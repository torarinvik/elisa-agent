include "std:arena.elisa"
include "std:effects.elisa"
include "../abi/request_turns.elisa"
include "../abi/shortages.elisa"
include "../libraries/handles.elisa.inc"

"""
Conversations with independently loaded experts that ask while they work
(`abi/expert_requests.elisa`). An expert asks by suspending itself in its own library, so a
conversation is a loop here: its library is entered for each turn and has returned before the
question is answered. Questions are put through the effect `Outside`, which the caller
handles at once or suspends.
"""

# Caller-owned copies of request ports cross the library boundary.
alias RequestStorage = Abort.Panic, Memory.Allocate, Memory.Release

effect Outside:
    # Asks whoever started the inquiry for an answer of type OUTPUT to PORTS.
    def ask(output: i64, ports: darray[darray[u8]]) -> RequestReply

# A suspension can outlive the installation, so it cannot borrow a pointer.
# Each calling convention has its own address type. Keep the library loaded
# until all its invocations have ended.
struct RequestBegin:
    address: uintptr

struct RequestResume:
    address: uintptr

struct RequestCancel:
    address: uintptr

# Only the originating library can interpret a cell and generation.
struct RequestActions:
    resume: RequestResume
    cancel: RequestCancel

struct RequestLibrary:
    begin: RequestBegin
    actions: RequestActions

# The host keeps the callbacks with the ticket until it resumes or cancels.
# Neither may outlive the library.
struct RequestTicket:
    actions: RequestActions
    cell: u64
    generation: u64

struct Heard:
    state: TurnState
    request: i64
    confidence: f64
    pending: RequestTicket?
    ports: darray[darray[u8]]

# Distinguish a zero-port delivery from an omitted or repeated delivery.
const enum Receipt of i64:
    Pending = 0
    Received = 1
    Invalid = 2

# Caller-owned copy of the port ends followed by the payload.
struct Delivery:
    receipt: mutable Receipt
    block: mutable uintptr
    ports: mutable usize

module ForeignRequests:
    public:
        # The entries of a library that starts its work at the entry BEGINNING, or null where it
        # does not export all three.
        def entries(handle: void&, beginning: cstr = "nca_request_begin_v1") -> RequestLibrary?:
            begin: uintptr = address_of(LibraryHandles::symbol(handle, beginning))
            resume: uintptr = address_of(LibraryHandles::symbol(handle, "nca_request_resume_v1"))
            cancel: uintptr = address_of(LibraryHandles::symbol(handle, "nca_request_cancel_v1"))
            return null if begin == 0 or resume == 0 or cancel == 0
            RequestLibrary{begin: RequestBegin{address: begin},
                           actions: RequestActions{resume: RequestResume{address: resume},
                                                   cancel: RequestCancel{address: cancel}}}

        # Starts an invocation on PORTS.
        def begun(library: RequestLibrary, ports: darray[darray[u8]]&) -> Heard can[RequestStorage]:
            bytes, starts, stops =
                for port in ports |bytes: mutable darray[u8] = [], starts: mutable darray[i64] = [], stops: mutable darray[i64] = []| -> (bytes, starts, stops):
                    starts.push(bytes.count.i64())
                    bytes.extend(port)
                    stops.push(bytes.count.i64())
            turn: mutable RequestTurn = RequestTurn{request: 0, confidence: 0.0, cell: 0, generation: 0}
            delivery: mutable Delivery = Delivery{receipt: Receipt.Pending, block: 0, ports: 0}
            trusted Unsafe.PointerCast, Unsafe.PointerArithmetic:
                state: i64 = |turn, delivery|
                    receiver: TurnReceiver = receiver_of(&delivery)
                    empty: u8 = 0
                    nowhere: i64 = 0
                    entry: void& = library.begin.address.cast[void&]
                    entry.call_as[fn(u8&, usize, i64&, usize, i64&, usize, mutable RequestTurn&, TurnReceiver&) -> i64]((&bytes[0] if bytes.count > 0 else &empty), bytes.count, (&starts[0] if starts.count > 0 else &nowhere), starts.count, (&stops[0] if stops.count > 0 else &nowhere), stops.count, &turn, &receiver)
                return checked_turn(library.actions, state, turn, delivery) can RequestStorage

        def resumed(heard: Heard&, reply: RequestReply&) -> Heard can[RequestStorage]:
            ticket: RequestTicket = get heard.pending else return Heard{state: TurnState.Failed, request: 0, confidence: 0.0, pending: null, ports: []}
            turn: mutable RequestTurn = RequestTurn{request: 0, confidence: 0.0, cell: 0, generation: 0}
            delivery: mutable Delivery = Delivery{receipt: Receipt.Pending, block: 0, ports: 0}
            trusted Unsafe.PointerCast, Unsafe.PointerArithmetic:
                state: i64 = |turn, delivery|
                    receiver: TurnReceiver = receiver_of(&delivery)
                    empty: u8 = 0
                    entry: void& = ticket.actions.resume.address.cast[void&]
                    entry.call_as[fn(u64, u64, u8&, usize, i64, f64, mutable RequestTurn&, TurnReceiver&) -> i64](ticket.cell, ticket.generation, (&reply.value[0] if reply.value.count > 0 else &empty), reply.value.count, (TurnState.Answered.i64() if reply.answered else TurnState.Abstained.i64()), reply.confidence, &turn, &receiver)
                return checked_turn(ticket.actions, state, turn, delivery) can RequestStorage

        def dropped(heard: Heard&) -> void:
            if heard.pending is ticket:
                cancel(ticket)

        # Runs one expert on PORTS to its end, putting each of its questions outside as output
        # type the request it names.
        def conversed(library: RequestLibrary, ports: darray[darray[u8]]) -> RequestReply can[Outside, RequestStorage]:
            can RequestStorage:
                while heard.state == TurnState.Asking |heard: mutable Heard = begun(library, ports)| -> concluded(heard):
                    reply: RequestReply = outside_reply(heard) can Outside
                    heard <- resumed(heard, reply)

        # What an invocation that asks no more came to.
        def concluded(heard: Heard&) -> RequestReply can[Abort.Panic, Memory.Allocate]:
            return refused() if heard.state != TurnState.Answered or heard.ports.count != 1
            RequestReply{answered: true, value: heard.ports[0], confidence: heard.confidence}

        def refused() -> RequestReply:
            RequestReply{answered: false, value: [], confidence: 0.0}

    private:
        def cancel(ticket: RequestTicket) -> void:
            trusted Unsafe.PointerCast, Unsafe.PointerArithmetic:
                _ = ticket.actions.cancel.address.cast[void&].call_as[fn(u64, u64) -> i64](ticket.cell, ticket.generation)

        # Decode the integer only at the library boundary. A rejected question
        # still owns a suspended computation that its library must release.
        def checked_turn(actions: RequestActions, code: i64, turn: RequestTurn, delivery: Delivery) -> Heard can[RequestStorage]:
            ticket: RequestTicket = RequestTicket{actions: actions, cell: turn.cell, generation: turn.generation}
            state: TurnState =
                if delivery.receipt != Receipt.Received:
                    cancel(ticket) if code == TurnState.Asking.i64()
                    TurnState.Failed
                elif code == TurnState.Asking.i64():
                    TurnState.Asking
                elif code == TurnState.Answered.i64() and delivery.ports == 1 and turn.confidence >= 0.0 and turn.confidence <= 1.0:
                    TurnState.Answered
                elif code == TurnState.Abstained.i64() and delivery.ports == 0:
                    TurnState.Abstained
                elif Shortage.from_value(code) is shortage and delivery.ports == 0:
                    TurnState.LacksLibrary if shortage == Shortage.Library else TurnState.LacksFile
                else:
                    TurnState.Failed
            Heard{state: state, request: turn.request, confidence: turn.confidence,
                  pending: ticket if state == TurnState.Asking else null,
                  ports: unpacked(delivery, state) can RequestStorage}

        # The reply from outside to the question HEARD. Where the caller gives up instead, so is
        # the invocation that waits.
        def outside_reply(heard: Heard) -> RequestReply can[Outside, Abort.Panic, Memory.Allocate]:
            waits: mutable bool = true
            defer block:
                dropped(heard) if waits
            reply: RequestReply = Outside.ask(heard.request, heard.ports)
            waits <- false
            reply

        const EndBytes: usize = 8

        def address_of(symbol: void&?) -> uintptr:
            trusted Unsafe.PointerCast:
                return (get symbol else return 0).cast[uintptr]

        def receiver_of(delivery: mutable Delivery&) -> TurnReceiver:
            trusted Unsafe.PointerCast:
                return TurnReceiver{context: delivery.cast[mutable void&?], receive: received}

        # Require exactly one complete partition. Repeated ends denote empty ports.
        def partitioned(size: usize, ends: view[i64]) -> bool can[Abort.Panic]:
            return size == 0 if ends.len == 0
            ends[ends.len - 1] == size.i64() and all index in 0..<ends.len where ends[index] >= (ends[index - 1] if index > 0 else 0)

        # Copy while the library still owns the data. A zero-port question is
        # a successful delivery even though it needs no allocation.
        def received(context: mutable void&?, bytes: view[u8], ends: view[i64]) -> void can[Abort.Panic, Memory.Allocate]:
            trusted Unsafe.RawExtern, Unsafe.PointerCast, Unsafe.PointerArithmetic:
                place: mutable void& = get context else return
                delivery: mutable Delivery& = place.cast[mutable Delivery&]
                if delivery.receipt != Receipt.Pending or not (partitioned(bytes.len, ends) can Abort.Panic):
                    delivery.receipt <- Receipt.Invalid
                    return
                if ends.len == 0:
                    delivery.receipt <- Receipt.Received
                    return
                delivery.receipt <- Receipt.Invalid
                block: mutable heap void& = get (malloc(ends.len * EndBytes + bytes.len) can Memory.Allocate) else return
                laid: mutable i64& = block.cast[mutable i64&]
                for index, end in ends.enumerate() |laid|:
                    laid[index] <- end
                copied: mutable u8& = (block.cast[uintptr] + (ends.len * EndBytes).uintptr()).cast[mutable u8&]
                for index, byte in bytes.enumerate() |copied|:
                    copied[index] <- byte
                delivery.block <- block.cast[uintptr]
                delivery.receipt <- Receipt.Received
                delivery.ports <- ends.len

        # The ports of DELIVERY, whose memory is given back.
        def unpacked(delivery: Delivery, state: TurnState) -> darray[darray[u8]] can[RequestStorage]:
            return [] if delivery.block == 0
            trusted Unsafe.RawExtern, Unsafe.PointerCast, Unsafe.PointerArithmetic:
                if state == TurnState.Failed:
                    free(delivery.block.cast[heap void&]) can Memory.Release
                    return []
                ends: i64& = delivery.block.cast[i64&]
                bytes: u8& = (delivery.block + (delivery.ports * EndBytes).uintptr()).cast[u8&]
                ports: darray[darray[u8]] = [[bytes[index] for index in (ends[port - 1] if port > 0 else 0)..<ends[port]] for port in 0..<delivery.ports]
                free(delivery.block.cast[heap void&]) can Memory.Release
                return ports

