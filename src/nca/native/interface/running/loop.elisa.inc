"""
The live loop (THEORY §94) as C calls it: an open set of experts stepped over a store of channels.

`open` finds the expert libraries in a folder and keeps a route for every input and output channel that
one of them joins. `size` receives the numbers and bytes the loop takes, its routes and the bytes of one
step's answers. With too little memory lent it answers 7, so a first call may lend none. `memory` is the
path of a store made with `elisa_agent_store_create`, where each step's entries are written under the
step's number, or an empty path for none. `stream_bytes` is what an expert that streams its answers may
keep between steps, or 0 to ask every expert once a step.

Ownership. A loop is two arrays the caller owns. No call keeps a pointer to them, so copying both copies
the loop, saving both saves it, and freeing them ends it. The store is a file and outlives the loop. The
only thing the library keeps is the expert libraries it opened: at most `limit` of them between calls, as
`elisa_agent_experts_keep` last set, and 64 at first. A limit of 0 closes them all, so set it at the end and after
a library's file was replaced, which runs only once the old one has closed. While the limit is 0 every step opens its
libraries anew, and the system may keep some memory for each opening.

Steps. `sizes` holds the length of each input's entry, or -1 for none, and `entries` the entries one after
another. `lengths` receives the length of each route's answer, 0 for none or -1 if its expert failed, and
`answers` the answers, each at the place `routes` gives after the route's input and output. A step
that answers 20 changed nothing. One that answers 32 may have been written: open the loop again, which
goes on from the store's clock. The other failures leave the loop's arrays as after the last whole step.

`run` takes turns until it has taken `turns`, `turn` returns something other than 0, or `cancelled`, which
may be null, is nonzero. `turn` points to a function

    int32_t turn(void *context, uint64_t steps, const int64_t *lengths, const uint8_t *answers, int64_t *sizes, uint8_t *entries)

called before each step with what the last one answered, to fill in what the next one is given. In the
first turn `lengths` and `answers` hold what the caller put there. They hold the last answers when `run`
returns. `taken` receives the steps taken.

Threads. A loop takes one call at a time, and different loops may run on different threads, which
take turns to ask experts. Any thread may set `cancelled`, atomically. It is looked at between steps, so a
cancelled run answers 33 after at most one more, and can be run again. `turn` runs on the calling thread
and may call the library, but not with the same loop. An expert must not call this library.

Installed parameters. Some experts take parameters from the host for the stream of a route. `fitted_revision` receives the
revision that a route has now, 1 before any was installed, or answers 37 where a route takes none. `install` gives the
stream other parameters in place of revision `expected`, or with none, once after each such change, those it had
before. `review` asks an expert that revises itself for the revision after `expected`. `fresh` and `retained` are your
verdicts, 1 or 0, on new and on old cases, and both have to be 1. `revision` receives the new revision. Both answer 36
while the stream has more to answer, and 37 where nothing changed because the verdicts, the revision or the expert say no.
Parameters are kept among the loop's numbers. Where these do not fit in `numbers`, `install` answers 7, writes the
count needed to `size` and changes nothing: copy the loop to a longer array and install again.

A loop saved by an earlier version of this library is read, and written in the present format, which takes 4 numbers
more for each route. Where `numbers` has only the old length, a step, a run and a reset answer 7 and change nothing:
copy the loop to arrays of the size that `elisa_agent_loop_measure` tells, and call again.

A store's file grows with every step. To bound it, its only writer may write `elisa_agent_store_compact`
to a new file and rename that over the store, between steps or in `turn`.
"""
include "../../public/live/loop_types.elisa"
include "../../live/cells.elisa.inc"
include "../library_turns.elisa.inc"

# A channel the host gives entries to, and how many steps the store keeps them, or 0 for ever.
struct ElisaAgentInput layout(c):
    name: cstr
    type_name: cstr
    retention: i64

# A channel the host takes answers from, and the most bytes of one.
struct ElisaAgentOutput layout(c):
    name: cstr
    type_name: cstr
    capacity: i64

module LoopInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
        const Shape: i32 = 20
        const Configuration: i32 = 30
        const Folder: i32 = 31
        const Memory: i32 = 32
        const Cancelled: i32 = 33
        const Closing: i32 = 34
        const Waiting: i32 = 36
        const Refused: i32 = 37

        def refused(reason: LoopError) -> i32:
            match reason:
                LoopError.Input(_): Configuration
                LoopError.Output(_): Configuration
                LoopError.SameName(_): Configuration
                LoopError.Budget: Configuration
                LoopError.Confidence: Configuration
                LoopError.Competing(_): Configuration
                LoopError.Folder: Folder
                LoopError.Memory: Memory
                LoopError.Behind(_): Memory
                LoopError.Lost(_): Memory
                LoopError.OtherMemory: Memory
                LoopError.Step: Shape
                LoopError.Version: Shape
                LoopError.Damaged: Shape

        def requested(flag: u32&?) -> bool can[Unsafe.PointerCast]:
            place: u32& = get flag else return false
            (load[u32](place.cast[AtomicSlot[u32]&], MemoryOrder.Acquire) != 0) can Atomics.Load

        # One step of a loop at rest. What the step allocates is freed when it ends, so a run of any length
        # takes no more memory than its longest step.
        def stepped(numbers: mutable view[u64], bytes: mutable view[u8], sizes: view[i64], entries: view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> void error[LoopError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            loop: mutable LiveLoop = try LoopCells::woken(numbers, bytes)
            LibraryTurns::begun() can Global{Read,Write}
            catch (Live::stepped(loop, sizes, entries, lengths, answers) can Global{Read,Write}):
                next:
                    LibraryTurns::ended() can Global{Read,Write}
                    try LoopCells::kept(&next, numbers, bytes)
                error reason:
                    LibraryTurns::ended() can Global{Read,Write}
                    raise reason

        # Whether cells of an older format are too few for the present one, which a call would write them in.
        def outgrown(numbers: view[u64], bytes: view[u8]) -> bool can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return false if not LoopCells::is_older(numbers)
            catch LoopCells::woken(numbers, bytes):
                loop: LoopCells::measured(&loop).numbers > numbers.len
                # The call itself says what is wrong with them.
                error _: false

        # 0 keeps an entry for ever. A negative number is no number of steps, and `opened` refuses the input for it.
        def kept_for(retention: i64) -> u64?:
            null if retention == 0 else retention.u64()

        # A negative number is no room, and `opened` refuses the output for it.
        def room_of(capacity: i64) -> usize:
            capacity.usize() if capacity > 0 else 0

        def opened(folder: cstr, inputs: view[ElisaAgentInput], outputs: view[ElisaAgentOutput], terms: LoopTerms, memory: cstr) -> LiveLoop error[LoopError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            given: darray[LoopInput] = [LoopInput{name: input.name[:], type_name: input.type_name[:], retention: kept_for(input.retention)} for input in inputs]
            taken: darray[LoopOutput] = [LoopOutput{name: output.name[:], type_name: output.type_name[:], capacity: room_of(output.capacity)} for output in outputs]
            LibraryTurns::begun() can Global{Read,Write}
            catch (Live::opened(folder, &given, &taken, terms, memory if memory[:].len > 0 else null) can Global{Read,Write}):
                loop:
                    LibraryTurns::ended() can Global{Read,Write}
                    loop
                error reason:
                    LibraryTurns::ended() can Global{Read,Write}
                    raise reason

        # Take turns until `turns` are taken, the host ends the run or another thread cancels it.
        def ran(numbers: mutable view[u64], bytes: mutable view[u8], turns: u64, turn: void&, context: void&?, cancelled: u32&?, taken: mutable view[u64], sizes: mutable view[i64], entries: mutable view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> i32 error[LoopError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise LoopError.Step if sizes.len == 0 or entries.len == 0 or lengths.len == 0 or answers.len == 0
            while taken[0] < turns |numbers, bytes, taken, sizes, entries, lengths, answers| -> Success:
                return Cancelled if requested(cancelled)
                break if turn.call_as[fn(void&?, u64, i64&, u8&, mutable i64&, mutable u8&) -> i32](context, (try LoopCells::header_of(numbers)).steps, &lengths[0], &answers[0], &sizes[0], &entries[0]) != 0
                try stepped(numbers, bytes, sizes, entries, lengths, answers) can Global{Read,Write}
                taken[0] <- taken[0] + 1

        # Review a route's stream, or with a proposal install it. The loop at rest changes only as a whole.
        def changed(numbers: mutable view[u64], bytes: mutable view[u8], route: u64, expected: u64, fresh: u32, retained: u32, proposal: view[f64]?, revision: mutable view[u64], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if revision.len != 1 or size.len != 1
            catch LoopCells::woken(numbers, bytes):
                woken:
                    return Shape if route >= woken.streams.count.u64()
                    loop: mutable LiveLoop = move woken
                    LibraryTurns::begun() can Global{Read,Write}
                    came: Reviewed = |loop|
                        if proposal is parameters:
                            Live::install(&loop, route.usize(), expected, fresh != 0, retained != 0, parameters) can Global{Read,Write}
                        else:
                            Live::review(&loop, route.usize(), expected, fresh != 0, retained != 0) can Global{Read,Write}
                    LibraryTurns::ended() can Global{Read,Write}
                    match came:
                        Reviewed.Refused: Refused
                        Reviewed.Waiting: Waiting
                        Reviewed.Installed(number): settled(&loop, numbers, bytes, number, revision, size)
                error reason: refused(reason)

        def settled(loop: LiveLoop&, numbers: mutable view[u64], bytes: mutable view[u8], number: u64, revision: mutable view[u64], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            size[0] <- LoopCells::measured(loop).numbers.u64()
            return Small if size[0] > numbers.len.u64()
            revision[0] <- number
            catch LoopCells::kept(loop, numbers, bytes):
                _: Success
                error reason: refused(reason)

    public:
        # Keep at most `limit` expert libraries open between calls, closing the others now.
        def keep(limit: u64, open: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if open.len != 1 or limit > 0x7fffffffffffffff
            can Global{Read,Write}:
                LibraryTurns::begun()
                closed: bool = ResidentLibraries::kept(limit.i64())
                open[0] <- ResidentLibraries::resident().u64()
                LibraryTurns::ended()
                Success if closed else Closing

        # `keep` by the name and with the numbers it was first published with.
        def keep_signed(limit: i64, resident: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if limit < 0 or resident.len != 1
            open: mutable u64[1] = []
            status: i32 = keep(limit.u64(), open[0:1]) can Global{Read,Write}
            resident[0] <- open[0].i64()
            status

        # `size` receives the numbers and bytes the loop takes, its routes and the bytes of its answers.
        def open(folder: cstr, inputs: view[ElisaAgentInput], outputs: view[ElisaAgentOutput], budget: i64, confidence: f64, memory: cstr, stream_bytes: u64, numbers: mutable view[u64], bytes: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if size.len != 4
            catch (opened(folder, inputs, outputs, LoopTerms{budget: budget, confidence: confidence, stream_bytes: stream_bytes.usize()}, memory) can Global{Read,Write}):
                loop:
                    needed: LoopSize = LoopCells::measured(&loop)
                    size[0] <- needed.numbers.u64()
                    size[1] <- needed.bytes.u64()
                    size[2] <- loop.table.routes.count.u64()
                    size[3] <- Live::answer_bytes(&loop).u64()
                    return Small if needed.numbers > numbers.len or needed.bytes > bytes.len
                    catch LoopCells::kept(&loop, numbers, bytes):
                        _: Success
                        error reason: refused(reason)
                error reason:
                    refused(reason)

        # Each route's input, its output, and where its answer starts among a step's answers.
        def routes(numbers: view[u64], bytes: view[u8], places: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            catch LoopCells::woken(numbers, bytes):
                loop:
                    return Shape if places.len != 3 * loop.table.routes.count
                    for index, route in loop.table.routes.enumerate() |places| -> Success:
                        places[3 * index] <- route.input.u64()
                        places[3 * index + 1] <- route.output.u64()
                        places[3 * index + 2] <- route.offset.u64()
                error reason:
                    refused(reason)

        def step(numbers: mutable view[u64], bytes: mutable view[u8], sizes: view[i64], entries: view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Small if outgrown(numbers, bytes)
            catch (stepped(numbers, bytes, sizes, entries, lengths, answers) can Global{Read,Write}):
                _: Success
                error reason: refused(reason)

        def run(numbers: mutable view[u64], bytes: mutable view[u8], turns: u64, turn: void&, context: void&?, cancelled: u32&?, taken: mutable view[u64], sizes: mutable view[i64], entries: mutable view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if taken.len != 1
            taken[0] <- 0
            return Small if outgrown(numbers, bytes)
            catch (ran(numbers, bytes, turns, turn, context, cancelled, taken, sizes, entries, lengths, answers) can Global{Read,Write}):
                status: status
                error reason: refused(reason)

        # Forget the answers before and the suspended streams. The store and its clock stay.
        def reset(numbers: mutable view[u64], bytes: mutable view[u8]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Small if outgrown(numbers, bytes)
            catch LoopCells::woken(numbers, bytes):
                loop:
                    rested: mutable LiveLoop = move loop
                    rested <- Live::reset(rested)
                    catch LoopCells::kept(&rested, numbers, bytes):
                        _: Success
                        error reason: refused(reason)
                error reason:
                    refused(reason)

        # `size` receives the numbers and bytes that the loop takes in the present format.
        def measure(numbers: view[u64], bytes: view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if size.len != 2
            catch LoopCells::woken(numbers, bytes):
                loop:
                    needed: LoopSize = LoopCells::measured(&loop)
                    size[0] <- needed.numbers.u64()
                    size[1] <- needed.bytes.u64()
                    Success
                error reason: refused(reason)

        # The revision of the parameters of a route's stream.
        def fitted(numbers: view[u64], bytes: view[u8], route: u64, revision: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if revision.len != 1
            catch LoopCells::woken(numbers, bytes):
                loop:
                    return Shape if route >= loop.streams.count.u64()
                    return Refused if not loop.streams[route.usize()].fitted
                    revision[0] <- loop.streams[route.usize()].parameters.revision
                    Success
                error reason: refused(reason)

        def review(numbers: mutable view[u64], bytes: mutable view[u8], route: u64, expected: u64, fresh: u32, retained: u32, revision: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            # A review changes no parameters, so what a loop at rest takes stays as it was.
            size: mutable u64[1] = []
            changed(numbers, bytes, route, expected, fresh, retained, null, revision, size[:]) can Global{Read,Write}

        def install(numbers: mutable view[u64], bytes: mutable view[u8], route: u64, expected: u64, fresh: u32, retained: u32, proposal: view[f64], revision: mutable view[u64], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            changed(numbers, bytes, route, expected, fresh, retained, proposal, revision, size) can Global{Read,Write}

export type ElisaAgentInput
export type ElisaAgentOutput
export fn elisa_agent_experts_keep(limit: u64, open: mutable view[u64]) -> i32 = LoopInterface::keep
export fn elisa_agent_keep_libraries(limit: i64, resident: mutable view[i64]) -> i32 = LoopInterface::keep_signed
export fn elisa_agent_loop_open(folder: cstr, inputs: view[ElisaAgentInput], outputs: view[ElisaAgentOutput], budget: i64, confidence: f64, memory: cstr, stream_bytes: u64, numbers: mutable view[u64], bytes: mutable view[u8], size: mutable view[u64]) -> i32 = LoopInterface::open
export fn elisa_agent_loop_routes(numbers: view[u64], bytes: view[u8], places: mutable view[u64]) -> i32 = LoopInterface::routes
export fn elisa_agent_loop_step(numbers: mutable view[u64], bytes: mutable view[u8], sizes: view[i64], entries: view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> i32 = LoopInterface::step
export fn elisa_agent_loop_run(numbers: mutable view[u64], bytes: mutable view[u8], turns: u64, turn: void&, context: void&?, cancelled: u32&?, taken: mutable view[u64], sizes: mutable view[i64], entries: mutable view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> i32 = LoopInterface::run
export fn elisa_agent_loop_reset(numbers: mutable view[u64], bytes: mutable view[u8]) -> i32 = LoopInterface::reset
export fn elisa_agent_loop_measure(numbers: view[u64], bytes: view[u8], size: mutable view[u64]) -> i32 = LoopInterface::measure
export fn elisa_agent_loop_fitted_revision(numbers: view[u64], bytes: view[u8], route: u64, revision: mutable view[u64]) -> i32 = LoopInterface::fitted
export fn elisa_agent_loop_review(numbers: mutable view[u64], bytes: mutable view[u8], route: u64, expected: u64, fresh: u32, retained: u32, revision: mutable view[u64]) -> i32 = LoopInterface::review
export fn elisa_agent_loop_install(numbers: mutable view[u64], bytes: mutable view[u8], route: u64, expected: u64, fresh: u32, retained: u32, proposal: view[f64], revision: mutable view[u64], size: mutable view[u64]) -> i32 = LoopInterface::install
