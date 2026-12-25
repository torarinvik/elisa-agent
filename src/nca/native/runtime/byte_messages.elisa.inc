"""
The messages of a run as bytes, for experts in libraries. A sequence is a count and then each element behind its length, as in
`sequence_execution.elisa.inc`.
"""
include "./slot_trails.elisa.inc"
include "./port_host.elisa.inc"
include "../public/own_experts.elisa"
include "../sequence_execution.elisa.inc"

struct ByteMessages:
    values: mutable ByteValues
    room: mutable PortRoom
    # The open library of each of the plan's experts, or null for one that has none; the most bytes of its answers;
    # and where an expert stands among them.
    steps: darray[BoundStep?]
    capacities: darray[i64]
    places: NumberMap
    # Where the next element of each sequence begins that is being mapped over.
    cursors: mutable NumberMap
    # The least that an expert held its answer right with.
    confidence: mutable f64
    # If each answer's own is kept: the messages that experts gave, and how sure each was.
    reporting: mutable bool
    answers: mutable darray[i64]
    confidences: mutable darray[f64]

# The experts of the program's own as a run on bytes asks them. Whoever runs it says what each may do (`OwnExperts`).
effect AskedExperts:
    def invoke(expert: ExpertNumber, inputs: view[view[u8]]) -> OwnAnswer

extend Native:
    private:
        handler static ByteHost(store: mutable ByteMessages&) for MessageHost:
            def invoke(expert: ExpertNumber, inputs: view[ValueNumber]) -> Asked:
                library_answer(store, expert, inputs)

            def element(sequence: ValueNumber, place: i64) -> Element:
                try next_element(store, sequence, place) else Element.Malformed

            def joined(elements: view[ValueNumber]) -> ValueNumber:
                sequence_kept(store, elements)

        def library_answer(store: mutable ByteMessages&, expert: ExpertNumber, inputs: view[ValueNumber]) -> Asked can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            while store.room.starts.count < inputs.len |store|:
                store.room.starts.push(0)
                store.room.stops.push(0)
            place: i64 = NumberMaps::found(&store.places, expert.number, -1)
            return Asked.Failed if place < 0
            step: BoundStep = get (store.steps[place]) else return Asked.Failed
            reply_kept(store, port_reply(step, store.capacities[place], inputs, &store.values, &store.room))

        def reply_kept(store: mutable ByteMessages&, reply: Reply) -> Asked can[Memory.Allocate, Abort.Panic]:
            return Asked.Abstained if reply.length == 0
            return Asked.Untried(shortage) if Shortage.from_value(reply.length) is shortage
            message: ValueNumber = get port_answer(reply, &store.values) else return Asked.Failed
            sure_of(store, message, reply.confidence)
            Asked.Answered(message)

        # Counts how sure an expert was of its answer.
        def sure_of(store: mutable ByteMessages&, message: ValueNumber, confidence: f64) -> void can[Memory.Allocate]:
            store.confidence <- min(store.confidence, confidence)
            if store.reporting:
                store.answers.push(message.number)
                store.confidences.push(confidence)

        # How sure each message's expert said that it was, or null for what no expert said and for one that only passes on what it is
        # given. `by` has who answers for each expert.
        def confidences_told(store: ByteMessages&, following: Following&, by: view[Answers]) -> darray[f64?] can[Memory.Allocate, Abort.Panic]:
            told: darray[f64?] =
                for place, message in store.answers.enumerate() |told: darray[f64?] = [null for _ in 0..<value_count(&store.values)]| -> told:
                    told[message] <- store.confidences[place]
            [(told[following.numbers[place].number] if origin is TrailOrigin.Expert(expert) and by[expert] != Answers.Input else null) for place, origin in following.trail.origins.enumerate()]

        def newest(values: ByteValues&) -> ValueNumber:
            ValueNumber{number: value_count(values) - 1}

        # Follows a run as far as libraries go.
        def followed_in_libraries(run: mutable PlanRun&, experts: view[ExpertNumber], by: view[Answers], following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can MessageHost with ByteHost(store):
                return try HostedRuns::followed(run, experts, by, following)

        def bytes_of[@storage](store: ByteMessages& @storage, message: ValueNumber) -> view[u8] @storage can[Abort.Panic]:
            store.values.bytes[store.values.bounds[message.number]:store.values.bounds[message.number + 1]]

        def given_bytes[@storage](store: ByteMessages& @storage, inputs: view[ValueNumber]) -> darray[view[u8]] @storage can[Memory.Allocate, Abort.Panic]:
            [bytes_of(store, input) for input in inputs]

        # Keeps what an expert of the program's own answers to these messages. Where it does not, `responsible` is named.
        def own_answer(store: mutable ByteMessages&, expert: ExpertNumber, responsible: ExpertNumber, inputs: view[ValueNumber]) -> ValueNumber error[HostedError] can[AskedExperts, Memory.Allocate, Abort.Panic]:
            answer: OwnAnswer =
                given: darray[view[u8]] = given_bytes(store, inputs)
                AskedExperts.invoke(expert, given[:])
            match answer:
                OwnAnswer.Value(bytes, confidence):
                    raise HostedError.Failed(responsible) if bytes.count == 0 or not (confidence >= 0.0 and confidence <= 1.0)
                    message: ValueNumber = message_kept(&store.values, bytes[:])
                    sure_of(store, message, confidence)
                    message
                OwnAnswer.Abstained: raise HostedError.Abstained(responsible)
                OwnAnswer.Failed: raise HostedError.Failed(responsible)
                OwnAnswer.Untried(shortage): raise HostedError.Untried(responsible, shortage)

        def kept_copy(values: mutable ByteValues&, start: i64, stop: i64) -> void can[Memory.Allocate, Abort.Panic]:
            first: i64 = room_for(values, stop - start)
            copied(values, start, first, stop - start)
            values.bounds.push(first + stop - start)

        def copied(values: mutable ByteValues&, start: i64, first: i64, size: i64) -> void can[Abort.Panic]:
            for place in 0..<size |values|:
                values.bytes[first + place] <- values.bytes[start + place]

        def next_element(store: mutable ByteMessages&, sequence: ValueNumber, place: i64) -> Element error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            start, stop = try element_bounds(store, sequence, place)
            return Element.End if start < 0
            NumberMaps::put(&store.cursors, sequence.number, stop)
            kept_copy(&store.values, start, stop)
            Element.Found(newest(&store.values))

        # Where an element begins and ends among all bytes, or below nought where the sequence has no more. The elements are
        # asked for in their order.
        def element_bounds(store: ByteMessages&, sequence: ValueNumber, place: i64) -> (start: i64, stop: i64) error[EpisodeError] can[Abort.Panic]:
            limit: i64 = store.values.bounds[sequence.number + 1]
            cursor, count =
                first: i64 = store.values.bounds[sequence.number]
                (first + 8 if place == 0 else NumberMaps::found(&store.cursors, sequence.number, limit), try PackedSequence::length_word(store.values.bytes[first:limit], 0))
            if place == count:
                raise EpisodeError.InvalidObservation if cursor != limit
                (-1, -1)
            else:
                size: i64 = try PackedSequence::length_word(store.values.bytes[cursor:limit], 0)
                raise EpisodeError.InvalidObservation if size == 0 or size > limit - cursor - 8
                (cursor + 8, cursor + 8 + size)

        def sequence_kept(store: mutable ByteMessages&, elements: view[ValueNumber]) -> ValueNumber can[Memory.Allocate, Abort.Panic]:
            _ = |store|
                length: i64 = (length + 8 + store.values.bounds[element.number + 1] - store.values.bounds[element.number] for element in elements with length: i64 = 8)
                first: i64 = room_for(&store.values, length)
                PackedSequence::write_word(elements.len.i64(), store.values.bytes[first:first + 8], 0)
                for element in elements |store, cursor: i64 = first + 8|:
                    cursor <- |store|
                        start, stop = (store.values.bounds[element.number], store.values.bounds[element.number + 1])
                        PackedSequence::write_word(stop - start, store.values.bytes[cursor:cursor + 8], 0)
                        copied(&store.values, start, cursor + 8, stop - start)
                        cursor + 8 + stop - start
                store.values.bounds.push(first + length)
            newest(&store.values)

    public:
        # Ends a call that opened libraries, and says whether each that may not stay open was closed.
        def let_go() -> bool can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            settled() can Global{Read,Write}

        # Opens the libraries of a plan's experts, which stay open until `let_go`, and keeps the messages that the plan is given,
        # one value after another.
        def byte_messages(ports: PortTable&, experts: view[ExpertNumber], payload: view[u8], ends: view[i64]) -> ByteMessages error[PortError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            values: ByteValues = try byte_values(payload, ends)
            steps, places =
                for place, expert in experts.enumerate() |steps: darray[BoundStep?] = [], places: NumberMap = NumberMaps::empty()| -> (steps, places):
                    steps.push((try (library_step(ports, expert) can Global{Read,Write})) if ports.versions[expert.number] > 0 else null)
                    NumberMaps::put(&places, expert.number, place.i64())
            ByteMessages{values: values, room: PortRoom{starts: [], stops: []}, steps: steps, capacities: [ports.capacities[expert.number] for expert in experts], places: places, cursors: NumberMaps::empty(), confidence: 1.0, reporting: false, answers: [], confidences: []}
