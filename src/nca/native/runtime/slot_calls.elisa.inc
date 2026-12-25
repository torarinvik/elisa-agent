"""
Experts in libraries that call slots while they work (`abi/expert_abi.elisa`), within a run on bytes. The library stays entered
while the filling of a slot runs. Each call is a run of its own over the same plan, which may spend what the run around it has
left and is then counted there: nothing that the library's call came from grows meanwhile. Nobody asks experts of the program's
own there or looks for results that it keeps, since a library's call cannot hand on the program's handlers. A run that keeps a
trail keeps what was said in its slots too.
"""
include "../graphs/slot_steps.elisa.inc"

# The place of a library among the plan's experts, and the message of the run that comes next.
struct SlotCaller:
    place: i64
    next: i64

# One entry into a library, which the runtime gets back with each call of a slot.
struct SlotWork:
    asking: mutable ByteRun&
    store: ByteMessages&
    # The node that asks the library, and who is named where the library does not keep to its contract.
    node: i64
    asker: ExpertNumber
    caller: SlotCaller
    # What went wrong within a call, after which no other is served.
    stopped: mutable HostedError?

extend PlanRuns:
    public:
        # A run of the plan that ends at a node, on messages of these types, for the expert that is invoked now. It may spend
        # what is left around it, and the experts whose plans are running no more than they may.
        def aside(run: PlanRun&, node: i64, kinds: view[i64]) -> PlanRun error[RunError] can[Memory.Allocate, Abort.Panic]:
            within: mutable PlanRun = PlanRun{
                nodes: run.nodes.clone(), links: run.links.clone(), experts: run.experts.clone(), messages: [], bound: [], chains: [], fillings: run.fillings.clone(), tasks: [], values: [],
                spending: RunSpending{calls: run.spending.calls, funds: run.spending.funds, paid: 0.0}, limits: run.limits.clone(), watch: RunWatches::of(run.watch.expert), cached: false, told: []}
            _ = |within|
                inputs: RunScope = with_inputs(&within, kinds, -1, top(run).scope.fillings, Everything, false)
                _ = begun(&within, TaskStep.Ending, -1, inputs, 0)
                _ = begun(&within, TaskStep.Visit, node, inputs, 0)
            within

        # Counts what such a run has spent, which had so many calls to spend.
        def counted(run: mutable PlanRun&, within: PlanRun&, had: i64) -> void can[Abort.Panic]:
            calls, paid = (had - within.spending.calls, within.spending.paid)
            run.spending.calls <- run.spending.calls - calls
            run.spending.funds <- run.spending.funds - paid
            run.spending.paid <- run.spending.paid + paid
            RunWatches::rejoined(&run.watch, &within.watch)
            for place in 0..<run.limits.count |run|:
                run.limits[place].calls <- run.limits[place].calls - calls
                run.limits[place].funds <- run.limits[place].funds - paid

extend Native:
    private:
        handler static LibrariesAlone(unserved: mutable ExpertNumber?&) for AskedExperts:
            def invoke(expert: ExpertNumber, inputs: view[view[u8]]) -> OwnAnswer:
                unserved <- expert
                OwnAnswer.Failed

        def slot_called(context: mutable void&?, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Abort.Panic, Memory.Allocate, Global{Read,Write}]:
            confidence <- 0.0
            if context is place:
                # The library has the context of `slots_reply` alone, whose work lives until the library has answered. What the
                # filling's libraries are given is checked as in every run.
                trusted Unsafe.PointerCast, Unsafe.PointerArithmetic:
                    answer: SlotAnswer = filling_told(place.cast[mutable SlotWork&], slot, storage, starts, stops, output) can Global{Read,Write}
                    confidence <- answer.confidence
                    return answer.length
            -1

        # What the library is told of a call: an answer without bytes where the filling abstained, and -1 for its length where
        # the run has stopped.
        def filling_told(work: mutable SlotWork&, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8]) -> SlotAnswer can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            return SlotAnswer{length: -1, confidence: 0.0} if work.stopped is not null
            catch (filling_answered(work, slot, storage, starts, stops, output) can Global{Read,Write}):
                answer: answer
                error reason:
                    return SlotAnswer{length: 0, confidence: 0.0} if reason is HostedError.Abstained(_)
                    work.stopped <- reason
                    SlotAnswer{length: -1, confidence: 0.0}

        # Runs what fills a slot and writes its answer, and keeps what is said in it if the run around it keeps a trail.
        def filling_answered(work: mutable SlotWork&, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8]) -> SlotAnswer error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            store: mutable ByteMessages = try given_to_slot(work, slot, storage, starts, stops)
            asking: mutable ByteRun = try filling_run(work, slot)
            if asking.filled is record:
                SlotTrails::entered(record, asking.level)
            bytes: darray[u8] = |work, asking, store|
                had: i64 = asking.run.spending.calls
                defer block:
                    PlanRuns::counted(&work.asking.run, &asking.run, had)
                following: mutable Following = try followed_from(&asking.run, &store, store.reporting)
                defer block:
                    slot_trail_kept(work, &asking, &following, &store)
                try (ended_in_libraries(&asking, &following, &store) can Global{Read,Write})
            raise HostedError.Failed(work.asker) if bytes.count > output.len
            output[0:bytes.count] <- bytes
            SlotAnswer{length: bytes.count.i64(), confidence: store.confidence}

        # The types of what a slot takes, or null where the library's expert has no such slot.
        def slot_types[@storage](work: SlotWork& @storage, slot: i64) -> view[i64]? @storage can[Abort.Panic]:
            return null if slot < 0 or slot >= work.asking.run.nodes[work.node].slots
            Rows::row(&work.asking.slots.types, work.asking.slots.first[work.node] + slot)

        # What the library gave a slot, which has to be what the slot takes, as the messages of a run.
        def given_to_slot(work: SlotWork&, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64]) -> ByteMessages error[HostedError] can[Memory.Allocate, Abort.Panic]:
            raise HostedError.Failed(work.asker) if:
                (get slot_types(work, slot) else raise HostedError.Failed(work.asker)).len != starts.len or stops.len != starts.len
                any place in 0..<starts.len where starts[place] < 0 or stops[place] <= starts[place] or stops[place] > storage.len.i64()
            values: mutable ByteValues = ByteValues{bytes: [], bounds: [0]}
            for place, start in starts.enumerate() |values|:
                _ = message_kept(&values, storage[start:stops[place]])
            ByteMessages{values: values, room: PortRoom{starts: [], stops: []}, steps: work.store.steps, capacities: work.store.capacities, places: work.store.places, cursors: NumberMaps::empty(), confidence: 1.0, reporting: work.store.reporting, answers: [], confidences: []}

        def filling_run(work: SlotWork&, slot: i64) -> ByteRun error[HostedError] can[Memory.Allocate, Abort.Panic]:
            run: PlanRun =
                node: PlanNode = work.asking.run.nodes[work.node]
                try PlanRuns::aside(&work.asking.run, work.asking.run.links[node.first + node.arguments + slot], (get slot_types(work, slot) else raise HostedError.Shape)) else raise HostedError.Shape
            ByteRun{run: run, experts: work.asking.experts, by: work.asking.by, questions: work.asking.questions, waiting: [], stored: [false for _ in work.asking.stored], slots: work.asking.slots, filled: work.asking.filled, level: work.asking.level + 1}

        # Keeps the messages of a slot's run for the run around it. What the library gave the slot came from all that it had heard.
        handler static AroundSlot(record: mutable SlotRecord&, level: usize, caller: SlotCaller) for SaidMessages:
            def given(place: i64, type_name: i64, bytes: view[u8]) -> i64:
                heard: darray[i64] = record.levels[level].heard.clone()
                SlotTrails::kept(record, level, FilledMessage{type_name: type_name, origin: TrailOrigin.Question(caller.place), confidence: null, before: caller.next}, bytes, heard[:])

            def said(type_name: i64, origin: TrailOrigin, confidence: f64?, bytes: view[u8], parents: view[i64]) -> i64:
                SlotTrails::kept(record, level, FilledMessage{type_name: type_name, origin: origin, confidence: confidence, before: caller.next}, bytes, parents)

        # Keeps what was said in a slot, also where its run stopped. Only an answer is heard by the library.
        def slot_trail_kept(work: mutable SlotWork&, asking: ByteRun&, following: Following&, store: ByteMessages&) -> void can[Memory.Allocate, Abort.Panic]:
            if work.asking.filled is record:
                numbers: darray[i64] = numbers_around(record, work.asking.level, work.caller, asking, following, store)
                if HostedRuns::has_ended(following):
                    SlotTrails::told_library(record, work.asking.level, numbers[HostedRuns::last_number(&asking.run)])

        def numbers_around(record: mutable SlotRecord&, level: usize, caller: SlotCaller, asking: ByteRun&, following: Following&, store: ByteMessages&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            can SaidMessages with AroundSlot(record, level, caller):
                return trail_told(asking, following, store)

        # The number of each message of a run that keeps a trail, for whoever keeps them.
        def trail_told(asking: ByteRun&, following: Following&, store: ByteMessages&) -> darray[i64] can[SaidMessages, Memory.Allocate, Abort.Panic]:
            confidences: darray[f64?] = confidences_told(store, following, asking.by[:])
            if asking.filled is record:
                SlotTrails::told(&asking.run, following, &record.levels[asking.level], store.values.bytes[:], store.values.bounds[:], confidences[:])
            else:
                filled: FilledSlots = SlotTrails::nothing()
                SlotTrails::told(&asking.run, following, &filled, store.values.bytes[:], store.values.bounds[:], confidences[:])

        def ended_in_libraries(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> darray[u8] error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            unserved: mutable ExpertNumber? = null
            catch (ended_alone(asking, following, store, &unserved) can Global{Read,Write}):
                bytes: bytes
                error reason: raise (HostedError.Unserved(expert) if unserved is expert else reason)

        def ended_alone(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&, unserved: mutable ExpertNumber?&) -> darray[u8] error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            can AskedExperts with LibrariesAlone(unserved):
                can AnswerStore with NothingStored():
                    return try (ended_with(asking, following, store) can Global{Read,Write})

        # What a library that calls slots writes to `output`, given these messages.
        def slots_reply(work: mutable SlotWork&, entry: void&, inputs: view[ValueNumber], output: mutable view[u8]) -> Reply error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}]:
            calls: SlotCalls =
                context: mutable void&? = work.cast[mutable void&?] can Unsafe.PointerCast
                SlotCalls{context: context, slots: work.asking.run.nodes[work.node].slots, call: slot_called}
            reply: Reply = |output|
                nothing: u8[1] = [0]
                starts: darray[i64] = [work.store.values.bounds[input.number] for input in inputs]
                stops: darray[i64] = [work.store.values.bounds[input.number + 1] for input in inputs]
                invoke_with_slots(entry, false, work.store.values.bytes[:], starts[:], stops[:], nothing[0:0], output, 0, output.len.i64(), &calls)
            if work.stopped is reason:
                raise reason
            reply

        # Asks an expert that calls slots.
        def slots_served(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&, place: i64, entry: void&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}]:
            message: ValueNumber = |asking, store|
                try slots_answer(asking, following, store, place, entry)
            nothing: i64[1] = [0]
            try HostedRuns::answered(&asking.run, following, message, nothing[0:0])

        def slots_answer(asking: mutable ByteRun&, following: Following&, store: mutable ByteMessages&, place: i64, entry: void&) -> ValueNumber error[HostedError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}]:
            output: mutable darray[u8] = [0 for _ in 0..<store.capacities[place]]
            asker: ExpertNumber = responsible_for(asking, place)
            given: darray[i64] = HostedRuns::trailed_inputs(&asking.run, following)
            if asking.filled is record:
                SlotTrails::asked(record, asking.level, given[:])
            reply: Reply = |asking, output|
                inputs: darray[ValueNumber] = HostedRuns::inputs(&asking.run, following)
                work: mutable SlotWork = SlotWork{asking: asking, store: store, node: asking.run.told[2], asker: asker, caller: SlotCaller{place: place, next: following.numbers.count.i64()}, stopped: null}
                try slots_reply(&work, entry, inputs[:], output[:])
            raise HostedError.Abstained(asker) if reply.length == 0
            raise HostedError.Untried(asker, shortage) if Shortage.from_value(reply.length) is shortage
            raise HostedError.Failed(asker) if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0)
            if asking.filled is record:
                SlotTrails::answered(record, asking.level, given.count, following.numbers.count.i64())
            kept_reply(store, output[0:reply.length], reply.confidence)

        def kept_reply(store: mutable ByteMessages&, bytes: view[u8], confidence: f64) -> ValueNumber can[Memory.Allocate, Abort.Panic]:
            message: ValueNumber = message_kept(&store.values, bytes)
            sure_of(store, message, confidence)
            message
