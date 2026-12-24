"""
Runs on the messages of a record, which keeps what is said in them.
"""
include "./run_records.elisa.inc"
include "./kernel_library.elisa.inc"

extend KernelLibrary:
    private:
        # The names that a record has for the references of a plan's experts.
        def references_named(state: KernelState&, record: mutable RunRecord&, experts: view[ExpertNumber]) -> darray[i64] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for expert in experts |record, names: darray[i64] = []| -> names:
                name: i64 = |record|
                    reference: darray[u8] =
                        described: ExpertManifest = manifest(state, expert)
                        reference_of(&described)
                    RunRecords::named(record, reference[:]) can Global{Read,Write}
                names.push(name)

        # How a record keeps a message of a type that has this name in it.
        def recorded_as(work: RunWork&, type_name: i64, references: view[i64], confidences: NumberMap&, place: usize) -> RecordedMessage can[Abort.Panic]:
            match work.following.trail.origins[place]:
                TrailOrigin.Expert(expert): RecordedMessage{type_name: type_name, kind: RecordedKind.Expert, detail: references[expert], expert: work.asking.experts[expert].number, confidence: confidence_of(work, confidences, expert, work.following.numbers[place])}
                TrailOrigin.Question(expert): RecordedMessage{type_name: type_name, kind: RecordedKind.Question, detail: references[expert], expert: work.asking.experts[expert].number, confidence: null}
                TrailOrigin.Element(element): RecordedMessage{type_name: type_name, kind: RecordedKind.Element, detail: element, expert: 0, confidence: null}
                TrailOrigin.Collected: RecordedMessage{type_name: type_name, kind: RecordedKind.Collected, detail: 0, expert: 0, confidence: null}
                _: RecordedMessage{type_name: type_name, kind: RecordedKind.Given, detail: 0, expert: 0, confidence: null}

        # How sure an expert said that it was, or null for one that only passes on what it is given. `confidences` has where the
        # run keeps it for each message.
        def confidence_of(work: RunWork&, confidences: NumberMap&, expert: i64, message: ValueNumber) -> f64? can[Abort.Panic]:
            return null if work.asking.by[expert] == Answers.Input
            place: i64 = NumberMaps::found(confidences, message.number, -1)
            work.store.confidences[place] if place >= 0 else null

        # Adds what a run said, and gives the record's number of each of its messages. `given` are those of its inputs.
        def run_recorded(state: KernelState&, record: mutable RunRecord&, work: RunWork&, given: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            confidences: NumberMap =
                for place, message in work.store.answers.enumerate() |found: NumberMap = NumberMaps::empty()| -> found:
                    NumberMaps::put(&found, message, place.i64())
            references: darray[i64] = references_named(state, record, work.asking.experts[:]) can Global{Read,Write}
            for place, origin in work.following.trail.origins.enumerate() |record, numbers: darray[i64] = []| -> numbers:
                number: i64 = |record|
                    match origin:
                        TrailOrigin.Given: given[place]
                        TrailOrigin.Same(message): numbers[message]
                        _: message_recorded(state, record, work, references[:], &confidences, numbers[:], place) can Global{Read,Write}
                numbers.push(number)

        def message_recorded(state: KernelState&, record: mutable RunRecord&, work: RunWork&, references: view[i64], confidences: NumberMap&, numbers: view[i64], place: usize) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            type_name: i64 = RunRecords::named(record, Places::name(&state.types, work.asking.run.messages[place].kind)) can Global{Read,Write}
            parents: darray[i64] = [numbers[parent] for parent in Rows::row(&work.following.trail.parents, place.i64())]
            value: i64 = work.following.numbers[place].number
            RunRecords::added(record, recorded_as(work, type_name, references, confidences, place), work.store.values.bytes[work.store.values.bounds[value]:work.store.values.bounds[value + 1]], parents[:])

        # Runs a plan on messages of a record. The number is that of the message it ends with, or below nought where it stops.
        def worked_in(state: KernelState&, record: mutable RunRecord&, plan: Kernels::PlanNumber, given: view[i64], allowed: Allowance, granted: Kernels::Granted, results: bool) -> (attempt: Kernels::Attempt, number: i64) error[KernelError] can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            raise KernelError.Input if any number in given where number < 0 or number >= RunRecords::count(record)
            work: mutable RunWork =
                values: darray[Kernels::Value] = [Kernels::Value{type_name: Places::name(&record.names, record.messages[number].type_name).sview(), bytes: RunRecords::bytes(record, number)} for number in given]
                try (work_begun(state, &state.plans[try admitted(state, plan, granted)], values[:], allowed, RunKeeping{trail: true, results: results}) can Global{Read,Write})
            attempt: Kernels::Attempt = work_ended_storing(&work) can Global{Read,Write}
            numbers: darray[i64] = run_recorded(state, record, &work, given) can Global{Read,Write}
            RunRecords::spent(record, calls_made(&work), work.asking.run.spending.paid)
            (attempt, numbers[HostedRuns::last_number(&work.asking.run)] if attempt is Kernels::Attempt.Answered(_) else -1)

    public:
        # Runs a plan on messages of a record, which keeps what is said on the way, also where the run stops.
        def attempted_in(state: KernelState&, record: mutable RunRecord&, plan: Kernels::PlanNumber, given: view[i64], allowed: Allowance, granted: Kernels::Granted) -> (attempt: Kernels::Attempt, number: i64) can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            can AnswerStore with NothingStored():
                return attempted_in_storing(state, record, plan, given, allowed, granted, false) can Global{Read,Write}

        # The same, where the host may have `results` of the experts that were identified.
        def attempted_in_storing(state: KernelState&, record: mutable RunRecord&, plan: Kernels::PlanNumber, given: view[i64], allowed: Allowance, granted: Kernels::Granted, results: bool) -> (attempt: Kernels::Attempt, number: i64) can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            attempt, number = |record|
                catch (worked_in(state, record, plan, given, allowed, granted, results) can Global{Read,Write}):
                    ended: ended
                    error reason: (Kernels::Attempt.Stopped(reason, 0, 0.0), -1)
            (attempt if (Native::let_go() can Global{Read,Write}) else unreleased(attempt), number)

        # The same for a plan whose experts all stand in libraries.
        def attempted_in_with_libraries(state: KernelState&, record: mutable RunRecord&, plan: Kernels::PlanNumber, given: view[i64], allowed: Allowance, granted: Kernels::Granted) -> (attempt: Kernels::Attempt, number: i64) can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            catch in_libraries(state, plan):
                _:
                    can OwnExperts with NoOwnExperts():
                        return attempted_in(state, record, plan, given, allowed, granted) can Global{Read,Write}
                error reason: (Kernels::Attempt.Stopped(reason, 0, 0.0), -1)
