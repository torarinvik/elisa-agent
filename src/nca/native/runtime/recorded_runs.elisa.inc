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

        # How a record keeps a message that is new in a run.
        def recorded_as(experts: view[ExpertNumber], references: view[i64], type_name: i64, origin: TrailOrigin, confidence: f64?) -> RecordedMessage can[Abort.Panic]:
            match origin:
                TrailOrigin.Expert(expert): RecordedMessage{type_name: type_name, kind: RecordedKind.Expert, detail: references[expert], expert: experts[expert].number, confidence: confidence}
                TrailOrigin.Question(expert): RecordedMessage{type_name: type_name, kind: RecordedKind.Question, detail: references[expert], expert: experts[expert].number, confidence: null}
                TrailOrigin.Element(element): RecordedMessage{type_name: type_name, kind: RecordedKind.Element, detail: element, expert: 0, confidence: null}
                TrailOrigin.Collected: RecordedMessage{type_name: type_name, kind: RecordedKind.Collected, detail: 0, expert: 0, confidence: null}
                _: RecordedMessage{type_name: type_name, kind: RecordedKind.Given, detail: 0, expert: 0, confidence: null}

        # Keeps what a run says in a record. `givens` has the record's numbers of the run's inputs.
        handler static InRecord(state: KernelState&, record: mutable RunRecord&, experts: view[ExpertNumber], references: view[i64], givens: view[i64]) for SaidMessages:
            def given(place: i64, type_name: i64, bytes: view[u8]) -> i64:
                givens[place]

            def said(type_name: i64, origin: TrailOrigin, confidence: f64?, bytes: view[u8], parents: view[i64]) -> i64:
                named: i64 = RunRecords::named(record, Places::name(&state.types, type_name)) can Global{Read,Write}
                RunRecords::added(record, recorded_as(experts, references, named, origin, confidence), bytes, parents)

        # Adds what a run said, and gives the record's number of each of its messages. `given` are those of its inputs.
        def run_recorded(state: KernelState&, record: mutable RunRecord&, work: RunWork&, given: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            references: darray[i64] = references_named(state, record, work.asking.experts[:]) can Global{Read,Write}
            can SaidMessages with InRecord(state, record, work.asking.experts[:], references[:], given):
                return Native::trail_told(&work.asking, &work.following, &work.store)

        # Runs a plan on messages of a record. The number is that of the message it ends with, or below nought where it stops.
        def worked_in(state: KernelState&, record: mutable RunRecord&, plan: Kernels::PlanNumber, given: view[i64], allowed: Allowance, granted: Kernels::Granted, results: bool) -> (attempt: Kernels::Attempt, number: i64) error[KernelError] can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            raise KernelError.Input if any number in given where number < 0 or number >= RunRecords::count(record)
            number: i64 = try admitted(state, plan, granted)
            if any expert in state.plans[number].table.experts where calls_slots(state, expert):
                slots: mutable SlotRecord = SlotTrails::opened()
                SlotTrails::entered(&slots, 0)
                work: mutable RunWork = try (work_in(state, record, &state.plans[number], given, allowed, RunKeeping{trail: true, slots: &slots, results: results}) can Global{Read,Write})
                worked_out(state, record, &work, given) can Global{Read,Write}
            else:
                work: mutable RunWork = try (work_in(state, record, &state.plans[number], given, allowed, RunKeeping{trail: true, slots: null, results: results}) can Global{Read,Write})
                worked_out(state, record, &work, given) can Global{Read,Write}

        def work_in(state: KernelState&, record: RunRecord&, plan: KernelPlan&, given: view[i64], allowed: Allowance, keeping: RunKeeping) -> RunWork error[KernelError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            values: darray[Kernels::Value] = [Kernels::Value{type_name: Places::name(&record.names, record.messages[number].type_name).sview(), bytes: RunRecords::bytes(record, number)} for number in given]
            try (work_begun(state, plan, values[:], allowed, keeping) can Global{Read,Write})

        # Ends a run that was begun, and has the record keep what was said in it.
        def worked_out(state: KernelState&, record: mutable RunRecord&, work: mutable RunWork&, given: view[i64]) -> (attempt: Kernels::Attempt, number: i64) can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            attempt: Kernels::Attempt = work_ended_storing(work) can Global{Read,Write}
            numbers: darray[i64] = run_recorded(state, record, work, given) can Global{Read,Write}
            RunRecords::spent(record, calls_made(work), work.asking.run.spending.paid)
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
