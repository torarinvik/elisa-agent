"""
Runs of a kernel's plan that also give what one of its experts was asked and answered. Such a run keeps a trail, which names the
expert of each message. An expert that is a plan itself is asked by nobody, so the run is told to show what that one answers.
"""
include "./kernel_library.elisa.inc"

struct WatchedRun:
    attempt: Kernels::Attempt
    # In the order in which the expert answered.
    calls: darray[Kernels::ExpertCall]
    # Whether the expert answered in one of the slots that a library calls, which is not among the calls.
    missed: bool

extend PlanRuns:
    public:
        # Has the host told what an expert answers each time, if that is a plan.
        def showing(run: mutable PlanRun&, expert: i64) -> void can[Abort.Panic]:
            requires expert >= 0 and expert < run.experts.count.i64()
            run.experts[expert].shown <- true

extend Native:
    public:
        # What the expert at a place was given and answered in a run with a trail, where it takes so many values. Behind these the
        # trail has what the expert heard in its course.
        def calls_of(trail: RunTrail&, numbers: view[ValueNumber], store: ByteMessages&, expert: i64, inputs: usize) -> darray[Kernels::ExpertCall] can[Memory.Allocate, Abort.Panic]:
            [Kernels::ExpertCall{
                inputs: [bytes_of(store, numbers[parent]).clone() for parent in Rows::row(&trail.parents, place.i64())[0:inputs]],
                output: bytes_of(store, numbers[place]).clone()}
             for place, origin in trail.origins.enumerate() if is_of(origin, expert)]

        def is_of(origin: TrailOrigin, expert: i64) -> bool:
            origin is TrailOrigin.Expert(place) and place == expert

extend KernelLibrary:
    private:
        # Only a run whose libraries call slots needs a record of what is said there.
        def worked_watching(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], expert: ExpertNumber, allowed: Allowance, granted: Kernels::Granted) -> WatchedRun error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            number: i64 = try admitted(state, plan, granted)
            if any asked in state.plans[number].table.experts where calls_slots(state, asked):
                slots: mutable SlotRecord = SlotTrails::opened()
                SlotTrails::entered(&slots, 0)
                return try (worked_showing(state, number, given, expert, allowed, granted, &slots) can Global{Read,Write})
            try (worked_showing(state, number, given, expert, allowed, granted, null) can Global{Read,Write})

        def worked_showing(state: KernelState&, plan: i64, given: view[Kernels::Value], expert: ExpertNumber, allowed: Allowance, granted: Kernels::Granted, slots: mutable SlotRecord&?) -> WatchedRun error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            work: mutable RunWork = |slots|
                try (work_begun(state, &state.plans[plan], given, allowed, RunKeeping{trail: true, slots: slots, results: false}) can Global{Read,Write})
            # Nobody has answered yet.
            place: i64 = place_itself(state, plan, expert)
            PlanRuns::showing(&work.asking.run, place)
            attempt: Kernels::Attempt = work_ended(&work, described(state), granted) can Global{Read,Write}
            calls: darray[Kernels::ExpertCall] = Native::calls_of(&work.following.trail, work.following.numbers[:], &work.store, place, manifest(state, expert).contract.inputs.count)
            WatchedRun{attempt: attempt, calls: calls, missed: work.asking.filled is record and (any said in record.levels[0].messages where Native::is_of(said.origin, place))}

        # The place of an expert that the plan asks itself.
        def place_itself(state: KernelState&, plan: i64, expert: ExpertNumber) -> i64 can[Abort.Panic]:
            for place, asked in state.plans[plan].table.experts[0:state.plans[plan].own.experts].enumerate() |found: i64 = -1| -> found:
                if asked.number == expert.number:
                    found <- place.i64()
                    break

    public:
        # Runs a plan as `attempted` does, and gives what it asked of one expert meanwhile, also where it stops. The plan has to
        # ask that expert itself.
        def attempted_watching(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], expert: ExpertNumber, allowed: Allowance, granted: Kernels::Granted) -> WatchedRun can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            run: WatchedRun =
                catch (worked_watching(state, plan, given, expert, allowed, granted) can Global{Read,Write}):
                    run: run
                    error reason: WatchedRun{attempt: Kernels::Attempt.Stopped(reason, 0, 0.0), calls: [], missed: false}
            WatchedRun{attempt: run.attempt if (Native::let_go() can Global{Read,Write}) else unreleased(run.attempt), calls: run.calls, missed: run.missed}
