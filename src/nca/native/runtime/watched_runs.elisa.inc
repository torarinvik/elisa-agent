"""
Runs of a kernel's plan that also give what one of its experts was asked and answered.
"""
include "./kernel_library.elisa.inc"

struct WatchedRun:
    attempt: Kernels::Attempt
    # In the order in which the expert answered.
    calls: darray[Kernels::ExpertCall]
    # Whether a library asked the expert in one of its slots, which is not among the calls.
    missed: bool

extend Native:
    public:
        # What the watched expert of a run was given and answered, where it takes so many values.
        def calls_seen(asking: ByteRun&, following: Following&, store: ByteMessages&, inputs: usize) -> darray[Kernels::ExpertCall] can[Memory.Allocate, Abort.Panic]:
            [Kernels::ExpertCall{
                inputs: [bytes_of(store, following.numbers[message]).clone() for message in given],
                output: bytes_of(store, following.numbers[asking.run.watch.answers[place]]).clone()}
             for place, given in RunWatches::calls(&asking.run.watch, inputs).enumerate()]

extend KernelLibrary:
    private:
        def worked_watching(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], expert: ExpertNumber, allowed: Allowance, granted: Kernels::Granted) -> WatchedRun error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            work: mutable RunWork =
                number: i64 = try admitted(state, plan, granted)
                try (work_begun(state, &state.plans[number], given, allowed, RunKeeping{trail: false, slots: null, results: false}) can Global{Read,Write})
            # Nobody has answered yet.
            work.asking.run.watch <- RunWatches::of(place_itself(state, plan.number, expert))
            attempt: Kernels::Attempt = work_ended(&work, described(state), granted) can Global{Read,Write}
            WatchedRun{attempt: attempt, calls: Native::calls_seen(&work.asking, &work.following, &work.store, manifest(state, expert).contract.inputs.count), missed: work.asking.run.watch.missed}

        # The place of an expert that the plan asks itself.
        def place_itself(state: KernelState&, plan: i64, expert: ExpertNumber) -> i64 can[Abort.Panic]:
            for place, asked in state.plans[plan].table.experts[0:state.plans[plan].own.experts].enumerate() |found: i64 = -1| -> found:
                if asked.number == expert.number:
                    found <- place.i64()
                    break

    public:
        # Runs a plan as `attempted` does, and gives what it asked of one expert meanwhile, also where it stops.
        def attempted_watching(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], expert: ExpertNumber, allowed: Allowance, granted: Kernels::Granted) -> WatchedRun can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            run: WatchedRun =
                catch (worked_watching(state, plan, given, expert, allowed, granted) can Global{Read,Write}):
                    run: run
                    error reason: WatchedRun{attempt: Kernels::Attempt.Stopped(reason, 0, 0.0), calls: [], missed: false}
            WatchedRun{attempt: run.attempt if (Native::let_go() can Global{Read,Write}) else unreleased(run.attempt), calls: run.calls, missed: run.missed}
