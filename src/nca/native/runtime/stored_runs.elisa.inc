"""
Runs that use results of experts which their host keeps, and which results may be kept.
"""
include "./kernel_library.elisa.inc"

extend KernelLibrary:
    private:
        # Whether an expert answers by what it is given alone: it has no effect and asks nobody.
        def is_function(state: KernelState&, expert: ExpertNumber) -> void error[KernelError] can[Memory.Allocate, Abort.Panic]:
            match state.experts[expert.number].kind:
                ExpertKind.Library: pass
                ExpertKind.Own: pass
                _: raise KernelError.Unsupported
            effects: darray[sview] = get manifest(state, expert).effects else raise KernelError.Undescribed(expert)
            raise KernelError.Denied(expert) if effects.count > 0

        def stored_and_answered(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt error[KernelError] can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            work: mutable RunWork = try (work_begun(state, &state.plans[try admitted(state, plan, granted)], given, allowed, RunKeeping{trail: false, slots: null, results: true}) can Global{Read,Write})
            work_ended_storing(&work, described(state), granted) can Global{Read,Write}

    public:
        # Lets hosts keep the results of an expert under this name.
        def identified(state: mutable KernelState&, expert: ExpertNumber, name: view[u8]) -> void error[KernelError] can[Memory.Allocate, Abort.Panic]:
            raise KernelError.Unknown if expert.number < 0 or expert.number >= state.experts.count.i64() or name.len == 0
            try is_function(state, expert)
            while state.identities.count.i64() <= expert.number |state|:
                state.identities.push([])
            state.identities[expert.number] <- name.clone()

        # Runs a plan like `attempted`, where the host has results of the experts that were identified.
        def attempted_storing(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            attempt: Kernels::Attempt =
                catch (stored_and_answered(state, plan, given, allowed, granted) can Global{Read,Write}):
                    attempt: attempt
                    error reason: Kernels::Attempt.Stopped(reason, 0, 0.0)
            attempt if (Native::let_go() can Global{Read,Write}) else unreleased(attempt)

        # The same for a plan whose experts all stand in libraries.
        def attempted_storing_in_libraries(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt can[AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            catch in_libraries(state, plan):
                _:
                    can OwnExperts with NoOwnExperts():
                        return attempted_storing(state, plan, given, allowed, granted) can Global{Read,Write}
                error reason: Kernels::Attempt.Stopped(reason, 0, 0.0)
