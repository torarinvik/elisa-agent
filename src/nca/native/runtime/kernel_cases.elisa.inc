"""
The plans of a `Kernel` over many cases.
"""
include "./kernel_library.elisa.inc"
include "./plan_cases.elisa.inc"

extend KernelLibrary:
    private:
        # Whether an expert waits for others while it is asked, or stands for them.
        def involves_others(kind: ExpertKind) -> bool:
            match kind:
                ExpertKind.Asker(_, _): true
                ExpertKind.Slot(_): true
                _: false

        # Whether nobody can tell from its effects in which order the experts of a plan are asked. Whatever else keeps the plan
        # from running, each case is to say for itself.
        def runs_together(state: KernelState&, plan: Kernels::PlanNumber, names: view[sview], allowed: Allowance, granted: Kernels::Granted) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if not has_plan(state, plan) or not Spending::sound(allowed) or (any name in names where Places::of(&state.types, name[:]) < 0)
            catch PlanGrants::permitted(described(state), &state.plans[plan.number], state.plans[:], granted):
                _:
                    has_none(effects(state, plan)) and not KernelPlans::has_slots(&state.plans[plan.number]) and not (any expert in state.plans[plan.number].table.experts where involves_others(state.experts[expert.number].kind))
                error _: false

        # Whether an expert may be asked about several elements of one case. Where not, a single case is run alone, which is cheaper.
        def has_map(plan: KernelPlan&) -> bool can[Abort.Panic]:
            any node in 0..<plan.table.nodes.count / 6 where plan.table.nodes[6 * node] == PlanKind.Map.i64()

        def has_none(effects: darray[sview]?) -> bool:
            (get effects else return false).count == 0

        def allowance_of(kind: ExpertKind) -> Allowance:
            match kind:
                ExpertKind.Plan(_, allowed): allowed
                _: Allowance{}

        def case_experts(state: KernelState&, plan: KernelPlan&, followed: bool, unread: ValueNumber?) -> CaseExperts can[Memory.Allocate, Abort.Panic]:
            CaseExperts{
                followed: followed,
                unread: unread,
                costs: [state.experts[expert.number].cost for expert in plan.table.experts],
                allowed: [allowance_of(state.experts[expert.number].kind) for expert in plan.table.experts],
                passes: [state.experts[expert.number].kind is ExpertKind.Refinement for expert in plan.table.experts]}

        def answered_together(state: KernelState&, plan: KernelPlan&, names: view[sview], cases: CaseTable, wanted: CaseDemand, unread: ValueNumber?, allowed: Allowance, followed: bool) -> darray[Kernels::HostedAnswer?] can[CaseHost, CaseFollowing, CaseDemands, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            experts: CaseExperts = case_experts(state, plan, followed, unread)
            PlanCases::together(plan, &experts, [Places::of(&state.types, name[:]) for name in names], cases, wanted, allowed) can Global{Read,Write}

        def alone(state: KernelState&, plan: Kernels::PlanNumber, names: view[sview], cases: CaseTable, case: usize, allowed: Allowance, granted: Kernels::Granted) -> Kernels::HostedAttempt can[MessageHost, Memory.Allocate, Abort.Panic]:
            given: darray[Kernels::Message] = [Kernels::Message{type_name: name, message: cases.values[case * names.len + place]} for place, name in names.enumerate()]
            hosted_attempt(state, plan, given[:], allowed, granted)

    public:
        # Runs a plan on every case, for a host that has their messages and may follow the run.
        def case_attempts(state: KernelState&, plan: Kernels::PlanNumber, names: view[sview], cases: CaseTable, allowed: Allowance, granted: Kernels::Granted, followed: bool) -> darray[Kernels::HostedAttempt] can[CaseHost, CaseFollowing, CaseDemands, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            answers: darray[Kernels::HostedAnswer?] =
                if runs_together(state, plan, names, allowed, granted) and (followed or cases.count > 1 or has_map(&state.plans[plan.number])):
                    answered_together(state, &state.plans[plan.number], names, cases, CaseDemand{read: AnswerDemand.Everything, matters: AnswerDemand.Everything}, null, allowed, followed) can Global{Read,Write}
                else:
                    [null for _ in 0..<cases.count]
            for case, answer in answers.enumerate() |attempts: darray[Kernels::HostedAttempt] = []| -> attempts:
                attempts.push(Kernels::HostedAttempt.Answered(answer) if answer is found else alone(state, plan, names, cases, case, allowed, granted))

        # What came of a plan in each case where some of it may stay unread, or null where a case has no answer.
        def case_answers(state: KernelState&, plan: Kernels::PlanNumber, names: view[sview], cases: CaseTable, wanted: CaseDemand, unread: ValueNumber, allowed: Allowance) -> darray[Kernels::HostedAnswer?] can[CaseHost, CaseFollowing, CaseDemands, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            together: bool =
                nothing: sview[1] = [""]
                runs_together(state, plan, names, allowed, Kernels::Granted.Only(nothing[0:0]))
            if together:
                answered_together(state, &state.plans[plan.number], names, cases, wanted, unread, allowed, true) can Global{Read,Write}
            else:
                [null for _ in 0..<cases.count]
