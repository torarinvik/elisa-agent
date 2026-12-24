"""
A plan of a `Kernel` with other experts in the place of some (THEORY §43.5). Its steps stay as they are, maps and slots too.
"""
include "../public/expert_number.elisa"

extend KernelLibrary:
    private:
        def same_types(left: view[sview], right: view[sview]) -> bool can[Abort.Panic]:
            left.len == right.len and all place, name in left.enumerate() where name == right[place]

        def same_contract(left: ManifestContract, right: ManifestContract) -> bool can[Abort.Panic]:
            return false if left.output != right.output or not same_types(left.inputs[:], right.inputs[:]) or left.slots.count != right.slots.count
            all place, slot in left.slots.enumerate() where slot.output == right.slots[place].output and same_types(slot.inputs[:], right.slots[place].inputs[:])

        # Who stands in the place of an expert.
        def exchanged_expert(expert: ExpertNumber, changes: view[ExpertChange]) -> ExpertNumber:
            for change in changes:
                return change.later if change.earlier.number == expert.number
            expert

        def place_among(numbers: view[ExpertNumber], expert: ExpertNumber) -> i64 can[Abort.Panic]:
            for place, number in numbers.enumerate():
                return place.i64() if number.number == expert.number
            panic("every expert of the plan has a place")

        # The columns of the plan's own steps, whose experts have the places of `later` among `numbers`.
        def exchanged_program(plan: KernelPlan&, later: view[ExpertNumber], numbers: view[ExpertNumber]) -> PlanProgram can[Memory.Allocate, Abort.Panic]:
            nodes: darray[i64] =
                places: darray[i64] = [place_among(numbers, expert) for expert in later]
                [(places[value] if column % 6 == 2 and plan.table.nodes[column - 2] == 2 else value) for column, value in plan.table.nodes[0:6 * plan.own.nodes].enumerate()]
            types: NumberRows =
                for row in 0..<plan.own.slots.i64() |types: NumberRows = Rows::empty()| -> types:
                    Rows::add(&types, Rows::row(&plan.table.slots.types, row))
            PlanProgram{nodes: nodes, links: plan.table.links[0:plan.own.links].clone(), slots: SlotInputs{types: types, first: plan.table.slots.first[0:plan.own.nodes].clone()}, rules: [], root: plan.root}

    public:
        # Whether a plan runs on values of these types and ends with one of this type.
        def takes(state: KernelState&, plan: Kernels::PlanNumber, inputs: view[sview], output: sview) -> bool can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            numbers: darray[i64] = [Places::of(&state.types, input[:]) for input in inputs]
            KernelPlans::takes(&state.plans[plan.number], numbers[:], Places::of(&state.types, output[:]))

        # Whether one expert may stand in the place of another: it takes and gives the same and has the same slots.
        def may_replace(state: KernelState&, later: ExpertNumber, earlier: ExpertNumber) -> bool can[Memory.Allocate, Abort.Panic]:
            same_contract(manifest(state, later).contract, manifest(state, earlier).contract)

        # The experts that steps of the plan itself ask.
        def asked_itself(state: KernelState&, plan: Kernels::PlanNumber) -> darray[ExpertNumber] can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            state.plans[plan.number].table.experts[0:state.plans[plan.number].own.experts].clone()

        # Keeps the plan with the later experts in the place of the earlier ones. What they ask is answered as in a plan of the
        # scope.
        def exchanged(state: mutable KernelState&, scope: i64, plan: Kernels::PlanNumber, changes: view[ExpertChange]) -> Kernels::PlanNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            requires has_scope(state, scope) and has_plan(state, plan)
            _ = |state|
                later: darray[ExpertNumber] = [exchanged_expert(expert, changes) for expert in state.plans[plan.number].table.experts[0:state.plans[plan.number].own.experts]]
                numbers: darray[ExpertNumber] = [expert for place, expert in later.enumerate() if not (any earlier in later[0:place] where earlier.number == expert.number)]
                program: PlanProgram = exchanged_program(&state.plans[plan.number], later[:], numbers[:])
                nobody: i64[1] = [0]
                answers: darray[i64] = |state|
                    try (answers_of(state, scope, numbers[:], nobody[0:0]) can Global{Read,Write})
                state.plans.push(plan_of(state, program, numbers, answers))
            Kernels::PlanNumber{number: state.plans.count.i64() - 1}
