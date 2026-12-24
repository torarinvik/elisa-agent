"""
Whether the experts of a plan may do what they do under a policy. Each may have only effects that the policy grants. What fills an
expert's slots and who answers its questions work on its behalf, so they may have none that it does not declare itself: one that
calls its slot for each element of a sequence and declares no effect takes no expert that draws a sample. A plan's experts are
compared with one another once, when the plan is made.
"""
include "./kernel_plans.elisa.inc"

struct Reliances:
    pairs: mutable darray[Reliance]
    around: mutable darray[SlotGuard]

module PassedEffects:
    public:
        # Who works on whose behalf in a program of these experts: directly, or through others in between.
        def of(program: PlanProgram&, numbers: view[ExpertNumber], answers: view[i64], experts: view[KernelExpert], plans: view[KernelPlan]) -> Reliances can[Memory.Allocate, Abort.Panic]:
            with_answers(with_fillings(program, numbers, experts, plans), numbers, answers, experts, plans)

    private:
        def with_fillings(program: PlanProgram&, numbers: view[ExpertNumber], experts: view[KernelExpert], plans: view[KernelPlan]) -> Reliances can[Memory.Allocate, Abort.Panic]:
            for place in 0..<program.nodes.count / 6 |found: Reliances = Reliances{pairs: [], around: []}| -> found:
                row: view[i64] = program.nodes[6 * place:6 * place + 6]
                for slot, end in program.links[row[3] + row[4]:row[3] + row[4] + row[5]].enumerate() |found|:
                    guards: darray[ExpertNumber] = guards_of(numbers[row[2]], slot.i64(), experts, plans)
                    for helper in below(program, end) |found|:
                        found <- relied(found, guards[:], numbers[helper], experts)

        def with_answers(filled: Reliances, numbers: view[ExpertNumber], answers: view[i64], experts: view[KernelExpert], plans: view[KernelPlan]) -> Reliances can[Memory.Allocate, Abort.Panic]:
            for number in numbers |found: Reliances = filled, first: i64 = 0| -> found:
                count: i64 = KernelPlans::questions_of(experts[number.number].kind)
                for answer in answers[first:first + count] |found|:
                    if answer >= 0:
                        found <- with_answer(found, number, &plans[answer], experts)
                first <- first + count

        def with_answer(found: mutable Reliances, asker: ExpertNumber, plan: KernelPlan&, experts: view[KernelExpert]) -> Reliances can[Memory.Allocate, Abort.Panic]:
            guards: ExpertNumber[1] = [asker]
            for guard in plan.around |found|:
                found.around.extend([guard, SlotGuard{slot: guard.slot, expert: asker}])
            for helper in plan.table.experts[0:plan.own.experts] |found| -> found:
                found <- relied(found, guards[:], helper, experts)

        # The expert that has a slot, and where it is a plan, those within on whose behalf the slot is called there.
        def guards_of(expert: ExpertNumber, slot: i64, experts: view[KernelExpert], plans: view[KernelPlan]) -> darray[ExpertNumber] can[Memory.Allocate, Abort.Panic]:
            guards: mutable darray[ExpertNumber] = [expert]
            if experts[expert.number].kind is ExpertKind.Plan(plan, _):
                guards.extend([guard.expert for guard in plans[plan].around if guard.slot == slot])
            guards

        # Who stands for a slot of the plan is nobody yet: whoever fills it answers to the same guards.
        def relied(found: mutable Reliances, guards: view[ExpertNumber], helper: ExpertNumber, experts: view[KernelExpert]) -> Reliances can[Memory.Allocate, Abort.Panic]:
            if experts[helper.number].kind is ExpertKind.Slot(slot):
                found.around.extend([SlotGuard{slot: slot, expert: guard} for guard in guards])
            else:
                found.pairs.extend([Reliance{expert: guard, helper: helper} for guard in guards])
            found

        # The places of the experts in the part of a program that ends at a node, fillings of slots within it included.
        def below(program: PlanProgram&, end: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            read: darray[bool] =
                for back in 0..<program.nodes.count / 6 |read: darray[bool] = [place == end for place in 0..<program.nodes.count.i64() / 6]| -> read:
                    # A node stands behind those it is made of.
                    place: usize = program.nodes.count / 6 - 1 - back
                    if read[place]:
                        row: view[i64] = program.nodes[6 * place:6 * place + 6]
                        for part in program.links[row[3]:row[3] + row[4] + row[5]] |read|:
                            read[part] <- true
            [program.nodes[6 * place + 2] for place in 0..<program.nodes.count / 6 if read[place] and program.nodes[6 * place] == PlanKind.Apply.i64()]

# Experts, and their descriptions as the libraries gave them.
struct DescribedExperts:
    experts: view[KernelExpert]
    manifests: view[u8]

module PlanGrants:
    public:
        # Those of these pairs in which the helper may have an effect that the other expert does not declare. Nothing is known of an
        # expert that does not say what it does, which no policy admits.
        def exceeding(described: DescribedExperts, pairs: view[Reliance]) -> darray[Reliance] can[Memory.Allocate, Abort.Panic]:
            [pair for pair in pairs if exceeds(described, pair)]

        # Refuses a plan with an expert that may do what is not granted, or that passes on what it does not declare.
        def permitted(described: DescribedExperts, plan: KernelPlan&, plans: view[KernelPlan], granted: Kernels::Granted) -> void error[KernelError] can[Memory.Allocate, Abort.Panic]:
            if granted is Kernels::Granted.Only(effects):
                for expert in plan.open:
                    raise KernelError.Denied(expert) if any effect in (try declared(described, expert)) where not names(effects, effect)
                try passed_on(described, plan, effects)
                for inner in plan.within:
                    try passed_on(described, &plans[inner], effects)

        # What an expert may do while it is asked.
        def authority(described: DescribedExperts, expert: ExpertNumber, granted: Kernels::Granted) -> Authority can[Abort.Panic]:
            requires expert.number >= 0 and expert.number < described.experts.len.i64()
            entry: KernelExpert = described.experts[expert.number]
            Authority{expert: expert, description: described.manifests[entry.first:entry.stop], granted: granted}

    private:
        def exceeds(described: DescribedExperts, pair: Reliance) -> bool can[Memory.Allocate, Abort.Panic]:
            own: darray[sview] = get effects_of(described, pair.expert) else return false
            any effect in (get effects_of(described, pair.helper) else return false) where not names(own[:], effect)

        # Refuses a plan in which one of its own experts passes on what it does not declare, and names the first such effect.
        def passed_on(described: DescribedExperts, plan: KernelPlan&, granted: view[sview]) -> void error[KernelError] can[Memory.Allocate, Abort.Panic]:
            for pair in plan.exceeding:
                own: darray[sview] = try declared(described, pair.expert)
                needed: darray[sview] = try declared(described, pair.helper)
                for effect in granted:
                    raise KernelError.Exceeds(pair.expert, pair.helper, effect) if names(needed[:], effect) and not names(own[:], effect)

        def declared(described: DescribedExperts, expert: ExpertNumber) -> darray[sview] error[KernelError] can[Memory.Allocate, Abort.Panic]:
            get effects_of(described, expert) else raise KernelError.Undescribed(expert)

        def effects_of(described: DescribedExperts, expert: ExpertNumber) -> darray[sview]? can[Memory.Allocate, Abort.Panic]:
            manifest: ExpertManifest =
                entry: KernelExpert = described.experts[expert.number]
                try Manifests::read(described.manifests[entry.first:entry.stop]) else panic("a description was read before it was installed")
            manifest.effects

        def names(effects: view[sview], wanted: sview) -> bool:
            any effect in effects where effect == wanted
