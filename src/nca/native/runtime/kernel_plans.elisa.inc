"""
The plans that a `Kernel` keeps (THEORY §20, §28.3, §31.6), ready to run. An expert may itself be a plan of the kernel, which
runs in the place of its application. A plan therefore stands together with every plan that a run of it may come to, each once.
"""
include "./plan_programs.elisa.inc"
include "../caching/named_places.elisa.inc"

enum ExpertKind:
    Library
    # A library that asks others in its course: the first of the kernel's questions that are its own, and how many.
    Asker(first: i64, count: i64)
    # Part of the program.
    Own
    # Gives back what it is given, under a wider type.
    Refinement
    # The kernel's plan with this number, within an allowance of its own.
    Plan(plan: i64, allowed: Allowance)
    # What fills the slot at this place of the plan that has the expert in it.
    Slot(place: i64)

struct KernelExpert:
    kind: ExpertKind
    cost: f64
    # How often it calls each of its slots.
    calls: darray[ManifestCalls]
    # Where its description begins and ends among all.
    first: i64
    stop: i64

# The columns of a run. Of each expert: its number, and the node that ends the plan it is, or -1.
struct RunTable:
    nodes: mutable darray[i64]
    links: mutable darray[i64]
    slots: mutable SlotInputs
    experts: mutable darray[ExpertNumber]
    inside: mutable darray[i64]
    # Where the questions of each expert begin, and of each question the node that ends the plan which answers it, or -1.
    questions: mutable darray[i64]
    answers: mutable darray[i64]

# How much of a table one plan takes.
struct PlanSize:
    nodes: usize
    links: usize
    slots: usize
    experts: usize

# An expert that works on another's behalf: it fills a slot of that one, or answers a question.
struct Reliance:
    expert: ExpertNumber
    helper: ExpertNumber

# An expert on whose behalf a plan calls one of its slots.
struct SlotGuard:
    slot: i64
    expert: ExpertNumber

struct KernelPlan:
    table: RunTable
    # What the plan takes itself, at the front, and its last node. Behind stand the plans with the numbers `within`.
    own: PlanSize
    root: i64
    within: darray[i64]
    # The plan for each question of its own experts, in their order, or -1 where there is none.
    answers: darray[i64]
    # Every expert that a run may ask by the plan's own account: its own, and those that answer their questions.
    open: darray[ExpertNumber]
    # Where an expert of its own passes on effects that it does not declare, and who has the plan's slots filled.
    exceeding: darray[Reliance]
    around: darray[SlotGuard]

module KernelPlans:
    private:
        # The plans with these numbers and all that they come to, each once.
        def reached(numbers: view[i64], plans: view[KernelPlan]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for number in numbers |found: darray[i64] = []| -> found:
                if number >= 0:
                    found <- with_number(found, number)
                    for inner in plans[number].within |found|:
                        found <- with_number(found, inner)

        # The plan that an expert is, or -1.
        def plan_of(kind: ExpertKind) -> i64:
            match kind:
                ExpertKind.Plan(plan, _): plan
                _: -1

        # These experts, and those that answer their questions.
        def opened(numbers: view[ExpertNumber], answers: view[i64], plans: view[KernelPlan]) -> darray[ExpertNumber] can[Memory.Allocate, Abort.Panic]:
            for answer in answers |found: darray[ExpertNumber] = numbers.clone()| -> found:
                if answer >= 0:
                    for expert in plans[answer].open |found|:
                        found.push(expert) if not (any kept in found where kept.number == expert.number)

        def with_number(numbers: mutable darray[i64], number: i64) -> darray[i64] can[Memory.Allocate]:
            return numbers if any kept in numbers where kept == number
            _ = |numbers|
                numbers.push(number)
            numbers

        # Puts a plan's own columns behind those that are there.
        def appended(table: mutable RunTable&, part: RunTable&, size: PlanSize) -> void can[Memory.Allocate, Abort.Panic]:
            node, link, expert = (table.nodes.count.i64() / 6, table.links.count.i64(), table.experts.count.i64())
            for place in 0..<size.nodes |table|:
                row: view[i64] = part.nodes[6 * place:6 * place + 6]
                table.nodes.extend([row[0], row[1], row[2] + expert if row[0] == 2 else row[2], row[3] + link, row[4], row[5]][:])
            for child in part.links[0:size.links] |table|:
                table.links.push(child + node)
            table.experts.extend(part.experts[0:size.experts])
            for first in part.slots.first[0:size.nodes] |table, before: i64 = table.slots.types.ends.count.i64()|:
                table.slots.first.push(before + first)
            for row in 0..<size.slots.i64() |table|:
                Rows::add(&table.slots.types, Rows::row(&part.slots.types, row))

        # The node that ends the plan with this number, given where each plan's nodes begin, or -1 for none.
        def end_of(number: i64, plans: view[KernelPlan], within: view[i64], starts: view[i64]) -> i64 can[Abort.Panic]:
            for place, inner in within.enumerate() |found: i64 = -1| -> found:
                if inner == number:
                    found <- starts[place] + plans[number].root
                    break

        # Puts the questions of a plan's own experts behind those that are there.
        def with_questions(table: mutable RunTable&, counts: darray[i64], ends: darray[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for count in counts |table, next: i64 = table.answers.count.i64()|:
                table.questions.push(next)
                next <- next + count
            table.answers.extend(ends[:])

        # Which of the plan's own nodes read its inputs. The body of a map reads the element alone.
        def outside_maps(plan: KernelPlan&) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<plan.own.nodes |read: darray[bool] = [place == plan.root for place in 0..<plan.own.nodes.i64()]| -> read:
                # A node stands behind those it is made of.
                place: usize = plan.own.nodes - 1 - back
                row: view[i64] = plan.table.nodes[6 * place:6 * place + 6]
                if read[place]:
                    for part in plan.table.links[row[3]:row[3] + (1 if row[0] == 1 else row[4])] |read|:
                        read[part] <- true

    public:
        def questions_of(kind: ExpertKind) -> i64:
            match kind:
                ExpertKind.Asker(_, count): count
                _: 0

        # A plan of these experts, whose program names them by their places, with the plans that answer their questions.
        def of(program: PlanProgram, numbers: darray[ExpertNumber], answers: darray[i64], exceeding: darray[Reliance], around: darray[SlotGuard], experts: view[KernelExpert], plans: view[KernelPlan]) -> KernelPlan can[Memory.Allocate, Abort.Panic]:
            own: PlanSize = PlanSize{nodes: program.nodes.count / 6, links: program.links.count, slots: program.slots.types.ends.count, experts: numbers.count}
            open: darray[ExpertNumber] = opened(numbers[:], answers[:], plans)
            within: darray[i64] =
                needed: mutable darray[i64] = [plan_of(experts[expert.number].kind) for expert in numbers]
                needed.extend(answers[:])
                reached(needed[:], plans)
            table: mutable RunTable = RunTable{nodes: program.nodes, links: program.links, slots: program.slots, experts: numbers, inside: [], questions: [], answers: []}
            _ = |table|
                starts: darray[i64] =
                    for plan in within |table, starts: darray[i64] = []| -> starts:
                        starts.push(table.nodes.count.i64() / 6)
                        appended(&table, &plans[plan].table, plans[plan].own)
                for expert in table.experts |table|:
                    table.inside.push(end_of(plan_of(experts[expert.number].kind), plans, within[:], starts[:]))
                for place in 0..<within.count + 1 |table, first: usize = 0|:
                    first <- |table|
                        size, answered = (own.experts, answers[:]) if place == 0 else (plans[within[place - 1]].own.experts, plans[within[place - 1]].answers[:])
                        with_questions(&table, [questions_of(experts[expert.number].kind) for expert in table.experts[first:first + size]], [end_of(answer, plans, within[:], starts[:]) for answer in answered])
                        first + size
            KernelPlan{table: table, own: own, root: program.root, within: within, answers: answers, open: open, exceeding: exceeding, around: around}

        # Whether the plan runs on inputs of these types, by the kernel's numbers, and ends with this one.
        def takes(plan: KernelPlan&, inputs: view[i64], output: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if plan.table.nodes[6 * plan.root + 1] != output
            read: darray[bool] = outside_maps(plan)
            all place in 0..<plan.own.nodes where not read[place] or plan.table.nodes[6 * place] != 0 or (any input in inputs where input == plan.table.nodes[6 * place + 1])

        # The plan's own steps, whose inputs are its own links.
        def steps[@storage](plan: KernelPlan& @storage, types: NamedPlaces& @storage) -> darray[Kernels::PlanStep] @storage can[Memory.Allocate, Abort.Panic]:
            for place in 0..<plan.own.nodes |steps: darray[Kernels::PlanStep] = []| -> steps:
                row: view[i64] = plan.table.nodes[6 * place:6 * place + 6]
                kind: Kernels::StepKind =
                    if row[0] == 0:
                        Kernels::StepKind.Required(row[2]) if row[2] >= 0 else Kernels::StepKind.Input
                    elif row[0] == 1:
                        Kernels::StepKind.Map
                    else:
                        Kernels::StepKind.Expert(plan.table.experts[row[2]])
                steps.push(Kernels::PlanStep{kind: kind, inputs: plan.table.links[row[3]:row[3] + row[4]], output: Places::name(types, row[1]).sview(), slots: plan.table.links[row[3] + row[4]:row[3] + row[4] + row[5]].clone()})

        # Whether a part of the plan or of one that runs in it fills a slot.
        def has_slots(plan: KernelPlan&) -> bool can[Abort.Panic]:
            any place in 0..<plan.table.nodes.count / 6 where plan.table.nodes[6 * place + 5] > 0

        # What the plan weighs where every sequence has so many elements and each of its experts weighs so much by itself.
        def weight(plan: KernelPlan&, experts: view[KernelExpert], own: view[f64], length: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires own.len >= plan.own.experts
            weights: darray[f64] =
                for place in 0..<plan.own.nodes |weights: darray[f64] = []| -> weights:
                    weight: f64 =
                        row: view[i64] = plan.table.nodes[6 * place:6 * place + 6]
                        parts: view[i64] = plan.table.links[row[3]:row[3] + row[4]]
                        if row[0] == 1:
                            weights[parts[0]] + length * weights[parts[1]]
                        else:
                            itself: f64 = own[row[2]] if row[0] == 2 else 0.0
                            (sum + weights[part] for part in parts with sum: f64 = itself) + slots_weight(plan, experts, row, weights[:], length)
                    weights.push(weight)
            weights[plan.root]

    private:
        # What the fillings of an application's slots weigh, each as often as it is called.
        def slots_weight(plan: KernelPlan&, experts: view[KernelExpert], row: view[i64], weights: view[f64], length: f64) -> f64 can[Abort.Panic]:
            for place, part in plan.table.links[row[3] + row[4]:row[3] + row[4] + row[5]].enumerate() |sum: f64 = 0.0| -> sum:
                calls: ManifestCalls = experts[plan.table.experts[row[2]].number].calls[place]
                sum <- sum + (calls.fixed + length * calls.per_element) * weights[part]
