"""
The plans that a `Kernel` keeps (THEORY §20, §28.3, §31.6), ready to run. An expert may itself be a plan of the kernel, which
runs in the place of its application. A plan therefore stands together with every plan that a run of it may come to, each once.
"""
include "./plan_programs.elisa.inc"

enum ExpertKind:
    Library
    # Part of the program.
    Own
    # Gives back what it is given, under a wider type.
    Refinement
    # The kernel's plan with this number, within an allowance of its own.
    Plan(plan: i64, allowed: Allowance)

struct KernelExpert:
    kind: ExpertKind
    cost: f64
    # Where its description begins and ends among all.
    first: i64
    stop: i64

# The columns of a run. Of each expert: its number, and the node that ends the plan it is, or -1.
struct RunTable:
    nodes: mutable darray[i64]
    links: mutable darray[i64]
    experts: mutable darray[ExpertNumber]
    inside: mutable darray[i64]

# How much of a table one plan takes.
struct PlanSize:
    nodes: usize
    links: usize
    experts: usize

struct KernelPlan:
    table: RunTable
    # What the plan takes itself, at the front, and its last node. Behind stand the plans with the numbers `within`.
    own: PlanSize
    root: i64
    within: darray[i64]

module KernelPlans:
    private:
        # What the plans that some experts are come to, each once.
        def reached(kinds: view[ExpertKind], plans: view[KernelPlan]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for kind in kinds |found: darray[i64] = []| -> found:
                if kind is ExpertKind.Plan(plan, _):
                    found <- with_number(found, plan)
                    for inner in plans[plan].within |found|:
                        found <- with_number(found, inner)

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

        # The node that ends the plan with this number, given where each plan's nodes begin.
        def end_of(kind: ExpertKind, plans: view[KernelPlan], within: view[i64], starts: view[i64]) -> i64 can[Abort.Panic]:
            if kind is ExpertKind.Plan(plan, _):
                for place, inner in within.enumerate() |found: i64 = -1| -> found:
                    if inner == plan:
                        found <- starts[place] + plans[plan].root
                        break
            else:
                -1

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
        # A plan of these experts, whose program names them by their places.
        def of(program: PlanProgram, numbers: darray[ExpertNumber], experts: view[KernelExpert], plans: view[KernelPlan]) -> KernelPlan can[Memory.Allocate, Abort.Panic]:
            own: PlanSize = PlanSize{nodes: program.nodes.count / 6, links: program.links.count, experts: numbers.count}
            within: darray[i64] =
                kinds: darray[ExpertKind] = [experts[expert.number].kind for expert in numbers]
                reached(kinds[:], plans)
            table: mutable RunTable = RunTable{nodes: program.nodes, links: program.links, experts: numbers, inside: []}
            _ = |table|
                starts: darray[i64] =
                    for plan in within |table, starts: darray[i64] = []| -> starts:
                        starts.push(table.nodes.count.i64() / 6)
                        appended(&table, &plans[plan].table, plans[plan].own)
                for expert in table.experts |table|:
                    table.inside.push(end_of(experts[expert.number].kind, plans, within[:], starts[:]))
            KernelPlan{table: table, own: own, root: program.root, within: within}

        # The experts that the plan itself asks, each once.
        def asked[@storage](plan: KernelPlan& @storage) -> view[ExpertNumber] @storage:
            plan.table.experts[0:plan.own.experts]

        # Whether the plan runs on inputs of these types, by the kernel's numbers, and ends with this one.
        def takes(plan: KernelPlan&, inputs: view[i64], output: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if plan.table.nodes[6 * plan.root + 1] != output
            read: darray[bool] = outside_maps(plan)
            all place in 0..<plan.own.nodes where not read[place] or plan.table.nodes[6 * place] != 0 or (any input in inputs where input == plan.table.nodes[6 * place + 1])

        # What the plan costs where every sequence has so many elements.
        def price(plan: KernelPlan&, experts: view[KernelExpert], length: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            prices: darray[f64] =
                for place in 0..<plan.own.nodes |prices: darray[f64] = []| -> prices:
                    price: f64 =
                        row: view[i64] = plan.table.nodes[6 * place:6 * place + 6]
                        parts: view[i64] = plan.table.links[row[3]:row[3] + row[4]]
                        if row[0] == 1:
                            prices[parts[0]] + length * prices[parts[1]]
                        else:
                            own: f64 = experts[plan.table.experts[row[2]].number].cost if row[0] == 2 else 0.0
                            (sum + prices[part] for part in parts with sum: f64 = own)
                    prices.push(price)
            prices[plan.root]
