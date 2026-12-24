"""
A plan over many cases (THEORY §34): each application is worked out for all cases together, and a map's body for the elements of
all their sequences. What a case costs is counted as by a run of its own, though in another order. A case that such a run would
not bring to an answer is only marked.
"""
include "./kernel_plans.elisa.inc"
include "./followed_cases.elisa.inc"

# What a run on cases needs to know of each of a plan's experts, by their places.
struct CaseExperts:
    costs: darray[f64]
    # What one that is a plan may spend each time.
    allowed: darray[Allowance]
    # Whether it gives back what it is given.
    passes: darray[bool]
    # Whether somebody follows the run.
    followed: bool

# Rows of values of these types, end to end. Each belongs to a case.
struct CaseRows:
    values: darray[ValueNumber]
    types: darray[i64]
    owners: darray[i64]
    # The case of the whole run that each row belongs to, if somebody follows it.
    cases: darray[i64]

# What each case has cost, and whether it has stopped.
struct CaseSpending:
    allowed: Allowance
    calls: mutable darray[i64]
    funds: mutable darray[f64]
    stopped: mutable darray[bool]

module PlanCases:
    private:
        const Nothing: ValueNumber = ValueNumber{number: -1}

        # Counts calls at a cost for a case, or marks it where the allowance does not cover them.
        def charge(spending: mutable CaseSpending&, case: i64, calls: i64, cost: f64) -> void can[Abort.Panic]:
            _ = |spending|
                total: f64 = spending.funds[case] + cost
                made: i64 = spending.calls[case] + calls
                if (get spending.allowed.calls else made) < made or (get spending.allowed.funds else total) < total:
                    spending.stopped[case] <- true
                else:
                    spending.calls[case] <- made
                    spending.funds[case] <- total

        # The rows whose cases go on.
        def going_on(rows: CaseRows&, spending: CaseSpending&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [row.i64() for row, owner in rows.owners.enumerate() if not spending.stopped[owner]]

        # The input that a plan reads, chosen as in `PlanRuns`, or null where none has the type.
        def input_place(types: view[i64], wanted: i64, required: i64) -> i64? can[Abort.Panic]:
            return required if required >= 0 and required < types.len.i64() and types[required] == wanted
            for place, kind in types.enumerate():
                return place.i64() if kind == wanted
            null

        def given(rows: CaseRows&, wanted: i64, required: i64, spending: mutable CaseSpending&) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            if input_place(rows.types[:], wanted, required) is place:
                [rows.values[row * rows.types.count + place.usize()] for row in 0..<rows.owners.count]
            else:
                for owner in rows.owners |spending|:
                    spending.stopped[owner] <- true
                [Nothing for _ in rows.owners]

        # The elements of a row's sequence, or null where it is none.
        def elements_of(sequence: ValueNumber) -> darray[ValueNumber]? can[MessageHost, Memory.Allocate, Abort.Panic]:
            while true |elements: darray[ValueNumber] = []| -> elements:
                match MessageHost.element(sequence, elements.count.i64()):
                    Element.Found(message): elements.push(message)
                    Element.End: break
                    Element.Malformed: return null

        # The elements of all sequences as rows of their own, and where those of each row end.
        def opened(rows: CaseRows&, sequences: view[ValueNumber], kind: i64, spending: mutable CaseSpending&) -> (elements: CaseRows, ends: darray[i64]) can[MessageHost, Memory.Allocate, Abort.Panic]:
            values, owners, cases, ends =
                for row, owner in rows.owners.enumerate() |spending, values: darray[ValueNumber] = [], owners: darray[i64] = [], cases: darray[i64] = [], ends: darray[i64] = []| -> (values, owners, cases, ends):
                    if not spending.stopped[owner]:
                        if elements_of(sequences[row]) is found:
                            for element in found |values, owners, cases|:
                                values.push(element)
                                owners.push(owner)
                                if rows.cases.count > 0:
                                    cases.push(rows.cases[row])
                        else:
                            spending.stopped[owner] <- true
                    ends.push(values.count.i64())
            (CaseRows{values: values, types: [kind], owners: owners, cases: cases}, ends)

        def mapped(plan: KernelPlan&, experts: CaseExperts&, place: i64, rows: CaseRows&, spending: mutable CaseSpending&) -> darray[ValueNumber] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            source, body, kind =
                row: view[i64] = plan.table.nodes[6 * place:6 * place + 6]
                (plan.table.links[row[3]], plan.table.links[row[3] + 1], row[2])
            elements, ends = |spending|
                sequences: darray[ValueNumber] = worked_out(plan, experts, source, rows, spending) can Global{Read,Write}
                opened(rows, sequences[:], kind, spending)
            answers: darray[ValueNumber] = worked_out(plan, experts, body, &elements, spending) can Global{Read,Write}
            for row, owner in rows.owners.enumerate() |joined: darray[ValueNumber] = []| -> joined:
                first: i64 = ends[row - 1] if row > 0 else 0
                joined.push(MessageHost.joined(answers[first:ends[row]]) if not spending.stopped[owner] else Nothing)

        # What the experts are given in the rows that go on.
        def arguments(plan: KernelPlan&, experts: CaseExperts&, parts: view[i64], rows: CaseRows&, spending: mutable CaseSpending&) -> darray[darray[ValueNumber]] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for part in parts |spending, columns: darray[darray[ValueNumber]] = []| -> columns:
                columns.push((worked_out(plan, experts, part, rows, spending) can Global{Read,Write}))

        # Charges an expert that is no plan for the rows that go on, and gives those that still do.
        def charged(rows: CaseRows&, own: bool, cost: f64, spending: mutable CaseSpending&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            if own:
                for row in going_on(rows, spending) |spending|:
                    charge(spending, rows.owners[row], 1, cost)
            going_on(rows, spending)

        def applied(plan: KernelPlan&, experts: CaseExperts&, place: i64, rows: CaseRows&, spending: mutable CaseSpending&) -> darray[ValueNumber] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            going, table, expert = |spending|
                expert: i64 = plan.table.nodes[6 * place + 2]
                parts: view[i64] = links_of(plan, place)
                columns: darray[darray[ValueNumber]] = (arguments(plan, experts, parts, rows, spending) can Global{Read,Write})
                going: darray[i64] = charged(rows, plan.table.inside[expert] < 0, experts.costs[expert], spending)
                (going, CaseRows{
                    values: [columns[at % parts.len][going[at / parts.len]] for at in 0..<going.count * parts.len],
                    types: [plan.table.nodes[6 * part + 1] for part in parts],
                    owners: [row.i64() for row in 0..<going.count],
                    cases: [rows.cases[row] for row in going if experts.followed]}, expert)
            answers: darray[ValueNumber?] = answers_of(plan, experts, expert, &table, rows, going[:], spending) can Global{Read,Write}
            spread(answers[:], going[:], rows, spending)

        def answers_of(plan: KernelPlan&, experts: CaseExperts&, expert: i64, table: CaseRows&, rows: CaseRows&, going: view[i64], spending: mutable CaseSpending&) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            if experts.passes[expert]:
                [value for value in table.values]
            elif plan.table.inside[expert] >= 0:
                inside(plan, experts, expert, table, rows, going, spending) can Global{Read,Write}
            else:
                FollowedCases::asked(plan.table.experts[expert], CaseTable{values: table.values[:], arity: table.types.count.i64(), count: table.owners.count.i64()}, table.cases[:], experts.followed) can Global{Read,Write}

        # The nodes that a node is made of.
        def links_of[@storage](plan: KernelPlan& @storage, place: i64) -> view[i64] @storage can[Abort.Panic]:
            first: i64 = plan.table.nodes[6 * place + 3]
            plan.table.links[first:first + plan.table.nodes[6 * place + 4]]

        # The answers in the places of their rows. A case without one stops.
        def spread(answers: view[ValueNumber?], going: view[i64], rows: CaseRows&, spending: mutable CaseSpending&) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            for at, row in going.enumerate() |spending, column: darray[ValueNumber] = [Nothing for _ in rows.owners]| -> column:
                if answers[at] is answer:
                    column[row] <- answer
                else:
                    spending.stopped[rows.owners[row]] <- true

        # What an expert that is a plan answers, each time within its allowance. What that cost counts for the case as well.
        def inside(plan: KernelPlan&, experts: CaseExperts&, expert: i64, table: CaseRows&, rows: CaseRows&, going: view[i64], spending: mutable CaseSpending&) -> darray[ValueNumber?] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            own: mutable CaseSpending = unspent(table.owners.count, experts.allowed[expert])
            answers: darray[ValueNumber] = worked_out(plan, experts, plan.table.inside[expert], table, &own) can Global{Read,Write}
            for at, row in going.enumerate() |spending|:
                charge(spending, rows.owners[row], own.calls[at], own.funds[at])
            [(answer if not own.stopped[at] else null) for at, answer in answers.enumerate()]

        def unspent(cases: usize, allowed: Allowance) -> CaseSpending can[Memory.Allocate]:
            CaseSpending{allowed: allowed, calls: [0 for _ in 0..<cases], funds: [0.0 for _ in 0..<cases], stopped: [false for _ in 0..<cases]}

        # The value of a node in each row; nothing where the case has stopped.
        def worked_out(plan: KernelPlan&, experts: CaseExperts&, place: i64, rows: CaseRows&, spending: mutable CaseSpending&) -> darray[ValueNumber] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            row: view[i64] = plan.table.nodes[6 * place:6 * place + 6]
            if row[0] == 0:
                given(rows, row[1], row[2], spending)
            elif row[0] == 1:
                mapped(plan, experts, place, rows, spending) can Global{Read,Write}
            else:
                applied(plan, experts, place, rows, spending) can Global{Read,Write}

    public:
        # What came of a plan in each case, or null where a run of its own has to tell why there is no answer.
        def together(plan: KernelPlan&, experts: CaseExperts&, types: darray[i64], cases: CaseTable, allowed: Allowance) -> darray[Kernels::HostedAnswer?] can[CaseHost, CaseFollowing, MessageHost, Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            spending: mutable CaseSpending = unspent(cases.count.usize(), allowed)
            messages: darray[ValueNumber] = |spending|
                rows: CaseRows = CaseRows{values: cases.values.clone(), types: types, owners: [case for case in 0..<cases.count], cases: [case for case in 0..<cases.count if experts.followed]}
                worked_out(plan, experts, plan.root, &rows, &spending) can Global{Read,Write}
            for case, answer in messages.enumerate() |answers: darray[Kernels::HostedAnswer?] = []| -> answers:
                answers.push(Kernels::HostedAnswer{message: answer, calls: spending.calls[case], cost: spending.funds[case]} if not spending.stopped[case] else null)
