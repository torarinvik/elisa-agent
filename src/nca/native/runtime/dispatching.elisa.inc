"""
Runs experts and composites of them over cases (THEORY §20). What a case is given and what comes of it are values that the
host keeps, by numbers of its own.

Scope, revision and allowance are checked before anything runs. Where every effect is declared empty and the allowance covers
the dearest way of each case, an expert is asked once for all cases that need it; otherwise one case ends before the next
begins. Nobody can tell the two apart by the answers, by what was spent or by where a run stopped: should an expert stop
in the first, the cases from the first unanswered one on run again one after another.
"""
include "./expert_catalog.elisa.inc"
include "../planner/rows.elisa.inc"

struct ValueNumber:
    number: i64

# Cases of the same arity end to end.
struct CaseTable:
    values: view[ValueNumber]
    arity: i64
    count: i64

const enum CaseEnd of i64:
    # Nothing has come of it: the run stopped earlier.
    Waiting = 0
    Answered = 1
    # An expert asked for something or answers in steps, and its answer says what. The host goes on with it.
    Asks = 2
    # The allowance did not cover the next call, here or in an earlier case.
    Unpaid = 3
    # An expert or an operation stopped here.
    Stopped = 4

# What may be spent: `calls` invocations and, where `limited`, `funds`.
struct Allowance:
    calls: i64
    funds: f64
    limited: bool

struct DispatchReport:
    answered: i64
    calls: i64
    cost: f64
    # Where the run stopped, or below nought: the case, and the expert and the step in it, or the expert itself.
    stopped: i64
    expert: ExpertNumber
    step: i64

error DispatchError:
    Unknown(expert: ExpertNumber)
    # The cases do not fit the experts, or the room for what comes of them.
    Shape
    # The effect is below nought where the expert does not say what it does.
    Denied(expert: ExpertNumber, needed: EffectNumber)
    # The numbers are of another revision than the catalog, which has this one.
    Stale(revision: i64)
    # A negative allowance, or one that is no number.
    Allowed

effect ExpertHost:
    # Runs an expert on cases in their order, and says how many it has done; fewer than all where it stopped. It writes the
    # answer to each and leaves `asks` as it is unless the answer asks for something.
    def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64
    # The same for a composite's own work.
    def work(operation: OperationNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64
    # The same for what decides where to go on: a number from nought for each case.
    def choose(operation: OperationNumber, cases: CaseTable, choices: mutable view[i64]) -> i64

struct Spent:
    calls: i64
    funds: f64

# What came of one case.
struct CaseOutcome:
    ended: CaseEnd
    answer: ValueNumber
    spent: Spent
    expert: ExpertNumber
    step: i64

module Dispatch:
    private:
        const Nobody: ExpertNumber = ExpertNumber{number: -1}
        const Nothing: ValueNumber = ValueNumber{number: -1}
        const Free: Spent = Spent{calls: 0, funds: 0.0}

        def waiting() -> CaseOutcome:
            CaseOutcome{ended: CaseEnd.Waiting, answer: Nothing, spent: Free, expert: Nobody, step: -1}

        def together(first: Spent, second: Spent) -> Spent:
            Spent{calls: first.calls + second.calls, funds: first.funds + second.funds}

        def price_of(entry: InstalledExpert, charging: bool) -> Spent:
            Spent{calls: 1, funds: entry.cost} if charging and entry.whole else Free

        def covers(left: Allowance, price: Spent) -> bool:
            price.calls <= left.calls and (not left.limited or price.funds <= left.funds)

        def lowered(left: Allowance, price: Spent) -> Allowance:
            Allowance{calls: left.calls - price.calls, funds: left.funds - price.funds if left.limited else left.funds, limited: left.limited}

        def ended(outcome: CaseOutcome, end: CaseEnd, answer: ValueNumber, expert: ExpertNumber, step: i64) -> CaseOutcome:
            CaseOutcome{ended: end, answer: answer, spent: outcome.spent, expert: expert, step: step}

        # What has come of a case after an expert that it called.
        def after_call(outcome: CaseOutcome, inner: CaseOutcome) -> CaseOutcome:
            CaseOutcome{ended: CaseEnd.Waiting if inner.ended == CaseEnd.Answered else inner.ended, answer: inner.answer, spent: together(outcome.spent, inner.spent), expert: inner.expert, step: inner.step}

        # One case of an expert that the host runs.
        def asked(expert: ExpertNumber, values: view[ValueNumber], spent: Spent) -> CaseOutcome can[ExpertHost, Abort.Panic]:
            answers: mutable ValueNumber[1] = [Nothing]
            asks: mutable bool[1] = [false]
            begun: CaseOutcome = CaseOutcome{ended: CaseEnd.Waiting, answer: Nothing, spent: spent, expert: Nobody, step: -1}
            if ExpertHost.run(expert, CaseTable{values: values, arity: values.len.i64(), count: 1}, answers[:], asks[:]) != 1:
                ended(begun, CaseEnd.Stopped, Nothing, expert, -1)
            else:
                ended(begun, CaseEnd.Asks if asks[0] else CaseEnd.Answered, answers[0], Nobody, -1)

        def picked(row: view[ValueNumber], places: view[i64]) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            [row[place] for place in places]

        # Runs one case to its end. `charging` is false within an expert that is paid for as a whole.
        def followed(state: CatalogState&, expert: ExpertNumber, values: view[ValueNumber], charging: bool, allowed: Allowance) -> CaseOutcome can[ExpertHost, Memory.Allocate, Abort.Panic]:
            entry: InstalledExpert = state.experts[expert.number]
            price: Spent = price_of(entry, charging)
            return ended(waiting(), CaseEnd.Unpaid, Nothing, expert, -1) if not covers(allowed, price)
            return asked(expert, values, price) if entry.steps == 0
            row: mutable darray[ValueNumber] = [values[place] if place < entry.arity else Nothing for place in 0..<entry.width]
            while outcome.ended == CaseEnd.Waiting |row, step: i64 = 0, left: Allowance = lowered(allowed, price), outcome: CaseOutcome = CaseOutcome{ended: CaseEnd.Waiting, answer: Nothing, spent: price, expert: Nobody, step: -1}| -> outcome:
                placed: PlacedStep = state.steps[entry.first_step + step]
                given: darray[ValueNumber] = picked(row[:], state.operands[placed.first:placed.first + placed.count])
                if placed.kind == StepKind.Give:
                    outcome <- ended(outcome, CaseEnd.Answered, given[0], Nobody, -1)
                elif placed.kind == StepKind.Branch:
                    choices: mutable i64[1] = [-1]
                    done: i64 = ExpertHost.choose(OperationNumber{number: placed.number}, CaseTable{values: given[:], arity: placed.count, count: 1}, choices[:])
                    if done != 1 or choices[0] < 0 or choices[0] >= placed.many:
                        outcome <- ended(outcome, CaseEnd.Stopped, Nothing, expert, step)
                    else:
                        step <- state.targets[placed.ways + choices[0]]
                elif placed.kind == StepKind.Own:
                    answers: mutable ValueNumber[1] = [Nothing]
                    if ExpertHost.work(OperationNumber{number: placed.number}, CaseTable{values: given[:], arity: placed.count, count: 1}, answers[:]) != 1:
                        outcome <- ended(outcome, CaseEnd.Stopped, Nothing, expert, step)
                    else:
                        row[placed.place] <- answers[0]
                        step <- step + 1
                else:
                    inner: CaseOutcome = followed(state, ExpertNumber{number: placed.number}, given[:], charging and not entry.whole, left)
                    left <- lowered(left, inner.spent)
                    outcome <- after_call(outcome, inner)
                    if inner.ended == CaseEnd.Answered:
                        row[placed.place] <- inner.answer
                        step <- step + 1

        # Cases on their way through a composite. `made` holds a column for each value that a step makes, `spent` what each case
        # has cost. Cases that a branch sent ahead wait at their step in chains: the first at each, and the next after each case;
        # -1 for none.
        struct Sweep:
            entry: InstalledExpert
            cases: CaseTable
            made: mutable darray[ValueNumber]
            spent: mutable darray[Spent]
            heads: mutable darray[i64]
            next: mutable darray[i64]

        # The cases that run on together. Where `whole`, these are all in their order.
        struct Running:
            whole: bool
            cases: darray[i64]

        # What a step made of the cases that came to it.
        enum StepResult:
            # Somebody stopped.
            Stopped
            Made(price: Spent, answers: darray[ValueNumber], asks: darray[bool])
            # What came of each case in a composite.
            Nested(outcomes: darray[CaseOutcome])
            Chose(choices: darray[i64])
            Gave(answers: darray[ValueNumber])

        def begun(entry: InstalledExpert, cases: CaseTable, price: Spent, branches: bool) -> Sweep can[Memory.Allocate, Abort.Panic]:
            Sweep{
                entry: entry,
                cases: cases,
                made: [Nothing for _ in 0..<cases.count * (entry.width - entry.arity)],
                spent: [price for _ in 0..<cases.count],
                heads: [-1 for _ in 0..<(entry.steps if branches else 0)],
                next: [-1 for _ in 0..<(cases.count if branches else 0)]}

        def value_at(sweep: Sweep&, case: i64, place: i64) -> ValueNumber can[Abort.Panic]:
            if place < sweep.entry.arity:
                sweep.cases.values[case * sweep.entry.arity + place]
            else:
                sweep.made[(place - sweep.entry.arity) * sweep.cases.count + case]

        # Those that run on, and those that wait at the step.
        def joined(sweep: Sweep&, step: i64, running: Running) -> Running can[Memory.Allocate, Abort.Panic]:
            return running if sweep.heads.count == 0 or sweep.heads[step] < 0
            cases: darray[i64] =
                while case >= 0 |cases: darray[i64] = running.cases.clone(), case: i64 = sweep.heads[step]| -> cases:
                    cases.push(case)
                    case <- sweep.next[case]
            Running{whole: false, cases: cases}

        # Runs a step on what the cases bring to it, and changes nothing. A column that all cases share is lent as it is.
        def asked_step(sweep: Sweep&, state: CatalogState&, placed: PlacedStep, running: Running, charging: bool) -> StepResult can[ExpertHost, Memory.Allocate, Abort.Panic]:
            places: view[i64] = state.operands[placed.first:placed.first + placed.count]
            count: i64 = running.cases.count.i64()
            if running.whole and places.len == 1 and places[0] >= sweep.entry.arity:
                first: i64 = (places[0] - sweep.entry.arity) * count
                asked_table(state, placed, CaseTable{values: sweep.made[first:first + count], arity: 1, count: count}, charging)
            elif running.whole and places.len == 1 and sweep.entry.arity == 1:
                asked_table(state, placed, sweep.cases, charging)
            else:
                given: darray[ValueNumber] = [value_at(sweep, case, place) for case in running.cases for place in places]
                asked_table(state, placed, CaseTable{values: given[:], arity: placed.count, count: count}, charging)

        def asked_table(state: CatalogState&, placed: PlacedStep, table: CaseTable, charging: bool) -> StepResult can[ExpertHost, Memory.Allocate, Abort.Panic]:
            if placed.kind == StepKind.Call:
                asked_expert(state, ExpertNumber{number: placed.number}, table, charging)
            elif placed.kind == StepKind.Own:
                answers: mutable darray[ValueNumber] = [Nothing for _ in 0..<table.count]
                asks: darray[bool] = []
                done: i64 = ExpertHost.work(OperationNumber{number: placed.number}, table, answers[:])
                StepResult.Made(Free, answers, asks) if done == table.count else StepResult.Stopped
            elif placed.kind == StepKind.Branch:
                choices: mutable darray[i64] = [-1 for _ in 0..<table.count]
                done: i64 = ExpertHost.choose(OperationNumber{number: placed.number}, table, choices[:])
                stray: bool = any choice in choices where choice < 0 or choice >= placed.many
                StepResult.Chose(choices) if done == table.count and not stray else StepResult.Stopped
            else:
                StepResult.Gave(table.values.clone())

        def asked_expert(state: CatalogState&, expert: ExpertNumber, table: CaseTable, charging: bool) -> StepResult can[ExpertHost, Memory.Allocate, Abort.Panic]:
            if state.experts[expert.number].steps > 0:
                outcomes: mutable darray[CaseOutcome] = [waiting() for _ in 0..<table.count]
                well: bool = swept(state, expert, table, charging, outcomes[:])
                StepResult.Nested(outcomes) if well else StepResult.Stopped
            else:
                answers: mutable darray[ValueNumber] = [Nothing for _ in 0..<table.count]
                asks: mutable darray[bool] = [false for _ in 0..<table.count]
                done: i64 = ExpertHost.run(expert, table, answers[:], asks[:])
                StepResult.Made(price_of(state.experts[expert.number], charging), answers, asks) if done == table.count else StepResult.Stopped

        # Keeps in `column` what a step made of the cases, and says which run on: those that nobody asks for something in.
        def kept(column: mutable view[ValueNumber], spent: mutable view[Spent], running: Running, price: Spent, answers: view[ValueNumber], asks: view[bool], outcomes: mutable view[CaseOutcome]) -> Running can[Memory.Allocate, Abort.Panic]:
            for at, case in running.cases.enumerate():
                column[case] <- answers[at]
            if price.calls > 0:
                for case in running.cases:
                    spent[case] <- together(spent[case], price)
            return running if not (any ask in asks where ask)
            for at, case in running.cases.enumerate():
                if asks[at]:
                    outcomes[case] <- CaseOutcome{ended: CaseEnd.Asks, answer: answers[at], spent: spent[case], expert: Nobody, step: -1}
            Running{whole: false, cases: [case for at, case in running.cases.enumerate() if not asks[at]]}

        # The same after a composite, whose cases each cost something else.
        def returned(column: mutable view[ValueNumber], spent: mutable view[Spent], running: Running, inner: view[CaseOutcome], outcomes: mutable view[CaseOutcome]) -> Running can[Memory.Allocate, Abort.Panic]:
            for at, case in running.cases.enumerate():
                spent[case] <- together(spent[case], inner[at].spent)
            answers: darray[ValueNumber] = [outcome.answer for outcome in inner]
            asks: darray[bool] = [outcome.ended == CaseEnd.Asks for outcome in inner]
            kept(column, spent, running, Free, answers[:], asks[:], outcomes)

        # The column that a step writes; none for one that makes no value.
        def column(sweep: mutable Sweep&, placed: PlacedStep) -> mutable view[ValueNumber] can[Abort.Panic]:
            first: i64 = (placed.place - sweep.entry.arity) * sweep.cases.count
            sweep.made[first:first + sweep.cases.count]

        # Sends each case to the step that was chosen for it.
        def sent(sweep: mutable Sweep&, targets: view[i64], running: Running, choices: view[i64]) -> Running can[Memory.Allocate, Abort.Panic]:
            for back in 0..<choices.len |sweep|:
                at: usize = choices.len - 1 - back
                step: i64 = targets[choices[at]]
                sweep.next[running.cases[at]] <- sweep.heads[step]
                sweep.heads[step] <- running.cases[at]
            Running{whole: false, cases: []}

        def given_out(sweep: Sweep&, running: Running, answers: view[ValueNumber], outcomes: mutable view[CaseOutcome]) -> Running can[Memory.Allocate, Abort.Panic]:
            for at, case in running.cases.enumerate():
                outcomes[case] <- CaseOutcome{ended: CaseEnd.Answered, answer: answers[at], spent: sweep.spent[case], expert: Nobody, step: -1}
            Running{whole: false, cases: []}

        # Runs an expert on all cases together, step by step, each expert at once on the cases that need it. Says whether nobody
        # stopped; where somebody did, the outcomes of cases that had not ended are as they were. Every call is known to be
        # covered.
        def swept(state: CatalogState&, expert: ExpertNumber, cases: CaseTable, charging: bool, outcomes: mutable view[CaseOutcome]) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            entry: InstalledExpert = state.experts[expert.number]
            return swept_expert(expert, cases, price_of(entry, charging), outcomes) if entry.steps == 0
            steps: view[PlacedStep] = state.steps[entry.first_step:entry.first_step + entry.steps]
            sweep: mutable Sweep = begun(entry, cases, price_of(entry, charging), any step in steps where step.kind == StepKind.Branch)
            for step, placed in steps.enumerate() |sweep, before: Running = Running{whole: true, cases: [case for case in 0..<cases.count]}| -> true:
                running: Running = joined(&sweep, step.i64(), before)
                before <- running
                continue if running.cases.count == 0
                match asked_step(&sweep, state, placed, running, charging and not entry.whole):
                    StepResult.Stopped: return false
                    StepResult.Made(price, answers, asks):
                        before <- kept(column(&sweep, placed), sweep.spent[:], running, price, answers[:], asks[:], outcomes)
                    StepResult.Nested(inner):
                        before <- returned(column(&sweep, placed), sweep.spent[:], running, inner[:], outcomes)
                    StepResult.Chose(choices):
                        before <- sent(&sweep, state.targets[placed.ways:placed.ways + placed.many], running, choices[:])
                    StepResult.Gave(answers):
                        before <- given_out(&sweep, running, answers[:], outcomes)

        # Keeps the answers of the first `done` cases, and says how many these are.
        def answered(done: i64, price: Spent, answers: view[ValueNumber], asks: view[bool], outcomes: mutable view[CaseOutcome]) -> i64 can[Abort.Panic]:
            for case in 0..<done:
                outcomes[case] <- CaseOutcome{ended: CaseEnd.Asks if asks[case] else CaseEnd.Answered, answer: answers[case], spent: price, expert: Nobody, step: -1}
            done

        # The same for an expert that the host runs, which takes the cases in their order. Where it stops, what came of the
        # cases until there stands.
        def swept_expert(expert: ExpertNumber, cases: CaseTable, price: Spent, outcomes: mutable view[CaseOutcome]) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            done: i64 =
                answers: mutable darray[ValueNumber] = [Nothing for _ in 0..<cases.count]
                asks: mutable darray[bool] = [false for _ in 0..<cases.count]
                answered(max(0, min(ExpertHost.run(expert, cases, answers[:], asks[:]), cases.count)), price, answers[:], asks[:], outcomes)
            if done < cases.count:
                outcomes[done] <- CaseOutcome{ended: CaseEnd.Stopped, answer: Nothing, spent: price, expert: expert, step: -1}
            done == cases.count

        # Whether the allowance covers the dearest way of so many cases, with room for how sums are rounded.
        def covers_all(allowed: Allowance, entry: InstalledExpert, count: i64) -> bool:
            return true if count == 0
            entry.most_calls <= allowed.calls / count and (not allowed.limited or entry.most_funds * count.f64() * 1.000001 <= allowed.funds)

        def admitted(state: CatalogState&, expert: ExpertNumber, granted: DeclaredEffects) -> void error[DispatchError] can[Abort.Panic]:
            raise DispatchError.Unknown(expert) if not Catalogs::has(state, expert)
            raise DispatchError.Denied(expert, refused) if Catalogs::refused_effect(state, expert, granted) is refused

        def checked(state: CatalogState&, revision: i64, allowed: Allowance) -> void error[DispatchError]:
            raise DispatchError.Stale(state.revision) if revision != state.revision
            # What is no number is not at least nought.
            raise DispatchError.Allowed if allowed.calls < 0 or (allowed.limited and not (allowed.funds >= 0.0))

        # What a run came to: up to the first case that did not end by itself, or all of them.
        def reported(outcomes: view[CaseOutcome]) -> DispatchReport can[Abort.Panic]:
            for outcome in outcomes |report: DispatchReport = DispatchReport{answered: 0, calls: 0, cost: 0.0, stopped: -1, expert: Nobody, step: -1}| -> report:
                if has_answer(outcome):
                    report <- DispatchReport{answered: report.answered + 1, calls: report.calls + outcome.spent.calls, cost: report.cost + outcome.spent.funds, stopped: -1, expert: Nobody, step: -1}
                else:
                    report <- DispatchReport{answered: report.answered, calls: report.calls + outcome.spent.calls, cost: report.cost + outcome.spent.funds, stopped: report.answered if outcome.ended == CaseEnd.Stopped else -1, expert: outcome.expert, step: outcome.step}
                    break

        def has_answer(outcome: CaseOutcome) -> bool:
            outcome.ended == CaseEnd.Answered or outcome.ended == CaseEnd.Asks

        # The experts of cases and what each case is given: one expert and one arity for all, or an expert for each case and
        # where its values end.
        struct CaseList:
            experts: view[ExpertNumber]
            values: view[ValueNumber]
            ends: view[i64]
            arity: i64
            count: i64

        def expert_of(cases: CaseList, case: i64) -> ExpertNumber can[Abort.Panic]:
            cases.experts[case] if cases.arity < 0 else cases.experts[0]

        def values_of(cases: CaseList, case: i64) -> view[ValueNumber] can[Abort.Panic]:
            if cases.arity < 0:
                cases.values[(cases.ends[case - 1] if case > 0 else 0):cases.ends[case]]
            else:
                cases.values[case * cases.arity:(case + 1) * cases.arity]

        # What is left once the cases before the first that has not ended are paid for, and which that is.
        def left_after(outcomes: view[CaseOutcome], allowed: Allowance) -> (first: i64, left: Allowance) can[Abort.Panic]:
            for outcome in outcomes |first: i64 = 0, left: Allowance = allowed| -> (first, left):
                break if not has_answer(outcome)
                left <- lowered(left, outcome.spent)
                first <- first + 1

        # Runs the cases that have not ended one after another, from the first of them on, and those after it anew.
        def one_by_one(state: CatalogState&, cases: CaseList, allowed: Allowance, outcomes: mutable view[CaseOutcome]) -> void can[ExpertHost, Memory.Allocate, Abort.Panic]:
            first, begun = left_after(outcomes, allowed)
            for case in first..<cases.count:
                outcomes[case] <- waiting()
            for case in first..<cases.count |left: Allowance = begun|:
                outcomes[case] <- followed(state, expert_of(cases, case), values_of(cases, case), true, left)
                left <- lowered(left, outcomes[case].spent)
                break if outcomes[case].ended == CaseEnd.Stopped
                if outcomes[case].ended == CaseEnd.Unpaid:
                    for later in case + 1..<cases.count:
                        outcomes[later] <- ended(waiting(), CaseEnd.Unpaid, Nothing, Nobody, -1)
                    break

        def written(outcomes: view[CaseOutcome], answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> void can[Abort.Panic]:
            for case, outcome in outcomes.enumerate():
                answers[case] <- outcome.answer
                ends[case] <- outcome.ended

        # The cases of each expert, once every expert is known to be granted what it does and every case to fit.
        def grouped(state: CatalogState&, cases: CaseList, granted: DeclaredEffects) -> ChainTable error[DispatchError] can[Memory.Allocate, Abort.Panic]:
            for case in 0..<cases.count |groups: ChainTable = Chains::empty(), start: i64 = 0| -> groups:
                _ = |groups|
                    expert: ExpertNumber = cases.experts[case]
                    raise DispatchError.Unknown(expert) if not Catalogs::has(state, expert)
                    if Chains::start(&groups, expert.number) < 0:
                        try admitted(state, expert, granted)
                    raise DispatchError.Shape if cases.ends[case] - start != state.experts[expert.number].arity or cases.ends[case] > cases.values.len.i64()
                    Chains::add(&groups, expert.number, case)
                start <- cases.ends[case]

        # Whether no expert has an effect, and the allowance covers every case even if each took the dearest way of all.
        def all_pure_and_covered(state: CatalogState&, cases: CaseList, groups: ChainTable&, allowed: Allowance) -> bool can[Abort.Panic]:
            (all case in 0..<cases.count where not begins(cases, groups, case) or (Catalogs::is_pure(state, cases.experts[case]) and covers_all(allowed, state.experts[cases.experts[case].number], cases.count)))

        # Whether a case is the first with its expert.
        def begins(cases: CaseList, groups: ChainTable&, case: i64) -> bool can[Abort.Panic]:
            groups.items[Chains::start(groups, cases.experts[case].number)] == case

        def members(groups: ChainTable&, expert: ExpertNumber) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |members: darray[i64] = [], cell: i64 = Chains::start(groups, expert.number)| -> members:
                members.push(groups.items[cell])
                cell <- groups.next[cell]

        def swept_group(state: CatalogState&, cases: CaseList, expert: ExpertNumber, group: view[i64], outcomes: mutable view[CaseOutcome]) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            inner: mutable darray[CaseOutcome] = [waiting() for _ in group]
            well: bool =
                given: darray[ValueNumber] = [value for member in group for value in values_of(cases, member)]
                swept(state, expert, CaseTable{values: given[:], arity: state.experts[expert.number].arity, count: group.len.i64()}, true, inner[:])
            for at, member in group.enumerate():
                outcomes[member] <- inner[at]
            well

        # Each expert at once on its cases, in the order in which the experts come first.
        def swept_groups(state: CatalogState&, cases: CaseList, groups: ChainTable&, outcomes: mutable view[CaseOutcome]) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            for case in 0..<cases.count:
                if begins(cases, groups, case):
                    group: darray[i64] = members(groups, cases.experts[case])
                    return false if not swept_group(state, cases, cases.experts[case], group[:], outcomes)
            true

        # Runs one expert on all cases, at once where nobody can tell.
        def ran(state: CatalogState&, expert: ExpertNumber, allowed: Allowance, cases: CaseTable, outcomes: mutable view[CaseOutcome]) -> void can[ExpertHost, Memory.Allocate, Abort.Panic]:
            if cases.count > 1 and covers_all(allowed, state.experts[expert.number], cases.count):
                # An expert that the host runs takes the cases in their order anyway, so it stops where it would have stopped.
                if state.experts[expert.number].steps == 0:
                    _ = swept(state, expert, cases, true, outcomes)
                    return
                return if Catalogs::is_pure(state, expert) and swept(state, expert, cases, true, outcomes)
            experts: ExpertNumber[1] = [expert]
            nothing: i64[1] = [0]
            one_by_one(state, CaseList{experts: experts[:], values: cases.values, ends: nothing[0:0], arity: cases.arity, count: cases.count}, allowed, outcomes)

    public:
        # Whether these experts may run with this scope and allowance, as each run checks for itself. For hosts that have
        # something to get ready before.
        def permitted(state: CatalogState&, revision: i64, experts: view[ExpertNumber], granted: DeclaredEffects, allowed: Allowance) -> void error[DispatchError] can[Abort.Panic]:
            try checked(state, revision, allowed)
            for expert in experts:
                try admitted(state, expert, granted)

        # Runs one expert on every case. `revision` is that of the catalog when the caller got the expert's number.
        def run(state: CatalogState&, revision: i64, expert: ExpertNumber, granted: DeclaredEffects, allowed: Allowance, cases: CaseTable, answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport error[DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            requires answers.len == ends.len
            try checked(state, revision, allowed)
            try admitted(state, expert, granted)
            raise DispatchError.Shape if cases.arity != state.experts[expert.number].arity or cases.count != answers.len.i64() or cases.values.len.i64() != cases.count * cases.arity
            outcomes: mutable darray[CaseOutcome] = [waiting() for _ in answers]
            ran(state, expert, allowed, cases, outcomes[:])
            written(outcomes[:], answers, ends)
            reported(outcomes[:])

        # Runs the only expert on every case where `value_ends` is empty, and otherwise an expert of its own on each.
        def run_cases(state: CatalogState&, revision: i64, experts: view[ExpertNumber], granted: DeclaredEffects, allowed: Allowance, values: view[ValueNumber], value_ends: view[i64], answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport error[DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            if value_ends.len > 0 or experts.len != 1:
                try run_each(state, revision, experts, granted, allowed, values, value_ends, answers, ends)
            else:
                raise DispatchError.Unknown(experts[0]) if not Catalogs::has(state, experts[0])
                try run(state, revision, experts[0], granted, allowed, CaseTable{values: values, arity: state.experts[experts[0].number].arity, count: answers.len.i64()}, answers, ends)

        # Runs an expert of its own on each case. The values of case `c` end before `value_ends[c]`.
        def run_each(state: CatalogState&, revision: i64, experts: view[ExpertNumber], granted: DeclaredEffects, allowed: Allowance, values: view[ValueNumber], value_ends: view[i64], answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport error[DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            requires answers.len == ends.len
            try checked(state, revision, allowed)
            raise DispatchError.Shape if value_ends.len != experts.len or answers.len != experts.len
            outcomes: mutable darray[CaseOutcome] = [waiting() for _ in experts]
            _ = |outcomes|
                cases: CaseList = CaseList{experts: experts, values: values, ends: value_ends, arity: -1, count: experts.len.i64()}
                groups: ChainTable = try grouped(state, cases, granted)
                if not (all_pure_and_covered(state, cases, &groups, allowed) and swept_groups(state, cases, &groups, outcomes[:])):
                    one_by_one(state, cases, allowed, outcomes[:])
            written(outcomes[:], answers, ends)
            reported(outcomes[:])
