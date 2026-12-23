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
include "../public/allowance.elisa"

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

# Where a run ended before its last case, and how: `Unpaid` or `Stopped`. The step is one of the expert's, or null where the
# expert itself was asked.
struct DispatchStop:
    end: CaseEnd
    case: i64
    expert: ExpertNumber
    step: i64?

struct DispatchReport:
    answered: i64
    calls: i64
    cost: f64
    # Null where every case ended by itself.
    stop: DispatchStop?

error DispatchError:
    Unknown(expert: ExpertNumber)
    # The cases do not fit the experts, or the room for what comes of them.
    Shape
    # The expert may have an effect that is not granted, or does not say what it does.
    Denied(expert: ExpertNumber, needed: EffectNumber)
    Undescribed(expert: ExpertNumber)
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

# What was spent, or what is left to spend, which is infinite where nothing limits it.
struct Spent:
    calls: i64
    funds: f64

# What came of one case, and who stopped where in it.
struct CaseOutcome:
    ended: CaseEnd
    answer: ValueNumber
    spent: Spent
    expert: ExpertNumber
    step: i64

# What came of many cases. Those that have not ended wait, and their other values mean nothing.
struct CaseColumns:
    answers: mutable view[ValueNumber]
    ends: mutable view[CaseEnd]
    spent: mutable view[Spent]

# Who stopped a run where, or below nought.
struct StopPlace:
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

        def covers(left: Spent, price: Spent) -> bool:
            price.calls <= left.calls and price.funds <= left.funds

        def lowered(left: Spent, price: Spent) -> Spent:
            Spent{calls: left.calls - price.calls, funds: left.funds - price.funds}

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
        def followed(state: CatalogState&, expert: ExpertNumber, values: view[ValueNumber], charging: bool, allowed: Spent) -> CaseOutcome can[ExpertHost, Memory.Allocate, Abort.Panic]:
            entry: InstalledExpert = state.experts[expert.number]
            price: Spent = price_of(entry, charging)
            return ended(waiting(), CaseEnd.Unpaid, Nothing, expert, -1) if not covers(allowed, price)
            return asked(expert, values, price) if entry.steps == 0
            row: mutable darray[ValueNumber] = [values[place] if place < entry.arity else Nothing for place in 0..<entry.width]
            while outcome.ended == CaseEnd.Waiting |row, step: i64 = 0, left: Spent = lowered(allowed, price), outcome: CaseOutcome = CaseOutcome{ended: CaseEnd.Waiting, answer: Nothing, spent: price, expert: Nobody, step: -1}| -> outcome:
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

        # Cases on their way through a composite. `made` holds a column for each value that a step makes. Cases that a branch sent
        # ahead wait at their step in chains: the first at each, and the next after each case; -1 for none.
        struct Sweep:
            entry: InstalledExpert
            cases: CaseTable
            made: mutable darray[ValueNumber]
            heads: mutable darray[i64]
            next: mutable darray[i64]

        # The cases that run on together: all of them in their order, `count` in number, of which each has cost the same; or some,
        # and what each has cost stands with the outcomes.
        enum Running:
            All(count: i64, spent: Spent)
            Some(cases: darray[i64])

        # What a step made of the cases that came to it.
        enum StepResult:
            # Somebody stopped.
            Stopped
            Made(price: Spent, answers: darray[ValueNumber], asks: darray[bool])
            # What came of each case in a composite.
            Nested(answers: darray[ValueNumber], ends: darray[CaseEnd], spent: darray[Spent])
            Chose(choices: darray[i64])
            Gave(answers: darray[ValueNumber])

        def begun(entry: InstalledExpert, cases: CaseTable, branches: bool) -> Sweep can[Memory.Allocate, Abort.Panic]:
            Sweep{
                entry: entry,
                cases: cases,
                made: [Nothing for _ in 0..<cases.count * (entry.width - entry.arity)],
                heads: [-1 for _ in 0..<(entry.steps if branches else 0)],
                next: [-1 for _ in 0..<(cases.count if branches else 0)]}

        # The values that the cases bring to a step, case by case.
        def gathered(sweep: Sweep&, places: view[i64], running: Running) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            given: mutable darray[ValueNumber] = [Nothing for _ in 0..<running_count(running) * places.len.i64()]
            for port, place in places.enumerate():
                if place < sweep.entry.arity:
                    brought(sweep.cases.values, sweep.entry.arity.usize(), place.usize(), running, given[:], places.len, port)
                else:
                    brought(made_column(sweep, place), 1, 0, running, given[:], places.len, port)
            given

        # Copies the value at `from` of each case's `width` to its place `port` among `ports`.
        def brought(values: view[ValueNumber], width: usize, from: usize, running: Running, given: mutable view[ValueNumber], ports: usize, port: usize) -> void can[Abort.Panic]:
            match running:
                Running.All(count, spent):
                    for case in 0..<count.usize():
                        given[case * ports + port] <- values[case * width + from]
                Running.Some(cases):
                    for at, case in cases.enumerate():
                        given[at * ports + port] <- values[case.usize() * width + from]

        def made_column(sweep: Sweep&, place: i64) -> view[ValueNumber] can[Abort.Panic]:
            first: i64 = (place - sweep.entry.arity) * sweep.cases.count
            sweep.made[first:first + sweep.cases.count]

        def running_count(running: Running) -> i64:
            match running:
                Running.All(count, spent): count
                Running.Some(cases): cases.count.i64()

        # The cases by their numbers, once what each has cost is written down.
        def parted(running: Running, outcomes: CaseColumns) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            match running:
                Running.All(count, spent):
                    for case in 0..<count:
                        outcomes.spent[case] <- spent
                    [case for case in 0..<count]
                Running.Some(cases): cases

        # Those that run on, and those that wait at the step.
        def joined(sweep: Sweep&, step: i64, running: Running, outcomes: CaseColumns) -> Running can[Memory.Allocate, Abort.Panic]:
            return running if sweep.heads.count == 0 or sweep.heads[step] < 0
            cases: darray[i64] =
                while case >= 0 |cases: darray[i64] = parted(running, outcomes), case: i64 = sweep.heads[step]| -> cases:
                    cases.push(case)
                    case <- sweep.next[case]
            Running.Some(cases)

        # Runs a step on what the cases bring to it, and changes nothing. A column that all cases share is lent as it is.
        def asked_step(sweep: Sweep&, state: CatalogState&, placed: PlacedStep, running: Running, charging: bool) -> StepResult can[ExpertHost, Memory.Allocate, Abort.Panic]:
            places: view[i64] = state.operands[placed.first:placed.first + placed.count]
            if running is Running.All(count, spent) and places.len == 1 and places[0] >= sweep.entry.arity:
                asked_table(state, placed, CaseTable{values: made_column(sweep, places[0]), arity: 1, count: count}, charging)
            elif running is Running.All(count, spent) and places.len == 1 and sweep.entry.arity == 1:
                asked_table(state, placed, sweep.cases, charging)
            else:
                given: darray[ValueNumber] = gathered(sweep, places, running)
                asked_table(state, placed, CaseTable{values: given[:], arity: placed.count, count: running_count(running)}, charging)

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
                answers: mutable darray[ValueNumber] = [Nothing for _ in 0..<table.count]
                ends: mutable darray[CaseEnd] = [CaseEnd.Waiting for _ in answers]
                spent: mutable darray[Spent] = [Free for _ in answers]
                well: bool = swept(state, expert, table, charging, CaseColumns{answers: answers[:], ends: ends[:], spent: spent[:]})
                StepResult.Nested(answers, ends, spent) if well else StepResult.Stopped
            else:
                answers: mutable darray[ValueNumber] = [Nothing for _ in 0..<table.count]
                asks: mutable darray[bool] = [false for _ in 0..<table.count]
                done: i64 = ExpertHost.run(expert, table, answers[:], asks[:])
                StepResult.Made(price_of(state.experts[expert.number], charging), answers, asks) if done == table.count else StepResult.Stopped

        # Keeps in `column` what a step made of the cases, and says which run on: those that nobody asks for something in.
        def kept(column: mutable view[ValueNumber], running: Running, price: Spent, answers: view[ValueNumber], asks: view[bool], outcomes: CaseColumns) -> Running can[Memory.Allocate, Abort.Panic]:
            paid: Running =
                match running:
                    Running.All(count, spent):
                        copied(answers, column)
                        Running.All(count, together(spent, price))
                    Running.Some(cases):
                        placed_at(cases[:], price, answers, column, outcomes)
                        running
            paid if not (any ask in asks where ask) else unasked(paid, answers, asks, outcomes)

        def copied(answers: view[ValueNumber], column: mutable view[ValueNumber]) -> void can[Abort.Panic]:
            for case, answer in answers.enumerate():
                column[case] <- answer

        def placed_at(cases: view[i64], price: Spent, answers: view[ValueNumber], column: mutable view[ValueNumber], outcomes: CaseColumns) -> void can[Abort.Panic]:
            for at, case in cases.enumerate():
                column[case] <- answers[at]
                outcomes.spent[case] <- together(outcomes.spent[case], price)

        # Ends the cases in which somebody asks for something, and gives the others.
        def unasked(running: Running, answers: view[ValueNumber], asks: view[bool], outcomes: CaseColumns) -> Running can[Memory.Allocate, Abort.Panic]:
            cases: darray[i64] = parted(running, outcomes)
            for at, case in cases.enumerate():
                if asks[at]:
                    outcomes.answers[case] <- answers[at]
                    outcomes.ends[case] <- CaseEnd.Asks
            Running.Some([case for at, case in cases.enumerate() if not asks[at]])

        # The same after a composite, whose cases may each cost something else.
        def returned(column: mutable view[ValueNumber], running: Running, answers: view[ValueNumber], ends: view[CaseEnd], spent: view[Spent], outcomes: CaseColumns) -> Running can[Memory.Allocate, Abort.Panic]:
            asks: darray[bool] = [end == CaseEnd.Asks for end in ends]
            if (all each in spent where each.calls == spent[0].calls and each.funds == spent[0].funds):
                kept(column, running, spent[0], answers, asks[:], outcomes)
            else:
                cases: darray[i64] = parted(running, outcomes)
                for at, case in cases.enumerate():
                    outcomes.spent[case] <- together(outcomes.spent[case], spent[at])
                kept(column, Running.Some(cases), Free, answers, asks[:], outcomes)

        # The column that a step writes; none for one that makes no value.
        def column(sweep: mutable Sweep&, placed: PlacedStep) -> mutable view[ValueNumber] can[Abort.Panic]:
            first: i64 = (placed.place - sweep.entry.arity) * sweep.cases.count
            sweep.made[first:first + sweep.cases.count]

        # Sends each case to the step that was chosen for it.
        def sent(sweep: mutable Sweep&, targets: view[i64], cases: view[i64], choices: view[i64]) -> Running can[Memory.Allocate, Abort.Panic]:
            for back in 0..<choices.len |sweep|:
                at: usize = choices.len - 1 - back
                step: i64 = targets[choices[at]]
                sweep.next[cases[at]] <- sweep.heads[step]
                sweep.heads[step] <- cases[at]
            Running.Some([])

        def given_out(running: Running, answers: view[ValueNumber], outcomes: CaseColumns) -> Running can[Memory.Allocate, Abort.Panic]:
            match running:
                Running.All(count, spent):
                    for case in 0..<count:
                        outcomes.answers[case] <- answers[case]
                        outcomes.ends[case] <- CaseEnd.Answered
                        outcomes.spent[case] <- spent
                Running.Some(cases):
                    for at, case in cases.enumerate():
                        outcomes.answers[case] <- answers[at]
                        outcomes.ends[case] <- CaseEnd.Answered
            Running.Some([])

        # Runs a composite on all cases together, step by step, each expert at once on the cases that need it. Says whether nobody
        # stopped; where somebody did, the cases that had not ended wait. Every call is known to be covered.
        def swept(state: CatalogState&, expert: ExpertNumber, cases: CaseTable, charging: bool, outcomes: CaseColumns) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            entry: InstalledExpert = state.experts[expert.number]
            steps: view[PlacedStep] = state.steps[entry.first_step:entry.first_step + entry.steps]
            sweep: mutable Sweep = begun(entry, cases, any step in steps where step.kind == StepKind.Branch)
            for step, placed in steps.enumerate() |sweep, before: Running = Running.All(cases.count, price_of(entry, charging))| -> true:
                running: Running = joined(&sweep, step.i64(), before, outcomes)
                before <- running
                continue if running_count(running) == 0
                match asked_step(&sweep, state, placed, running, charging and not entry.whole):
                    StepResult.Stopped: return false
                    StepResult.Made(paid, answers, asks):
                        before <- kept(column(&sweep, placed), running, paid, answers[:], asks[:], outcomes)
                    StepResult.Nested(answers, ends, spent):
                        before <- returned(column(&sweep, placed), running, answers[:], ends[:], spent[:], outcomes)
                    StepResult.Chose(choices):
                        chosen: darray[i64] = parted(running, outcomes)
                        before <- sent(&sweep, state.targets[placed.ways:placed.ways + placed.many], chosen[:], choices[:])
                    StepResult.Gave(answers):
                        before <- given_out(running, answers[:], outcomes)

        # Asks an expert that the host runs on cases that the allowance covers. It takes them in their order, so it stops where it
        # would have stopped had they come one by one; the cases from there on wait.
        def host_asked(expert: ExpertNumber, price: Spent, cases: CaseTable, answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport can[ExpertHost, Memory.Allocate, Abort.Panic]:
            asks: mutable darray[bool] = [false for _ in ends]
            done: i64 = max(0, min(ExpertHost.run(expert, cases, answers, asks[:]), cases.count))
            stopped: bool = done < cases.count
            for case, ask in asks[0:done].enumerate():
                ends[case] <- CaseEnd.Asks if ask else CaseEnd.Answered
            for case in done..<cases.count:
                answers[case] <- Nothing
                ends[case] <- CaseEnd.Stopped if case == done else CaseEnd.Waiting
            paid: i64 = done + (1 if stopped else 0)
            cost: f64 = (cost + price.funds for _ in 0..<paid with cost: f64 = 0.0)
            DispatchReport{answered: done, calls: paid * price.calls, cost: cost, stop: DispatchStop{end: CaseEnd.Stopped, case: done, expert: expert, step: null} if stopped else null}

        # Whether the allowance covers the dearest way of so many cases, with room for how sums are rounded.
        def covers_all(allowed: Spent, entry: InstalledExpert, count: i64) -> bool:
            return true if count == 0
            entry.most_calls <= allowed.calls / count and entry.most_funds * count.f64() * 1.000001 <= allowed.funds

        def admitted(state: CatalogState&, expert: ExpertNumber, granted: DeclaredEffects) -> void error[DispatchError] can[Abort.Panic]:
            raise DispatchError.Unknown(expert) if not Catalogs::has(state, expert)
            match Catalogs::grant(state, expert, granted):
                EffectGrant.Granted: pass
                EffectGrant.Unknown: raise DispatchError.Undescribed(expert)
                EffectGrant.Refused(effect): raise DispatchError.Denied(expert, effect)

        # What a run may spend, once the numbers and the allowance hold.
        def checked(state: CatalogState&, revision: i64, allowed: Allowance) -> Spent error[DispatchError]:
            raise DispatchError.Stale(state.revision) if revision != state.revision
            raise DispatchError.Allowed if not Spending::sound(allowed)
            Spent{calls: get allowed.calls else 9223372036854775807, funds: get allowed.funds else 1.0 / 0.0}

        # What a run came to: up to the first case that did not end by itself, or all of them.
        def reported(outcomes: CaseColumns, place: StopPlace) -> DispatchReport can[Abort.Panic]:
            answered, calls, cost =
                for end in outcomes.ends |answered: i64 = 0, calls: i64 = 0, cost: f64 = 0.0| -> (answered, calls, cost):
                    calls <- calls + outcomes.spent[answered].calls
                    cost <- cost + outcomes.spent[answered].funds
                    break if not has_answer(end)
                    answered <- answered + 1
            DispatchReport{answered: answered, calls: calls, cost: cost, stop: stop_at(outcomes, answered, place)}

        def stop_at(outcomes: CaseColumns, case: i64, place: StopPlace) -> DispatchStop? can[Abort.Panic]:
            return null if case == outcomes.ends.len.i64()
            step: i64? = null if place.step < 0 else place.step
            DispatchStop{end: outcomes.ends[case], case: case, expert: place.expert, step: step}

        def has_answer(end: CaseEnd) -> bool:
            end == CaseEnd.Answered or end == CaseEnd.Asks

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
        def left_after(outcomes: CaseColumns, allowed: Spent) -> (first: i64, left: Spent) can[Abort.Panic]:
            for end in outcomes.ends |first: i64 = 0, left: Spent = allowed| -> (first, left):
                break if not has_answer(end)
                left <- lowered(left, outcomes.spent[first])
                first <- first + 1

        def put(outcomes: CaseColumns, case: i64, outcome: CaseOutcome) -> void can[Abort.Panic]:
            outcomes.answers[case] <- outcome.answer
            outcomes.ends[case] <- outcome.ended
            outcomes.spent[case] <- outcome.spent

        def unpaid_after(outcomes: CaseColumns, case: i64) -> void can[Abort.Panic]:
            for later in case + 1..<outcomes.ends.len.i64():
                outcomes.ends[later] <- CaseEnd.Unpaid

        # Runs the cases that have not ended one after another, from the first of them on, and those after it anew. Says where it
        # stopped.
        def one_by_one(state: CatalogState&, cases: CaseList, allowed: Spent, outcomes: CaseColumns) -> StopPlace can[ExpertHost, Memory.Allocate, Abort.Panic]:
            first, begun = left_after(outcomes, allowed)
            for case in first..<cases.count:
                put(outcomes, case, waiting())
            for case in first..<cases.count |left: Spent = begun, place: StopPlace = StopPlace{expert: Nobody, step: -1}| -> place:
                outcome: CaseOutcome = followed(state, expert_of(cases, case), values_of(cases, case), true, left)
                put(outcomes, case, outcome)
                left <- lowered(left, outcome.spent)
                if not has_answer(outcome.ended):
                    place <- StopPlace{expert: outcome.expert, step: outcome.step}
                    unpaid_after(outcomes, case) if outcome.ended == CaseEnd.Unpaid
                    break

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
        def all_pure_and_covered(state: CatalogState&, cases: CaseList, groups: ChainTable&, allowed: Spent) -> bool can[Abort.Panic]:
            (all case in 0..<cases.count where not begins(cases, groups, case) or (Catalogs::is_pure(state, cases.experts[case]) and covers_all(allowed, state.experts[cases.experts[case].number], cases.count)))

        # Whether a case is the first with its expert.
        def begins(cases: CaseList, groups: ChainTable&, case: i64) -> bool can[Abort.Panic]:
            groups.items[Chains::start(groups, cases.experts[case].number)] == case

        def members(groups: ChainTable&, expert: ExpertNumber) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |members: darray[i64] = [], cell: i64 = Chains::start(groups, expert.number)| -> members:
                members.push(groups.items[cell])
                cell <- groups.next[cell]

        # The cases of one expert, together. Where it stops, those that had not ended wait.
        def swept_group(state: CatalogState&, cases: CaseList, expert: ExpertNumber, group: view[i64], outcomes: CaseColumns) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            answers: mutable darray[ValueNumber] = [Nothing for _ in group]
            ends: mutable darray[CaseEnd] = [CaseEnd.Waiting for _ in group]
            spent: mutable darray[Spent] = [price_of(state.experts[expert.number], true) for _ in group]
            well: bool =
                given: darray[ValueNumber] = [value for member in group for value in values_of(cases, member)]
                table: CaseTable = CaseTable{values: given[:], arity: state.experts[expert.number].arity, count: group.len.i64()}
                if state.experts[expert.number].steps == 0:
                    host_asked(expert, Free, table, answers[:], ends[:]).stop == null
                else:
                    swept(state, expert, table, true, CaseColumns{answers: answers[:], ends: ends[:], spent: spent[:]})
            for at, member in group.enumerate():
                outcomes.answers[member] <- answers[at]
                outcomes.ends[member] <- ends[at]
                outcomes.spent[member] <- spent[at]
            well

        # Each expert at once on its cases, in the order in which the experts come first.
        def swept_groups(state: CatalogState&, cases: CaseList, groups: ChainTable&, outcomes: CaseColumns) -> bool can[ExpertHost, Memory.Allocate, Abort.Panic]:
            for case in 0..<cases.count:
                if begins(cases, groups, case):
                    group: darray[i64] = members(groups, cases.experts[case])
                    return false if not swept_group(state, cases, cases.experts[case], group[:], outcomes)
            true

        def all_wait(ends: mutable view[CaseEnd]) -> void can[Abort.Panic]:
            for case in 0..<ends.len:
                ends[case] <- CaseEnd.Waiting

        # Runs one expert on all cases, at once where nobody can tell, and says where it stopped.
        def stop_of(state: CatalogState&, expert: ExpertNumber, allowed: Spent, cases: CaseTable, outcomes: CaseColumns) -> StopPlace can[ExpertHost, Memory.Allocate, Abort.Panic]:
            all_wait(outcomes.ends)
            composite: bool = cases.count > 1 and state.experts[expert.number].steps > 0 and Catalogs::is_pure(state, expert)
            if composite and covers_all(allowed, state.experts[expert.number], cases.count) and swept(state, expert, cases, true, outcomes):
                StopPlace{expert: Nobody, step: -1}
            else:
                experts: ExpertNumber[1] = [expert]
                nothing: i64[1] = [0]
                one_by_one(state, CaseList{experts: experts[:], values: cases.values, ends: nothing[0:0], arity: cases.arity, count: cases.count}, allowed, outcomes)

        # The same for an expert of its own on each case.
        def stop_of_each(state: CatalogState&, granted: DeclaredEffects, allowed: Spent, cases: CaseList, outcomes: CaseColumns) -> StopPlace error[DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            groups: ChainTable = try grouped(state, cases, granted)
            all_wait(outcomes.ends)
            if all_pure_and_covered(state, cases, &groups, allowed) and swept_groups(state, cases, &groups, outcomes):
                StopPlace{expert: Nobody, step: -1}
            else:
                one_by_one(state, cases, allowed, outcomes)

    public:
        # Whether these experts may run with this scope and allowance, as each run checks for itself. For hosts that have
        # something to get ready before.
        def permitted(state: CatalogState&, revision: i64, experts: view[ExpertNumber], granted: DeclaredEffects, allowed: Allowance) -> void error[DispatchError] can[Abort.Panic]:
            _ = try checked(state, revision, allowed)
            for expert in experts:
                try admitted(state, expert, granted)

        # Runs one expert on every case. `revision` is that of the catalog when the caller got the expert's number.
        def run(state: CatalogState&, revision: i64, expert: ExpertNumber, granted: DeclaredEffects, allowed: Allowance, cases: CaseTable, answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport error[DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            requires answers.len == ends.len
            most: Spent = try checked(state, revision, allowed)
            try admitted(state, expert, granted)
            raise DispatchError.Shape if cases.arity != state.experts[expert.number].arity or cases.count != answers.len.i64() or cases.values.len.i64() != cases.count * cases.arity
            if state.experts[expert.number].steps == 0 and covers_all(most, state.experts[expert.number], cases.count):
                host_asked(expert, price_of(state.experts[expert.number], true), cases, answers, ends)
            else:
                spent: mutable darray[Spent] = [Free for _ in answers]
                outcomes: CaseColumns = CaseColumns{answers: answers, ends: ends, spent: spent[:]}
                reported(outcomes, stop_of(state, expert, most, cases, outcomes))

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
            most: Spent = try checked(state, revision, allowed)
            raise DispatchError.Shape if value_ends.len != experts.len or answers.len != experts.len
            spent: mutable darray[Spent] = [Free for _ in answers]
            outcomes: CaseColumns = CaseColumns{answers: answers, ends: ends, spent: spent[:]}
            cases: CaseList = CaseList{experts: experts, values: values, ends: value_ends, arity: -1, count: experts.len.i64()}
            reported(outcomes, (try stop_of_each(state, granted, most, cases, outcomes)))
