"""
Plans as programs of the slotted runner (`slot_programs.elisa.inc`), so the plans of a batch run without leaving the library.
"""
include "./slot_programs.elisa.inc"
include "./batches.elisa.inc"

# Plan p, or -1, over the types of list `lists[p]`, and 0 or why there is none.
struct AnsweredPlans:
    lists: view[i64]
    plans: view[i64]
    statuses: view[i64]

# Program p is `words[ends[p - 1]:ends[p]]`, without words where its status is not 0 or there is no plan.
struct RoutePrograms:
    words: mutable darray[i64]
    ends: mutable darray[i64]
    statuses: mutable darray[i64]

module PlannedParts:
    private:
        # The place in a list of types that an input takes: its own, or else the first of its type.
        def place_of(state: PlannerState&, list: i64, term: i64, place: i64) -> i64 can[Abort.Panic]:
            place if place >= 0 else Planner::first_place(WordTables::entry(&state.search.tables.lists, list), term)

        # The plans that fill the slots of an application.
        def fillings(state: mutable PlannerState&, words: view[i64]) -> darray[ScopedPlan] can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(&state.rules, words[0])
            behind: usize = (1 + Rows::size(&state.rules.inputs, words[0])).usize()
            count: usize = (stop - first).usize()
            for place in 0..<count |state, found: darray[ScopedPlan] = []| -> found:
                list: i64 = Planner::slot_goal(&state.rules, &state.search, first + place.i64(), words[behind + count:], 1).list
                found.push(scoped(state, words[behind + place], list))

    public:
        # A plan that runs from the types of a list.
        def scoped(state: PlannerState&, plan: i64, list: i64) -> ScopedPlan can[Abort.Panic]:
            ScopedPlan{plan: plan, given: list, count: WordTables::entry(&state.search.tables.lists, list).len.i64()}

        # `calls` has the number of each rule's call, or -1 for one that cannot be called.
        def part(state: mutable PlannerState&, calls: view[i64], plan: i64, list: i64) -> PlanPart error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] = WordTables::entry(&state.search.plans.nodes, plan).clone()
            raise PlannerError.Unsupported if words[0] == Planner::Mapped or words[0] >= 0 and calls[words[0]] < 0
            return PlanPart.Given(place_of(state, list, words[1], words[2])) if words[0] == Planner::Given
            PlanPart.Call(calls[words[0]], words[1:1 + Rows::size(&state.rules.inputs, words[0]).usize()].clone(), fillings(state, words[:]))

# Plans of a planner, whose values are the types of its lists.
handler static PartsPlanned(state: mutable PlannerState&, calls: view[i64]) for PlanParts:
    def part(plan: i64, given: i64) -> PlanPart error[PlannerError]:
        try PlannedParts::part(state, calls, plan, given)

module RouteCompiler:
    private:
        def program(state: mutable PlannerState&, calls: view[i64], list: i64, plan: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            can PlanParts with PartsPlanned(state, calls):
                return try SlotPrograms::of(PlannedParts::scoped(state, plan, list), state.search.cost.most_steps)

        # Adds the program of plan `index` and gives its status.
        def added(state: mutable PlannerState&, calls: view[i64], answers: AnsweredPlans, index: usize, made: mutable RoutePrograms&) -> i64 can[Memory.Allocate, Abort.Panic]:
            return answers.statuses[index] if answers.plans[index] < 0
            catch program(state, calls, answers.lists[index], answers.plans[index]):
                words:
                    made.words.extend(words[:])
                    0
                error reason:
                    RouteBatches::number_of(reason)

    public:
        # The programs of the plans of a batch. What was refused keeps its status.
        def programs(state: mutable PlannerState&, calls: view[i64], answers: AnsweredPlans) -> RoutePrograms error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Unknown if calls.len.i64() != Rules::count(&state.rules)
            for index in 0..<answers.plans.len |state, made: RoutePrograms = RoutePrograms{words: [], ends: [], statuses: []}| -> made:
                made.statuses.push(added(state, calls, answers, index, &made))
                made.ends.push(made.words.count.i64())
