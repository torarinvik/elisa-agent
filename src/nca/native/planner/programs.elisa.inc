"""
Plans as programs of the slotted runner (graphs/slots.elisa.inc of the episodes kernel, THEORY §20.27), so the plans of
a batch run without leaving the library.

Body 0 is the route over what the request gives. Each slot of an application opens a later body over the slot's own
inputs. A body's codes are its arguments' codes, then the call, then the bodies filling the call's slots; the bodies are
numbered in the order they are met. An input is written as -1 less its place, and a call as its number.
"""
include "./batches.elisa.inc"

# Plan p, or -1, over the types of list `lists[p]`, and 0 or why there is none.
struct AnsweredPlans:
    lists: view[i64]
    plans: view[i64]
    statuses: view[i64]

# The bodies of a program: the node each starts at, the list of the types it is given, and where its codes end.
struct ProgramBodies:
    roots: mutable darray[i64]
    lists: mutable darray[i64]
    limits: mutable darray[i64]
    codes: mutable darray[i64]

# Program p is `words[ends[p - 1]:ends[p]]`, without words where its status is not 0 or there is no plan.
struct RoutePrograms:
    words: mutable darray[i64]
    ends: mutable darray[i64]
    statuses: mutable darray[i64]

module RouteCompiler:
    private:
        # What is left to write: a node with all it is made of, or the call of one whose arguments are written.
        enum Emission:
            Visit(node: i64)
            Call(node: i64)

        # The place in a body's list that an input takes: its own, or else the first of its type.
        def place_of(state: PlannerState&, list: i64, term: i64, place: i64) -> i64 can[Abort.Panic]:
            place if place >= 0 else Planner::first_place(WordTables::entry(&state.search.tables.lists, list), term)

        # The calls of a node's arguments, the last first, after its own.
        def visits(state: PlannerState&, node: i64) -> darray[Emission] can[Memory.Allocate, Abort.Panic]:
            words: view[i64] = WordTables::entry(&state.search.plans.nodes, node)
            count: i64 = Rows::size(&state.rules.inputs, words[0])
            for back in 0..<count |pending: darray[Emission] = [Emission.Call(node)]| -> pending:
                pending.push(Emission.Visit(words[count - back]))

        # Opens a body for each slot of an application and writes their numbers.
        def opened(state: mutable PlannerState&, node: i64, bodies: mutable ProgramBodies&) -> void can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] = WordTables::entry(&state.search.plans.nodes, node).clone()
            first, stop = Rules::slots_of(&state.rules, words[0])
            inputs: i64 = Rows::size(&state.rules.inputs, words[0])
            for slot in first..<stop |state, bodies|:
                bodies.lists.push(Planner::slot_goal(&state.rules, &state.search, slot, words[1 + inputs + stop - first:], 1).list)
                bodies.roots.push(words[1 + inputs + slot - first])
                bodies.codes.push(bodies.roots.count.i64() - 1)

        # Writes the codes of a body. `calls` has the number of each rule's call, or -1 for one that cannot be called.
        def written(state: mutable PlannerState&, calls: view[i64], body: usize, bodies: mutable ProgramBodies&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            pending: mutable darray[Emission] = [Emission.Visit(bodies.roots[body])]
            while pending.count > 0 |state, bodies, pending|:
                raise PlannerError.Exceeded if bodies.codes.count.i64() > state.search.cost.most_steps
                action: Emission = pending.pop()
                if action is Emission.Visit(node):
                    words: view[i64] = WordTables::entry(&state.search.plans.nodes, node)
                    raise PlannerError.Unsupported if words[0] == Planner::Mapped or words[0] >= 0 and calls[words[0]] < 0
                    if words[0] == Planner::Given:
                        bodies.codes.push(-1 - place_of(state, bodies.lists[body], words[1], words[2]))
                    else:
                        pending.extend(visits(state, node))
                elif action is Emission.Call(called):
                    bodies.codes.push(calls[WordTables::entry(&state.search.plans.nodes, called)[0]])
                    opened(state, called, bodies)

        # The program's words: how many types the request gives, three zeros, the count of bodies, where each
        # one's codes end and how many inputs it has, and the codes.
        def framed(state: PlannerState&, bodies: ProgramBodies&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            header: darray[i64] =
                given: darray[i64] = [WordTables::entry(&state.search.tables.lists, list).len.i64() for list in bodies.lists]
                for body, limit in bodies.limits.enumerate() |words: darray[i64] = [given[0], 0, 0, 0, bodies.roots.count.i64()]| -> words:
                    words.push(limit)
                    words.push(given[body])
            for code in bodies.codes |words: darray[i64] = header| -> words:
                words.push(code)

        def program(state: mutable PlannerState&, calls: view[i64], list: i64, plan: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            while bodies.limits.count < bodies.roots.count |state, bodies: ProgramBodies = ProgramBodies{roots: [plan], lists: [list], limits: [], codes: []}| -> framed(state, &bodies):
                try written(state, calls, bodies.limits.count, &bodies)
                bodies.limits.push(bodies.codes.count.i64())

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
