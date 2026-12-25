"""
A search by suggestions (proposals.elisa.inc) for a Python caller, who has the experts, their witnesses, the goals and their
examples. The search numbers goals and says how goals, hints and witnesses nest. Each list here holds the caller's values by these
numbers, and is shortened where the search numbers anew.
"""
include "./proposals.elisa.inc"
include "./python_plans.elisa.inc"
include "./python_suggestions.elisa.inc"

extern PyObject_CallNoArgs(function: py::Object) -> py::Object?
extern PyUnicode_FromStringAndSize(text: u8&, size: isize) -> py::Object?

# What the tuple of a caller holds whose experts are composed.
const enum ProposingHeld of i64:
    # A function of a plan and messages that gives what the plan makes of them, and one of this and an output that says whether
    # they agree.
    Run = 0
    Agree = 1
    # A function of a goal and fuel that gives a plan of the caller's own or None.
    Fallback = 2
    # Functions or None: of an expert, its contract at some types and a goal, for hints; of a question and a goal, for the
    # answers or None; and of nothing, whether one more unit may be spent.
    Hints = 3
    Answer = 4
    Charge = 5

# What a tuple holds by which the values of a search are made and judged.
const enum ProposingMeans of i64:
    # A function of a type, a value, and the places of the example and of the input, that gives a message.
    Message = 0
    # Functions of a goal and an expert's contract, the hint or None and `Agree`, that gives a request; and of the name of a
    # witness, that gives this.
    Request = 1
    Resolve = 2
    # Functions of the experts, a tuple of inputs and a plan, that gives the type of the plan or None; and of a plan and a tuple
    # of inputs, that gives the places of those used.
    Infer = 3
    Uses = 4
    # The errors by which a route or an account fails without ending the search, and None.
    Failures = 5
    Nothing = 6

# The caller's values by the search's numbers, lists that are let go with the search.
struct ProposedValues:
    goals: py::Object
    # For each goal the messages of each example, a tuple of tuples, or None where it was not evaluated yet.
    messages: py::Object
    # By the level of the goal: the hints to come, the hint in hand, the steps of the witness, its request, and its question or
    # the answers to this.
    hints: py::Object
    hint: py::Object
    witnesses: py::Object
    requests: py::Object
    questions: py::Object
    # The plan being evaluated.
    plan: py::Object

struct PythonSearch:
    caller: py::Object
    means: py::Object
    kinds: py::Object
    routes: PythonRoutes
    held: ProposedValues

module PythonProposing:
    private:
        def new_list() -> py::Object error[NumberingError]:
            get PyList_New(0) else raise NumberingError.Raised

        def callback(search: PythonSearch&, place: ProposingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(search.caller, place.i64().isize())

        def means(search: PythonSearch&, place: ProposingMeans) -> py::Object error[NumberingError]:
            try PythonValues::item(search.means, place.i64().isize())

        def add(values: py::Object, value: py::Object) -> void error[NumberingError]:
            raise NumberingError.Raised if PyList_Append(values, value) != 0

        # Puts a value at a level of a list, of which nothing deeper is needed any more.
        def place_at(values: py::Object, level: i64, value: py::Object) -> void error[NumberingError]:
            try PythonCalls::shorten(values, level)
            try add(values, value)

        # Whether Python raised one of the errors that do not end the search, which is then dropped.
        def failed(search: PythonSearch&) -> bool error[NumberingError]:
            return false if PyErr_ExceptionMatches(try means(search, ProposingMeans.Failures)) == 0
            PyErr_Clear()
            true

        def spent(search: PythonSearch&) -> bool error[NumberingError]:
            told: py::Object = get PyObject_CallNoArgs(try callback(search, ProposingHeld.Charge)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # The contract of a goal, or one of its parts, which is the caller's to let go.
        def scope_of(goal: py::Object, name: cstr) -> py::Object error[NumberingError]:
            contract: py::Object = try PythonCalls::part(goal, "contract")
            defer block:
                Py_DecRef(contract)
            try PythonCalls::part(contract, name)

        def message(search: PythonSearch&, kind: py::Object, value: py::Object, example: isize, place: isize) -> py::Object error[NumberingError] can[Abort.Panic]:
            row: py::Object = try PythonCalls::integer(example.i64())
            defer block:
                Py_DecRef(row)
            column: py::Object = try PythonCalls::integer(place.i64())
            defer block:
                Py_DecRef(column)
            arguments: py::Object[4] = [kind, value, row, column]
            try PythonCalls::applied((try means(search, ProposingMeans.Message)), arguments[:])

        # Adds the messages of one example to a list, as a tuple.
        def add_messages(search: PythonSearch&, inputs: py::Object, given: py::Object, example: isize, all_messages: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            row: py::Object = try new_list()
            defer block:
                Py_DecRef(row)
            for place in 0..<PyTuple_Size(inputs):
                try PythonCalls::append_new(row, (try message(search, (try PythonValues::item(inputs, place)), (try PythonValues::item(given, place)), example, place)))
            try PythonCalls::append_new(all_messages, (get PyList_AsTuple(row) else raise NumberingError.Raised))

        # The messages of each example of a goal, a list that the caller lets go.
        def messages_of(search: PythonSearch&, goal: py::Object) -> py::Object error[NumberingError] can[Abort.Panic]:
            inputs: py::Object = try scope_of(goal, "inputs")
            defer block:
                Py_DecRef(inputs)
            examples: py::Object = try PythonCalls::part(goal, "examples")
            defer block:
                Py_DecRef(examples)
            made: py::Object = try new_list()
            for example in 0..<PyTuple_Size(examples):
                given: py::Object = try PythonCalls::part((try PythonValues::item(examples, example)), "inputs")
                defer block:
                    Py_DecRef(given)
                try add_messages(search, inputs, given, example, made)
            made

        # Reads the route that is to be evaluated for a goal, and makes the goal's messages where it has none yet.
        def prepare(search: PythonSearch&, number: i64, route: view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            goal: py::Object = try PythonCalls::listed(search.held.goals, number)
            _ =
                inputs: py::Object = try scope_of(goal, "inputs")
                defer block:
                    Py_DecRef(inputs)
                read: ReadPlan = try PythonPlans::read(&search.routes, route, 0, inputs)
                try PythonCalls::shorten(search.held.plan, 0)
                try PythonCalls::append_new(search.held.plan, read.plan)
            return if Py_IsNone(try PythonCalls::listed(search.held.messages, number)) == 0
            raise NumberingError.Raised if PyList_SetItem(search.held.messages, number.isize(), (try messages_of(search, goal))) != 0

        # Whether the plan in hand gives what an example of a goal wants.
        def answers(search: PythonSearch&, number: i64, example: i64) -> bool error[NumberingError]:
            result: py::Object = try PythonCalls::called((try callback(search, ProposingHeld.Run)), (try PythonCalls::listed(search.held.plan, 0)), (try PythonCalls::listed((try PythonCalls::listed(search.held.messages, number)), example)))
            defer block:
                Py_DecRef(result)
            examples: py::Object = try PythonCalls::part((try PythonCalls::listed(search.held.goals, number)), "examples")
            defer block:
                Py_DecRef(examples)
            output: py::Object = try PythonCalls::part((try PythonValues::item(examples, example.isize())), "output")
            defer block:
                Py_DecRef(output)
            told: py::Object = try PythonCalls::called((try callback(search, ProposingHeld.Agree)), result, output)
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # The contract of an expert at chosen types, which is the caller's to let go.
        def contract_of(search: PythonSearch&, chosen: ChosenExpert) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = [chosen.expert.i64()]
            words <- words.extend(chosen.types)
            try PythonPlans::instance(&search.routes, words[:])

        # A request for a goal to an expert at some types, which is the caller's to let go.
        def requested(search: PythonSearch&, level: i64, goal: i64, chosen: ChosenExpert, hinted: bool) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            contract: py::Object = try contract_of(search, chosen)
            defer block:
                Py_DecRef(contract)
            hint: py::Object = (try PythonCalls::listed(search.held.hint, level)) if hinted else (try means(search, ProposingMeans.Nothing))
            arguments: py::Object[4] = [(try PythonCalls::listed(search.held.goals, goal)), contract, hint, (try callback(search, ProposingHeld.Agree))]
            try PythonCalls::applied((try means(search, ProposingMeans.Request)), arguments[:])

        # The steps of the witness of an expert for a request, which are the caller's to let go.
        def witness_for(search: PythonSearch&, expert: py::Object, request: py::Object) -> py::Object error[NumberingError]:
            manifest: py::Object = try PythonCalls::part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            name: py::Object = try PythonCalls::part(manifest, "witness")
            defer block:
                Py_DecRef(name)
            try PythonSuggestions::begun((try means(search, ProposingMeans.Resolve)), name, request)

        # A step of the witness of a level. The goals that it suggests are numbered from the place's on.
        def stepped(search: PythonSearch&, place: WitnessPlace, sent: py::Object?, values: mutable ValueTable&, kinds: view[py::Object], goals: mutable darray[SuggestedGoal]&) -> WitnessStep error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try PythonCalls::shorten(search.held.goals, place.first_goal.i64())
            try PythonCalls::shorten(search.held.messages, place.first_goal.i64())
            step: py::Object = get (try PythonSuggestions::advanced(search.kinds, (try PythonCalls::listed(search.held.witnesses, place.level.i64())), sent)) else return WitnessStep.Ended
            defer block:
                Py_DecRef(step)
            kind: WitnessStep = try PythonSuggestions::kind_of(search.kinds, step, (try PythonCalls::listed(search.held.requests, place.level.i64())))
            if kind == WitnessStep.Asked:
                Py_IncRef(step)
                raise NumberingError.Raised if PyList_SetItem(search.held.questions, place.level.isize(), step) != 0
            elif kind == WitnessStep.Suggested:
                try take_up(search, step, "inputs", values, kinds, goals)
                try take_up(search, step, "slots", values, kinds, goals)
            kind

        # Takes up the goals of a suggestion for the inputs or the slots, and describes them.
        def take_up(search: PythonSearch&, suggestion: py::Object, name: cstr, values: mutable ValueTable&, kinds: view[py::Object], goals: mutable darray[SuggestedGoal]&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            suggested: py::Object = try PythonSuggestions::goals_for(suggestion, name)
            defer block:
                Py_DecRef(suggested)
            for at in 0..<PyTuple_Size(suggested) |values, goals|:
                goal: py::Object = try PythonValues::item(suggested, at)
                try add(search.held.goals, goal)
                try add(search.held.messages, (try means(search, ProposingMeans.Nothing)))
                goals.push(try described(goal, values, kinds))

        # The numbers of a set in ascending order.
        def sorted_places(places: py::Object) -> darray[usize] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            listed: py::Object = get PySequence_List(places) else raise NumberingError.Raised
            defer block:
                Py_DecRef(listed)
            raise NumberingError.Raised if PyList_Sort(listed) != 0
            [try place_in(listed, at) for at in 0..<PyList_Size(listed).i64()]

        # The place of an input that a list has. No input stands below 0.
        def place_in(listed: py::Object, at: i64) -> usize error[NumberingError]:
            place: i64 = try PythonValues::whole(try PythonCalls::listed(listed, at))
            raise NumberingError.Malformed if place < 0
            place.usize()

        # Whether a plan of the caller's gives what a goal wants from its inputs.
        def fits(search: PythonSearch&, plan: py::Object, inputs: py::Object, goal: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            arguments: py::Object[3] = [search.routes.experts, inputs, plan]
            given: py::Object = try PythonCalls::applied((try means(search, ProposingMeans.Infer)), arguments[:])
            defer block:
                Py_DecRef(given)
            contract: py::Object = try PythonCalls::part(goal, "contract")
            defer block:
                Py_DecRef(contract)
            try PythonSuggestions::equals(contract, "output", given)

        def places_used(search: PythonSearch&, plan: py::Object, inputs: py::Object) -> darray[usize] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            used: py::Object = try PythonCalls::called((try means(search, ProposingMeans.Uses)), plan, inputs)
            defer block:
                Py_DecRef(used)
            try sorted_places(used)

    public:
        # Whether one more unit may be spent. An error of the caller's account refuses an evaluation and ends an expansion.
        def charged(search: PythonSearch&, evaluation: bool) -> bool error[NumberingError]:
            catch spent(search):
                told: told
                error reason:
                    raise reason if not evaluation or not try failed(search)
                    false

        def evaluated(search: PythonSearch&, goal: i64, example: i64, route: view[i64]) -> bool error[NumberingError] can[Abort.Panic]:
            if example == 0:
                try prepare(search, goal, route)
            catch answers(search, goal, example):
                told: told
                error reason:
                    raise reason if not try failed(search)
                    false

        # Has the caller begin its hints for an expert at some types. It is asked for the first when this is wanted.
        def begin_hints(search: PythonSearch&, goal: i64, level: i64, chosen: ChosenExpert) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            contract: py::Object = try contract_of(search, chosen)
            defer block:
                Py_DecRef(contract)
            arguments: py::Object[3] = [(try PythonValues::item(search.routes.experts, chosen.expert.isize())), contract, (try PythonCalls::listed(search.held.goals, goal))]
            hints: py::Object = try PythonCalls::applied((try callback(search, ProposingHeld.Hints)), arguments[:])
            defer block:
                Py_DecRef(hints)
            try place_at(search.held.hints, level, hints)
            try place_at(search.held.hint, level, (try means(search, ProposingMeans.Nothing)))

        # Takes the next hint of a level, or tells that there is none.
        def hinted(search: PythonSearch&, level: i64) -> bool error[NumberingError]:
            raise NumberingError.Raised if PyList_SetItem(search.held.hints, level.isize(), (get PyObject_GetIter(try PythonCalls::listed(search.held.hints, level)) else raise NumberingError.Raised)) != 0
            _ =
                hint: py::Object? = PyIter_Next(try PythonCalls::listed(search.held.hints, level))
                raise NumberingError.Raised if hint == null and PyErr_Occurred() != null
                raise NumberingError.Raised if PyList_SetItem(search.held.hint, level.isize(), (get hint else return false)) != 0
            true

        # Begins the witness of an expert for a goal, and takes a step.
        def begin_witness(search: PythonSearch&, place: WitnessPlace, goal: i64, chosen: ChosenExpert, hinted: bool, values: mutable ValueTable&, kinds: view[py::Object], goals: mutable darray[SuggestedGoal]&) -> WitnessStep error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            _ =
                request: py::Object = try requested(search, place.level.i64(), goal, chosen, hinted)
                defer block:
                    Py_DecRef(request)
                try leave(search, place.level.i64())
                steps: py::Object = try witness_for(search, (try PythonValues::item(search.routes.experts, chosen.expert.isize())), request)
                defer block:
                    Py_DecRef(steps)
                try add(search.held.witnesses, steps)
                try add(search.held.requests, request)
                try add(search.held.questions, (try means(search, ProposingMeans.Nothing)))
            try stepped(search, place, null, values, kinds, goals)

        # Takes the witness of a level a step further. It is sent what answers its question: the answers, or None where this was
        # refused.
        def go_on(search: PythonSearch&, place: WitnessPlace, reply: WitnessReply, values: mutable ValueTable&, kinds: view[py::Object], goals: mutable darray[SuggestedGoal]&) -> WitnessStep error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return try stepped(search, place, null, values, kinds, goals) if reply == WitnessReply.Unasked
            sent: py::Object = (try PythonCalls::listed(search.held.questions, place.level.i64())) if reply == WitnessReply.Answered else (try means(search, ProposingMeans.Nothing))
            try stepped(search, place, sent, values, kinds, goals)

        # Answers what the witness of a level asked, and tells whether it did.
        def answered(search: PythonSearch&, level: i64, number: i64) -> bool error[NumberingError]:
            _ =
                answers: py::Object = try PythonCalls::called((try callback(search, ProposingHeld.Answer)), (try PythonCalls::listed(search.held.questions, level)), (try PythonCalls::listed(search.held.goals, number)))
                raise NumberingError.Raised if PyList_SetItem(search.held.questions, level.isize(), answers) != 0
            Py_IsNone(try PythonCalls::listed(search.held.questions, level)) == 0

        # Lets the witnesses from a level on go.
        def leave(search: PythonSearch&, level: i64) -> void error[NumberingError]:
            try PythonCalls::shorten(search.held.witnesses, level)
            try PythonCalls::shorten(search.held.requests, level)
            try PythonCalls::shorten(search.held.questions, level)

        # Asks for a plan of the caller's own, and says whether it has the goal's type and what inputs it uses.
        def fallen_back(search: PythonSearch&, number: i64, fuel: i64) -> OwnRoute? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            goal: py::Object = try PythonCalls::listed(search.held.goals, number)
            plan: py::Object =
                left: py::Object = try PythonCalls::integer(fuel)
                defer block:
                    Py_DecRef(left)
                try PythonCalls::called((try callback(search, ProposingHeld.Fallback)), goal, left)
            defer block:
                Py_DecRef(plan)
            return null if Py_IsNone(plan) != 0
            try add(search.routes.plans, plan)
            inputs: py::Object = try scope_of(goal, "inputs")
            defer block:
                Py_DecRef(inputs)
            fitting: bool = try fits(search, plan, inputs, goal)
            used: darray[usize] = (try places_used(search, plan, inputs)) if fitting else []
            OwnRoute{fits: fitting, used: used}

        # The number of a goal's examples, the same for equal ones, or null where they cannot be compared.
        def key_of(examples: py::Object, values: mutable ValueTable&, kinds: view[py::Object]) -> usize? error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            pairs: py::Object = try new_list()
            defer block:
                Py_DecRef(pairs)
            for at in 0..<PyTuple_Size(examples):
                example: py::Object = try PythonValues::item(examples, at)
                inputs: py::Object = try PythonCalls::part(example, "inputs")
                defer block:
                    Py_DecRef(inputs)
                output: py::Object = try PythonCalls::part(example, "output")
                defer block:
                    Py_DecRef(output)
                try PythonCalls::append_new(pairs, (try PythonCalls::pair(inputs, output)))
            number: i64 = ValueKeys::number(values, pairs, kinds)
            return null if number < 0
            number.usize()

        # How many examples a goal has, their key, and the inputs that it requires.
        def described(goal: py::Object, values: mutable ValueTable&, kinds: view[py::Object]) -> SuggestedGoal error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            examples: py::Object = try PythonCalls::part(goal, "examples")
            defer block:
                Py_DecRef(examples)
            required: py::Object = try PythonCalls::part(goal, "required")
            defer block:
                Py_DecRef(required)
            SuggestedGoal{examples: PyTuple_Size(examples).usize(), key: try key_of(examples, values, kinds), required: try sorted_places(required)}

        # Takes up the names of types, each ended by a space.
        def name_types(search: PythonSearch&, text: view[u8]) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerArithmetic]:
            for place, byte in text.enumerate() |start: usize = 0|:
                continue if byte != 32
                try PythonCalls::append_new(search.routes.types, (get PyUnicode_FromStringAndSize(&text[start], (place - start).isize()) else raise NumberingError.Raised))
                start <- place + 1

        def opened(caller: py::Object, means: py::Object, making: py::Object, kinds: py::Object, experts: py::Object, target: py::Object) -> PythonSearch error[NumberingError]:
            routes: PythonRoutes = PythonRoutes{making: making, experts: experts, names: try new_list(), types: try new_list(), plans: try new_list()}
            held: ProposedValues = ProposedValues{goals: try new_list(), messages: try new_list(), hints: try new_list(), hint: try new_list(), witnesses: try new_list(), requests: try new_list(), questions: try new_list(), plan: try new_list()}
            try PythonPlans::name_variables(experts, routes.names)
            try add(held.goals, target)
            try add(held.messages, (try PythonValues::item(means, ProposingMeans.Nothing.i64().isize())))
            PythonSearch{caller: caller, means: means, kinds: kinds, routes: routes, held: held}

        # What the search may do, by what the caller has for it.
        def limits(caller: py::Object, fuel: i64, expansions: i64, nested: i64) -> ProposalLimits error[NumberingError]:
            hinted: bool = Py_IsNone(try PythonValues::item(caller, ProposingHeld.Hints.i64().isize())) == 0
            charged: bool = Py_IsNone(try PythonValues::item(caller, ProposingHeld.Charge.i64().isize())) == 0
            questions: bool = Py_IsNone(try PythonValues::item(caller, ProposingHeld.Answer.i64().isize())) == 0
            raise NumberingError.Malformed if fuel < 1 or expansions < 1 or nested < 1
            ProposalLimits{fuel: fuel.usize(), expansions: expansions.usize(), nested: nested.usize(), hinted: hinted, charged: charged, questions: questions}

        # Gives the caller the plan that a route writes for the target.
        def give(search: PythonSearch&, route: view[i64], found: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            inputs: py::Object = try scope_of((try PythonCalls::listed(search.held.goals, 0)), "inputs")
            defer block:
                Py_DecRef(inputs)
            try PythonCalls::append_new(found, (try PythonPlans::read(&search.routes, route, 0, inputs)).plan)

        def close(search: PythonSearch&) -> void:
            for list in [search.routes.names, search.routes.types, search.routes.plans, search.held.goals, search.held.messages, search.held.hints, search.held.hint, search.held.witnesses, search.held.requests, search.held.questions, search.held.plan]:
                Py_DecRef(list)

# What a function raises ends the search. The search shows its counts to the caller.
handler static AskedProposing(search: PythonSearch&, values: mutable ValueTable&, kinds: view[py::Object], counts: mutable view[i64]) for RouteProposer:
    def charge(evaluation: bool) -> bool error[ProposalError]:
        catch PythonProposing::charged(search, evaluation):
            told: told
            error _: raise ProposalError.Stopped

    def evaluate(goal: usize, example: usize, route: view[i64]) -> bool error[ProposalError]:
        catch PythonProposing::evaluated(search, goal.i64(), example.i64(), route):
            told: told
            error _: raise ProposalError.Stopped

    def begin_hints(goal: usize, level: usize, chosen: ChosenExpert) -> void error[ProposalError]:
        catch PythonProposing::begin_hints(search, goal.i64(), level.i64(), chosen):
            _: return
            error _: raise ProposalError.Stopped

    def hint(level: usize) -> bool error[ProposalError]:
        catch PythonProposing::hinted(search, level.i64()):
            told: told
            error _: raise ProposalError.Stopped

    def suggest(place: WitnessPlace, goal: usize, chosen: ChosenExpert, hinted: bool, goals: mutable darray[SuggestedGoal]&) -> WitnessMove error[ProposalError]:
        catch PythonProposing::begin_witness(search, place, goal.i64(), chosen, hinted, values, kinds, goals):
            step: move_of(step)
            error _: raise ProposalError.Stopped

    def proceed(place: WitnessPlace, reply: WitnessReply, goals: mutable darray[SuggestedGoal]&) -> WitnessMove error[ProposalError]:
        catch PythonProposing::go_on(search, place, reply, values, kinds, goals):
            step: move_of(step)
            error _: raise ProposalError.Stopped

    def answer(level: usize, goal: usize) -> bool error[ProposalError]:
        catch PythonProposing::answered(search, level.i64(), goal.i64()):
            told: told
            error _: raise ProposalError.Stopped

    def leave(level: usize) -> void error[ProposalError]:
        catch PythonProposing::leave(search, level.i64()):
            _: return
            error _: raise ProposalError.Stopped

    def own_route(goal: usize, fuel: usize) -> OwnRoute? error[ProposalError]:
        catch PythonProposing::fallen_back(search, goal.i64(), fuel.i64()):
            own: own
            error _: raise ProposalError.Stopped

    def show(progress: SearchProgress) -> void:
        match progress:
            SearchProgress.Expansions(spent): show_count(counts, 0, spent)
            SearchProgress.Evaluations(spent): show_count(counts, 1, spent)
            SearchProgress.Depth(experts): show_count(counts, 2, experts)
            SearchProgress.Asking(level, expert): show_count(counts, 3 + level, expert)

    def named(first: usize, names: view[u8]) -> void:
        catch PythonProposing::name_types(search, names):
            _: pass
            error _: pass

# Shows a count that the caller has a place for.
def show_count(counts: mutable view[i64], place: usize, count: usize) -> void can[Abort.Panic]:
    counts[place] <- count.i64() if place < counts.len

def move_of(step: WitnessStep) -> WitnessMove:
    match step:
        WitnessStep.Ended: WitnessMove.Ended
        WitnessStep.Suggested: WitnessMove.Suggested
        WitnessStep.Progressed: WitnessMove.Progressed
        WitnessStep.Asked: WitnessMove.Asked

module PythonProposals:
    private:
        # Searches for a route, and gives the caller its plan.
        def searched(library: ProposalLibrary&, search: PythonSearch&, request: view[u8], limits: ProposalLimits, values: mutable ValueTable&, kinds: view[py::Object], counts: mutable view[i64], found: py::Object) -> void error[ProposalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            wanted: SuggestedGoal = |values|
                catch PythonProposing::described((try target_of(search)), values, kinds):
                    described: described
                    error _: raise ProposalError.Stopped
            can RouteProposer with AskedProposing(search, values, kinds, counts):
                route: darray[i64] = try ProposalSearch::proposed(&library.experts, &library.tables, RouteGoal{request: request, examples: wanted.examples, key: wanted.key, required: wanted.required[:]}, limits)
                return if route.count == 0
                try give(search, route[:], found)

        def give(search: PythonSearch&, route: view[i64], found: py::Object) -> void error[ProposalError] can[Abort.Panic]:
            catch PythonProposing::give(search, route, found):
                _: pass
                error _: raise ProposalError.Stopped

        def target_of(search: PythonSearch&) -> py::Object error[ProposalError]:
            get PyList_GetItem(search.held.goals, 0) else raise ProposalError.Stopped

    public:
        # Adds the plan found for a target to a list, or nothing. `request` is the target's contract like `a seq[b] -> c`.
        def propose(library: ProposalLibrary&, request: view[u8], fuel: i64, expansions: i64, nested: i64, counts: mutable view[i64], values: mutable ValueTable&, value_kinds: view[py::Object], target: py::Object, experts: py::Object, caller: py::Object, means: py::Object, making: py::Object, kinds: py::Object, found: py::Object) -> void error[ProposalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            search: PythonSearch =
                catch PythonProposing::opened(caller, means, making, kinds, experts, target):
                    search: search
                    error _: raise ProposalError.Stopped
            defer block:
                PythonProposing::close(&search)
            limits: ProposalLimits =
                catch PythonProposing::limits(caller, fuel, expansions, nested):
                    limits: limits
                    error _: raise ProposalError.Stopped
            try searched(library, &search, request, limits, values, value_kinds, counts, found)
