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

        # Whether one more unit may be spent. An error of the caller's account refuses an evaluation and ends an expansion.
        def charged(search: PythonSearch&, evaluation: bool) -> i64 error[NumberingError]:
            catch spent(search):
                told: 1 if told else 0
                error reason:
                    raise reason if not evaluation or not try failed(search)
                    0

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

        def evaluated(search: PythonSearch&, words: view[i64]) -> i64 error[NumberingError] can[Abort.Panic]:
            if words[1] == 0:
                try prepare(search, words[0], words[2:])
            catch answers(search, words[0], words[1]):
                told: 1 if told else 0
                error reason:
                    raise reason if not try failed(search)
                    0

        # Has the caller begin its hints for an expert at some types. It is asked for the first when this is wanted.
        def begin_hints(search: PythonSearch&, words: view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            contract: py::Object = try PythonPlans::instance(&search.routes, words[2:])
            defer block:
                Py_DecRef(contract)
            arguments: py::Object[3] = [(try PythonValues::item(search.routes.experts, words[2].isize())), contract, (try PythonCalls::listed(search.held.goals, words[0]))]
            hints: py::Object = try PythonCalls::applied((try callback(search, ProposingHeld.Hints)), arguments[:])
            defer block:
                Py_DecRef(hints)
            try place_at(search.held.hints, words[1], hints)
            try place_at(search.held.hint, words[1], (try means(search, ProposingMeans.Nothing)))

        # Takes the next hint of a level, or tells that there is none.
        def hinted(search: PythonSearch&, level: i64) -> i64 error[NumberingError]:
            raise NumberingError.Raised if PyList_SetItem(search.held.hints, level.isize(), (get PyObject_GetIter(try PythonCalls::listed(search.held.hints, level)) else raise NumberingError.Raised)) != 0
            _ =
                hint: py::Object? = PyIter_Next(try PythonCalls::listed(search.held.hints, level))
                raise NumberingError.Raised if hint == null and PyErr_Occurred() != null
                raise NumberingError.Raised if PyList_SetItem(search.held.hint, level.isize(), (get hint else return 0)) != 0
            1

        # A request for a goal to an expert at some types, which is the caller's to let go.
        def requested(search: PythonSearch&, words: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            contract: py::Object = try PythonPlans::instance(&search.routes, words[4:])
            defer block:
                Py_DecRef(contract)
            hint: py::Object = (try PythonCalls::listed(search.held.hint, words[0])) if words[3] != 0 else (try means(search, ProposingMeans.Nothing))
            arguments: py::Object[4] = [(try PythonCalls::listed(search.held.goals, words[2])), contract, hint, (try callback(search, ProposingHeld.Agree))]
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

        # Begins the witness of an expert for a goal, and takes a step.
        def begin_witness(search: PythonSearch&, words: view[i64], values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            level: i64 = words[0]
            _ =
                request: py::Object = try requested(search, words)
                defer block:
                    Py_DecRef(request)
                try leave(search, level)
                steps: py::Object = try witness_for(search, (try PythonValues::item(search.routes.experts, words[4].isize())), request)
                defer block:
                    Py_DecRef(steps)
                try add(search.held.witnesses, steps)
                try add(search.held.requests, request)
                try add(search.held.questions, (try means(search, ProposingMeans.Nothing)))
            try stepped(search, level, words[1], null, values, kinds, reply)

        # Takes the witness of a level a step further. With `answered` it is sent what answers its question: the answers, or None
        # where this was refused.
        def go_on(search: PythonSearch&, words: view[i64], values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return try stepped(search, words[0], words[1], null, values, kinds, reply) if words[2] == 0
            sent: py::Object = (try PythonCalls::listed(search.held.questions, words[0])) if words[2] == 1 else (try means(search, ProposingMeans.Nothing))
            try stepped(search, words[0], words[1], sent, values, kinds, reply)

        # A step of the witness of a level. The goals that it suggests are numbered from `first` on.
        def stepped(search: PythonSearch&, level: i64, first: i64, sent: py::Object?, values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try PythonCalls::shorten(search.held.goals, first)
            try PythonCalls::shorten(search.held.messages, first)
            step: py::Object = get (try PythonSuggestions::advanced(search.kinds, (try PythonCalls::listed(search.held.witnesses, level)), sent)) else return WitnessStep.Ended.i64()
            defer block:
                Py_DecRef(step)
            kind: WitnessStep = try PythonSuggestions::kind_of(search.kinds, step, (try PythonCalls::listed(search.held.requests, level)))
            if kind == WitnessStep.Asked:
                Py_IncRef(step)
                raise NumberingError.Raised if PyList_SetItem(search.held.questions, level.isize(), step) != 0
            elif kind == WitnessStep.Suggested:
                try suggested(search, step, values, kinds, reply)
            kind.i64()

        # Takes up the goals of a suggestion, for the inputs and then for the slots, and describes them in the reply.
        def suggested(search: PythonSearch&, suggestion: py::Object, values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64]) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            after: usize = |values, reply|
                inputs: py::Object = try PythonSuggestions::goals_for(suggestion, "inputs")
                defer block:
                    Py_DecRef(inputs)
                try take_up(search, inputs, values, kinds, reply, 0)
            slots: py::Object = try PythonSuggestions::goals_for(suggestion, "slots")
            defer block:
                Py_DecRef(slots)
            _ = try take_up(search, slots, values, kinds, reply, after)

        # Takes up some goals, describes them in the reply from `start` on, and says where the next begins.
        def take_up(search: PythonSearch&, goals: py::Object, values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64], start: usize) -> usize error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(goals) |values, reply, next: usize = start| -> next:
                goal: py::Object = try PythonValues::item(goals, at)
                try add(search.held.goals, goal)
                try add(search.held.messages, (try means(search, ProposingMeans.Nothing)))
                next <- try described(goal, values, kinds, reply, next)

        # Writes how many examples a goal has, its key, and how many inputs it requires and which, and where the next begins.
        def described(goal: py::Object, values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64], at: usize) -> usize error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            examples: py::Object = try PythonCalls::part(goal, "examples")
            defer block:
                Py_DecRef(examples)
            try write(reply, at, PyTuple_Size(examples).i64())
            try write(reply, at + 1, (try key_of(examples, values, kinds)))
            required: darray[i64] =
                held: py::Object = try PythonCalls::part(goal, "required")
                defer block:
                    Py_DecRef(held)
                try sorted_places(held)
            try write_places(reply, at + 2, required[:])

        def write(reply: mutable view[i64], at: usize, number: i64) -> void error[NumberingError] can[Abort.Panic]:
            raise NumberingError.Malformed if at >= reply.len
            reply[at] <- number

        # Writes how many places there are and which, and says what comes after.
        def write_places(reply: mutable view[i64], at: usize, places: view[i64]) -> usize error[NumberingError] can[Abort.Panic]:
            try write(reply, at, places.len.i64())
            for index, place in places.enumerate() |reply| -> at + 1 + places.len:
                try write(reply, at + 1 + index, place)

        # The numbers of a set in ascending order.
        def sorted_places(places: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            listed: py::Object = get PySequence_List(places) else raise NumberingError.Raised
            defer block:
                Py_DecRef(listed)
            raise NumberingError.Raised if PyList_Sort(listed) != 0
            for at in 0..<PyList_Size(listed).i64() |found: darray[i64] = []| -> found:
                found.push(try PythonValues::whole(try PythonCalls::listed(listed, at)))

        # Answers what the witness of a level asked, and tells whether it did.
        def answered(search: PythonSearch&, level: i64, number: i64) -> i64 error[NumberingError]:
            _ =
                answers: py::Object = try PythonCalls::called((try callback(search, ProposingHeld.Answer)), (try PythonCalls::listed(search.held.questions, level)), (try PythonCalls::listed(search.held.goals, number)))
                raise NumberingError.Raised if PyList_SetItem(search.held.questions, level.isize(), answers) != 0
            0 if Py_IsNone(try PythonCalls::listed(search.held.questions, level)) != 0 else 1

        # Lets the witnesses from a level on go.
        def leave(search: PythonSearch&, level: i64) -> void error[NumberingError]:
            try PythonCalls::shorten(search.held.witnesses, level)
            try PythonCalls::shorten(search.held.requests, level)
            try PythonCalls::shorten(search.held.questions, level)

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

        def places_used(search: PythonSearch&, plan: py::Object, inputs: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            used: py::Object = try PythonCalls::called((try means(search, ProposingMeans.Uses)), plan, inputs)
            defer block:
                Py_DecRef(used)
            try sorted_places(used)

        # Asks for a plan of the caller's own, and replies whether it has the goal's type and what inputs it uses.
        def fallen_back(search: PythonSearch&, number: i64, fuel: i64, reply: mutable view[i64]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            goal: py::Object = try PythonCalls::listed(search.held.goals, number)
            plan: py::Object =
                left: py::Object = try PythonCalls::integer(fuel)
                defer block:
                    Py_DecRef(left)
                try PythonCalls::called((try callback(search, ProposingHeld.Fallback)), goal, left)
            defer block:
                Py_DecRef(plan)
            return 0 if Py_IsNone(plan) != 0
            try add(search.routes.plans, plan)
            inputs: py::Object = try scope_of(goal, "inputs")
            defer block:
                Py_DecRef(inputs)
            _ = |reply|
                used: darray[i64] =
                    fitting: bool = try fits(search, plan, inputs, goal)
                    try write(reply, 0, (1 if fitting else 0))
                    (try places_used(search, plan, inputs)) if fitting else []
                _ = try write_places(reply, 1, used[:])
            1

    public:
        # The number of a goal's examples, the same for equal ones, or -1 where they cannot be compared.
        def key_of(examples: py::Object, values: mutable ValueTable&, kinds: view[py::Object]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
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
            ValueKeys::number(values, pairs, kinds)

        # What the caller answers to a question of the search.
        def told(search: PythonSearch&, question: i64, words: view[i64], values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            asked: Question = get Question.from_value(question) else raise NumberingError.Malformed
            match asked:
                Question.Charge: try charged(search, words[0] != 0)
                Question.Evaluate: try evaluated(search, words)
                Question.Hints:
                    try begin_hints(search, words)
                    0
                Question.Hint: try hinted(search, words[0])
                Question.Suggest: try begin_witness(search, words, values, kinds, reply)
                Question.Next: try go_on(search, words, values, kinds, reply)
                Question.Answer: try answered(search, words[0], words[1])
                Question.Leave:
                    try leave(search, words[0])
                    0
                Question.Fallback: try fallen_back(search, words[0], words[1], reply)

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

        # The goal of the search as it states it: how many examples it has, their key, and the inputs that it requires.
        def described_target(target: py::Object, values: mutable ValueTable&, kinds: view[py::Object]) -> (examples: i64, key: i64, required: darray[i64]) error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            examples: py::Object = try PythonCalls::part(target, "examples")
            defer block:
                Py_DecRef(examples)
            required: py::Object = try PythonCalls::part(target, "required")
            defer block:
                Py_DecRef(required)
            (PyTuple_Size(examples).i64(), try key_of(examples, values, kinds), try sorted_places(required))

        # How many inputs a goal has.
        def width_of(goal: py::Object) -> usize error[NumberingError]:
            inputs: py::Object = try scope_of(goal, "inputs")
            defer block:
                Py_DecRef(inputs)
            PyTuple_Size(inputs).usize()

        # What the search may do, by what the caller has for it.
        def limits(caller: py::Object, fuel: i64, expansions: i64, nested: i64) -> ProposalLimits error[NumberingError]:
            hinted: bool = Py_IsNone(try PythonValues::item(caller, ProposingHeld.Hints.i64().isize())) == 0
            charged: bool = Py_IsNone(try PythonValues::item(caller, ProposingHeld.Charge.i64().isize())) == 0
            questions: bool = Py_IsNone(try PythonValues::item(caller, ProposingHeld.Answer.i64().isize())) == 0
            ProposalLimits{fuel: fuel, expansions: expansions, nested: nested, hinted: hinted, charged: charged, questions: questions}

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
handler static AskedProposing(search: PythonSearch&, values: mutable ValueTable&, kinds: view[py::Object], reply: mutable view[i64], counts: mutable view[i64]) for ProposalCaller:
    def ask(question: i64, words: view[i64]) -> i64:
        catch PythonProposing::told(search, question, words, values, kinds, reply):
            told: told
            error _: -1

    def told(place: usize) -> i64:
        reply[place] if place < reply.len else -2

    def show(place: usize, count: i64) -> void:
        counts[place] <- count if place < counts.len

    def named(first: i64, text: view[u8]) -> void:
        catch PythonProposing::name_types(search, text):
            _: pass
            error _: pass

module PythonProposals:
    private:
        # Searches for a route, and gives the caller its plan.
        def searched(library: ProposalLibrary&, search: PythonSearch&, request: view[u8], limits: ProposalLimits, values: mutable ValueTable&, kinds: view[py::Object], counts: mutable view[i64], found: py::Object) -> void error[ProposalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            examples, key, required = |values|
                catch PythonProposing::described_target((try target_of(search)), values, kinds):
                    described: described
                    error _: raise ProposalError.Stopped
            reply: mutable darray[i64] = [0 for _ in 0..<(try reply_room(library, search))]
            can ProposalCaller with AskedProposing(search, values, kinds, reply[:], counts):
                route: darray[i64] = try Proposals::proposed(&library.experts, &library.tables, request, required[:], examples, key, limits)
                return if route.count == 0
                try give(search, route[:], found)

        def give(search: PythonSearch&, route: view[i64], found: py::Object) -> void error[ProposalError] can[Abort.Panic]:
            catch PythonProposing::give(search, route, found):
                _: pass
                error _: raise ProposalError.Stopped

        def target_of(search: PythonSearch&) -> py::Object error[ProposalError]:
            get PyList_GetItem(search.held.goals, 0) else raise ProposalError.Stopped

        def reply_room(library: ProposalLibrary&, search: PythonSearch&) -> usize error[ProposalError] can[Abort.Panic]:
            catch PythonProposing::width_of(try target_of(search)):
                width: ProposalGoals::reply_room(&library.experts, width)
                error _: raise ProposalError.Stopped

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
