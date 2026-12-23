"""
Witnesses of a Python caller: iterators, of which some are sent the answers to what they asked. A step of one is a suggestion, a
question or neither. A suggestion is checked here to have a goal for each input and slot of the expert that it is for.
"""
include "./python_questions.elisa.inc"
include "./contracts.elisa.inc"

extern PyObject_RichCompareBool(first: py::Object, second: py::Object, operation: i32) -> i32
extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PyObject_GetIter(value: py::Object) -> py::Object?
extern PyIter_Next(iterator: py::Object) -> py::Object?
extern PyIter_Send(iterator: py::Object, argument: py::Object, result: mutable uintptr&) -> i32
extern PyErr_ExceptionMatches(kind: py::Object) -> i32

# What a tuple holds by which the steps of witnesses are told apart.
const enum SuggestingHeld of i64:
    # The kinds of what a witness gives, and the error by which one that is sent to ends.
    Need = 0
    Progress = 1
    Suggestion = 2
    Ending = 3
    # The error of a value without an attribute.
    Missing = 4
    # What is raised: for a step that is none of these, for goals that are not those of the expert, for a slot's goal that
    # requires inputs, for a question about nothing, for a witness that asks and cannot be sent to, for an expert that is no
    # instance of what it declares.
    Unknown = 5
    Unlike = 6
    Requiring = 7
    Empty = 8
    Deaf = 9
    Foreign = 10

# What a tuple holds that walks through what a witness suggests: the declared contract of its expert, the request, the name of the
# witness, a function that gives a witness by its name, the account of questions or None, and None.
const enum WalkingHeld of i64:
    Declared = 0
    Request = 1
    Name = 2
    Resolve = 3
    Queries = 4
    Nothing = 5

# How far a walk is. The list that goes with it holds the witness, what it is sent next, what answers its question, and the last
# suggestion.
struct WitnessPassage:
    begun: mutable bool
    ended: mutable bool
    # Whether the witness is sent something, and whether a question of it was refused.
    sending: mutable bool
    refused: mutable bool

const enum PassageHeld of i64:
    Steps = 0
    Sent = 1
    Answering = 2
    Given = 3

# What a step of a witness is.
const enum WitnessStep of i64:
    Ended = 0
    Suggested = 1
    Progressed = 2
    Asked = 3

module PythonSuggestions:
    public:
        const Returned: i32 = 0

        # Raises one of the refusals of `kinds`.
        def refused(kinds: py::Object, refusal: SuggestingHeld) -> void error[NumberingError]:
            try PythonRefusals::refuse(try PythonValues::item(kinds, refusal.i64().isize()))

        # Whether the attribute of a value equals another.
        def equals(value: py::Object, name: cstr, wanted: py::Object) -> bool error[NumberingError]:
            held: py::Object = try PythonCalls::part(value, name)
            defer block:
                Py_DecRef(held)
            told: i32 = PyObject_RichCompareBool(held, wanted, Equal)
            raise NumberingError.Raised if told < 0
            told != 0

        # The goals of a suggestion for inputs or slots as a tuple, which is the caller's to let go.
        def goals_for(suggestion: py::Object, name: cstr) -> py::Object error[NumberingError]:
            held: py::Object = try PythonCalls::part(suggestion, name)
            defer block:
                Py_DecRef(held)
            get PySequence_Tuple(held) else raise NumberingError.Raised

    private:
        const Equal: i32 = 2

        def is_a(value: py::Object, kinds: py::Object, kind: SuggestingHeld) -> bool error[NumberingError]:
            told: i32 = PyObject_IsInstance(value, (try PythonValues::item(kinds, kind.i64().isize())))
            raise NumberingError.Raised if told < 0
            told != 0

        def is_empty(value: py::Object, name: cstr) -> bool error[NumberingError]:
            held: py::Object = try PythonCalls::part(value, name)
            defer block:
                Py_DecRef(held)
            (try PythonCalls::size(held)) == 0

        # Whether a goal has a contract without slots from these inputs to this output.
        def states(goal: py::Object, inputs: py::Object, output: py::Object) -> bool error[NumberingError]:
            contract: py::Object = try PythonCalls::part(goal, "contract")
            defer block:
                Py_DecRef(contract)
            (try equals(contract, "inputs", inputs)) and (try equals(contract, "output", output)) and (try is_empty(contract, "slots")) and (try is_empty(contract, "relevant"))

        # Whether there is a goal for each input of an expert, from the inputs of the target.
        def states_inputs(goals: py::Object, taken: py::Object, inputs: py::Object) -> bool error[NumberingError]:
            return false if PyTuple_Size(goals) != PyTuple_Size(taken)
            for at in 0..<PyTuple_Size(taken):
                return false if not (try states((try PythonValues::item(goals, at)), inputs, (try PythonValues::item(taken, at))))
            true

        # Whether there is a goal for each slot of an expert, from what the slot takes.
        def states_slots(goals: py::Object, slots: py::Object) -> bool error[NumberingError]:
            return false if PyTuple_Size(goals) != PyTuple_Size(slots)
            for at in 0..<PyTuple_Size(slots):
                slot: py::Object = try PythonValues::item(slots, at)
                return false if not (try states((try PythonValues::item(goals, at)), (try PythonValues::item(slot, 0)), (try PythonValues::item(slot, 1))))
            true

        def inputs_fit(suggestion: py::Object, request: py::Object, expert: py::Object) -> bool error[NumberingError]:
            target: py::Object = try PythonCalls::part(request, "target")
            defer block:
                Py_DecRef(target)
            contract: py::Object = try PythonCalls::part(target, "contract")
            defer block:
                Py_DecRef(contract)
            inputs: py::Object = try PythonCalls::part(contract, "inputs")
            defer block:
                Py_DecRef(inputs)
            goals: py::Object = try goals_for(suggestion, "inputs")
            defer block:
                Py_DecRef(goals)
            taken: py::Object = try PythonCalls::part(expert, "inputs")
            defer block:
                Py_DecRef(taken)
            try states_inputs(goals, taken, inputs)

        def slots_fit(kinds: py::Object, suggestion: py::Object, expert: py::Object) -> void error[NumberingError]:
            goals: py::Object = try goals_for(suggestion, "slots")
            defer block:
                Py_DecRef(goals)
            slots: py::Object = try PythonCalls::part(expert, "slots")
            defer block:
                Py_DecRef(slots)
            if not try states_slots(goals, slots):
                try refused(kinds, SuggestingHeld.Unlike)
            for at in 0..<PyTuple_Size(goals):
                required: py::Object = try PythonCalls::part((try PythonValues::item(goals, at)), "required")
                defer block:
                    Py_DecRef(required)
                if try PythonCalls::truth(required):
                    try refused(kinds, SuggestingHeld.Requiring)

        # Refuses a step that is no suggestion of goals for the inputs and slots of the expert of a request.
        def check(kinds: py::Object, step: py::Object, request: py::Object) -> void error[NumberingError]:
            if not try is_a(step, kinds, SuggestingHeld.Suggestion):
                try refused(kinds, SuggestingHeld.Unknown)
            expert: py::Object = try PythonCalls::part(request, "expert")
            defer block:
                Py_DecRef(expert)
            if not try inputs_fit(step, request, expert):
                try refused(kinds, SuggestingHeld.Unlike)
            try slots_fit(kinds, step, expert)

        # What sends to a witness, which is the caller's to let go.
        def sender(kinds: py::Object, steps: py::Object) -> py::Object error[NumberingError]:
            if PyObject_GetAttrString(steps, "send") is send:
                return send
            if PyErr_ExceptionMatches(try PythonValues::item(kinds, SuggestingHeld.Missing.i64().isize())) != 0:
                PyErr_Clear()
                try refused(kinds, SuggestingHeld.Deaf)
            raise NumberingError.Raised

        # What a witness gives for what it is sent, or null where it ends.
        def sent_to(kinds: py::Object, steps: py::Object, sent: py::Object) -> py::Object? error[NumberingError]:
            send: py::Object = try sender(kinds, steps)
            defer block:
                Py_DecRef(send)
            step: py::Object? = PyObject_CallOneArg(send, sent)
            if step == null:
                raise NumberingError.Raised if PyErr_ExceptionMatches(try PythonValues::item(kinds, SuggestingHeld.Ending.i64().isize())) == 0
                PyErr_Clear()
            step

        # Puts what a generator gave at a place of a list, and tells whether the generator has returned it.
        def given_by(result: uintptr, told: i32, values: py::Object, place: i64) -> bool error[NumberingError] can[Unsafe.PointerCast]:
            raise NumberingError.Raised if told < 0 or result == 0
            raise NumberingError.Raised if PyList_SetItem(values, place.isize(), (result.cast[py::Object] can Unsafe.PointerCast)) != 0
            told == Returned

        def next_of(steps: py::Object) -> py::Object? error[NumberingError]:
            step: py::Object? = PyIter_Next(steps)
            raise NumberingError.Raised if step == null and PyErr_Occurred() != null
            step

    public:
        # What a witness gives next, or null where it ends. With `sent` it is sent that.
        def advanced(kinds: py::Object, steps: py::Object, sent: py::Object?) -> py::Object? error[NumberingError]:
            return try sent_to(kinds, steps, sent) if sent is sent
            try next_of(steps)

        # Lets a generator go on, puts what it gives at a place of a list, and tells whether it has returned that.
        def returned(generator: py::Object, nothing: py::Object, values: py::Object, place: i64) -> bool error[NumberingError] can[Unsafe.PointerCast]:
            result: mutable uintptr = 0
            told: i32 = PyIter_Send(generator, nothing, &result)
            try given_by(result, told, values, place)

        # What a step of a witness is, which must fit the request.
        def kind_of(kinds: py::Object, step: py::Object, request: py::Object) -> WitnessStep error[NumberingError]:
            if try is_a(step, kinds, SuggestingHeld.Need):
                inputs: py::Object = try PythonCalls::part(step, "inputs")
                defer block:
                    Py_DecRef(inputs)
                if not try PythonCalls::truth(inputs):
                    try refused(kinds, SuggestingHeld.Empty)
                return WitnessStep.Asked
            return WitnessStep.Progressed if try is_a(step, kinds, SuggestingHeld.Progress)
            try check(kinds, step, request)
            WitnessStep.Suggested

        # The steps of a witness, by its name, for a request, which are the caller's to let go.
        def begun(resolve: py::Object, name: py::Object, request: py::Object) -> py::Object error[NumberingError]:
            witness: py::Object = get PyObject_CallOneArg(resolve, name) else raise NumberingError.Raised
            defer block:
                Py_DecRef(witness)
            found: py::Object = get PyObject_CallOneArg(witness, request) else raise NumberingError.Raised
            defer block:
                Py_DecRef(found)
            get PyObject_GetIter(found) else raise NumberingError.Raised
