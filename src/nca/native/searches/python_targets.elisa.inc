"""
Targets of a Python caller, searched together over native experts (compositions.elisa.inc). The caller encodes each value as the
bytes that the experts' libraries read, and gets a plan or None for each target.
"""
include "./compositions.elisa.inc"
include "./python_plans.elisa.inc"

extern PyBytes_AsStringAndSize(value: py::Object, bytes: mutable uintptr&, size: mutable isize&) -> i32
extern PyObject_RichCompareBool(first: py::Object, second: py::Object, operation: i32) -> i32

# What the tuple of a caller holds who has targets searched.
const enum TargetsHeld of i64:
    # The targets, and the types of their inputs with that of their output after them: tuples.
    Targets = 0
    Ports = 1
    # A function of a type and a value that gives the bytes of this.
    Encode = 2
    # A tuple of the experts, a list of the universe of types, and what makes plans.
    Experts = 3
    Universe = 4
    Making = 5
    Nothing = 6

struct TargetExamples:
    bytes: mutable darray[u8]
    # Where each value ends, and the number of examples up to the end of each target.
    ends: mutable darray[i64]
    target_ends: mutable darray[i64]

# The limits and aids of a search to one depth.
struct TargetSearch:
    aids: CompositionAids
    depth: i64
    expansions: i64

handler static KeptWords(output: mutable darray[i64]&) for Native::WitnessOutput:
    def write(start: usize, route: view[i64]) -> void:
        output.extend(route)

module PythonTargets:
    private:
        const Equal: i32 = 2

        def held(caller: py::Object, place: TargetsHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # Adds the bytes of a value, which has a type of `ports`.
        def add_value(caller: py::Object, port: isize, value: py::Object, examples: mutable TargetExamples&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            encoded: py::Object = try PythonCalls::called((try held(caller, TargetsHeld.Encode)), (try PythonValues::item((try held(caller, TargetsHeld.Ports)), port)), value)
            defer block:
                Py_DecRef(encoded)
            address: mutable uintptr = 0
            size: mutable isize = 0
            raise NumberingError.Raised if PyBytes_AsStringAndSize(encoded, &address, &size) != 0
            append(address, size, examples)

        def append(address: uintptr, size: isize, examples: mutable TargetExamples&) -> void can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            _ = |examples|
                bytes: view[u8] = DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast
                examples.bytes.extend(bytes)
            examples.ends.push(examples.bytes.count.i64())

        def add_example(caller: py::Object, example: py::Object, examples: mutable TargetExamples&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            inputs: py::Object = try PythonCalls::part(example, "inputs")
            defer block:
                Py_DecRef(inputs)
            for port in 0..<PyTuple_Size(inputs) |examples|:
                try add_value(caller, port, (try PythonValues::item(inputs, port)), examples)
            output: py::Object = try PythonCalls::part(example, "output")
            defer block:
                Py_DecRef(output)
            try add_value(caller, PyTuple_Size(inputs), output, examples)

        def add_target(caller: py::Object, target: py::Object, examples: mutable TargetExamples&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            given: py::Object = try PythonCalls::part(target, "examples")
            defer block:
                Py_DecRef(given)
            for at in 0..<PyTuple_Size(given) |examples|:
                try add_example(caller, (try PythonValues::item(given, at)), examples)
            _ = |examples|
                before: i64 = examples.target_ends[examples.target_ends.count - 1] if examples.target_ends.count > 0 else 0
                examples.target_ends.push(before + PyTuple_Size(given).i64())

        def encoded(caller: py::Object) -> TargetExamples error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            targets: py::Object = try held(caller, TargetsHeld.Targets)
            for at in 0..<PyTuple_Size(targets) |examples: TargetExamples = TargetExamples{bytes: [], ends: [], target_ends: []}| -> examples:
                try add_target(caller, (try PythonValues::item(targets, at)), &examples)

        # Whether an attribute of a target counts as nothing.
        def lacks(target: py::Object, name: cstr) -> bool error[NumberingError]:
            value: py::Object = try PythonCalls::part(target, name)
            defer block:
                Py_DecRef(value)
            not try PythonCalls::truth(value)

        def has_contract(target: py::Object, contract: py::Object) -> bool error[NumberingError]:
            own: py::Object = try PythonCalls::part(target, "contract")
            defer block:
                Py_DecRef(own)
            told: i32 = PyObject_RichCompareBool(own, contract, Equal)
            raise NumberingError.Raised if told < 0
            told != 0

        # The plan that a route writes for some experts, a universe of types and a scope, which is the caller's to let go.
        def written(experts: py::Object, universe: py::Object, making: py::Object, scope: py::Object, route: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            names: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(names)
            try PythonPlans::name_variables(experts, names)
            plans: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(plans)
            routes: PythonRoutes = PythonRoutes{making: making, experts: experts, names: names, types: universe, plans: plans}
            (try PythonPlans::read(&routes, route, 0, scope)).plan

        # The plan that the route of a target writes, which is the caller's to let go.
        def plan_of(caller: py::Object, route: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            experts: py::Object = try held(caller, TargetsHeld.Experts)
            universe: py::Object = try held(caller, TargetsHeld.Universe)
            making: py::Object = try held(caller, TargetsHeld.Making)
            inputs: py::Object = try held(caller, TargetsHeld.Ports)
            try written(experts, universe, making, inputs, route)

        # Adds a plan or None for each target to a list.
        def give(caller: py::Object, words: view[i64], ends: view[i64], found: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for end in ends |start: i64 = 0|:
                if end == start:
                    raise NumberingError.Raised if PyList_Append(found, (try held(caller, TargetsHeld.Nothing))) != 0
                else:
                    try PythonCalls::append_new(found, (try plan_of(caller, words[start:end])))
                start <- end

        def searched(space: CompositionSpace&, examples: TargetExamples&, search: TargetSearch&, ends: mutable view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            words: mutable darray[i64] = []
            _ = |words, ends|
                can Native::WitnessOutput with KeptWords(&words):
                    _ = try Compositions::searched(space, CompositionExamples{values: examples.bytes[:], ends: examples.ends[:], target_ends: examples.target_ends[:]}, search.aids, search.depth, search.expansions, ends) can Global{Read,Write}
            words

        def count_of(caller: py::Object) -> isize error[EpisodeError]:
            catch held(caller, TargetsHeld.Targets):
                targets: PyTuple_Size(targets)
                error _: raise EpisodeError.InvalidObservation

    public:
        # Whether there are targets and all have the contract of the first, examples, and no inputs that they require.
        def alike(targets: py::Object) -> bool error[NumberingError]:
            return false if PyTuple_Size(targets) == 0
            contract: py::Object = try PythonCalls::part((try PythonValues::item(targets, 0)), "contract")
            defer block:
                Py_DecRef(contract)
            for at in 0..<PyTuple_Size(targets):
                target: py::Object = try PythonValues::item(targets, at)
                return false if not (try has_contract(target, contract)) or not (try lacks(target, "required")) or (try lacks(target, "examples"))
            true

        # Adds the plan that a route writes to a list.
        def plan(experts: py::Object, universe: py::Object, making: py::Object, scope: py::Object, route: view[i64], found: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            try PythonCalls::append_new(found, (try written(experts, universe, making, scope, route)))

        # Searches the targets of a caller by what witnesses suggest, and adds a plan or None for each to a list.
        def search(space: CompositionSpace&, fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool, depth: i64, expansions: i64, oracle: view[u8], questions: i64, caller: py::Object, found: py::Object) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            ends: mutable darray[i64] = [0 for _ in 0..<(try count_of(caller))]
            words: darray[i64] = |ends|
                examples: TargetExamples =
                    catch encoded(caller):
                        examples: examples
                        error _: raise EpisodeError.InvalidObservation
                search: TargetSearch =
                    aids: CompositionAids = CompositionAids{value_room: value_room, hinted: hinted, fallback: CompositionFallback{size: fallback_size, work: fallback_work}, oracle: oracle, questions: questions}
                    TargetSearch{aids: aids, depth: depth, expansions: expansions}
                try searched(space, &examples, &search, ends[:]) can Global{Read,Write}
            catch give(caller, words[:], ends[:], found):
                _: pass
                error _: raise EpisodeError.InvalidResponse
