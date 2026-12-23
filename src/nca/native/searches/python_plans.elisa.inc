"""The plans of a Python caller that routes stand for, by the words of proposal_goals.elisa.inc."""
include "../credit/python_refusals.elisa.inc"

extern PyList_AsTuple(value: py::Object) -> py::Object?
extern PyList_Sort(value: py::Object) -> i32
extern PySequence_List(value: py::Object) -> py::Object?

# What a tuple holds that makes plans: the kinds of a plan that is an input, and of one that applies an expert.
const enum MakingHeld of i64:
    Given = 0
    Apply = 1

# What the words of a route speak of.
struct PythonRoutes:
    making: py::Object
    # A tuple of the experts, and lists of the names of each one's variables, of the types and of the caller's own plans.
    experts: py::Object
    names: py::Object
    types: py::Object
    plans: py::Object

# A plan, which is the caller's to let go, and where the words after it start.
struct ReadPlan:
    plan: py::Object
    next: usize

module PythonPlans:
    private:
        def new_list() -> py::Object error[NumberingError]:
            get PyList_New(0) else raise NumberingError.Raised

        # A pair for each variable of an expert and the type that a word names for it, as a tuple.
        def binding(routes: PythonRoutes&, expert: i64, words: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            pairs: py::Object = try new_list()
            defer block:
                Py_DecRef(pairs)
            _ =
                names: py::Object = try PythonCalls::listed(routes.names, expert)
                raise NumberingError.Malformed if words.len < PyTuple_Size(names).usize()
                for at in 0..<PyTuple_Size(names):
                    try PythonCalls::append_new(pairs, (try PythonCalls::pair((try PythonValues::item(names, at)), (try PythonCalls::listed(routes.types, words[at.usize()])))))
            get PyList_AsTuple(pairs) else raise NumberingError.Raised

        # Reads as many plans as a tuple has places, one after another, within the scope or, with `slots`, each within what this
        # slot takes, and says where the words after them start.
        def fill(routes: PythonRoutes&, words: view[i64], start: usize, scope: py::Object, slots: bool, made: py::Object) -> usize error[NumberingError] can[Abort.Panic]:
            for at in 0..<PyTuple_Size(made) |next: usize = start| -> next:
                part: ReadPlan = try read(routes, words, next, ((try PythonValues::item((try PythonValues::item(scope, at)), 0)) if slots else scope))
                raise NumberingError.Raised if PyTuple_SetItem(made, at, part.plan) != 0
                next <- part.next

        # A tuple of `count` plans, as `fill` reads them.
        def plans(routes: PythonRoutes&, words: view[i64], start: usize, scope: py::Object, slots: bool, count: isize) -> ReadPlan error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(count) else raise NumberingError.Raised
            catch fill(routes, words, start, scope, slots, made):
                next: ReadPlan{plan: made, next: next}
                error reason:
                    Py_DecRef(made)
                    raise reason

        # A plan for each slot of a contract, within what the slot takes with the variables bound.
        def fillings(routes: PythonRoutes&, words: view[i64], start: usize, contract: py::Object, bound: py::Object) -> ReadPlan error[NumberingError] can[Abort.Panic]:
            _ =
                declared: py::Object = try PythonCalls::part(contract, "slots")
                return ReadPlan{plan: declared, next: start} if PyTuple_Size(declared) == 0
                Py_DecRef(declared)
            instance: py::Object = try bind(contract, bound)
            defer block:
                Py_DecRef(instance)
            slots: py::Object = try PythonCalls::part(instance, "slots")
            defer block:
                Py_DecRef(slots)
            try plans(routes, words, start, slots, true, PyTuple_Size(slots))

        # A contract with its variables bound, which is the caller's to let go.
        def bind(contract: py::Object, bound: py::Object) -> py::Object error[NumberingError]:
            if PyTuple_Size(bound) == 0:
                Py_IncRef(contract)
                return contract
            instance: py::Object = try PythonCalls::part(contract, "instance")
            defer block:
                Py_DecRef(instance)
            get PyObject_CallOneArg(instance, bound) else raise NumberingError.Raised

        def input(routes: PythonRoutes&, place: i64, scope: py::Object) -> py::Object error[NumberingError] can[Abort.Panic]:
            number: py::Object = try PythonCalls::integer(place)
            defer block:
                Py_DecRef(number)
            try PythonCalls::called((try PythonValues::item(routes.making, MakingHeld.Given.i64().isize())), (try PythonValues::item(scope, place.isize())), number)

        # An expert applied to the plans that follow its types.
        def applied(routes: PythonRoutes&, words: view[i64], start: usize, scope: py::Object) -> ReadPlan error[NumberingError] can[Abort.Panic]:
            expert: py::Object = try PythonValues::item(routes.experts, words[start].isize())
            bound: py::Object = try binding(routes, words[start], words[start + 1:])
            defer block:
                Py_DecRef(bound)
            contract: py::Object = try contract_of(expert)
            defer block:
                Py_DecRef(contract)
            inputs: ReadPlan =
                wanted: py::Object = try PythonCalls::part(contract, "inputs")
                defer block:
                    Py_DecRef(wanted)
                try plans(routes, words, start + 1 + PyTuple_Size(bound).usize(), scope, false, PyTuple_Size(wanted))
            defer block:
                Py_DecRef(inputs.plan)
            slots: ReadPlan = try fillings(routes, words, inputs.next, contract, bound)
            defer block:
                Py_DecRef(slots.plan)
            arguments: py::Object[4] = [expert, inputs.plan, slots.plan, bound]
            ReadPlan{plan: try PythonCalls::applied((try PythonValues::item(routes.making, MakingHeld.Apply.i64().isize())), arguments[:]), next: slots.next}

    public:
        # The contract of an expert with its variables bound, which is the caller's to let go.
        def instance_of(expert: py::Object, bound: py::Object) -> py::Object error[NumberingError]:
            contract: py::Object = try contract_of(expert)
            defer block:
                Py_DecRef(contract)
            try bind(contract, bound)

        def contract_of(expert: py::Object) -> py::Object error[NumberingError]:
            manifest: py::Object = try PythonCalls::part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            try PythonCalls::part(manifest, "contract")

        # The contract of an expert at the types that follow its number.
        def instance(routes: PythonRoutes&, words: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            bound: py::Object = try binding(routes, words[0], words[1:])
            defer block:
                Py_DecRef(bound)
            try instance_of((try PythonValues::item(routes.experts, words[0].isize())), bound)

        # Adds to a list the names of each expert's variables in their order, as a tuple.
        def name_variables(experts: py::Object, names: py::Object) -> void error[NumberingError]:
            for at in 0..<PyTuple_Size(experts):
                contract: py::Object = try contract_of(try PythonValues::item(experts, at))
                defer block:
                    Py_DecRef(contract)
                variables: py::Object = try PythonCalls::part(contract, "variables")
                defer block:
                    Py_DecRef(variables)
                sorted: py::Object = get PySequence_List(variables) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(sorted)
                raise NumberingError.Raised if PyList_Sort(sorted) != 0
                try PythonCalls::append_new(names, (get PyList_AsTuple(sorted) else raise NumberingError.Raised))

        # The plan that the words from `start` on write for a scope, a tuple of types.
        def read(routes: PythonRoutes&, words: view[i64], start: usize, scope: py::Object) -> ReadPlan error[NumberingError] can[Abort.Panic]:
            raise NumberingError.Malformed if start >= words.len
            return ReadPlan{plan: try input(routes, -1 - words[start], scope), next: start + 1} if words[start] < 0
            return try applied(routes, words, start, scope) if words[start] < PyTuple_Size(routes.experts).i64()
            plan: py::Object = try PythonCalls::listed(routes.plans, words[start] - PyTuple_Size(routes.experts).i64())
            Py_IncRef(plan)
            ReadPlan{plan: plan, next: start + 1}
