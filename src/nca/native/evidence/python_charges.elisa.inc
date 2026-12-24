"""What the routes of a Python caller are charged, by what the caller's functions say of the experts and of what matters."""
include "./python_routes.elisa.inc"

# What the tuple of a caller holds for the charges, behind what `RouteHeld` has.
const enum ChargeHeld of i64:
    # The kind of error and the text for a rate, a length or a level that is none.
    Setting = 8
    # What stands for all of a value and for none of it.
    Everything = 9
    Nothing = 10
    # Gives what matters of an expert's input, from the expert, the place of the input and what matters of the answer.
    Decided = 11
    # Gives what matters of an element, from what matters of its sequence, its place and the length.
    Element = 12

# The parts of values that a caller spoke of: a list of them by their numbers, and a dictionary with the number of each.
struct DemandParts:
    values: py::Object
    numbers: py::Object

# Routes as `RouteRisk` takes them.
struct RouteTables:
    sources: darray[i64]
    splits: darray[i64]
    ends: darray[i64]
    inputs: darray[i64]
    fixed: darray[f64]
    per_element: darray[f64]
    roots: darray[i64]

module PythonCharges:
    private:
        def held(caller: py::Object, place: ChargeHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def new_list() -> py::Object error[NumberingError]:
            get PyList_New(0) else raise NumberingError.Raised

        # A list of one route.
        def alone(route: py::Object) -> py::Object error[NumberingError]:
            routes: py::Object = try new_list()
            raise NumberingError.Raised if PyList_Append(routes, route) != 0
            routes

        # What a function of the caller's answers as a number, or null where that is None.
        def told(answer: py::Object) -> f64? error[NumberingError]:
            defer block:
                Py_DecRef(answer)
            return null if Py_IsNone(answer) != 0
            found: f64 = PyFloat_AsDouble(answer)
            raise NumberingError.Raised if found == -1.0 and PyErr_Occurred() != null
            found

        # The rate of each column, at most 1 where a certificate scales it. A certificate is a number that is not negative.
        def rates_of(caller: py::Object, experts: py::Object, factors: view[f64], length: i64, rate: py::Object, shift: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for column, factor in factors.enumerate() |rates: mutable darray[f64] = []| -> rates:
                _: f64 = try refused(caller) if factor < 0.0 or factor - factor != 0.0 else factor
                found: f64 = try rate_of(caller, (try PythonCalls::listed(experts, column.i64())), length, rate, shift)
                rates.push(found if found < 0.0 or factor == 1.0 else fmin(1.0, factor * found))

        # What the caller says of an expert, or `Unknown`. One with a route of its own fails at most as often as that is charged.
        def rate_of(caller: py::Object, expert: py::Object, length: i64, rate: py::Object, shift: py::Object) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if (try PythonRoutes::route_of(expert, caller)) is route:
                defer block:
                    Py_DecRef(route)
                return fmin(1.0, try charge(caller, route, length, rate, shift, false))
            found: f64 = get (try told(get PyObject_CallOneArg(rate, expert) else raise NumberingError.Raised)) else return StepRisks::Unknown
            return try refused(caller) if found < 0.0 or found - found != 0.0
            found

        # Kept as long as `kept`, a list of the caller's.
        def no_parts(kept: py::Object) -> DemandParts error[NumberingError]:
            values: py::Object = try new_list()
            try PythonCalls::append_new(kept, values)
            numbers: py::Object = get PyDict_New() else raise NumberingError.Raised
            try PythonCalls::append_new(kept, numbers)
            DemandParts{values: values, numbers: numbers}

        # What the caller's function answered about a demand. Equal parts have one number.
        def demand_of(answer: py::Object, caller: py::Object, parts: DemandParts) -> AnswerDemand error[NumberingError]:
            defer block:
                Py_DecRef(answer)
            if Py_IsNone(answer) != 0:
                AnswerDemand.Everything
            elif try is_nothing(answer, caller):
                AnswerDemand.Nothing
            else:
                AnswerDemand.Part(try PythonCalls::numbered(answer, parts.numbers, parts.values))

        def is_nothing(answer: py::Object, caller: py::Object) -> bool error[NumberingError]:
            same: py::Object = try PythonCalls::equality(answer, try held(caller, ChargeHeld.Nothing))
            defer block:
                Py_DecRef(same)
            try PythonCalls::truth(same)

        def input_demand(caller: py::Object, route: py::Object, parts: DemandParts, input: i64, wanted: AnswerDemand) -> AnswerDemand error[NumberingError] can[Abort.Panic]:
            place: py::Object = try PythonCalls::integer(input)
            defer block:
                Py_DecRef(place)
            expert: py::Object = try PythonCalls::part(route, "module")
            defer block:
                Py_DecRef(expert)
            arguments: py::Object[3] = [expert, place, try spoken(caller, parts, wanted)]
            try demand_of(try PythonCalls::applied((try held(caller, ChargeHeld.Decided)), arguments[:]), caller, parts)

        def element_demand(caller: py::Object, parts: DemandParts, part: i64, place: i64, length: i64) -> AnswerDemand error[NumberingError] can[Abort.Panic]:
            at: py::Object = try PythonCalls::integer(place)
            defer block:
                Py_DecRef(at)
            size: py::Object = try PythonCalls::integer(length)
            defer block:
                Py_DecRef(size)
            arguments: py::Object[3] = [try PythonCalls::listed(parts.values, part), at, size]
            try demand_of(try PythonCalls::applied((try held(caller, ChargeHeld.Element)), arguments[:]), caller, parts)

        # A demand as the caller has it.
        def spoken(caller: py::Object, parts: DemandParts, demand: AnswerDemand) -> py::Object error[NumberingError]:
            match demand:
                AnswerDemand.Everything: try held(caller, ChargeHeld.Everything)
                AnswerDemand.Nothing: try held(caller, ChargeHeld.Nothing)
                AnswerDemand.Part(number): try PythonCalls::listed(parts.values, number)

        # Whether a function of the caller's has raised. After that nothing more is asked, and the charge is not used.
        def has_raised() -> bool:
            PyErr_Occurred() != null

        handler static AskedDemands(caller: py::Object, steps: view[py::Object], parts: DemandParts) for StepDemands:
            def of_input(step: i64, input: i64, wanted: AnswerDemand) -> AnswerDemand:
                return AnswerDemand.Nothing if has_raised()
                catch input_demand(caller, steps[step], parts, input, wanted):
                    demand: demand
                    error _: AnswerDemand.Nothing

            def of_element(part: i64, place: i64, length: i64) -> AnswerDemand:
                return AnswerDemand.Nothing if has_raised()
                catch element_demand(caller, parts, part, place, length):
                    demand: demand
                    error _: AnswerDemand.Nothing

        handler static AskedProofs(experts: py::Object, exact: py::Object, bound: py::Object) for ColumnProofs:
            def exact(column: i64) -> bool:
                return false if has_raised()
                catch is_exact(experts, exact, column):
                    told: told
                    error _: false

            def bound(column: i64, chance: f64) -> f64?:
                return null if has_raised()
                catch bound_of(experts, bound, column, chance):
                    found: found
                    error _: null

        def is_exact(experts: py::Object, exact: py::Object, column: i64) -> bool error[NumberingError]:
            answer: py::Object = get PyObject_CallOneArg(exact, try PythonCalls::listed(experts, column)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

        def bound_of(experts: py::Object, bound: py::Object, column: i64, chance: f64) -> f64? error[NumberingError]:
            level: py::Object = get PyFloat_FromDouble(chance) else raise NumberingError.Raised
            defer block:
                Py_DecRef(level)
            try told(try PythonCalls::called(bound, (try PythonCalls::listed(experts, column)), level))

        def relevant_charge(caller: py::Object, reading: RouteReading&, rates: view[f64], length: i64, parts: DemandParts) -> f64? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            can StepDemands with AskedDemands(caller, reading.steps[:], parts):
                return try StepRisks::depended(&reading.table, rates, length)

        def proven_charge(reading: RouteReading&, experts: py::Object, length: i64, level: f64, exact: py::Object, bound: py::Object) -> f64? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            can ColumnProofs with AskedProofs(experts, exact, bound):
                return try StepRisks::bounded(&reading.table, level, length)

        # Raises what the caller raised, or that a number is not in its place.
        def refused(caller: py::Object) -> f64 error[NumberingError]:
            raise NumberingError.Raised if has_raised()
            try PythonRefusals::refuse(try held(caller, ChargeHeld.Setting))
            raise NumberingError.Raised

    public:
        # The routes of a list, the experts of whose columns are added to `experts` and their identities to `identities`.
        def tables(caller: py::Object, routes: py::Object, experts: py::Object, identities: py::Object) -> RouteTables error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kept: py::Object = try new_list()
            defer block:
                Py_DecRef(kept)
            reading: RouteReading = try PythonRoutes::read(caller, routes, RouteColumns{experts: experts, keys: identities, by_expert: false, shift: try held(caller, ChargeHeld.Everything)}, kept)
            RouteTables{sources: reading.table.sources, splits: reading.table.splits, ends: reading.table.ends, inputs: reading.table.inputs, fixed: reading.table.fixed, per_element: reading.table.per_element, roots: reading.roots}

        # What a route is charged where every sequence has `length` elements at most, or `Unknown`. `rate` gives an expert's rate
        # or None. `shift` is None or gives the certificates of `RouteColumns`. With `relevant` only what the answer depends on is
        # charged.
        def charge(caller: py::Object, route: py::Object, length: i64, rate: py::Object, shift: py::Object, relevant: bool) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kept: py::Object = try new_list()
            defer block:
                Py_DecRef(kept)
            experts: py::Object = try new_list()
            defer block:
                Py_DecRef(experts)
            found: f64? =
                reading: RouteReading = try read_alone(caller, route, experts, shift, true, kept)
                rates: darray[f64] = try rates_of(caller, experts, reading.factors[:], length, rate, shift)
                catch (relevant_charge(caller, &reading, rates[:], length, try no_parts(kept)) if relevant else StepRisks::total(&reading.table, rates[:], length)):
                    found: found
                    error _: return try refused(caller)
            raise NumberingError.Raised if has_raised()
            get found else StepRisks::Unknown

        # A bound on a route's charge that is wrong with a chance of `level` at most, or `Unknown`. `exact` says whether an expert
        # never fails, and `bound` gives a bound on its rate that is wrong with at most a chance, or None.
        def bound(caller: py::Object, route: py::Object, length: i64, level: f64, exact: py::Object, bound: py::Object) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kept: py::Object = try new_list()
            defer block:
                Py_DecRef(kept)
            experts: py::Object = try new_list()
            defer block:
                Py_DecRef(experts)
            found: f64? =
                reading: RouteReading = try read_alone(caller, route, experts, try held(caller, ChargeHeld.Everything), false, kept)
                catch proven_charge(&reading, experts, length, level, exact, bound):
                    found: found
                    error _: return try refused(caller)
            raise NumberingError.Raised if has_raised()
            get found else StepRisks::Unknown

    private:
        def read_alone(caller: py::Object, route: py::Object, experts: py::Object, shift: py::Object, by_expert: bool, kept: py::Object) -> RouteReading error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            routes: py::Object = try alone(route)
            try PythonCalls::append_new(kept, routes)
            keys: py::Object = get PyDict_New() else raise NumberingError.Raised
            try PythonCalls::append_new(kept, keys)
            try PythonRoutes::read(caller, routes, RouteColumns{experts: experts, keys: keys, by_expert: by_expert, shift: shift}, kept)
