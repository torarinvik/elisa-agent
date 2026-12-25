"""What the routes of a Python caller are charged, by what the caller's functions say of the experts and of what matters."""
include "./python_flow.elisa.inc"

# What the tuple of a caller holds for the charges, behind what `RouteHeld` has.
const enum ChargeHeld of i64:
    # What stands for all of a value and for none of it.
    Everything = 14
    Nothing = 15
    # Gives what matters of an expert's input, from the expert, the place of the input and what matters of the answer.
    Decided = 16
    # Gives what matters of an element, from what matters of its sequence, its place and the length.
    Element = 17

# Routes as `RouteRisk` takes them.
struct RouteTables:
    sources: darray[i64]
    splits: darray[i64]
    ends: darray[i64]
    inputs: darray[i64]
    fixed: darray[f64]
    per_element: darray[f64]
    roots: darray[i64]

# What the route of a package costs, and how often it asks each slot of the package: so many times and so many for each
# element. `counted` is false where a slot is asked otherwise.
struct PackageCharge:
    cost: f64
    counted: bool
    fixed: darray[f64]
    per_element: darray[f64]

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

        # The rate of each expert, or `Unknown`.
        def rates_of(caller: py::Object, experts: py::Object, rate: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            [try rate_of(caller, (try PythonCalls::listed(experts, number)), rate) for number in 0..<PyList_Size(experts).i64()]

        def rate_of(caller: py::Object, expert: py::Object, rate: py::Object) -> f64 error[NumberingError]:
            found: f64 = get (try told(get PyObject_CallOneArg(rate, expert) else raise NumberingError.Raised)) else return StepRisks::Unknown
            return try refused(caller) if found < 0.0 or found - found != 0.0
            found

        # Kept as long as `kept`, a list of the caller's.
        def no_values(kept: py::Object) -> NumberedValues error[NumberingError]:
            values: py::Object = try new_list()
            try PythonCalls::append_new(kept, values)
            numbers: py::Object = get PyDict_New() else raise NumberingError.Raised
            try PythonCalls::append_new(kept, numbers)
            NumberedValues{values: values, numbers: numbers}

        # What the caller's function answered about a demand. Equal parts have one number.
        def demand_of(answer: py::Object, caller: py::Object, parts: NumberedValues) -> AnswerDemand error[NumberingError]:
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

        def input_demand(caller: py::Object, route: py::Object, parts: NumberedValues, input: i64, wanted: AnswerDemand) -> AnswerDemand error[NumberingError] can[Abort.Panic]:
            place: py::Object = try PythonCalls::integer(input)
            defer block:
                Py_DecRef(place)
            expert: py::Object = try PythonCalls::part(route, "module")
            defer block:
                Py_DecRef(expert)
            arguments: py::Object[3] = [expert, place, try spoken(caller, parts, wanted)]
            try demand_of(try PythonCalls::applied((try held(caller, ChargeHeld.Decided)), arguments[:]), caller, parts)

        def element_demand(caller: py::Object, parts: NumberedValues, part: i64, place: i64, length: i64) -> AnswerDemand error[NumberingError] can[Abort.Panic]:
            at: py::Object = try PythonCalls::integer(place)
            defer block:
                Py_DecRef(at)
            size: py::Object = try PythonCalls::integer(length)
            defer block:
                Py_DecRef(size)
            arguments: py::Object[3] = [try PythonCalls::listed(parts.values, part), at, size]
            try demand_of(try PythonCalls::applied((try held(caller, ChargeHeld.Element)), arguments[:]), caller, parts)

        # A demand as the caller has it.
        def spoken(caller: py::Object, parts: NumberedValues, demand: AnswerDemand) -> py::Object error[NumberingError]:
            match demand:
                AnswerDemand.Everything: try held(caller, ChargeHeld.Everything)
                AnswerDemand.Nothing: try held(caller, ChargeHeld.Nothing)
                AnswerDemand.Part(number): try PythonCalls::listed(parts.values, number)

        handler static AskedDemands(caller: py::Object, routes: view[py::Object], nodes: view[i64], parts: NumberedValues) for StepDemands:
            def of_input(step: i64, input: i64, wanted: AnswerDemand) -> AnswerDemand:
                return AnswerDemand.Nothing if PythonFlow::has_raised()
                catch input_demand(caller, routes[nodes[step]], parts, input, wanted):
                    demand: demand
                    error _: AnswerDemand.Nothing

            def of_element(part: i64, place: i64, length: i64) -> AnswerDemand:
                return AnswerDemand.Nothing if PythonFlow::has_raised()
                catch element_demand(caller, parts, part, place, length):
                    demand: demand
                    error _: AnswerDemand.Nothing

        handler static AskedProofs(experts: py::Object, exact: py::Object, bound: py::Object) for ColumnProofs:
            def exact(column: i64) -> bool:
                return false if PythonFlow::has_raised()
                catch is_exact(experts, exact, column):
                    told: told
                    error _: false

            def bound(column: i64, chance: f64) -> f64?:
                return null if PythonFlow::has_raised()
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

        # What the answer depends on alone is charged, or everything. `kept` lives as long as what the caller speaks of.
        def total(caller: py::Object, reading: RouteReading&, charges: FlowCharges&, rates: view[f64], length: i64, relevant: bool, parts: NumberedValues) -> f64? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            return try StepRisks::total(&charges.table, rates, length) if not relevant
            can StepDemands with AskedDemands(caller, reading.routes[:], charges.nodes[:], parts):
                return try StepRisks::depended(&charges.table, rates, length)

        # The charges of a route, where None as `shift` takes every rate to hold for what its expert gets.
        def charges_of(caller: py::Object, reading: RouteReading&, experts: i64, shift: py::Object, types: NumberedValues) -> FlowCharges error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            return try PythonFlow::charges(caller, reading, shift, types) if Py_IsNone(shift) == 0
            FlowCharges{
                table: PlanFlow::plain_charges(reading.nodes[:], experts),
                columns: [RateColumn{subject: ColumnSubject.Expert(number), factor: 1.0} for number in 0..<experts],
                nodes: [node.i64() for node in 0..<reading.nodes.count]}

        def charged(caller: py::Object, reading: RouteReading&, charges: FlowCharges&, rates: view[f64], length: i64, relevant: bool, parts: NumberedValues) -> f64 error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            found: f64? = try total(caller, reading, charges, (try PlanFlow::column_rates(charges, rates, length))[:], length, relevant, parts)
            raise EvidenceError.Setting if PythonFlow::has_raised()
            get found else StepRisks::Unknown

        def proven_charge(table: ChargeTable&, experts: py::Object, length: i64, level: f64, exact: py::Object, bound: py::Object) -> f64? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            can ColumnProofs with AskedProofs(experts, exact, bound):
                return try StepRisks::bounded(table, level, length)

        # Raises what the caller raised, or that a number is not in its place.
        def refused(caller: py::Object) -> f64 error[NumberingError]:
            raise NumberingError.Raised if PythonFlow::has_raised()
            try PythonRefusals::refuse(try PythonValues::item(caller, RouteHeld.Setting.i64().isize()))
            raise NumberingError.Raised

    public:
        # The routes of a list, the experts of whose columns are added to `experts` and their identities to `identities`.
        def tables(caller: py::Object, routes: py::Object, experts: py::Object, identities: py::Object) -> RouteTables error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kept: py::Object = try new_list()
            defer block:
                Py_DecRef(kept)
            reading: RouteReading = try PythonRoutes::read(caller, routes, RouteColumns{experts: experts, keys: identities, by_expert: false}, kept)
            table: ChargeTable = PlanFlow::plain_charges(reading.nodes[:], PyList_Size(experts).i64())
            RouteTables{sources: table.sources, splits: table.splits, ends: table.ends, inputs: table.inputs, fixed: table.fixed, per_element: table.per_element, roots: reading.roots}

        # What a route is charged where every sequence has `length` elements at most, or `Unknown`. `rate` gives an expert's rate
        # or None. `shift` is None or gives the certificate of an expert that refined
        # values reach, for the types that they were made as, or None. With `relevant` only what the answer depends on is
        # charged.
        def charge(caller: py::Object, route: py::Object, length: i64, rate: py::Object, shift: py::Object, relevant: bool) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kept: py::Object = try new_list()
            defer block:
                Py_DecRef(kept)
            experts: py::Object = try new_list()
            defer block:
                Py_DecRef(experts)
            reading: RouteReading = try read_alone(caller, route, experts, true, kept)
            charges: FlowCharges = try charges_of(caller, &reading, PyList_Size(experts).i64(), shift, try no_values(kept))
            rates: darray[f64] = try rates_of(caller, experts, rate)
            parts: NumberedValues = try no_values(kept)
            catch charged(caller, &reading, &charges, rates[:], length, relevant, parts):
                found: found
                error _: try refused(caller)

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
                table: ChargeTable =
                    reading: RouteReading = try read_alone(caller, route, experts, false, kept)
                    PlanFlow::plain_charges(reading.nodes[:], PyList_Size(experts).i64())
                catch proven_charge(&table, experts, length, level, exact, bound):
                    found: found
                    error _: return try refused(caller)
            raise NumberingError.Raised if PythonFlow::has_raised()
            get found else StepRisks::Unknown

        # What the route of a package is charged by the costs that its experts declare. `slots` are the experts that stand for the
        # slots of the package. An expert that does not say how often it asks its own slots is taken to ask each once.
        def package(caller: py::Object, route: py::Object, length: i64, slots: py::Object) -> PackageCharge error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kept: py::Object = try new_list()
            defer block:
                Py_DecRef(kept)
            experts: py::Object = try new_list()
            defer block:
                Py_DecRef(experts)
            table: ChargeTable =
                parts: darray[PlanPart] = [asked_once(part) for part in (try read_package(caller, route, experts, slots, kept)).nodes]
                PlanFlow::plain_charges(parts[:], PyList_Size(experts).i64())
            costs: darray[f64] = [try cost_of(try PythonCalls::listed(experts, number)) for number in 0..<PyList_Size(experts).i64()]
            catch package_charge(&table, costs[:], length, PyList_Size(slots).usize()):
                charge: charge
                error _:
                    _ = try refused(caller)
                    raise NumberingError.Raised

    private:
        # The costs of the columns, of which the first stand for the slots.
        def package_charge(table: ChargeTable&, costs: view[f64], length: i64, slots: usize) -> PackageCharge error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            cost: f64 = get (try StepRisks::total(table, costs, length)) else raise EvidenceError.Setting
            asked: darray[AskedTimes] =
                times: darray[AskedTimes?] = try StepRisks::times_by_length(table)
                for column in 0..<slots |asked: mutable darray[AskedTimes] = []| -> asked:
                    asked.push(get times[column] else return PackageCharge{cost: cost, counted: false, fixed: [], per_element: []})
            PackageCharge{cost: cost, counted: true, fixed: [each.fixed for each in asked], per_element: [each.per_element for each in asked]}

        def asked_once(part: PlanPart) -> PlanPart can[Memory.Allocate]:
            return part if part.counted
            PlanPart{form: part.form, expert: part.expert, inputs: part.inputs, slots: [SlotFilling{node: filling.node, fixed: 1.0, per_element: 0.0} for filling in part.slots], route: part.route, counted: true}

        def cost_of(expert: py::Object) -> f64 error[NumberingError]:
            manifest: py::Object = try PythonCalls::part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            get (try told(try PythonCalls::part(manifest, "cost"))) else raise NumberingError.Malformed

        def read_package(caller: py::Object, route: py::Object, experts: py::Object, slots: py::Object, kept: py::Object) -> RouteReading error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            routes: py::Object = try alone(route)
            try PythonCalls::append_new(kept, routes)
            keys: py::Object = get PyDict_New() else raise NumberingError.Raised
            try PythonCalls::append_new(kept, keys)
            columns: RouteColumns = RouteColumns{experts: experts, keys: keys, by_expert: true}
            try PythonRoutes::with_columns(caller, slots, columns, kept)
            try PythonRoutes::read(caller, routes, columns, kept)

        def read_alone(caller: py::Object, route: py::Object, experts: py::Object, by_expert: bool, kept: py::Object) -> RouteReading error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            routes: py::Object = try alone(route)
            try PythonCalls::append_new(kept, routes)
            keys: py::Object = get PyDict_New() else raise NumberingError.Raised
            try PythonCalls::append_new(kept, keys)
            try PythonRoutes::read(caller, routes, RouteColumns{experts: experts, keys: keys, by_expert: by_expert}, kept)
