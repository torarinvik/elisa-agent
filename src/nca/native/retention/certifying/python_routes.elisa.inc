"""
The table of routes for a Python caller, whose plans and experts are its own objects. A route is a number here and so is an
expert; a plan that is proposed has a number for the length of a call. What a function of the caller raises ends the call, and is
raised by it.
"""
include "../../credit/names.elisa.inc"
include "../route_tables.elisa.inc"
include "./python_gates.elisa.inc"

struct KeptRoutes:
    memory: owned region
    state: mutable PlanRouteTables @memory

struct KeptSignatures:
    memory: owned region
    state: mutable RouteSignatures @memory

# Plans of the caller: whether each takes and gives what its route does, and the experts that each asks, which end where `ends`
# says.
struct OfferedPlans:
    fits: view[u8]
    experts: view[i64]
    ends: view[i64]

# The attested cases of the routes that a change is for, which end where `ends` says. `once` has 1 where the route was attested
# right. `right` has room for each route's present plan on all its cases and then for its proposed one; the caller's `replay` fills it.
struct OfferedCases:
    once: view[u8]
    ends: view[i64]
    right: view[u8]

# Whether each proposed plan is right in each case, and how that compares with what was attested and with the present plans.
struct ChangedRoutes:
    accepted: bool
    right: darray[u8]
    retained_losses: darray[i64]
    retained_wins: darray[i64]
    present_losses: darray[i64]
    present_wins: darray[i64]

# What the tuple of a caller holds, all functions.
const enum ReplayHeld of i64:
    # Whether it has tried both plans of a route itself and filled `right`. Else each case is asked for.
    Replay = 0
    # The record of a route's case by its place.
    Record = 1
    # Whether the proposed plan of a route, or its present one, is right on a record.
    Tried = 2

error RouteTableError:
    # What the caller gives does not fit together.
    Shape
    Route(route: i64)
    Types(route: i64)
    Ambiguous(route: i64)
    Unproven(route: i64)
    Changed(expert: i64)
    Limits
    # No number of cases is known to show so small a loss rate, or there are none left to decide with.
    Gate
    # The plan of this route doesn't ask the piece that training cases are to show.
    Unused(route: i64)
    # The gate may still draw the training case at this place.
    Undrawn(case: i64)
    # Python has the error to raise.
    Interrupted

module PythonRoutes:
    private:
        def held(caller: py::Object, place: ReplayHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def flag(value: bool) -> py::Object:
            PyBool_FromLong(1 if value else 0)

        def record_of(caller: py::Object, route: py::Object, case: i64) -> py::Object error[NumberingError]:
            place: py::Object = try PythonCalls::integer(case)
            defer block:
                Py_DecRef(place)
            try PythonCalls::called((try held(caller, ReplayHeld.Record)), route, place)

        # The present plan is asked first.
        def tried_case(caller: py::Object, route: py::Object, case: usize, right: mutable view[bool]) -> void error[NumberingError] can[Abort.Panic]:
            record: py::Object = try record_of(caller, route, case.i64())
            defer block:
                Py_DecRef(record)
            right[case] <- try tried(caller, route, false, record)
            right[right.len / 2 + case] <- try tried(caller, route, true, record)

        def tried(caller: py::Object, route: py::Object, proposed: bool, record: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            which: py::Object = flag(proposed)
            defer block:
                Py_DecRef(which)
            arguments: py::Object[3] = [route, which, record]
            answer: py::Object = try PythonCalls::applied((try held(caller, ReplayHeld.Tried)), arguments[:])
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

    public:
        def stands(asked: py::Object, expert: i64) -> bool error[NumberingError]:
            number: py::Object = try PythonCalls::integer(expert)
            defer block:
                Py_DecRef(number)
            answer: py::Object = get PyObject_CallOneArg(asked, number) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

        def replayed(caller: py::Object, route: i64, filled: view[u8], right: mutable view[bool]) -> void error[NumberingError] can[Abort.Panic]:
            number: py::Object = try PythonCalls::integer(route)
            defer block:
                Py_DecRef(number)
            itself: bool =
                answer: py::Object = get PyObject_CallOneArg((try held(caller, ReplayHeld.Replay)), number) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(answer)
                try PythonCalls::truth(answer)
            if itself:
                right[:] <- [flag != 0 for flag in filled]
            else:
                for case in 0..<right.len / 2 |right|:
                    try tried_case(caller, number, case, right)

        # Whether a plan of a route is right on a case that a gate drew.
        def right_on(judge: py::Object, route: i64, proposed: bool, case: sview) -> bool error[NumberingError] can[Abort.Panic]:
            number: py::Object = try PythonCalls::integer(route)
            defer block:
                Py_DecRef(number)
            which: py::Object = flag(proposed)
            defer block:
                Py_DecRef(which)
            record: py::Object = try PythonNames::named(case)
            defer block:
                Py_DecRef(record)
            arguments: py::Object[3] = [number, which, record]
            answer: py::Object = try PythonCalls::applied(judge, arguments[:])
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

        def refusal(reason: PlanRouteError) -> RouteTableError:
            match reason:
                PlanRouteError.Route(route): RouteTableError.Route(route)
                PlanRouteError.Types(route): RouteTableError.Types(route)
                PlanRouteError.Ambiguous(route): RouteTableError.Ambiguous(route)
                PlanRouteError.Unproven(route): RouteTableError.Unproven(route)
                PlanRouteError.Changed(expert): RouteTableError.Changed(expert.number)
                PlanRouteError.Limits: RouteTableError.Limits
                PlanRouteError.Gate(_): RouteTableError.Gate
                _: RouteTableError.Interrupted

        # Whether the columns have a row for each of so many plans.
        def fits_together(plans: OfferedPlans, count: usize) -> bool can[Abort.Panic]:
            plans.fits.len == count and plans.ends.len == count and ends_within(plans.ends, plans.experts.len)

        def ends_within(ends: view[i64], most: usize) -> bool can[Abort.Panic]:
            for end in ends |last: i64 = 0| -> last <= most.i64():
                return false if end < last
                last <- end

        # The number that no plan of a route has yet, from which on those of a proposal are counted.
        def fresh_plan(table: PlanRouteTables&) -> i64 can[Abort.Panic]:
            for route in table.routes |fresh: i64 = 0| -> fresh:
                fresh <- route.plan.number + 1 if route.plan.number >= fresh else fresh

        def proposals(routes: view[i64], first: i64) -> darray[RouteProposal] can[Memory.Allocate, Abort.Panic]:
            [RouteProposal{route: RouteNumber{number: route}, plan: Kernels::PlanNumber{number: first + place.i64()}} for place, route in routes.enumerate()]

        def names_of(given: PackedNames) -> darray[sview] error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
            catch PythonGates::names_of(given):
                names: names
                error _: raise RouteTableError.Shape

        # Each route's types end where `signatures` says, and the last is what it gives. Its plan has its own number.
        def routes[@names](names: view[sview] @names, types: view[sview] @names, signatures: view[i64]) -> darray[PlanRoute] can[Memory.Allocate, Abort.Panic]:
            for place, end in signatures.enumerate() |routes: darray[PlanRoute] = [], start: i64 = 0| -> routes:
                routes.push(PlanRoute{name: names[place], inputs: types[start:end - 1], output: types[end - 1], plan: Kernels::PlanNumber{number: place.i64()}, answers: false})
                start <- end

        # A caller knows an expert by what it declared at first.
        def one_when(stands: bool) -> darray[u8] can[Memory.Allocate]:
            [1 for _ in 0..<(1 if stands else 0)]

handler static DeclaredInPython(asked: py::Object) for ExpertContents:
    def content(expert: ExpertNumber) -> darray[u8]:
        catch PythonRoutes::stands(asked, expert.number):
            stands: PythonRoutes::one_when(stands)
            error _: PythonRoutes::one_when(false)

# The plans of a call, the first of which has the number `first`.
handler static OfferedInPython(first: i64, plans: OfferedPlans) for RoutedPlans:
    def fits(plan: Kernels::PlanNumber, inputs: view[sview], output: sview) -> bool:
        plans.fits[plan.number - first] != 0

    def reach(plan: Kernels::PlanNumber) -> darray[ExpertNumber]:
        start: i64 = plans.ends[plan.number - first - 1] if plan.number > first else 0
        [ExpertNumber{number: expert} for expert in plans.experts[start:plans.ends[plan.number - first]]]

handler static TriedInPython(caller: py::Object, cases: OfferedCases) for AttestedTrials:
    def right(place: usize, route: RouteNumber, plans: view[Kernels::PlanNumber], types: view[sview], right: mutable view[bool]) -> void error[PlanRouteError]:
        start: i64 = cases.ends[place - 1] if place > 0 else 0
        catch PythonRoutes::replayed(caller, route.number, cases.right[2 * start:2 * cases.ends[place]], right):
            _: return
            error _: raise PlanRouteError.Interrupted(route.number)

handler static DrawnInPython(judge: py::Object, first: i64) for RouteTrials:
    def right(route: RouteNumber, plans: view[Kernels::PlanNumber], types: view[sview], cases: view[sview], right: mutable view[bool]) -> void error[PlanRouteError]:
        for place, plan in plans.enumerate() |right|:
            for number, case in cases.enumerate() |right|:
                right[place * cases.len + number] <-
                    catch PythonRoutes::right_on(judge, route.number, plan.number >= first, case):
                        answer: answer
                        error _: raise PlanRouteError.Interrupted(route.number)

module RoutesOfPython:
    public:
        def opened(asked: py::Object, routes: view[PlanRoute], plans: OfferedPlans) -> PlanRouteTables error[PlanRouteError] can[Memory.Allocate, Abort.Panic]:
            can ExpertContents with DeclaredInPython(asked):
                can RoutedPlans with OfferedInPython(0, plans):
                    return try RouteTables::kept(routes)

        def unchanged(asked: py::Object, table: PlanRouteTables&) -> void error[PlanRouteError] can[Memory.Allocate, Abort.Panic]:
            can ExpertContents with DeclaredInPython(asked):
                try RouteTables::unchanged(table)

        # All experts of the table have to be what they were, also those that the change isn't about.
        def prepared(asked: py::Object, table: PlanRouteTables&, routes: view[i64], plans: OfferedPlans) -> PreparedChange error[PlanRouteError] can[Memory.Allocate, Abort.Panic]:
            try unchanged(asked, table)
            first: i64 = PythonRoutes::fresh_plan(table)
            proposals: darray[RouteProposal] = PythonRoutes::proposals(routes, first)
            can ExpertContents with DeclaredInPython(asked):
                can RoutedPlans with OfferedInPython(first, plans):
                    return try RouteTables::prepared(table, proposals[:])

        def changed(caller: py::Object, asked: py::Object, table: mutable PlanRouteTables&, change: PreparedChange&, cases: OfferedCases, limits: ReplayLimits) -> JudgedChange error[PlanRouteError] can[Memory.Allocate, Abort.Panic]:
            once: darray[darray[bool]] =
                for end in cases.ends |once: darray[darray[bool]] = [], start: i64 = 0| -> once:
                    raise PlanRouteError.Unproven(change.proposals[once.count].route.number) if end == start
                    once.push(flags(cases.once[start:end]))
                    start <- end
            can ExpertContents with DeclaredInPython(asked):
                can AttestedTrials with TriedInPython(caller, cases):
                    return try RouteTables::changed(table, change, once[:], limits)

        def sampled(judge: py::Object, asked: py::Object, table: mutable PlanRouteTables&, change: PreparedChange&, gate: mutable SampledGate&) -> SampledChange error[PlanRouteError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            for proposal in change.proposals:
                raise PlanRouteError.Unproven(proposal.route.number) if not SampledGates::knows(gate, table.routes[proposal.route.number].name[:].sview())
            first: i64 = PythonRoutes::fresh_plan(table)
            can ExpertContents with DeclaredInPython(asked):
                can RouteTrials with DrawnInPython(judge, first):
                    return try RouteTables::sampled(table, change, gate)

        def flags(bytes: view[u8]) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            [byte != 0 for byte in bytes]

# `stands` says whether an expert still is what it was declared to be. `types` has for each route what it takes and then what it gives, up to where `signatures` says.
def open_routes(stands: py::Object, names: view[u8], name_ends: view[i64], types: view[u8], type_ends: view[i64], signatures: view[i64], plans: OfferedPlans) -> KeptRoutes error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    raise RouteTableError.Shape if:
        signatures.len != name_ends.len or not PythonRoutes::ends_within(signatures, type_ends.len) or not PythonRoutes::fits_together(plans, name_ends.len)
        any place, end in signatures.enumerate() where end == (signatures[place - 1] if place > 0 else 0)
    region memory(4096)
    held: PlanRouteTables =
        route_names: darray[sview] = try PythonRoutes::names_of(PackedNames{text: names, ends: name_ends})
        type_names: darray[sview] = try PythonRoutes::names_of(PackedNames{text: types, ends: type_ends})
        catch RoutesOfPython::opened(stands, PythonRoutes::routes(route_names[:], type_names[:], signatures)[:], plans):
            table: table
            error reason: raise PythonRoutes::refusal(reason)
    KeptRoutes{memory: move memory, state: held}

# The same routes once more, of which one can change.
def copy_routes(kept: KeptRoutes&) -> KeptRoutes can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptRoutes{memory: move memory, state: RouteTables::copied(&kept.state)}

# The routes that may ask one of these experts.
def routes_asking(kept: KeptRoutes&, experts: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
    asked: darray[ExpertNumber] = [ExpertNumber{number: expert} for expert in experts]
    [route.number for route in RouteTables::asking(&kept.state, asked[:])]

# Whether training cases of these routes show what an expert does.
def check_training(kept: KeptRoutes&, expert: i64, routes: view[u8], ends: view[i64]) -> void error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    numbers: darray[RouteNumber] =
        names: darray[sview] = try PythonRoutes::names_of(PackedNames{text: routes, ends: ends})
        [get RouteTables::named(&kept.state, name) else raise RouteTableError.Route(-1) for name in names]
    if RouteTables::not_asking(&kept.state, ExpertNumber{number: expert}, numbers[:]) is route:
        raise RouteTableError.Unused(route.number)

# Whether a gate has done with all training cases for what is to take an expert's place.
def check_undrawn(kept: KeptRoutes&, gate: KeptGate&, expert: i64, cases: view[u8], ends: view[i64]) -> void error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    names: darray[sview] = try PythonRoutes::names_of(PackedNames{text: cases, ends: ends})
    if RouteTables::undrawn(&kept.state, &gate.state, ExpertNumber{number: expert}, names[:]) is place:
        raise RouteTableError.Undrawn(place.i64())

def is_unasked(kept: KeptRoutes&, expert: i64) -> bool can[Memory.Allocate, Abort.Panic]:
    RouteTables::is_unasked(&kept.state, ExpertNumber{number: expert})

# The experts that any route may ask.
def route_experts(kept: KeptRoutes&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
    [known.expert.number for known in kept.state.contents]

def check_experts(kept: KeptRoutes&, stands: py::Object) -> void error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    catch RoutesOfPython::unchanged(stands, &kept.state):
        _: return
        error reason: raise PythonRoutes::refusal(reason)

# Gives routes the plans that are offered for them, each at the place of its route in ROUTES, if that does no harm.
def change_routes(kept: mutable KeptRoutes&, caller: py::Object, stands: py::Object, routes: view[i64], plans: OfferedPlans, cases: OfferedCases, most: i64, losses: i64) -> ChangedRoutes error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    raise RouteTableError.Shape if:
        not PythonRoutes::fits_together(plans, routes.len) or cases.ends.len != routes.len or not PythonRoutes::ends_within(cases.ends, cases.once.len)
        cases.right.len != 2 * cases.once.len or (any place, route in routes.enumerate() where place > 0 and route <= routes[place - 1])
    change: PreparedChange = try prepared_change(&kept.state, stands, routes, plans)
    judged: JudgedChange =
        catch RoutesOfPython::changed(caller, stands, &kept.state, &change, cases, ReplayLimits{cases: most, losses: losses}):
            judged: judged
            error reason: raise PythonRoutes::refusal(reason)
    ChangedRoutes{
        accepted: judged.accepted, right: [(1.u8() if was_right else 0) for proposal in judged.proposals for was_right in proposal.right],
        retained_losses: [proposal.retained.losses for proposal in judged.proposals], retained_wins: [proposal.retained.wins for proposal in judged.proposals],
        present_losses: [proposal.present.losses for proposal in judged.proposals], present_wins: [proposal.present.wins for proposal in judged.proposals]}

# The same on the cases that a gate draws. `judge` says whether the proposed plan of a route, or its present one, is right on a
# record.
def sample_routes(kept: mutable KeptRoutes&, gate: mutable KeptGate&, judge: py::Object, stands: py::Object, routes: view[i64], plans: OfferedPlans) -> FoundLosses error[RouteTableError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    raise RouteTableError.Shape if not PythonRoutes::fits_together(plans, routes.len) or (any place, route in routes.enumerate() where place > 0 and route <= routes[place - 1])
    change: PreparedChange = try prepared_change(&kept.state, stands, routes, plans)
    catch RoutesOfPython::sampled(judge, stands, &kept.state, &change, &gate.state):
        made: FoundLosses{decision: get made.decision else -1, cases: made.cases, losses: losses_of(&made, routes)}
        error reason: raise PythonRoutes::refusal(reason)

# The losses of each route, or -1 for one that has too few cases.
def losses_of(change: SampledChange&, routes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
    return [judged.losses for judged in change.losses] if change.losses.count > 0
    [(-1 if (any short in change.short where short.number == route) else 0) for route in routes]

def prepared_change(table: PlanRouteTables&, stands: py::Object, routes: view[i64], plans: OfferedPlans) -> PreparedChange error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    catch RoutesOfPython::prepared(stands, table, routes, plans):
        change: change
        error reason: raise PythonRoutes::refusal(reason)

# What finds each of these routes by what it takes and gives. No two of them may take and give the same.
def bind_routes(kept: KeptRoutes&, routes: view[i64]) -> KeptSignatures error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    signatures: mutable RouteSignatures = RouteTables::no_signatures()
    for route in routes |signatures|:
        raise RouteTableError.Route(route) if route < 0 or route >= kept.state.routes.count.i64()
        inputs: darray[sview] = [input[:].sview() for input in kept.state.routes[route].inputs]
        raise RouteTableError.Ambiguous(route) if not RouteTables::answers_now(&signatures, inputs[:], kept.state.routes[route].output[:].sview(), RouteNumber{number: route})
    KeptSignatures{memory: move memory, state: signatures}

# The route that takes these types up to the last, which it gives, or -1.
def bound_route(kept: KeptSignatures&, types: view[u8], ends: view[i64]) -> i64 error[RouteTableError] can[Memory.Allocate, Abort.Panic]:
    names: darray[sview] = try PythonRoutes::names_of(PackedNames{text: types, ends: ends})
    return -1 if names.count == 0
    route: RouteNumber = get RouteTables::answering(&kept.state, names[0:names.count - 1], names[names.count - 1]) else return -1
    route.number
