"""Admission on fresh retained cases for a Python caller, whose function judges them."""
include "../../credit/names.elisa.inc"
include "../../public/evidence/sampled_gates.elisa"

extern PyBool_FromLong(value: i64) -> py::Object

# Names one after another, and where each ends.
struct PackedNames:
    text: view[u8]
    ends: view[i64]

struct KeptGate:
    memory: owned region
    state: mutable SampledGate @memory

# What a decision drew and found. `losses` has a number for each route, in the order in which they were first named: the losses, or
# -1 for a route with too few cases. The decision is -1 where nothing was drawn.
struct FoundLosses:
    decision: i64
    cases: i64
    losses: darray[i64]

module PythonGates:
    public:
        # Asks `judge` with the names of the route and the case, and with whether the case was right.
        def loses(judge: py::Object, route: sview, case: sview, was_right: bool) -> bool error[NumberingError] can[Abort.Panic]:
            identity: py::Object = try PythonNames::named(route)
            defer block:
                Py_DecRef(identity)
            record: py::Object = try PythonNames::named(case)
            defer block:
                Py_DecRef(record)
            right: py::Object = PyBool_FromLong(1 if was_right else 0)
            defer block:
                Py_DecRef(right)
            arguments: py::Object[3] = [identity, record, right]
            lost: py::Object = try PythonCalls::applied(judge, arguments[:])
            defer block:
                Py_DecRef(lost)
            try PythonCalls::truth(lost)

        def names_of(given: PackedNames) -> darray[sview] error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
            for end in given.ends |names: darray[sview] = [], start: i64 = 0| -> names:
                raise SampledGateError.Shape if end < start or end > given.text.len.i64()
                names.push(given.text[start:end].sview())
                start <- end

        # The columns of a caller as cases of each route.
        def retained(routes: darray[sview]&, ends: view[i64], cases: darray[sview]&, right: darray[bool]&) -> darray[RouteEvaluation] error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
            raise SampledGateError.Shape if ends.len != routes.count or right.count != cases.count
            for place, stop in ends.enumerate() |given: darray[RouteEvaluation] = [], first: i64 = 0| -> given:
                raise SampledGateError.Shape if stop < first or stop > cases.count.i64()
                given.push(RouteEvaluation{route: routes[place], cases: cases[first.usize():stop.usize()], right: right[first.usize():stop.usize()]})
                first <- stop

        def found(verdict: SampledVerdict, gate: SampledGate&, routes: view[sview]) -> FoundLosses can[Memory.Allocate, Abort.Panic]:
            match verdict:
                SampledVerdict.Unaffected: FoundLosses{decision: -1, cases: 0, losses: []}
                SampledVerdict.Short(cases, _): FoundLosses{decision: -1, cases: cases, losses: [(-1 if SampledGates::remaining(gate, route) < cases else 0) for route in routes]}
                SampledVerdict.Judged(decision, cases, judged): FoundLosses{decision: decision, cases: cases, losses: [route.losses for route in judged]}

# Where the function raises, nothing more is judged.
handler static JudgedInPython(judge: py::Object) for SampledCases:
    def loses(route: sview, case: sview, was_right: bool) -> bool error[SampledGateError]:
        catch PythonGates::loses(judge, route, case, was_right):
            lost: lost
            error _: raise SampledGateError.Stopped

def open_gate(tolerance: f64, risk: f64, most: i64, seed: u64) -> KeptGate error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptGate{memory: move memory, state: try SampledGates::opened(SampledTerms{tolerance: tolerance, risk: risk, most: most}, seed)}

# The cases of each route end where LAST says.
def gate_add(kept: mutable KeptGate&, routes: view[u8], route_ends: view[i64], last: view[i64], cases: view[u8], case_ends: view[i64], right: view[u8]) -> void error[SampledGateError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    route_names: darray[sview] = try PythonGates::names_of(PackedNames{text: routes, ends: route_ends})
    case_names: darray[sview] = try PythonGates::names_of(PackedNames{text: cases, ends: case_ends})
    flags: darray[bool] = [flag != 0 for flag in right]
    given: darray[RouteEvaluation] = try PythonGates::retained(&route_names, last, &case_names, &flags)
    try SampledGates::add(&kept.state, given[:])

def gate_knows(kept: KeptGate&, route: sview) -> bool can[Abort.Panic]:
    SampledGates::knows(&kept.state, route)

def gate_routes(kept: KeptGate&) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
    SampledGates::routes(&kept.state)

def gate_drawn(kept: KeptGate&, route: sview) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
    SampledGates::drawn(&kept.state, route)

def gate_unused(kept: KeptGate&, route: sview) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
    SampledGates::unused(&kept.state, route)

def gate_remaining(kept: KeptGate&, route: sview) -> i64 can[Abort.Panic]:
    SampledGates::remaining(&kept.state, route)

def gate_withdraw(kept: mutable KeptGate&, cases: view[u8], ends: view[i64]) -> darray[i64] error[SampledGateError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    names: darray[sview] = try PythonGates::names_of(PackedNames{text: cases, ends: ends})
    try SampledGates::withdraw(&kept.state, names[:])

def judged_in_python(gate: mutable SampledGate&, judge: py::Object, routes: view[sview]) -> SampledVerdict error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
    can SampledCases with JudgedInPython(judge):
        return try SampledGates::decided(gate, routes)

# Decides about routes that are each named once. `judge` says whether a case is lost.
def gate_decide(kept: mutable KeptGate&, judge: py::Object, routes: view[u8], ends: view[i64]) -> FoundLosses error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
    names: darray[sview] = try PythonGates::names_of(PackedNames{text: routes, ends: ends})
    verdict: SampledVerdict = try judged_in_python(&kept.state, judge, names[:])
    PythonGates::found(verdict, &kept.state, names[:])

def gate_saved(kept: KeptGate&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
    SampledGates::saved(&kept.state)

def gate_resumed(image: view[u8]) -> KeptGate error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptGate{memory: move memory, state: try SampledGates::resumed(image)}
