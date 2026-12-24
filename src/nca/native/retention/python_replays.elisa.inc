"""Changes replayed on retained cases for a Python caller, whose function judges them."""
include "../credit/names.elisa.inc"
include "../public/evidence/replay_gates.elisa"

# In which cases the change is right, and how that compares with the baseline.
struct ScoredRoute:
    right: darray[u8]
    losses: i64
    wins: i64

module PythonReplays:
    public:
        # Asks `judge` with the route and the name of the case.
        def right(judge: py::Object, route: py::Object, case: sview) -> bool error[NumberingError] can[Abort.Panic]:
            record: py::Object = try PythonNames::named(case)
            defer block:
                Py_DecRef(record)
            told: py::Object = try PythonCalls::called(judge, route, record)
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

# For one route, whose string is `named`. Where the function raises, nothing more is judged.
handler static ReplayedInPython(judge: py::Object, named: py::Object) for ReplayedCases:
    def right(route: sview, case: sview) -> bool error[GateError]:
        catch PythonReplays::right(judge, named, case):
            right: right
            error _: raise GateError.Stopped

# `right` has a byte for each case, 1 where the baseline was right.
def score_route(judge: py::Object, route: sview, cases: darray[sview], right: view[u8]) -> ScoredRoute error[GateError] can[Memory.Allocate, Abort.Panic]:
    named: py::Object =
        catch PythonNames::named(route):
            made: made
            error _: raise GateError.Stopped
    defer block:
        Py_DecRef(named)
    baseline: RouteBaseline = RouteBaseline{route: route, cases: cases, right: [flag != 0 for flag in right]}
    can ReplayedCases with ReplayedInPython(judge, named):
        replay: RouteReplay = try ReplayGates::scored(baseline)
        return ScoredRoute{right: [(1.u8() if was_right else 0) for was_right in replay.right], losses: replay.against.losses, wins: replay.against.wins}
