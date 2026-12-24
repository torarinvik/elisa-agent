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
        # Asks `judge` with the route and the caller's own string for the case.
        def right(judge: py::Object, route: py::Object, case: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            told: py::Object = try PythonCalls::called(judge, route, case)
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

# For one route, whose string is `named`. Its cases are asked for in their order, and `strings` is the tuple that has them.
# Where the function raises, nothing more is judged.
handler static ReplayedInPython(judge: py::Object, named: py::Object, strings: py::Object, asked: mutable isize&) for ReplayedCases:
    def right(route: sview, case: sview) -> bool error[GateError]:
        place: isize = asked
        asked <- asked + 1
        catch PythonReplays::right(judge, named, (try PythonValues::item(strings, place) else raise GateError.Stopped)):
            right: right
            error _: raise GateError.Stopped

# `right` has a byte for each case, 1 where the baseline was right. The names stay with the caller,
# so that none is copied: here they are empty.
def score_route(judge: py::Object, route: py::Object, cases: py::Object, right: view[u8]) -> ScoredRoute error[GateError] can[Memory.Allocate, Abort.Panic]:
    asked: mutable isize = 0
    baseline: RouteBaseline = RouteBaseline{route: "", cases: ["" for _ in right], right: [flag != 0 for flag in right]}
    raise GateError.Shape if PyTuple_Size(cases) != right.len.isize()
    can ReplayedCases with ReplayedInPython(judge, route, cases, &asked):
        replay: RouteReplay = try ReplayGates::scored(baseline)
        return ScoredRoute{right: [(1.u8() if was_right else 0) for was_right in replay.right], losses: replay.against.losses, wins: replay.against.wins}
