"""A Python caller's function that says which experts several routes may have."""
include "./routes.elisa.inc"
include "../credit/calls.elisa.inc"

module PythonSharing:
    public:
        # Whether the function admits the expert of a rule, which is its place in the tuple.
        def admitted(experts: py::Object, function: py::Object, rule: i64) -> bool error[NumberingError] can[Abort.Panic]:
            expert: py::Object[1] = [try PythonValues::item(experts, rule)]
            answer: py::Object = try PythonCalls::applied(function, expert[:])
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

handler static SharedInPython(experts: py::Object, function: py::Object) for SharedRules:
    def shared(rule: i64) -> bool error[PlannerError]:
        catch PythonSharing::admitted(experts, function, rule):
            admitted: admitted
            error _: raise PlannerError.Stopped
