"""A Python caller's function that says what the slots of an expert come to together."""
include "./prices.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyLong_FromLongLong(value: i64) -> py::Object?
extern PyErr_Occurred() -> py::Object?
extern PyUnicode_FromStringAndSize(text: u8&, size: isize) -> py::Object?

module PythonJudging:
    private:
        # Puts a new object into a tuple, which then has it.
        def put(tuple: py::Object, place: usize, item: py::Object?) -> void error[NumberingError]:
            made: py::Object = get item else raise NumberingError.Raised
            raise NumberingError.Raised if PyTuple_SetItem(tuple, place.isize(), made) != 0

        def text(bytes: view[u8]) -> py::Object? can[Abort.Panic]:
            nothing: u8 = 0
            PyUnicode_FromStringAndSize(&bytes[0] if bytes.len > 0 else &nothing, bytes.len.isize())

        def integers(values: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            tuple: py::Object = get PyTuple_New(values.len.isize()) else raise NumberingError.Raised
            for place, value in values.enumerate():
                try put(tuple, place, PyLong_FromLongLong(value))
            tuple

        def real_numbers(values: view[f64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            tuple: py::Object = get PyTuple_New(values.len.isize()) else raise NumberingError.Raised
            for place, value in values.enumerate():
                try put(tuple, place, PyFloat_FromDouble(value))
            tuple

        def real_number(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def share_of(answer: py::Object) -> SlotShare error[NumberingError]:
            SlotShare{cost: try real_number(try PythonValues::item(answer, 0)), risk: try real_number(try PythonValues::item(answer, 1))}

        def asked(judge: py::Object, rule: i64, names: view[u8], nodes: view[i64], fillings: view[PricedPlan]) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            question: py::Object = get PyTuple_New(6) else raise NumberingError.Raised
            defer block:
                Py_DecRef(question)
            _ =
                plans: darray[i64] = [filling.plan for filling in fillings]
                costs: darray[f64] = [filling.cost for filling in fillings]
                risks: darray[f64] = [filling.risk for filling in fillings]
                try put(question, 0, PyLong_FromLongLong(rule))
                try put(question, 1, text(names))
                try put(question, 2, try integers(nodes))
                try put(question, 3, try integers(plans[:]))
                try put(question, 4, try real_numbers(costs[:]))
                try put(question, 5, try real_numbers(risks[:]))
            get PyObject_CallObject(judge, question) else raise NumberingError.Raised

    public:
        # The function is called with a rule's number, the names of the types that are new since it was last called, the
        # nodes of the plans in the rule's slots, and each plan's number, cost and error bound. It answers with a pair of
        # what they cost and the bound on their error. It cannot ask the planner anything, which is still at work.
        def share(judge: py::Object, rule: i64, names: view[u8], nodes: view[i64], fillings: view[PricedPlan]) -> SlotShare error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            answer: py::Object = try asked(judge, rule, names, nodes, fillings)
            defer block:
                Py_DecRef(answer)
            try share_of(answer)

# `judged` has the numbers of the rules that the function judges, and `named` how many types it knows by name.
handler static JudgedInPython(judge: py::Object, judged: view[i64], named: mutable i64&) for FillingJudge:
    def share(rules: RuleTable&, search: RouteSearch&, rule: i64, fillings: view[PricedPlan]) -> SlotShare? error[PlannerError]:
        return null if not (any known in judged where known == rule)
        nodes: darray[i64] =
            numbers: darray[i64] = [filling.plan for filling in fillings]
            PlanNodes::described(rules, &search.plans, numbers[:])
        names: darray[u8] = TypeTerms::names_from(&search.tables.types, named)
        named <- search.tables.types.spans.count.i64()
        catch PythonJudging::share(judge, rule, names[:], nodes[:], fillings):
            share: share
            error _: raise PlannerError.Stopped
