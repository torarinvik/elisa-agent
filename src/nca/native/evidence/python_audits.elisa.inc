"""Audits of the answers of a Python caller's experts against a reference."""
include "../credit/python_refusals.elisa.inc"
include "../public/evidence/risk_audits.elisa"

extern PyFloat_AsDouble(value: py::Object) -> f64

module PythonAudits:
    private:
        def risk_among(answer: py::Object, place: isize) -> f64 error[NumberingError]:
            risk: f64 = PyFloat_AsDouble(try PythonValues::item(answer, place))
            raise NumberingError.Raised if risk == -1.0 and PyErr_Occurred() != null
            risk

        def asked(refer: py::Object, invocations: py::Object, answer: i64) -> ReferredAnswer error[NumberingError]:
            told: py::Object = get PyObject_CallOneArg(refer, (try PythonCalls::listed(invocations, answer))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            ReferredAnswer{risk: try risk_among(told, 0), reference_risk: try risk_among(told, 1), agrees: try PythonCalls::truth(try PythonValues::item(told, 2))}

        handler static AskedReference(refer: py::Object, invocations: py::Object) for AuditReference:
            def referred(answer: i64) -> ReferredAnswer?:
                catch asked(refer, invocations, answer):
                    found: found
                    error _: null

        def compared(refer: py::Object, invocations: py::Object, independent: bool) -> RiskAudit? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            can AuditReference with AskedReference(refer, invocations):
                return try RiskAudits::cross_audited(PyList_Size(invocations).i64(), independent)

    public:
        # Audits the invocations of a list. `refer` gives for one the risk that was reported, the risk that the reference reports
        # for its own answer, and whether the two answers agree. `refusal` is the kind of error and the text for a risk that is
        # none.
        def cross_audit(refer: py::Object, invocations: py::Object, independent: bool, refusal: py::Object) -> RiskAudit error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            catch compared(refer, invocations, independent):
                found: get found else raise NumberingError.Raised
                error _:
                    try PythonRefusals::refuse(refusal)
                    raise NumberingError.Raised
