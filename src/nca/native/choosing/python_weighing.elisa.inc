"""What offers are worth to a Python caller, by a rule or by a function of the caller's own (THEORY §87.1)."""
include "../public/choosing/action_offers.elisa"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyObject_CallObject(function: py::Object, arguments: py::Object) -> py::Object?

module PythonWeighing:
    private:
        # The place of an offer and its amounts, which are the caller's to let go.
        def arguments(place: i64, offer: ActionOffer) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(6) else raise NumberingError.Raised
            raise NumberingError.Raised if PyTuple_SetItem(made, 0, (try PythonCalls::integer(place))) != 0
            for at, amount in [offer.usefulness, offer.knowledge, offer.cost, offer.risk, offer.harm].enumerate():
                value: py::Object = get PyFloat_FromDouble(amount) else raise NumberingError.Raised
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize() + 1, value) != 0
            made

    public:
        # What the caller's function says of an offer: a number, or None for one that must not be taken.
        def worth(ask: py::Object, place: i64, offer: ActionOffer) -> f64? error[NumberingError] can[Abort.Panic]:
            given: py::Object =
                asked: py::Object = try arguments(place, offer)
                defer block:
                    Py_DecRef(asked)
                get PyObject_CallObject(ask, asked) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            return null if Py_IsNone(given) != 0
            worth: f64 = PyFloat_AsDouble(given)
            raise NumberingError.Raised if worth == -1.0 and PyErr_Occurred() != null
            worth

# By the rule where the caller has no function of its own, which is None then. The limit on risk holds for both.
handler static WeighedInPython(ask: py::Object, rule: WeighingRule) for OfferWeighing:
    def worth(place: i64, offer: ActionOffer) -> f64? error[WeighingError]:
        return ActionOffers::by_rule(rule, offer) if Py_IsNone(ask) != 0 or not (offer.risk <= rule.risk_limit)
        catch PythonWeighing::worth(ask, place, offer):
            worth: worth
            error _: raise WeighingError.Stopped
