"""Actions and things of a Python caller, read and asked about here (THEORY §87.1 to §87.3)."""
include "./asked.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?

# What the tuple of a caller holds who has the next thing to practise chosen.
const enum PractisingHeld of i64:
    # The things, a list, and a dictionary of the numbers of all that there were.
    Items = 0
    Numbers = 1
    # What a turn at a thing costs where that is not one, a dictionary.
    Costs = 2
    # What says how fast a thing is moving, or None.
    Speed = 3

# The places of the names of an action's parts in the tuple that has them.
const enum OfferPart of i64:
    Usefulness = 0
    Knowledge = 1
    Cost = 2
    Risk = 3
    Harm = 4
    Name = 5

module PythonOffers:
    private:
        def held(caller: py::Object, place: PractisingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def attribute(value: py::Object, names: py::Object, part: OfferPart) -> py::Object error[NumberingError]:
            get PyObject_GetAttr(value, (try PythonValues::item(names, part.i64().isize()))) else raise NumberingError.Raised

        def number(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def amount(offer: py::Object, names: py::Object, part: OfferPart) -> f64 error[NumberingError]:
            value: py::Object = try attribute(offer, names, part)
            defer block:
                Py_DecRef(value)
            try number(value)

        def offer_of(offer: py::Object, names: py::Object) -> ActionOffer error[NumberingError]:
            usefulness: f64 = try amount(offer, names, OfferPart.Usefulness)
            knowledge: f64 = try amount(offer, names, OfferPart.Knowledge)
            cost: f64 = try amount(offer, names, OfferPart.Cost)
            risk: f64 = try amount(offer, names, OfferPart.Risk)
            ActionOffer{usefulness: usefulness, knowledge: knowledge, cost: cost, risk: risk, harm: try amount(offer, names, OfferPart.Harm)}

    public:
        def read(offers: py::Object, names: py::Object) -> darray[ActionOffer] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyList_Size(offers).i64() |read: darray[ActionOffer] = []| -> read:
                read.push(try offer_of((try PythonCalls::listed(offers, at)), names))

        # What a signal says of an action by its name.
        def doubt(signals: py::Object, name: py::Object, signal: i64) -> f64 error[NumberingError]:
            given: py::Object = get PyObject_CallOneArg((try PythonValues::item(signals, signal.isize())), name) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try number(given)

        def doubt_of(signals: py::Object, offers: py::Object, names: py::Object, action: i64, signal: i64) -> f64 error[NumberingError]:
            name: py::Object = try attribute((try PythonCalls::listed(offers, action)), names, OfferPart.Name)
            defer block:
                Py_DecRef(name)
            try doubt(signals, name, signal)

        def item(caller: py::Object, place: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try held(caller, PractisingHeld.Items)), place)

        def numbers(caller: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            known: py::Object = try held(caller, PractisingHeld.Numbers)
            for at in 0..<PyList_Size(try held(caller, PractisingHeld.Items)).i64() |numbers: darray[i64] = []| -> numbers:
                numbers.push(try PythonValues::value_number((try item(caller, at)), known, PyDict_Size(known).i64()))

        # The speed of a thing without its sign, or -1 for None.
        def speed(caller: py::Object, place: i64) -> f64 error[NumberingError]:
            given: py::Object = get PyObject_CallOneArg((try held(caller, PractisingHeld.Speed)), (try item(caller, place))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            return -1.0 if Py_IsNone(given) != 0
            speed: f64 = try number(given)
            speed if speed >= 0.0 else -speed

        def cost(caller: py::Object, place: i64) -> f64 error[NumberingError]:
            if PyDict_GetItemWithError((try held(caller, PractisingHeld.Costs)), (try item(caller, place))) is cost:
                return try number(cost)
            raise NumberingError.Raised if PyErr_Occurred() != null
            1.0

        # The number of a thing among those that another dictionary numbers, or -1.
        def number_in(numbers: py::Object, caller: py::Object, place: i64) -> i64 error[NumberingError]:
            number: i64 = try PythonValues::number_held(numbers, (try item(caller, place)))
            number if number >= 0 else -1

# The signals of a caller that has offers, and of one that has the names of actions in a list.
handler static OfferSignals(signals: py::Object, offers: py::Object, names: py::Object) for SignalCaller:
    def doubt(action: i64, signal: i64, told: mutable f64&) -> i64:
        catch PythonOffers::doubt_of(signals, offers, names, action, signal):
            doubt:
                told <- doubt
                0
            error _: -1

handler static NamedSignals(signals: py::Object, actions: py::Object) for SignalCaller:
    def doubt(action: i64, signal: i64, told: mutable f64&) -> i64:
        catch PythonCalls::listed(actions, action):
            name:
                catch PythonOffers::doubt(signals, name, signal):
                    doubt:
                        told <- doubt
                        0
                    error _: -1
            error _: -1

handler static AskedPractice(caller: py::Object) for PracticeCaller:
    def speed(item: i64, told: mutable f64&) -> i64:
        catch PythonOffers::speed(caller, item):
            speed:
                told <- speed
                0
            error _: -1

    def cost(item: i64, told: mutable f64&) -> i64:
        catch PythonOffers::cost(caller, item):
            cost:
                told <- cost
                0
            error _: -1

# Things whose speed is that of the scores kept here.
handler static ScoredPractice(caller: py::Object, scores: ScoreBook&, numbers: py::Object) for PracticeCaller:
    def speed(item: i64, told: mutable f64&) -> i64:
        catch PythonOffers::number_in(numbers, caller, item):
            number:
                told <- ScoreBooks::progress(scores, number)
                0
            error _: -1

    def cost(item: i64, told: mutable f64&) -> i64:
        catch PythonOffers::cost(caller, item):
            cost:
                told <- cost
                0
            error _: -1
