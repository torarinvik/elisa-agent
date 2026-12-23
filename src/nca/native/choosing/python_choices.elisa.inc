"""
Steps at which a Python caller's experts are asked. The caller gives a tuple (`ChoiceHeld`). What it holds of a step is numbered
by its place in the lists there: the names of experts, the situations, the choosers, the askings and the proposals.
"""
include "./choices.elisa.inc"
include "./tallies.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyLong_FromVoidPtr(value: py::Object) -> py::Object?
extern PySequence_Concat(first: py::Object, second: py::Object) -> py::Object?

const enum ChoiceHeld of i64:
    # The names, a list, and a dictionary of their numbers.
    Names = 0
    NameNumbers = 1
    # The situations, a list, and a dictionary of their numbers by where they are in memory.
    Situations = 2
    SituationNumbers = 3
    # The chooser of each branch, a list.
    Choosers = 4
    # The askings, a list that has for each the names of the routers that led to it and its own.
    Askings = 5
    # The proposals, a list of pairs of an exploring and what it has taken.
    Proposals = 6

struct KeptStep:
    memory: owned region
    state: mutable ChoiceStep @memory
    # The turns that the caller was told of, by their numbers.
    turns: mutable darray[ChoiceTurn] @memory

module PythonChoices:
    private:
        def held(caller: py::Object, place: ChoiceHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def number(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def appended(values: py::Object, value: py::Object) -> i64 error[NumberingError]:
            raise NumberingError.Raised if PyList_Append(values, value) != 0
            PyList_Size(values).i64() - 1

        # The number of a value by a key, which is its place in a list. A new one is added.
        def numbered(key: py::Object, value: py::Object, numbers: py::Object, values: py::Object) -> i64 error[NumberingError]:
            found: i64 = try PythonValues::value_number(key, numbers, PyList_Size(values).i64())
            found if found < PyList_Size(values).i64() else try appended(values, value)

        # The number of a situation, told apart as objects. The list keeps it, so that no two are at one place.
        def situation_number(caller: py::Object, situation: py::Object) -> i64 error[NumberingError]:
            address: py::Object = get PyLong_FromVoidPtr(situation) else raise NumberingError.Raised
            defer block:
                Py_DecRef(address)
            try numbered(address, situation, (try held(caller, ChoiceHeld.SituationNumbers)), (try held(caller, ChoiceHeld.Situations)))

        def name_number(caller: py::Object, name: py::Object) -> i64 error[NumberingError]:
            try numbered(name, name, (try held(caller, ChoiceHeld.NameNumbers)), (try held(caller, ChoiceHeld.Names)))

        # The offers of a tuple of three tuples: names, chances and costs.
        def offers_in(caller: py::Object, said: py::Object) -> darray[WaitingOffer] error[NumberingError] can[Memory.Allocate]:
            names: py::Object = try PythonValues::item(said, 0)
            chances: py::Object = try PythonValues::item(said, 1)
            costs: py::Object = try PythonValues::item(said, 2)
            raise NumberingError.Malformed if PyTuple_Size(chances) != PyTuple_Size(names) or PyTuple_Size(costs) != PyTuple_Size(names)
            for at in 0..<PyTuple_Size(names) |offers: darray[WaitingOffer] = []| -> offers:
                offers.push(WaitingOffer{name: try name_number(caller, (try PythonValues::item(names, at))), chance: try number(try PythonValues::item(chances, at)), cost: try number(try PythonValues::item(costs, at))})

        # The name and the worth of each expert that may be asked first, as two lists.
        def described(caller: py::Object, offers: view[WaitingOffer], worths: view[f64], names: py::Object, amounts: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for place, offer in offers.enumerate():
                _ = try appended(names, (try PythonCalls::listed((try held(caller, ChoiceHeld.Names)), offer.name)))
                try PythonCalls::append_new(amounts, (get PyFloat_FromDouble(worths[place]) else raise NumberingError.Raised))

        # What a method of a chooser proposes: None, or a pair of what is kept of the proposal and the place of the expert.
        def weighed(caller: py::Object, chooser: i64, names: py::Object, amounts: py::Object) -> py::Object error[NumberingError]:
            weigh: py::Object = try PythonCalls::part((try PythonCalls::listed((try held(caller, ChoiceHeld.Choosers)), chooser)), "_weighed")
            defer block:
                Py_DecRef(weigh)
            try PythonCalls::called(weigh, names, amounts)

        # What is kept of a proposal: its exploring at place 0 and what that has taken at place 1.
        def proposal_part(caller: py::Object, proposal: i64, place: isize) -> py::Object error[NumberingError]:
            try PythonValues::item((try PythonCalls::listed((try held(caller, ChoiceHeld.Proposals)), proposal)), place)

        # What a method of the exploring of a proposal says of what it has taken, which is the caller's to let go.
        def explored(caller: py::Object, proposal: i64, method: cstr) -> py::Object error[NumberingError]:
            function: py::Object = try PythonCalls::part((try proposal_part(caller, proposal, 0)), method)
            defer block:
                Py_DecRef(function)
            get PyObject_CallOneArg(function, (try proposal_part(caller, proposal, 1))) else raise NumberingError.Raised

        def opportunities(caller: py::Object, proposal: i64) -> f64 error[NumberingError]:
            weighing: py::Object = try PythonCalls::part((try proposal_part(caller, proposal, 0)), "weighing")
            defer block:
                Py_DecRef(weighing)
            amount: py::Object = try PythonCalls::part(weighing, "opportunities")
            defer block:
                Py_DecRef(amount)
            try number(amount)

    public:
        def among(caller: py::Object, chooser: i64, offers: view[WaitingOffer], worths: view[f64]) -> Promotion error[NumberingError] can[Abort.Panic]:
            names: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(names)
            amounts: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(amounts)
            try described(caller, offers, worths, names, amounts)
            said: py::Object = try weighed(caller, chooser, names, amounts)
            defer block:
                Py_DecRef(said)
            return Promotion{place: null} if Py_IsNone(said) != 0
            place: i64 = try PythonValues::whole(try PythonValues::item(said, 1))
            raise NumberingError.Malformed if place < 0 or place >= offers.len.i64()
            Promotion{place: place, proposal: try appended((try held(caller, ChoiceHeld.Proposals)), (try PythonValues::item(said, 0)))}

        def covers(caller: py::Object, proposal: i64) -> bool error[NumberingError]:
            said: py::Object = try explored(caller, proposal, "covers")
            defer block:
                Py_DecRef(said)
            try PythonCalls::truth(said)

        def committed(caller: py::Object, proposal: i64) -> void error[NumberingError]:
            Py_DecRef(try explored(caller, proposal, "commit"))

        # Says what a proposal was found worth, by what steps are usually paid.
        def paid(caller: py::Object, usual: PayBook&, proposal: i64, share: f64, saved: f64, cost: f64) -> void error[NumberingError]:
            function: py::Object = try PythonCalls::part((try proposal_part(caller, proposal, 0)), "paid")
            defer block:
                Py_DecRef(function)
            worth: py::Object = get PyFloat_FromDouble(PayBooks::found_worth(usual, share, saved, cost, (try opportunities(caller, proposal)))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(worth)
            Py_DecRef(try PythonCalls::called(function, (try proposal_part(caller, proposal, 1)), worth))

        # The experts that a chooser offers in a situation, whose method says their names, chances and costs.
        def offers(caller: py::Object, chooser: py::Object, situation: py::Object) -> darray[WaitingOffer] error[NumberingError] can[Memory.Allocate]:
            function: py::Object = try PythonCalls::part(chooser, "_experts_for")
            defer block:
                Py_DecRef(function)
            said: py::Object = get PyObject_CallOneArg(function, situation) else raise NumberingError.Raised
            defer block:
                Py_DecRef(said)
            try offers_in(caller, said)

        # Notes a chooser and a situation, and gives their numbers.
        def place(caller: py::Object, chooser: py::Object, situation: py::Object) -> (chooser: i64, situation: i64) error[NumberingError]:
            (try appended((try held(caller, ChoiceHeld.Choosers)), chooser), try situation_number(caller, situation))

        # Adds the chooser, the situation and the name of an expert to a list.
        def tell(caller: py::Object, branch: ChoiceBranch, expert: i64, told: py::Object) -> void error[NumberingError]:
            _ = try appended(told, (try PythonCalls::listed((try held(caller, ChoiceHeld.Choosers)), branch.chooser)))
            _ = try appended(told, (try PythonCalls::listed((try held(caller, ChoiceHeld.Situations)), branch.situation)))
            _ = try appended(told, (try PythonCalls::listed((try held(caller, ChoiceHeld.Names)), expert)))

        # Notes the way to an asking: that to its router and its own name.
        def note(caller: py::Object, router: i64?, expert: i64) -> void error[NumberingError]:
            askings: py::Object = try held(caller, ChoiceHeld.Askings)
            own: py::Object = get PyTuple_New(1) else raise NumberingError.Raised
            defer block:
                Py_DecRef(own)
            _ =
                name: py::Object = try PythonCalls::listed((try held(caller, ChoiceHeld.Names)), expert)
                Py_IncRef(name)
                raise NumberingError.Raised if PyTuple_SetItem(own, 0, name) != 0
            if router is before:
                way: py::Object = try PythonCalls::listed(askings, before)
                try PythonCalls::append_new(askings, (get PySequence_Concat(way, own) else raise NumberingError.Raised))
            else:
                _ = try appended(askings, own)

# `usual` is what the chooser that is told of a payment knows of others.
handler static PromotedInPython(caller: py::Object, usual: PayBook&) for Promotions:
    def among(chooser: i64, offers: view[WaitingOffer], worths: view[f64]) -> Promotion error[ChoiceError]:
        catch PythonChoices::among(caller, chooser, offers, worths):
            promotion: promotion
            error _: raise ChoiceError.Stopped

    def covers(proposal: i64) -> bool error[ChoiceError]:
        catch PythonChoices::covers(caller, proposal):
            told: told
            error _: raise ChoiceError.Stopped

    def committed(proposal: i64) -> void error[ChoiceError]:
        catch PythonChoices::committed(caller, proposal):
            _: return
            error _: raise ChoiceError.Stopped

    def paid(proposal: i64, share: f64, saved: f64, cost: f64) -> void error[ChoiceError]:
        catch PythonChoices::paid(caller, usual, proposal, share, saved, cost):
            _: return
            error _: raise ChoiceError.Stopped
