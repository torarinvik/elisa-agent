"""Promotions among the experts of a Python caller."""
include "../credit/python_refusals.elisa.inc"
include "../public/evidence/promotions.elisa"

extern PyFloat_FromDouble(value: f64) -> py::Object?

# What the tuple of a caller holds for promotions.
const enum PromotingHeld of i64:
    # Gives which cases an expert got right, or None where nobody evaluated it.
    Outcomes = 0
    # Makes a promotion from the incumbent, the challenger, the wins, the losses, the chance and the level.
    Promotion = 1
    # Tuples of the kind of error and the text for evaluations of different lengths, and for a level that is none.
    Shape = 2
    Setting = 3

module PythonPromotions:
    private:
        # Which cases an expert got right, where somebody evaluated it.
        struct ToldOutcomes:
            evaluated: bool
            right: darray[bool]

        def held(caller: py::Object, place: PromotingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # The number of an expert's contract, which experts for one place share.
        def place_of(expert: py::Object, contracts: py::Object) -> i64 error[NumberingError]:
            manifest: py::Object = try PythonCalls::part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            contract: py::Object = try PythonCalls::part(manifest, "contract")
            defer block:
                Py_DecRef(contract)
            try PythonValues::value_number(contract, contracts, PyDict_Size(contracts).i64())

        def outcomes_of(caller: py::Object, expert: py::Object) -> ToldOutcomes error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            told: py::Object = get PyObject_CallOneArg((try held(caller, PromotingHeld.Outcomes)), expert) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            return ToldOutcomes{evaluated: false, right: []} if Py_IsNone(told) != 0
            outcomes: py::Object = get PySequence_Tuple(told) else raise NumberingError.Raised
            defer block:
                Py_DecRef(outcomes)
            ToldOutcomes{evaluated: true, right: [try PythonCalls::truth(try PythonValues::item(outcomes, case)) for case in 0..<PyTuple_Size(outcomes)]}

        def places_of(experts: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            contracts: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(contracts)
            [try place_of((try PythonCalls::listed(experts, number)), contracts) for number in 0..<PyList_Size(experts).i64()]

        # What the evidence supports, where an expert is its place in the list.
        def exchanged(caller: py::Object, experts: py::Object, level: f64) -> PromotedLibrary error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            places: darray[i64] = try places_of(experts)
            outcomes: darray[ToldOutcomes] = [try outcomes_of(caller, (try PythonCalls::listed(experts, number.i64()))) for number in 0..<places.count]
            evaluated: darray[EvaluatedExpert] = [EvaluatedExpert{expert: ExpertNumber{number: number.i64()}, place: place, right: seen(&outcomes[number])} for number, place in places.enumerate()]
            catch Promotions::exchanged(evaluated[:], level):
                library: library
                error reason: try refused(caller, reason)

        def seen(outcomes: ToldOutcomes&) -> view[bool]?:
            outcomes.right[:] if outcomes.evaluated else null

        def refused(caller: py::Object, reason: EvidenceError) -> PromotedLibrary error[NumberingError]:
            try PythonRefusals::refuse(try held(caller, PromotingHeld.Shape if reason == EvidenceError.Shape else PromotingHeld.Setting))
            raise NumberingError.Raised

    public:
        # A promotion as the caller makes it, which is the caller's to let go.
        def made(caller: py::Object, incumbent: py::Object, challenger: py::Object, promotion: Promotion) -> py::Object error[NumberingError] can[Abort.Panic]:
            wins: py::Object = try PythonCalls::integer(promotion.wins)
            defer block:
                Py_DecRef(wins)
            losses: py::Object = try PythonCalls::integer(promotion.losses)
            defer block:
                Py_DecRef(losses)
            chance: py::Object = get PyFloat_FromDouble(promotion.chance) else raise NumberingError.Raised
            defer block:
                Py_DecRef(chance)
            level: py::Object = get PyFloat_FromDouble(promotion.level) else raise NumberingError.Raised
            defer block:
                Py_DecRef(level)
            arguments: py::Object[6] = [incumbent, challenger, wins, losses, chance, level]
            try PythonCalls::applied((try held(caller, PromotingHeld.Promotion)), arguments[:])

        # Adds the experts of a list to `library`, each place's incumbent and the challenger that the evidence supports most in
        # each other's place, and the promotions to `promotions`. `caller` is as `PromotingHeld` says.
        def promote(caller: py::Object, experts: py::Object, level: f64, library: py::Object, promotions: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            found: PromotedLibrary = try exchanged(caller, experts, level)
            for expert in found.order:
                raise NumberingError.Raised if PyList_Append(library, try PythonCalls::listed(experts, expert.number)) != 0
            for promotion in found.promotions:
                incumbent: py::Object = try PythonCalls::listed(experts, promotion.incumbent.number)
                try PythonCalls::append_new(promotions, try made(caller, incumbent, (try PythonCalls::listed(experts, promotion.challenger.number)), promotion))
