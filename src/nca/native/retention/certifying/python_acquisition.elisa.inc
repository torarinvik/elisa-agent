"""
Decisions about what a Python caller's learner makes: its cases, candidates and judgements stay Python's and are asked for
here. What a function raises ends the decision and is raised by the call.
"""
include "../../public/certified_acquiring.elisa"
include "../../credit/python_refusals.elisa.inc"

extern PyUnicode_AsUTF8AndSize(value: py::Object, size: mutable isize&) -> uintptr

# What the tuple of a caller holds whose learner is tested.
const enum AcquirerHeld of i64:
    Contract = 0
    # Functions: fresh cases of a contract, so many; and the makers of the candidates for a contract, inputs and labels.
    Sample = 1
    Fit = 2
    # Lists: the cases, each an input and a label, then what the learner offered last, and the candidate of it in use.
    Cases = 3
    Offered = 4
    Chosen = 5
    # What runs an expert on inputs, and what says whether an answer is right for a label.
    Invoke = 6
    Agree = 7
    # Whether a case has its inputs in a tuple.
    Several = 8
    # What tests a candidate in one go or answers None, or None.
    Examine = 9
    # What is raised for a candidate with another contract.
    Mistaken = 10
    # What a screen asks, `ScreenHeld`, or None.
    Screen = 11

const enum ScreenHeld of i64:
    Cases = 0
    # Functions: what an input is compared by, and whether two labels contradict each other.
    Key = 1
    Separates = 2
    # A dictionary with the number of each input met.
    Numbers = 3

module PythonCases:
    public:
        # The input or the label of a case. The case keeps it.
        def part(cases: py::Object, case: i64, place: isize) -> py::Object error[NumberingError]:
            pair: py::Object = get PySequence_Tuple(try PythonCalls::listed(cases, case)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            # Unpacked as Python would, a case has two parts.
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            try PythonValues::item(pair, place)

        # Puts the values of a sequence behind those of a list, and says how many they are.
        def extended(values: py::Object, more: py::Object) -> i64 error[NumberingError]:
            added: py::Object = get PySequence_Tuple(more) else raise NumberingError.Raised
            defer block:
                Py_DecRef(added)
            for place in 0..<PyTuple_Size(added):
                raise NumberingError.Raised if PyList_Append(values, (try PythonValues::item(added, place))) != 0
            PyTuple_Size(added).i64()

        # Makes a value the only one of a list, which then has it alone.
        def put(values: py::Object, value: py::Object) -> void error[NumberingError]:
            try PythonCalls::append_new(values, value)
            size: i64 = PyList_Size(values).i64()
            raise NumberingError.Raised if PyList_SetSlice(values, 0, (size - 1).isize(), 0) != 0

module PythonAcquiring:
    private:
        def held(caller: py::Object, place: AcquirerHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # The inputs or the labels of the first cases, in a list that is the caller's to let go.
        def column(cases: py::Object, count: i64, place: isize) -> py::Object error[NumberingError]:
            values: py::Object = get PyList_New(0) else raise NumberingError.Raised
            for case in 0..<count:
                raise NumberingError.Raised if PyList_Append(values, (try PythonCases::part(cases, case, place))) != 0
            values

        # The inputs of a case in a tuple that is the caller's to let go.
        def inputs_of(caller: py::Object, case: i64) -> py::Object error[NumberingError]:
            if try PythonCalls::truth(try held(caller, AcquirerHeld.Several)):
                return get PySequence_Tuple(try PythonCases::part((try held(caller, AcquirerHeld.Cases)), case, 0)) else raise NumberingError.Raised
            inputs: py::Object = get PyTuple_New(1) else raise NumberingError.Raised
            _ =
                input: py::Object = try PythonCases::part((try held(caller, AcquirerHeld.Cases)), case, 0)
                Py_IncRef(input)
                raise NumberingError.Raised if PyTuple_SetItem(inputs, 0, input) != 0
            inputs

        # Whether a maker made a candidate, which must be one for the contract.
        def offers(caller: py::Object, candidate: py::Object) -> bool error[NumberingError]:
            return false if Py_IsNone(candidate) != 0
            try agreed(caller, candidate)
            true

        # Refuses a candidate that is made for another contract.
        def agreed(caller: py::Object, candidate: py::Object) -> void error[NumberingError]:
            manifest: py::Object = try PythonCalls::part(candidate, "manifest")
            defer block:
                Py_DecRef(manifest)
            contract: py::Object = try PythonCalls::part(manifest, "contract")
            defer block:
                Py_DecRef(contract)
            same: py::Object = try PythonCalls::equality(contract, (try held(caller, AcquirerHeld.Contract)))
            defer block:
                Py_DecRef(same)
            if not (try PythonCalls::truth(same)):
                try PythonRefusals::refuse(try held(caller, AcquirerHeld.Mistaken))

    public:
        def draw(caller: py::Object, count: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            wanted: py::Object = try PythonCalls::integer(count)
            defer block:
                Py_DecRef(wanted)
            arguments: py::Object[2] = [try held(caller, AcquirerHeld.Contract), wanted]
            came: py::Object = try PythonCalls::applied((try held(caller, AcquirerHeld.Sample)), arguments[:])
            defer block:
                Py_DecRef(came)
            return 0 if Py_IsNone(came) != 0
            try PythonCases::extended((try held(caller, AcquirerHeld.Cases)), came)

        def keep(caller: py::Object, count: i64) -> void error[NumberingError]:
            try PythonCalls::shorten((try held(caller, AcquirerHeld.Cases)), count)

        def fit(caller: py::Object, count: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            inputs: py::Object = try column((try held(caller, AcquirerHeld.Cases)), count, 0)
            defer block:
                Py_DecRef(inputs)
            labels: py::Object = try column((try held(caller, AcquirerHeld.Cases)), count, 1)
            defer block:
                Py_DecRef(labels)
            _ =
                arguments: py::Object[3] = [try held(caller, AcquirerHeld.Contract), inputs, labels]
                try PythonCases::put((try held(caller, AcquirerHeld.Offered)), (try PythonCalls::applied((try held(caller, AcquirerHeld.Fit)), arguments[:])))
            (try PythonCalls::size(try PythonCalls::listed((try held(caller, AcquirerHeld.Offered)), 0))).i64()

        def build(caller: py::Object, rank: i64) -> bool error[NumberingError]:
            candidate: py::Object =
                maker: py::Object = try PythonValues::item((try PythonCalls::listed((try held(caller, AcquirerHeld.Offered)), 0)), rank.isize())
                nothing: py::Object = get PyTuple_New(0) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(nothing)
                get PyObject_CallObject(maker, nothing) else raise NumberingError.Raised
            try PythonCases::put((try held(caller, AcquirerHeld.Chosen)), candidate)
            try offers(caller, candidate)

        def right(caller: py::Object, case: i64) -> bool error[NumberingError]:
            inputs: py::Object = try inputs_of(caller, case)
            defer block:
                Py_DecRef(inputs)
            answer: py::Object = try PythonCalls::said((try held(caller, AcquirerHeld.Invoke)), (try PythonCalls::listed((try held(caller, AcquirerHeld.Chosen)), 0)), inputs)
            defer block:
                Py_DecRef(answer)
            told: py::Object = try PythonCalls::called((try held(caller, AcquirerHeld.Agree)), answer, (try PythonCases::part((try held(caller, AcquirerHeld.Cases)), case, 1)))
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # What the caller's own test of the candidate in use says: a verdict, the cases drawn and those kept.
        def examine(caller: py::Object, plan: TestPlan, room: i64) -> CandidateTest? error[NumberingError] can[Abort.Panic]:
            return null if Py_IsNone(try held(caller, AcquirerHeld.Examine)) != 0
            cases: py::Object = try PythonCalls::integer(plan.cases)
            defer block:
                Py_DecRef(cases)
            most: py::Object = try PythonCalls::integer(plan.most)
            defer block:
                Py_DecRef(most)
            wanted: py::Object = try PythonCalls::integer(room)
            defer block:
                Py_DecRef(wanted)
            arguments: py::Object[4] = [try PythonCalls::listed((try held(caller, AcquirerHeld.Chosen)), 0), cases, most, wanted]
            said: py::Object = try PythonCalls::applied((try held(caller, AcquirerHeld.Examine)), arguments[:])
            defer block:
                Py_DecRef(said)
            return null if Py_IsNone(said) != 0
            verdict: i64 = try PythonValues::whole(try PythonValues::item(said, 0))
            raise NumberingError.Malformed if verdict < 0 or verdict > 2
            kept: i64 = try PythonCases::extended((try held(caller, AcquirerHeld.Cases)), (try PythonValues::item(said, 2)))
            CandidateTest{verdict: TestVerdict.Rejected if verdict == 0 else (TestVerdict.Admitted if verdict == 1 else TestVerdict.Short), drawn: try PythonValues::whole(try PythonValues::item(said, 1)), kept: kept}

        def name(caller: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            manifest: py::Object = try PythonCalls::part((try PythonCalls::listed((try held(caller, AcquirerHeld.Chosen)), 0)), "manifest")
            defer block:
                Py_DecRef(manifest)
            identity: py::Object = try PythonCalls::part(manifest, "module_id")
            defer block:
                Py_DecRef(identity)
            spelled: view[u8] =
                size: mutable isize = 0
                address: uintptr = PyUnicode_AsUTF8AndSize(identity, &size)
                raise NumberingError.Raised if address == 0
                DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast
            spelled.clone()

module PythonScreens:
    public:
        def held(screen: py::Object, place: ScreenHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(screen, place.i64().isize())

        def kind(screen: py::Object, case: i64) -> i64 error[NumberingError]:
            key: py::Object = get PyObject_CallOneArg((try held(screen, ScreenHeld.Key)), (try PythonCases::part((try held(screen, ScreenHeld.Cases)), case, 0))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(key)
            numbers: py::Object = try held(screen, ScreenHeld.Numbers)
            try PythonValues::value_number(key, numbers, PyDict_Size(numbers).i64())

        def apart(screen: py::Object, earlier: i64, later: i64) -> bool error[NumberingError]:
            cases: py::Object = try held(screen, ScreenHeld.Cases)
            told: py::Object = try PythonCalls::called((try held(screen, ScreenHeld.Separates)), (try PythonCases::part(cases, earlier, 1)), (try PythonCases::part(cases, later, 1)))
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

handler static AskedAcquiring(caller: py::Object) for Acquiring:
    def draw(count: i64) -> i64 error[CertificationError]:
        catch PythonAcquiring::draw(caller, count):
            came: came
            error _: raise CertificationError.Stopped

    def keep(count: i64) -> void error[CertificationError]:
        catch PythonAcquiring::keep(caller, count):
            _: return
            error _: raise CertificationError.Stopped

    def fit(count: i64) -> i64 error[CertificationError]:
        catch PythonAcquiring::fit(caller, count):
            offered: offered
            error _: raise CertificationError.Stopped

    def build(rank: i64) -> bool error[CertificationError]:
        catch PythonAcquiring::build(caller, rank):
            made: made
            error _: raise CertificationError.Stopped

    def right(case: i64) -> bool error[CertificationError]:
        catch PythonAcquiring::right(caller, case):
            right: right
            error _: raise CertificationError.Stopped

    def examine(plan: TestPlan, room: i64) -> CandidateTest? error[CertificationError]:
        catch PythonAcquiring::examine(caller, plan, room):
            tested: tested
            error _: raise CertificationError.Stopped

    def name() -> darray[u8] error[CertificationError]:
        catch PythonAcquiring::name(caller):
            name: name
            error _: raise CertificationError.Stopped

handler static AskedScreen(screen: py::Object) for Screening:
    def kind(case: i64) -> i64 error[CertificationError]:
        catch PythonScreens::kind(screen, case):
            number: number
            error _: raise CertificationError.Stopped

    def apart(earlier: i64, later: i64) -> bool error[CertificationError]:
        catch PythonScreens::apart(screen, earlier, later):
            apart: apart
            error _: raise CertificationError.Stopped

# A decision whose level the caller reserved, or else the acquirer's next. The caller keeps what a screen refuses.
handler static Reserved(decision: i64) for AttemptLog:
    def reserve(decisions: i64) -> Reservation error[CertificationError]:
        Reservation{decision: decision if decision >= 0 else decisions, logged: decision >= 0}

    def refused(screen: FeasibilityScreen&) -> void error[CertificationError]:
        return

struct KeptAcquirer:
    memory: owned region
    state: mutable CertifiedAcquirer @memory

struct KeptScreen:
    memory: owned region
    state: mutable FeasibilityScreen @memory

struct AcquiredRow:
    admitted: bool
    # Why nothing was admitted, `RefusalReason`.
    reason: i64

struct ScreenRow:
    cases: i64
    threshold: i64
    pairs: darray[i64]
    level: darray[u8]

def open_acquirer(terms: CertificationTerms, stages: view[i64]) -> KeptAcquirer error[CertificationError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptAcquirer{memory: move memory, state: try CertifiedAcquirers::opened(terms, stages)}

def decide_acquisition(kept: mutable KeptAcquirer&, screen: mutable KeptScreen&, caller: py::Object, decision: i64) -> AcquiredRow error[CertificationError] can[Memory.Allocate, Abort.Panic]:
    asked: py::Object =
        catch PythonValues::item(caller, AcquirerHeld.Screen.i64().isize()):
            asked: asked
            error _: raise CertificationError.Stopped
    can Acquiring with AskedAcquiring(caller):
        can Screening with AskedScreen(asked):
            can AttemptLog with Reserved(decision):
                outcome: Acquired = try CertifiedAcquirers::acquired(&kept.state, &screen.state)
                match outcome:
                    Acquired.Admitted(_, _): return AcquiredRow{admitted: true, reason: -1}
                    Acquired.Refused(reason): return AcquiredRow{admitted: false, reason: reason.i64()}

def acquirer_refused(kept: mutable KeptAcquirer&) -> void:
    _ = CertifiedAcquirers::refused_before(&kept.state)

# The new decisions, the cases drawn, and the refusals known before.
def acquirer_counts(kept: KeptAcquirer&) -> darray[i64] can[Memory.Allocate]:
    [kept.state.decisions, kept.state.labels, kept.state.known]

def acquirer_names(kept: KeptAcquirer&) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
    [KeyTables::key(&kept.state.certified, row).clone() for row in 0..<kept.state.certified.rows.count.i64()]

def open_screen(cases: i64, confidence: f64) -> KeptScreen error[CertificationError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptScreen{memory: move memory, state: try FeasibilityScreens::opened(cases, confidence)}

def no_screen() -> KeptScreen can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptScreen{memory: move memory, state: FeasibilityScreens::none()}

# Screens the caller's cases, for its next decision where `decision` is less than nought.
def screen_cases(kept: mutable KeptScreen&, asked: py::Object, cases: i64, tolerance: f64, decision: i64) -> bool error[CertificationError] can[Memory.Allocate, Abort.Panic]:
    can Screening with AskedScreen(asked):
        return try FeasibilityScreens::screened(&kept.state, cases, tolerance, decision if decision >= 0 else kept.state.decisions)

def screen_counts(kept: KeptScreen&) -> darray[i64] can[Memory.Allocate]:
    [kept.state.decisions, kept.state.rejections]

# What the last screening found. It has no cases where there was none.
def screen_result(kept: KeptScreen&) -> ScreenRow can[Memory.Allocate, Abort.Panic]:
    ScreenRow{cases: kept.state.last.cases, threshold: kept.state.last.threshold, pairs: kept.state.last.pairs.clone(), level: FeasibilityScreens::level_text(kept.state.confidence, kept.state.last.decision)}
