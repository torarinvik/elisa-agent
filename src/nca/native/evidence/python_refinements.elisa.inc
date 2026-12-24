"""Rounds of refinement for the runs of a Python caller, whose ledgers say what each risked."""
include "../credit/python_refusals.elisa.inc"
include "../public/evidence/refinement_rounds.elisa"

extern PyFloat_AsDouble(value: py::Object) -> f64

# What the tuple of a caller holds for its runs.
const enum RefiningHeld of i64:
    # Runs the cases of a list, and puts the ledger of each in its place.
    Run = 0
    # Gives a key for the expert and the inputs of an entry in a ledger, or None where the expert cannot do better.
    Subject = 1
    # Has the expert of an entry do better, or answers false.
    Refine = 2
    # The kind of error and the text for a limit that is none.
    Setting = 3

module PythonRefinements:
    private:
        # A caller sets no limit: its experts can do better only so often (THEORY §33.3).
        const Rounds: i64 = 9223372036854775807
        # What a case has after its function raised, so that nothing more is asked about it.
        const Nothing: RiskLedger = RiskLedger{charge: 0.0, unreported: 1}

        # What a caller has: its functions, a ledger for each case, and a dictionary with the numbers of the keys it gave.
        struct RunsHeld:
            caller: py::Object
            ledgers: py::Object
            keys: py::Object

        def held(runs: RunsHeld, place: RefiningHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(runs.caller, place.i64().isize())

        def real(value: py::Object) -> f64 error[NumberingError]:
            found: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if found == -1.0 and PyErr_Occurred() != null
            found

        # Whether a function of the caller's has raised. After that nothing more is asked, and no answer is used.
        def has_raised() -> bool:
            PyErr_Occurred() != null

        def ran(runs: RunsHeld, cases: view[i64]) -> bool error[NumberingError]:
            numbers: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(numbers)
            for case in cases:
                try PythonCalls::append_new(numbers, try PythonCalls::integer(case))
            Py_DecRef(get PyObject_CallOneArg((try held(runs, RefiningHeld.Run)), numbers) else raise NumberingError.Raised)
            true

        # A case's ledger.
        def ledger_of(runs: RunsHeld, case: i64) -> RiskLedger error[NumberingError]:
            ledger: py::Object = try PythonCalls::listed(runs.ledgers, case)
            unreported: py::Object = try PythonCalls::part(ledger, "uncertified")
            defer block:
                Py_DecRef(unreported)
            charge: py::Object = try PythonCalls::part(ledger, "charge")
            defer block:
                Py_DecRef(charge)
            RiskLedger{charge: try real(charge), unreported: PyList_Size(unreported).i64()}

        # The entries of a case's ledger, a list that lives as long as the ledger.
        def entries(runs: RunsHeld, case: i64) -> py::Object error[NumberingError]:
            entries: py::Object = try PythonCalls::part((try PythonCalls::listed(runs.ledgers, case)), "entries")
            Py_DecRef(entries)
            entries

        def entry(runs: RunsHeld, case: i64, answer: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed(try entries(runs, case), answer)

        def number_of(runs: RunsHeld, case: i64, answer: i64) -> i64? error[NumberingError]:
            key: py::Object = get PyObject_CallOneArg((try held(runs, RefiningHeld.Subject)), try entry(runs, case, answer)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(key)
            if Py_IsNone(key) != 0:
                null
            else:
                try PythonValues::value_number(key, runs.keys, PyDict_Size(runs.keys).i64())

        def improved(runs: RunsHeld, case: i64, answer: i64) -> bool error[NumberingError]:
            helped: py::Object = get PyObject_CallOneArg((try held(runs, RefiningHeld.Refine)), try entry(runs, case, answer)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(helped)
            try PythonCalls::truth(helped)

        handler static LedgerRuns(runs: RunsHeld) for RefinableRuns:
            def run(cases: view[i64]) -> bool:
                return false if has_raised()
                catch ran(runs, cases):
                    done: done
                    error _: false

            def ledger(case: i64) -> RiskLedger:
                return Nothing if has_raised()
                catch ledger_of(runs, case):
                    ledger: ledger
                    error _: Nothing

            def report_count(case: i64) -> i64:
                return 0 if has_raised()
                catch entries(runs, case):
                    entries: PyList_Size(entries).i64()
                    error _: 0

            def report(case: i64, answer: i64) -> f64:
                return 0.0 if has_raised()
                catch reported(runs, case, answer):
                    report: report
                    error _: 0.0

            def subject(case: i64, answer: i64) -> i64?:
                return null if has_raised()
                catch number_of(runs, case, answer):
                    number: number
                    error _: null

            def refine(case: i64, answer: i64) -> bool:
                return false if has_raised()
                catch improved(runs, case, answer):
                    helped: helped
                    error _: false

        def reported(runs: RunsHeld, case: i64, answer: i64) -> f64 error[NumberingError]:
            try real(try PythonValues::item(try entry(runs, case, answer), 2))

        def settled(runs: RunsHeld, limit: f64) -> RefinedRounds error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            can RefinableRuns with LedgerRuns(runs):
                return try RefinementRounds::settled(PyList_Size(runs.ledgers).i64(), limit, Rounds)

    public:
        # Runs a case for each ledger of a list until it is charged `limit` at most or nobody can do better, and gives how many
        # rounds that took. `caller` is as `RefiningHeld` says.
        def refine(caller: py::Object, ledgers: py::Object, limit: f64) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            keys: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(keys)
            catch settled(RunsHeld{caller: caller, ledgers: ledgers, keys: keys}, limit):
                found:
                    raise NumberingError.Raised if has_raised()
                    found.rounds
                error _:
                    try PythonRefusals::refuse(try PythonValues::item(caller, RefiningHeld.Setting.i64().isize()))
                    raise NumberingError.Raised
