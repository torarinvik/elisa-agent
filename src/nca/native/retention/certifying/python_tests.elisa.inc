"""A test of a fixed candidate on cases that a Python caller's functions draw and judge."""
include "./python_acquisition.elisa.inc"

# What the tuple of such a caller holds.
const enum TesterHeld of i64:
    # Functions: draws so many cases or gives None, and says whether the candidate is right in a case.
    Sample = 0
    Agree = 1
    # Lists: the cases of the batch in use, and the first cases of all whole batches.
    Batch = 2
    Retained = 3

module PythonTests:
    private:
        def held(caller: py::Object, place: TesterHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

    public:
        # Puts the next batch in the place of the one before, and keeps of a whole one what there is room for.
        def draw(caller: py::Object, count: i64, room: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            wanted: py::Object = try PythonCalls::integer(count)
            defer block:
                Py_DecRef(wanted)
            arguments: py::Object[1] = [wanted]
            came: py::Object = try PythonCalls::applied((try held(caller, TesterHeld.Sample)), arguments[:])
            defer block:
                Py_DecRef(came)
            return 0 if Py_IsNone(came) != 0
            cases: i64 =
                batch: py::Object = try held(caller, TesterHeld.Batch)
                try PythonCalls::shorten(batch, 0)
                try PythonCases::extended(batch, came)
            if cases == count:
                retained: py::Object = try held(caller, TesterHeld.Retained)
                _ = try PythonCases::extended(retained, came) if PyList_Size(retained).i64() < room else 0
                try PythonCalls::shorten(retained, room)
            cases

        def right(caller: py::Object, place: i64) -> bool error[NumberingError] can[Abort.Panic]:
            case: py::Object[1] = [try PythonCalls::listed((try held(caller, TesterHeld.Batch)), place)]
            told: py::Object = try PythonCalls::applied((try held(caller, TesterHeld.Agree)), case[:])
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

# `first` is the first case of the batch in use and `next` the one after its last.
handler static AskedTester(caller: py::Object, room: i64, first: mutable i64&, next: mutable i64&) for TestedCases:
    def draw(count: i64) -> i64 error[CertificationError]:
        catch PythonTests::draw(caller, count, room):
            came:
                first <- next
                next <- next + came
                came
            error _: raise CertificationError.Stopped

    def right(case: i64) -> bool error[CertificationError]:
        catch PythonTests::right(caller, case - first):
            right: right
            error _: raise CertificationError.Stopped

# Tests with `caller` (`TesterHeld`), which gets at most `room` cases of whole batches.
def test_cases(caller: py::Object, cases: i64, most: i64, batch_limit: i64, room: i64) -> TestOutcome error[CertificationError] can[Abort.Panic]:
    first: mutable i64 = 0
    next: mutable i64 = 0
    can TestedCases with AskedTester(caller, room, &first, &next):
        return try CandidateTests::tested(TestPlan{cases: cases, most: most}, batch_limit)
