"""Looking ahead and passing a skill along for a Python caller, whose situations, lessons and learners are its own objects."""
include "./ahead.elisa.inc"
include "./lessons.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyObject_CallNoArgs(function: py::Object) -> py::Object?

# What the tuple of a caller holds who looks ahead: what rules an action out, what follows one, the options of a situation, a
# list of the situations and one of the actions open in each, a tuple for each level.
const enum AheadHeld of i64:
    Bad = 0
    Follow = 1
    Options = 2
    Situations = 3
    Actions = 4

# What the tuple of a caller holds who teaches: what plays a run, what keeps a lesson, what is called when a run has ended or
# nothing, and a list for the lessons of the last run.
const enum LessonHeld of i64:
    Run = 0
    Keep = 1
    After = 2
    Lessons = 3

module PythonAhead:
    private:
        def held(caller: py::Object, place: AheadHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # What a function of the caller says of an action at a level.
        def said(caller: py::Object, function: AheadHeld, level: i64, action: i64) -> py::Object error[NumberingError]:
            open: py::Object = try PythonCalls::listed((try held(caller, AheadHeld.Actions)), level)
            situation: py::Object = try PythonCalls::listed((try held(caller, AheadHeld.Situations)), level)
            try PythonCalls::called((try held(caller, function)), situation, (try PythonValues::item(open, action.isize())))

        # Puts a value at a level of a list, in the place of what was there and after it.
        def put(values: py::Object, level: i64, value: py::Object) -> void error[NumberingError]:
            try PythonCalls::shorten(values, level)
            raise NumberingError.Raised if PyList_Append(values, value) != 0

    public:
        def ruled_out(caller: py::Object, level: i64, action: i64) -> i64 error[NumberingError]:
            answer: py::Object = try said(caller, AheadHeld.Bad, level, action)
            defer block:
                Py_DecRef(answer)
            bad: bool = try PythonCalls::truth(answer)
            1 if bad else 0

        def follow(caller: py::Object, level: i64, action: i64) -> i64 error[NumberingError]:
            after: py::Object = try said(caller, AheadHeld.Follow, level, action)
            defer block:
                Py_DecRef(after)
            return 0 if Py_IsNone(after) != 0
            try put((try held(caller, AheadHeld.Situations)), level + 1, after)
            1

        def options(caller: py::Object, level: i64) -> i64 error[NumberingError]:
            given: py::Object = get PyObject_CallOneArg((try held(caller, AheadHeld.Options)), (try PythonCalls::listed((try held(caller, AheadHeld.Situations)), level))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            open: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(open)
            try put((try held(caller, AheadHeld.Actions)), level, open)
            PyTuple_Size(open).i64()

module PythonLessons:
    private:
        def held(caller: py::Object, place: LessonHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # Puts lessons as a tuple in the place of those that a list has, and gives their number.
        def hold(lessons: py::Object, given: py::Object) -> i64 error[NumberingError]:
            try PythonCalls::shorten(lessons, 0)
            try PythonCalls::append_new(lessons, (get PySequence_Tuple(given) else raise NumberingError.Raised))
            PyTuple_Size(try PythonCalls::listed(lessons, 0)).i64()

        # Calls a function that takes nothing and whose answer says nothing.
        def call(function: py::Object) -> void error[NumberingError]:
            answer: py::Object = get PyObject_CallNoArgs(function) else raise NumberingError.Raised
            Py_DecRef(answer)

    public:
        def play(caller: py::Object, run: mutable PlayedRun&) -> void error[NumberingError]:
            given: py::Object = get PyObject_CallNoArgs(try held(caller, LessonHeld.Run)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            pair: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            run.lessons <- try hold((try held(caller, LessonHeld.Lessons)), (try PythonValues::item(pair, 0)))
            run.paid <- try PythonCalls::truth(try PythonValues::item(pair, 1))

        def keep(caller: py::Object, lesson: i64) -> void error[NumberingError]:
            lessons: py::Object = try PythonCalls::listed((try held(caller, LessonHeld.Lessons)), 0)
            answer: py::Object = get PyObject_CallOneArg((try held(caller, LessonHeld.Keep)), (try PythonValues::item(lessons, lesson.isize()))) else raise NumberingError.Raised
            Py_DecRef(answer)

        def ended(caller: py::Object) -> void error[NumberingError]:
            return if Py_IsNone(try held(caller, LessonHeld.After)) != 0
            try call(try held(caller, LessonHeld.After))

        # Has the last learner of a list teach another, which is added.
        def teach(taught_by: py::Object, learners: py::Object) -> void error[NumberingError]:
            pupil: py::Object = get PyObject_CallOneArg(taught_by, (try PythonCalls::listed(learners, PyList_Size(learners).i64() - 1))) else raise NumberingError.Raised
            try PythonCalls::append_new(learners, pupil)

handler static AheadPython(caller: py::Object) for AheadCaller:
    def ruled_out(level: i64, action: i64) -> i64:
        catch PythonAhead::ruled_out(caller, level, action):
            answer: answer
            error _: -1

    def follow(level: i64, action: i64) -> i64:
        catch PythonAhead::follow(caller, level, action):
            answer: answer
            error _: -1

    def options(level: i64) -> i64:
        catch PythonAhead::options(caller, level):
            answer: answer
            error _: -1

handler static LessonsPython(caller: py::Object) for LessonCaller:
    def play(run: mutable PlayedRun&) -> i64:
        catch PythonLessons::play(caller, run):
            _: 0
            error _: -1

    def keep(lesson: i64) -> i64:
        catch PythonLessons::keep(caller, lesson):
            _: 0
            error _: -1

    def ended() -> i64:
        catch PythonLessons::ended(caller):
            _: 0
            error _: -1

handler static PupilsPython(taught_by: py::Object, learners: py::Object) for PupilCaller:
    def teach(link: i64) -> i64:
        catch PythonLessons::teach(taught_by, learners):
            _: 0
            error _: -1
