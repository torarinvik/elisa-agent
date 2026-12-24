"""
Askers of a Python caller whose classes state something of their own: what askings are worth, which are to be tried, what is
recorded or promised, or how far sources are trusted (THEORY §76.13 to §76.23). Their methods are asked where the books would
be, and what is done with the answers is the same.
"""
include "./python_asking.elisa.inc"

extern PyObject_CallNoArgs(function: py::Object) -> py::Object?
extern PyObject_RichCompareBool(left: py::Object, right: py::Object, operation: i32) -> i32

# Where an inquiry stands and what it goes by. `learning` and `promise` are None where there is none, `open` maps each open asking
# to its request, `askings` has them in order, and `served` has the asking that led here or nothing.
struct DecidingObjects:
    worth: py::Object
    learning: py::Object
    promise: py::Object
    place: py::Object
    open: py::Object
    askings: py::Object
    served: py::Object

# An asking that was served, where it was made and where it led.
struct RecordingObjects:
    learning: py::Object
    place: py::Object
    asking: py::Object
    later: py::Object

module PythonMethods:
    private:
        const Equal: i32 = 2

        def real(number: f64) -> py::Object error[NumberingError]:
            get PyFloat_FromDouble(number) else raise NumberingError.Raised

    public:
        def none(value: py::Object) -> bool:
            Py_IsNone(value) != 0

        # What a method answers, which is the caller's to let go.
        def answered(object: py::Object, name: cstr, arguments: view[py::Object]) -> py::Object error[NumberingError] can[Abort.Panic]:
            method: py::Object = try PythonCalls::part(object, name)
            defer block:
                Py_DecRef(method)
            try PythonCalls::applied(method, arguments)

        def done(object: py::Object, name: cstr, arguments: view[py::Object]) -> void error[NumberingError] can[Abort.Panic]:
            Py_DecRef(try answered(object, name, arguments))

        # Calls a method that takes nothing.
        def run(object: py::Object, name: cstr) -> void error[NumberingError]:
            method: py::Object = try PythonCalls::part(object, name)
            defer block:
                Py_DecRef(method)
            Py_DecRef(get PyObject_CallNoArgs(method) else raise NumberingError.Raised)

        def number(object: py::Object, name: cstr, arguments: view[py::Object]) -> f64 error[NumberingError] can[Abort.Panic]:
            answer: py::Object = try answered(object, name, arguments)
            defer block:
                Py_DecRef(answer)
            try real_of(answer)

        def real_of(value: py::Object) -> f64 error[NumberingError]:
            read: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if read == -1.0 and PyErr_Occurred() != null
            read

        # The same of a method that is asked for a place and a chance there, and for a third thing where one is given.
        def answered_at(object: py::Object, name: cstr, place: py::Object, chance: f64, third: py::Object?) -> py::Object error[NumberingError] can[Abort.Panic]:
            stated: py::Object = try real(chance)
            defer block:
                Py_DecRef(stated)
            if third is given:
                return try answered(object, name, [place, stated, given][:])
            try answered(object, name, [place, stated][:])

        def number_at(object: py::Object, name: cstr, place: py::Object, chance: f64, third: py::Object?) -> f64 error[NumberingError] can[Abort.Panic]:
            answer: py::Object = try answered_at(object, name, place, chance, third)
            defer block:
                Py_DecRef(answer)
            try real_of(answer)

        def truth_at(object: py::Object, name: cstr, place: py::Object, chance: f64, third: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            answer: py::Object = try answered_at(object, name, place, chance, third)
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

        # The same of a method of the record that a learning keeps.
        def number_of_record(learning: py::Object, name: cstr, place: py::Object, chance: f64, asking: py::Object?) -> f64 error[NumberingError] can[Abort.Panic]:
            record: py::Object = try PythonCalls::part(learning, "askings")
            defer block:
                Py_DecRef(record)
            try number_at(record, name, place, chance, asking)

        def told(object: py::Object, name: cstr, share: f64) -> void error[NumberingError] can[Abort.Panic]:
            stated: py::Object = try real(share)
            defer block:
                Py_DecRef(stated)
            try done(object, name, [stated][:])

        # The place of a value among those of a tuple, or -1.
        def place_among(values: py::Object, value: py::Object) -> i64 error[NumberingError]:
            for at in 0..<PyTuple_Size(values):
                same: i32 = PyObject_RichCompareBool(try PythonValues::item(values, at), value, Equal)
                raise NumberingError.Raised if same < 0
                return at.i64() if same > 0
            -1

        # What an asking is worth to a class of the caller, or not a number where it has no word on it.
        def worth_of(worth: py::Object, place: py::Object, chance: f64, asking: py::Object) -> f64 error[NumberingError] can[Abort.Panic]:
            answer: py::Object = try answered_at(worth, "of", place, chance, asking)
            defer block:
                Py_DecRef(answer)
            0.0 / 0.0 if none(answer) else try real_of(answer)

        # The offer of a class of the caller, by the place of the asking in a tuple. An asking that is not there is at -2.
        def offered(worth: py::Object, place: py::Object, chance: f64, open: py::Object, askings: py::Object) -> AskingTaken error[NumberingError] can[Abort.Panic]:
            answer: py::Object = try answered_at(worth, "offer", place, chance, open)
            defer block:
                Py_DecRef(answer)
            return AskingTaken{choice: -1, worth: 0.0} if none(answer)
            pair: py::Object = get PySequence_Tuple(answer) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            stated: f64 = try real_of(try PythonValues::item(pair, 0))
            choice: i64 = try place_among(askings, try PythonValues::item(pair, 1))
            AskingTaken{choice: choice if choice >= 0 else -2, worth: stated}

        def noted(asked: RecordingObjects, before: f64, after: f64) -> void error[NumberingError] can[Abort.Panic]:
            record: py::Object = try PythonCalls::part(asked.learning, "askings")
            defer block:
                Py_DecRef(record)
            stated: py::Object = try real(before)
            defer block:
                Py_DecRef(stated)
            later: py::Object = try real(after)
            defer block:
                Py_DecRef(later)
            try done(record, "note", [asked.place, stated, asked.asking, asked.later, later][:])

        def judged(asked: RecordingObjects, chance: f64, paid: f64) -> void error[NumberingError] can[Abort.Panic]:
            record: py::Object = try PythonCalls::part(asked.learning, "askings")
            defer block:
                Py_DecRef(record)
            share: py::Object = try real(paid)
            defer block:
                Py_DecRef(share)
            Py_DecRef(try answered_at(record, "judged", asked.later, chance, share))

        def named(trust: py::Object, passed: py::Object, at: usize, answer: i64) -> void error[NumberingError] can[Abort.Panic]:
            number: py::Object = try PythonCalls::integer(answer)
            defer block:
                Py_DecRef(number)
            try done(trust, "note", [(try PythonCalls::listed(passed, at.i64())), number][:])

        def trusted(trust: py::Object, said: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            answer: py::Object = try answered(trust, "chances", [said][:])
            defer block:
                Py_DecRef(answer)
            chances: py::Object = get PySequence_Tuple(answer) else raise NumberingError.Raised
            defer block:
                Py_DecRef(chances)
            for at in 0..<PyTuple_Size(chances) |read: darray[f64] = []| -> read:
                read.push(try real_of(try PythonValues::item(chances, at)))

# What the options at a place are worth to a class of the caller. The scatter is that of the record.
handler static CallersOptions(worths: AskingWorths&, book: AskingBook&, worth: py::Object, place: py::Object, chance: f64, askings: py::Object) for OptionWorths:
    def worth(at: usize, option: i64) -> f64 error[AskingError]:
        asking: py::Object = try PythonValues::item(askings, at.isize()) else raise AskingError.Stopped
        try PythonMethods::worth_of(worth, place, chance, asking) else raise AskingError.Stopped

    def scatter(option: i64) -> f64 error[AskingError]:
        try AskingValues::scatter(worths, book, chance, option)

    def answer() -> f64 error[AskingError]:
        try PythonMethods::number_at(worth, "answer", place, chance, null) else raise AskingError.Stopped

handler static CallersCounts(record: py::Object, place: py::Object, chance: f64, asking: py::Object) for AskingCounts:
    def visits() -> f64 error[AskingError]:
        try PythonMethods::number_at(record, "visits", place, chance, null) else raise AskingError.Stopped

    def times() -> f64 error[AskingError]:
        try PythonMethods::number_at(record, "seen", place, chance, asking) else raise AskingError.Stopped

handler static CallersBooks(asked: DecidingObjects) for AskerBooks:
    def untried(stand: AskingStand, open: view[i64], place: usize) -> bool error[AskingError]:
        asking: py::Object = try PythonValues::item(asked.askings, place.isize()) else raise AskingError.Stopped
        try PythonMethods::truth_at(asked.learning, "untried", asked.place, stand.chance, asking) else raise AskingError.Stopped

    def times(stand: AskingStand, open: view[i64], place: usize) -> f64 error[AskingError]:
        asking: py::Object = try PythonValues::item(asked.askings, place.isize()) else raise AskingError.Stopped
        try PythonMethods::number_of_record(asked.learning, "seen", asked.place, stand.chance, asking) else raise AskingError.Stopped

    # The class is asked at every step, also where an asking is to be tried.
    def offer(stand: AskingStand, open: view[i64], tried: bool) -> AskingTaken error[AskingError]:
        offer: AskingTaken = try PythonMethods::offered(asked.worth, asked.place, stand.chance, asked.open, asked.askings) else raise AskingError.Stopped
        raise AskingError.Unrecorded if offer.choice < -1
        offer

    def answer(stand: AskingStand) -> f64 error[AskingError]:
        try PythonMethods::number_at(asked.worth, "answer", asked.place, stand.chance, null) else raise AskingError.Stopped

    def had(stand: AskingStand) -> f64 error[AskingError]:
        return 0.0 if PythonMethods::none(asked.promise)
        try PythonMethods::number_at(asked.worth, "had", asked.place, stand.chance, null) else raise AskingError.Stopped

    def promised(share: f64) -> void error[AskingError]:
        return if PythonMethods::none(asked.promise)
        try PythonMethods::told(asked.promise, "begun", share) else raise AskingError.Stopped

    def left_out() -> void error[AskingError]:
        return if PythonMethods::none(asked.promise)
        try PythonMethods::run(asked.promise, "void") else raise AskingError.Stopped

    def charged(recorded: f64) -> f64 error[AskingError]:
        return 0.0 if PythonMethods::none(asked.promise) or PyTuple_Size(asked.served) == 0
        asking: py::Object = try PythonValues::item(asked.served, 0) else raise AskingError.Stopped
        try PythonMethods::number(asked.worth, "charged", [asking][:]) else raise AskingError.Stopped

    def held(share: f64) -> void error[AskingError]:
        return if PythonMethods::none(asked.promise)
        try PythonMethods::told(asked.promise, "holds", share) else raise AskingError.Stopped

handler static CallersRecords(asked: RecordingObjects) for AskerRecords:
    def noted(served: ServedAsking, before: f64, after: f64) -> void error[AskingError]:
        try PythonMethods::noted(asked, before, after) else raise AskingError.Stopped

    def judged(place: i64, chance: f64, paid: f64) -> void error[AskingError]:
        try PythonMethods::judged(asked, chance, paid) else raise AskingError.Stopped

    def made(asking: i64) -> void error[AskingError]:
        try PythonMethods::done(asked.learning, "made", [asked.asking][:]) else raise AskingError.Stopped

# `passed` lists what the sources said at each place so far, and `said` is what they say now.
handler static CallersTrust(trust: py::Object, passed: py::Object, said: py::Object) for AskerTrust:
    def named(words: SourceWords, at: usize, answer: i64) -> void error[TrustError]:
        try PythonMethods::named(trust, passed, at, answer) else raise TrustError.Stopped

    def chances(words: SourceWords) -> darray[f64] error[TrustError]:
        try PythonMethods::trusted(trust, said) else raise TrustError.Stopped

module PythonWorths:
    private:
        # The numbers of things are the caller's here, and the inquiry goes by their places.
        const Unnumbered: ServedAsking = ServedAsking{place: 0, asking: 0, later: 0}

        def stand(caller: py::Object, place: py::Object, chance: f64) -> AskingStand error[AskerError]:
            AskingStand{place: try PythonAskers::place(caller, place), chance: chance, stated: chance}

        def offer_there(worths: AskingWorths&, book: AskingBook&, worth: py::Object, at: AskingStand, place: py::Object, askings: py::Object, open: view[i64]) -> AskingTaken error[AskingError] can[Memory.Allocate, Abort.Panic]:
            can OptionWorths with CallersOptions(worths, book, worth, place, at.chance, askings):
                return try AskingValues::offer_by(worths, book, at, open)

        def worth_there(worths: AskingWorths&, book: AskingBook&, worth: py::Object, at: AskingStand, place: py::Object, asking: i64) -> f64 error[AskingError] can[Abort.Panic]:
            can OptionWorths with CallersOptions(worths, book, worth, place, at.chance, place):
                return try AskingValues::of_by(worths, book, at, asking)

        def had_there(worths: AskingWorths&, book: AskingBook&, worth: py::Object, at: AskingStand, place: py::Object, askings: py::Object, open: view[i64]) -> f64 error[AskingError] can[Abort.Panic]:
            offer: AskingTaken = try PythonMethods::offered(worth, place, at.chance, askings, askings) else raise AskingError.Stopped
            answered: f64 = try PythonMethods::number_at(worth, "answer", place, at.chance, null) else raise AskingError.Stopped
            return answered if offer.choice == -1 or offer.worth <= answered
            raise AskingError.Unrecorded if offer.choice < 0
            try AskingValues::following(worths, book, at, open[offer.choice], offer.worth, answered)

        def untried_there(learning: AskingLearning&, record: py::Object, place: py::Object, chance: f64, asking: py::Object, number: i64) -> bool error[AskingError] can[Abort.Panic]:
            can AskingCounts with CallersCounts(record, place, chance, asking):
                return try AskingLearnings::untried_by(learning, number)

        def decided(inquiry: mutable UnsureInquiry&, asked: DecidingObjects, here: UnsurePlace, shown: mutable view[f64]) -> UnsureChoice error[AskingError] can[Memory.Allocate, Abort.Panic]:
            can AskerBooks with CallersBooks(asked):
                return try UnsureInquiries::decide_by(inquiry, here, shown)

        def recorded(inquiry: UnsureInquiry&, asked: RecordingObjects, chances: view[f64]) -> void error[AskingError] can[Abort.Panic]:
            can AskerRecords with CallersRecords(asked):
                return try UnsureInquiries::arrive_by(inquiry, Unnumbered, chances)

        def ended(inquiry: UnsureInquiry&, asked: RecordingObjects, paid: f64) -> void error[AskingError] can[Abort.Panic]:
            can AskerRecords with CallersRecords(asked):
                return try UnsureInquiries::end_by(inquiry, Unnumbered, paid)

        def believed(inquiry: mutable UnsureInquiry&, trust: py::Object, passed: py::Object, said: py::Object, named: view[f64]?) -> darray[f64] error[TrustError] can[Memory.Allocate, Abort.Panic]:
            # The inquiry keeps no words, which the caller has.
            sources: darray[i64] = []
            words: darray[f64] = []
            can AskerTrust with CallersTrust(trust, passed, said):
                return try UnsureInquiries::heard_by(inquiry, SourceWords{sources: sources[:], words: words[:], answers: 0}, named)

    public:
        # What an asking is worth, or not a number, where a class of the caller says what answering is had at.
        def worth_beside(worths: AskingWorths&, book: AskingBook&, caller: py::Object, place: py::Object, chance: f64, worth: py::Object, asking: py::Object) -> f64 error[AskerError] can[Abort.Panic]:
            at: AskingStand = try stand(caller, place, chance)
            catch worth_there(worths, book, worth, at, place, (try PythonAskers::asking(caller, asking))):
                found: found
                error reason: raise PythonAskers::stated(reason)

        # The offer among askings in a tuple, where a class of the caller says what each is worth.
        def offer_by(worths: AskingWorths&, book: AskingBook&, caller: py::Object, place: py::Object, chance: f64, worth: py::Object, askings: py::Object) -> AskingTaken error[AskerError] can[Memory.Allocate, Abort.Panic]:
            at: AskingStand = try stand(caller, place, chance)
            open: darray[i64] = try PythonAskers::askings(caller, askings)
            catch offer_there(worths, book, worth, at, place, askings, open[:]):
                taken: taken
                error reason: raise PythonAskers::stated(reason)

        # What is had by the rule where a class of the caller makes the offer or says what answering is had at.
        def had_by(worths: AskingWorths&, book: AskingBook&, caller: py::Object, place: py::Object, chance: f64, worth: py::Object) -> f64 error[AskerError] can[Memory.Allocate, Abort.Panic]:
            at: AskingStand = try stand(caller, place, chance)
            open: darray[i64] = AskingValues::askings_at(worths, book, at.place)
            askings: py::Object = try PythonAskers::named_askings(caller, open[:]) else raise AskerError.Raised
            defer block:
                Py_DecRef(askings)
            catch had_there(worths, book, worth, at, place, askings, open[:]):
                had: had
                error reason: raise PythonAskers::stated(reason)

        # Whether an asking is to be tried by the counts of a record of the caller's class.
        def is_untried_by(learning: AskingLearning&, caller: py::Object, record: py::Object, place: py::Object, chance: f64, asking: py::Object) -> bool error[AskerError] can[Abort.Panic]:
            catch untried_there(learning, record, place, chance, asking, (try PythonAskers::asking(caller, asking))):
                untried: untried
                error reason: raise PythonAskers::stated(reason)

        # Decides by the methods of the caller's objects.
        def decide_by(inquiry: mutable UnsureInquiry&, worth: py::Object, learning: py::Object, promise: py::Object, place: py::Object, open: py::Object, askings: py::Object, served: py::Object, namer: i64, chances: view[f64], readings: view[f64], shown: mutable view[f64]) -> UnsureChoice error[AskerError] can[Memory.Allocate, Abort.Panic]:
            places: darray[i64] = [at.i64() for at in 0..<PyTuple_Size(askings)]
            asked: DecidingObjects = DecidingObjects{worth: worth, learning: learning, promise: promise, place: place, open: open, askings: askings, served: served}
            catch decided(inquiry, asked, UnsurePlace{place: 0, chances: chances, readings: readings, open: places[:], namer: namer, charge: 0.0}, shown):
                choice: choice
                error reason: raise PythonAskers::stated(reason)

        def arrive_by(inquiry: UnsureInquiry&, learning: py::Object, place: py::Object, asking: py::Object, later: py::Object, chances: view[f64]) -> void error[AskerError] can[Abort.Panic]:
            catch recorded(inquiry, RecordingObjects{learning: learning, place: place, asking: asking, later: later}, chances):
                _: return
                error reason: raise PythonAskers::stated(reason)

        def end_by(inquiry: UnsureInquiry&, learning: py::Object, place: py::Object, asking: py::Object, later: py::Object, paid: f64) -> void error[AskerError] can[Abort.Panic]:
            catch ended(inquiry, RecordingObjects{learning: learning, place: place, asking: asking, later: later}, paid):
                _: return
                error reason: raise PythonAskers::stated(reason)

        # `named` has what the namer says that was just served, in a tuple, or nothing.
        def hear_by(inquiry: mutable UnsureInquiry&, trust: py::Object, passed: py::Object, said: py::Object, named: py::Object) -> darray[f64] error[AskerError] can[Memory.Allocate, Abort.Panic]:
            words: darray[f64] = try PythonAskers::words(named)
            catch believed(inquiry, trust, passed, said, (words[:] if words.count > 0 else null)):
                chances: chances
                error reason: raise PythonAskers::believed(reason)

        # How the chance of the answer that was held changed, or nothing where that can't be said.
        def held_change(inquiry: UnsureInquiry&, chances: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            change: HeldChange = get UnsureInquiries::changed(inquiry, chances) else return []
            [change.before, change.after]
