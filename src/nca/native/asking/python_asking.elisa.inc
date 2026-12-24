"""
Askings of a Python caller (THEORY §76.13 to §76.23), whose places, askings and sources have the numbers that dictionaries of
the caller hold. Those that Python calls equal are one.
"""
include "./inquiring.elisa.inc"
include "../credit/calls.elisa.inc"
include "std:python_rows.elisa"

extern PyErr_Clear() -> void
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyDict_Next(value: py::Object, place: mutable isize&, key: mutable py::Object&, item: mutable py::Object&) -> i32

# What the tuple of a caller holds who has a record of askings, or sources. Each kind of thing has a dictionary of numbers and
# after it a list of what they number.
const enum AskersHeld of i64:
    Places = 0
    Askings = 2

error AskerError:
    # Python has the error to raise.
    Raised
    # Numbers do not belong together, or one is out of range.
    Shape
    Setting
    # An asking that was recorded has no charge.
    Charge
    # An asking that the caller offers is not open, or was never recorded where the record is to say what comes of it.
    Unrecorded
    # The words of sources are not of the same answers, or none was named.
    Words
    # No weights fit the names.
    Unfit

# Which number of an asking a dictionary gives.
const enum AskingShare of i64:
    Charge = 0
    Tries = 1
    Limit = 2
    Price = 3

module PythonAskers:
    private:
        # The number of a thing, which is the next one where it had none.
        def numbered(caller: py::Object, kind: AskersHeld, value: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try PythonValues::item(caller, kind.i64().isize())
            things: py::Object = try PythonValues::item(caller, kind.i64().isize() + 1)
            try PythonCalls::numbered(value, numbers, things)

        # The number of a thing, or -1 where it has none.
        def known(caller: py::Object, kind: AskersHeld, value: py::Object) -> i64 error[NumberingError]:
            found: i64 =
                numbers: py::Object = try PythonValues::item(caller, kind.i64().isize())
                try PythonValues::number_held(numbers, value)
            found if found >= 0 else -1

        def number(value: py::Object) -> f64 error[NumberingError]:
            read: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if read == -1.0 and PyErr_Occurred() != null
            read

        def each_known(caller: py::Object, askings: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(askings) |numbers: darray[i64] = []| -> numbers:
                numbers.push(try known(caller, AskersHeld.Askings, (try PythonValues::item(askings, at))))

        # Adds what one source says, and gives how many numbers these are.
        def add_word(word: py::Object, words: mutable darray[f64]&) -> usize error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: py::Object = get PySequence_Tuple(word) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            count: usize = PyTuple_Size(items).usize()
            words.resize(words.count + count)
            try fill(items, words[words.count - count:])
            count

        def fill(items: py::Object, words: mutable view[f64]) -> void error[NumberingError] can[Abort.Panic]:
            return if PythonRows::column(items, words)
            for at in 0..<words.len |words|:
                words[at] <- try number(try PythonValues::item(items, at.isize()))

        # The thing that has a number.
        def named(caller: py::Object, kind: AskersHeld, number: i64) -> py::Object error[NumberingError]:
            things: py::Object = try PythonValues::item(caller, kind.i64().isize() + 1)
            try PythonCalls::listed(things, number)

        def key(caller: py::Object, place: i64, asking: i64, later: i64) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(3) else raise NumberingError.Raised
            _ =
                values: py::Object[3] = [(try named(caller, AskersHeld.Places, place)), (try named(caller, AskersHeld.Askings, asking)), (try named(caller, AskersHeld.Places, later))]
                for at in 0..<3:
                    Py_IncRef(values[at])
                    raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), values[at]) != 0
            made

    public:
        def stated(reason: AskingError) -> AskerError:
            match reason:
                AskingError.Shape: AskerError.Shape
                AskingError.Setting: AskerError.Setting
                AskingError.Charge: AskerError.Charge
                AskingError.Unrecorded: AskerError.Unrecorded
                AskingError.Stopped: AskerError.Raised

        def believed(reason: TrustError) -> AskerError:
            match reason:
                TrustError.Shape: AskerError.Words
                TrustError.Observation: AskerError.Unfit
                TrustError.Stopped: AskerError.Raised

        def place(caller: py::Object, value: py::Object) -> i64 error[AskerError]:
            catch known(caller, AskersHeld.Places, value):
                number: number
                error _: raise AskerError.Raised

        def new_place(caller: py::Object, value: py::Object) -> i64 error[AskerError]:
            catch numbered(caller, AskersHeld.Places, value):
                number: number
                error _: raise AskerError.Raised

        def asking(caller: py::Object, value: py::Object) -> i64 error[AskerError]:
            catch known(caller, AskersHeld.Askings, value):
                number: number
                error _: raise AskerError.Raised

        def new_asking(caller: py::Object, value: py::Object) -> i64 error[AskerError]:
            catch numbered(caller, AskersHeld.Askings, value):
                number: number
                error _: raise AskerError.Raised

        def askings(caller: py::Object, values: py::Object) -> darray[i64] error[AskerError] can[Memory.Allocate]:
            catch each_known(caller, values):
                numbers: numbers
                error _: raise AskerError.Raised

        # Where an asking was made, which it was and where it led, each numbered where it was not.
        def served(caller: py::Object, place: py::Object, asking: py::Object, later: py::Object) -> ServedAsking error[AskerError]:
            at: i64 = try new_place(caller, place)
            taken: i64 = try new_asking(caller, asking)
            ServedAsking{place: at, asking: taken, later: try new_place(caller, later)}

        # The numbers of sources, which the first dictionary of the caller holds.
        def sources(caller: py::Object, values: py::Object) -> darray[i64] error[AskerError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(values) |numbers: darray[i64] = []| -> numbers:
                catch PythonValues::item(values, at):
                    source: numbers.push(try new_place(caller, source))
                    error _: raise AskerError.Raised

        # What the sources say, one row after another, all of one length.
        def words(values: py::Object) -> darray[f64] error[AskerError] can[Memory.Allocate, Abort.Panic]:
            read, _ =
                for at in 0..<PyTuple_Size(values) |read: darray[f64] = [], answers: usize = 0| -> (read, answers):
                    count: usize =
                        catch PythonValues::item(values, at):
                            word:
                                catch add_word(word, &read):
                                    count: count
                                    error _: raise AskerError.Raised
                            error _: raise AskerError.Raised
                    raise AskerError.Words if count == 0 or (at > 0 and count != answers)
                    answers <- count
            read

        # What askings of these numbers are to the caller, in a new tuple.
        def named_askings(caller: py::Object, askings: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(askings.len.isize()) else raise NumberingError.Raised
            for at, asking in askings.enumerate():
                value: py::Object = try named(caller, AskersHeld.Askings, asking)
                Py_IncRef(value)
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), value) != 0
            made

        # Has a number of each asking of a dictionary taken over.
        def set_shares(learning: mutable AskingLearning&, caller: py::Object, share: i64, shares: py::Object) -> void error[AskerError] can[Memory.Allocate, Abort.Panic]:
            place: mutable isize = 0
            asking: mutable py::Object = shares
            value: mutable py::Object = shares
            while PyDict_Next(shares, &place, &asking, &value) != 0 |learning, place, asking, value|:
                taken: i64 = try new_asking(caller, asking)
                given: f64 =
                    catch number(value):
                        given: given
                        error _: raise AskerError.Raised
                catch set_share(learning, taken, share, given):
                    _: continue
                    error reason: raise stated(reason)

        def set_share(learning: mutable AskingLearning&, asking: i64, share: i64, value: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            if share == AskingShare.Charge.i64():
                try AskingLearnings::set_charge(learning, asking, value)
            elif share == AskingShare.Tries.i64():
                try AskingLearnings::set_tries(learning, asking, (value.i64() if value < 1.0e18 else 1000000000000000000))
            elif share == AskingShare.Limit.i64():
                try AskingLearnings::set_limit(learning, asking, value)
            else:
                try AskingLearnings::set_price(learning, asking, value)

        # A list with the place, the asking and the later place of each way.
        def way_keys(book: AskingBook&, caller: py::Object) -> py::Object error[AskerError] can[Abort.Panic]:
            keys: py::Object = get PyList_New(0) else raise AskerError.Raised
            for way in 0..<book.ways.count / 2:
                option: i64 = book.ways[2 * way]
                catch key(caller, book.options[option], AskingBooks::asking_of(book, option), book.ways[2 * way + 1]):
                    made:
                        catch PythonCalls::append_new(keys, made):
                            _: continue
                            error _: raise AskerError.Raised
                    error _: raise AskerError.Raised
            keys
