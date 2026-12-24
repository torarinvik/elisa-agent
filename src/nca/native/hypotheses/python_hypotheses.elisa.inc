"""
Hypotheses of a Python caller (THEORY §87.4 to §87.6). A rule is a dictionary of outcomes by tests, so tests, outcomes and names
have the numbers that dictionaries of the caller hold, and those that Python calls equal, such as `1`, `1.0` and `True`, are one.
This is so for Python alone: `written.elisa.inc` numbers values by what they are written as, which tells them apart.
"""
include "./entries.elisa.inc"
include "./testing.elisa.inc"
include "../choosing/python_weighing.elisa.inc"
include "../credit/calls.elisa.inc"
include "../credit/python_refusals.elisa.inc"
include "../packages/python_reading.elisa.inc"

extern PyObject_GetIter(value: py::Object) -> py::Object?
extern PyIter_Next(iterator: py::Object) -> py::Object?
extern PyDict_Update(value: py::Object, other: py::Object) -> i32
extern PyDict_Next(value: py::Object, place: mutable isize&, key: mutable py::Object&, item: mutable py::Object&) -> i32
extern PyBytes_FromStringAndSize(bytes: u8&, size: isize) -> py::Object?
extern PyBytes_AsString(value: py::Object) -> uintptr
extern PyBytes_Size(value: py::Object) -> isize
extern PyCallable_Check(value: py::Object) -> i32

# What the tuple of a caller holds who keeps hypotheses.
const enum KeepingHeld of i64:
    # The numbers of tests, outcomes and names, dictionaries, and after each a list of what they number.
    Tests = 0
    Outcomes = 2
    Names = 4
    # The types of the values that are kept, and what is raised for others: see `ValueTexts`.
    Kinds = 6
    Refusals = 7
    # What keeps the bytes of an entry at an address.
    Keep = 8
    # None.
    Nothing = 9

# What the tuple of a caller holds who has a test chosen.
const enum TestingHeld of i64:
    # The tests, a list.
    Tested = 0
    # The price of each, or a function that says it of a test, and a function that says the chance of harm and the harm or None.
    Price = 1
    Risk = 2
    # What is raised where that function gives no pair.
    Unpaired = 3

# A test and an outcome, or a name and a rule.
struct PythonPair:
    first: py::Object
    second: py::Object

module PythonPairs:
    public:
        # The two values of a pair in a tuple, which is the caller's to let go. `refusal` is what is raised for anything else.
        def unpacked(value: py::Object, refusal: py::Object) -> py::Object error[NumberingError]:
            _ =
                pair: py::Object = get PySequence_Tuple(value) else raise NumberingError.Raised
                return pair if PyTuple_Size(pair) == 2
                Py_DecRef(pair)
            try PythonRefusals::refuse(refusal)
            raise NumberingError.Raised

module PythonHypotheses:
    private:
        const KindCount: usize = 6

        def held(caller: py::Object, place: KeepingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def listed_beside(caller: py::Object, place: KeepingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize() + 1)

        def kinds_of(caller: py::Object) -> darray[py::Object] error[NumberingError] can[Memory.Allocate]:
            kinds: py::Object = try held(caller, KeepingHeld.Kinds)
            for at in 0..<KindCount.isize() |found: darray[py::Object] = []| -> found:
                found.push(try PythonValues::item(kinds, at))

        # The number of a value, or -1 for one that has none.
        def number(caller: py::Object, place: KeepingHeld, value: py::Object) -> i64 error[NumberingError]:
            found: i64 =
                known_numbers: py::Object = try held(caller, place)
                try PythonValues::number_held(known_numbers, value)
            found if found >= 0 else -1

        def numbered(caller: py::Object, place: KeepingHeld, value: py::Object) -> i64 error[NumberingError]:
            known_numbers: py::Object = try held(caller, place)
            values: py::Object = try listed_beside(caller, place)
            try PythonCalls::numbered(value, known_numbers, values)

        def valued(caller: py::Object, place: KeepingHeld, number: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try listed_beside(caller, place)), number)

        # Has Python raise why a value cannot be written.
        def refuse(caller: py::Object, reason: ValueTextError) -> void error[NumberingError]:
            refusals: py::Object = try held(caller, KeepingHeld.Refusals)
            match reason:
                ValueTextError.Raised: raise NumberingError.Raised
                ValueTextError.Unsupported: try PythonRefusals::refuse(try PythonValues::item(refusals, 0))
                ValueTextError.Infinite: try PythonRefusals::refuse(try PythonValues::item(refusals, 1))
                ValueTextError.Deep: try PythonRefusals::refuse(try PythonValues::item(refusals, 2))

        def write(caller: py::Object, value: py::Object, kinds: view[py::Object], texts: mutable WrittenKeys&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            catch ValueTexts::add(value, kinds, &texts.bytes):
                _: texts.ends.push(texts.bytes.count.i64())
                error reason: try refuse(caller, reason)

        def written(caller: py::Object, value: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            texts: mutable WrittenKeys = WrittenKeys{bytes: [], ends: []}
            _ = |texts|
                try write(caller, value, (try kinds_of(caller))[:], &texts)
            texts.bytes

        def written_name(caller: py::Object, name: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            text: mutable darray[u8] = []
            _ = |text|
                catch ValueTexts::add_text(name, &text):
                    _: return text
                    error reason: try refuse(caller, reason)
            text

        # The tests and outcomes of a rule in its order.
        def pairs_of(rule: py::Object) -> darray[PythonPair] error[NumberingError] can[Memory.Allocate]:
            place: mutable isize = 0
            test: mutable py::Object = rule
            outcome: mutable py::Object = rule
            while PyDict_Next(rule, &place, &test, &outcome) != 0 |pairs: darray[PythonPair] = [], place, test, outcome| -> pairs:
                pairs.push(PythonPair{first: test, second: outcome})

        def written_rule(caller: py::Object, pairs: view[PythonPair]) -> WrittenKeys error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kinds: darray[py::Object] = try kinds_of(caller)
            for pair in pairs |texts: WrittenKeys = WrittenKeys{bytes: [], ends: []}| -> texts:
                try write(caller, pair.first, kinds[:], &texts)
                try write(caller, pair.second, kinds[:], &texts)

        # Has the caller keep an entry at an address.
        def keep_at(caller: py::Object, following: i64, entry: view[u8]) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerArithmetic]:
            address: py::Object = try PythonCalls::integer(following)
            defer block:
                Py_DecRef(address)
            bytes: py::Object = get PyBytes_FromStringAndSize(&entry[0], entry.len.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(bytes)
            Py_DecRef(try PythonCalls::called((try held(caller, KeepingHeld.Keep)), address, bytes))

        # Has the caller keep an entry, which comes after those of the book.
        def keep(book: mutable HypothesisBook&, caller: py::Object, entry: view[u8]) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerArithmetic]:
            try keep_at(caller, book.following, entry)
            book.following <- book.following + 1

        # An entry in which values lie in one another too deeply for a reader is refused.
        def unreadable(caller: py::Object) -> darray[u8] error[NumberingError]:
            try refuse(caller, ValueTextError.Deep)
            raise NumberingError.Raised

        def shown_entry(caller: py::Object, test: py::Object, outcome: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            outcome_text: darray[u8] = try written(caller, outcome)
            catch HypothesisEntries::shown((try written(caller, test))[:], outcome_text[:]):
                entry: entry
                error _: try unreadable(caller)

        def proposed_entry(caller: py::Object, name: py::Object, pairs: view[PythonPair]) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            texts: WrittenKeys = try written_rule(caller, pairs)
            catch HypothesisEntries::proposed((try written_name(caller, name))[:], &texts):
                entry: entry
                error _: try unreadable(caller)

        # Takes a rule into the book under the next number, which its name then has.
        def take_rule(book: mutable HypothesisBook&, caller: py::Object, name: py::Object, pairs: view[PythonPair]) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            tests: darray[i64] =
                for pair in pairs |numbers: darray[i64] = []| -> numbers:
                    numbers.push(try numbered(caller, KeepingHeld.Tests, pair.first))
            outcomes: darray[i64] =
                for pair in pairs |numbers: darray[i64] = []| -> numbers:
                    numbers.push(try numbered(caller, KeepingHeld.Outcomes, pair.second))
            _ = |book|
                catch Hypotheses::propose(book, tests[:], outcomes[:]):
                    rule: rule
                    error _: raise NumberingError.Malformed
            _ = try numbered(caller, KeepingHeld.Names, name)

        def take_shown(book: mutable HypothesisBook&, caller: py::Object, test: py::Object, outcome: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            _ = |book|
                test_number: i64 = try numbered(caller, KeepingHeld.Tests, test)
                catch Hypotheses::show(book, test_number, (try numbered(caller, KeepingHeld.Outcomes, outcome))):
                    kept: kept
                    error _: raise NumberingError.Malformed

        def known(caller: py::Object, place: KeepingHeld, pairs: view[PythonPair]) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for pair in pairs |numbers: darray[i64] = []| -> numbers:
                numbers.push(try number(caller, place, (pair.first if place == KeepingHeld.Tests else pair.second)))

        # Whether a rule kept is this one.
        def is_same(book: HypothesisBook&, caller: py::Object, rule: i64, pairs: view[PythonPair]) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            tests: darray[i64] = try known(caller, KeepingHeld.Tests, pairs)
            outcomes: darray[i64] = try known(caller, KeepingHeld.Outcomes, pairs)
            return false if any test in tests where test < 0
            catch Hypotheses::same(book, rule, tests[:], outcomes[:]):
                same: same
                error _: raise NumberingError.Malformed

        def is_denied(book: HypothesisBook&, caller: py::Object, pairs: view[PythonPair]) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            tests: darray[i64] = try known(caller, KeepingHeld.Tests, pairs)
            outcomes: darray[i64] = try known(caller, KeepingHeld.Outcomes, pairs)
            catch Hypotheses::denied(book, tests[:], outcomes[:]):
                denied: denied
                error _: raise NumberingError.Malformed

        # A dictionary of the outcomes by the tests that have these numbers.
        def paired(caller: py::Object, tests: view[i64], outcomes: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyDict_New() else raise NumberingError.Raised
            for at, test in tests.enumerate():
                raise NumberingError.Raised if PyDict_SetItem(made, (try valued(caller, KeepingHeld.Tests, test)), (try valued(caller, KeepingHeld.Outcomes, outcomes[at]))) != 0
            made

        def refusal(caller: py::Object, place: isize) -> py::Object error[NumberingError]:
            try PythonValues::item((try held(caller, KeepingHeld.Refusals)), place)

        # A dictionary of its own with what a mapping holds, which is the caller's to let go.
        def copied(rule: py::Object) -> py::Object error[NumberingError]:
            _ =
                made: py::Object = get PyDict_New() else raise NumberingError.Raised
                return made if PyDict_Update(made, rule) == 0
                Py_DecRef(made)
            raise NumberingError.Raised

        # Keeps a hypothesis under a name that has none.
        def take(book: mutable HypothesisBook&, caller: py::Object, name: py::Object, pairs: view[PythonPair]) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            entry: darray[u8] = try proposed_entry(caller, name, pairs)
            try keep(book, caller, entry[:])
            try take_rule(book, caller, name, pairs)

        # Keeps a hypothesis that a caller made up, if nothing shown denies it and its name is new, and then lists the name.
        def consider(book: mutable HypothesisBook&, caller: py::Object, given: py::Object, names: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            pair: py::Object = try PythonPairs::unpacked(given, (try refusal(caller, 3)))
            defer block:
                Py_DecRef(pair)
            rule: py::Object = try copied(try PythonValues::item(pair, 1))
            defer block:
                Py_DecRef(rule)
            pairs: darray[PythonPair] = try pairs_of(rule)
            name: py::Object = try PythonValues::item(pair, 0)
            return if (try is_denied(book, caller, pairs[:])) or (try number(caller, KeepingHeld.Names, name)) >= 0
            try take(book, caller, name, pairs[:])
            raise NumberingError.Raised if PyList_Append(names, name) != 0

        # A value of an entry, which is the caller's to let go.
        def value_of(caller: py::Object, entry: HypothesisEntry&, place: usize) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            nothing: py::Object = try held(caller, KeepingHeld.Nothing)
            catch ReadValues::value(&entry.document, place, nothing):
                value: value
                error reason:
                    raise NumberingError.Malformed if reason == ValueTextError.Unsupported
                    raise NumberingError.Raised

        # Adds the pairs of an entry to a dictionary.
        def fill_rule(caller: py::Object, entry: HypothesisEntry&, rule: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            for pair in 0..<entry.pairs.count / 2:
                test: py::Object = try value_of(caller, entry, entry.pairs[2 * pair])
                defer block:
                    Py_DecRef(test)
                outcome: py::Object = try value_of(caller, entry, entry.pairs[2 * pair + 1])
                defer block:
                    Py_DecRef(outcome)
                raise NumberingError.Raised if PyDict_SetItem(rule, test, outcome) != 0

        # Takes in what an entry says, which was kept before.
        def take_entry(book: mutable HypothesisBook&, caller: py::Object, entry: HypothesisEntry&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            rule: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(rule)
            try fill_rule(caller, entry, rule)
            pairs: darray[PythonPair] = try pairs_of(rule)
            if entry.name < 0:
                try take_shown(book, caller, pairs[0].first, pairs[0].second)
                return
            name: py::Object = try value_of(caller, entry, entry.name.usize())
            defer block:
                Py_DecRef(name)
            try take_rule(book, caller, name, pairs[:])

        # 0 for an entry that was taken in, 1 for one that is that of no hypothesis and 2 for one too deep to be read.
        def read_entry(book: mutable HypothesisBook&, caller: py::Object, bytes: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            text: view[u8] =
                address: uintptr = PyBytes_AsString(bytes)
                raise NumberingError.Raised if address == 0
                DynArrayView{data: address.cast[u8&], len: PyBytes_Size(bytes).usize()} can Unsafe.PointerCast
            catch HypothesisEntries::read(text):
                entry:
                    catch take_entry(book, caller, &entry):
                        _: 0
                        error reason:
                            raise reason if reason == NumberingError.Raised
                            1
                error reason: 2 if reason == CanonicalError.TooDeep else 1

        def add_rule(book: HypothesisBook&, caller: py::Object, rule: i64, rules: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            outcomes: py::Object = try paired(caller, Rows::row(&book.spoken, rule), Rows::row(&book.foretold, rule))
            defer block:
                Py_DecRef(outcomes)
            raise NumberingError.Raised if PyDict_SetItem(rules, (try valued(caller, KeepingHeld.Names, rule)), outcomes) != 0

    public:
        # The numbers of the values in a list, -1 for each that has none.
        def numbers(caller: py::Object, place: KeepingHeld, values: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyList_Size(values).i64() |numbers: darray[i64] = []| -> numbers:
                numbers.push(try number(caller, place, (try PythonCalls::listed(values, at))))

        def test_number(caller: py::Object, test: py::Object) -> i64 error[NumberingError]:
            try number(caller, KeepingHeld.Tests, test)

        # Takes in entries that were kept before, of which an iterable gives the address and the bytes. At one that cannot be
        # read it ends and gives its address and why (`read_entry`), and otherwise nothing.
        def read(book: mutable HypothesisBook&, caller: py::Object, entries: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            walk: py::Object = get PyObject_GetIter(entries) else raise NumberingError.Raised
            defer block:
                Py_DecRef(walk)
            while true |book|:
                given: py::Object = get PyIter_Next(walk) else break
                defer block:
                    Py_DecRef(given)
                address: i64 = try PythonValues::whole(try PythonValues::item(given, 0))
                _ = |book|
                    fault: i64 = try read_entry(book, caller, (try PythonValues::item(given, 1)))
                    return [address, fault] if fault != 0
                book.following <- address + 1
            raise NumberingError.Raised if PyErr_Occurred() != null
            []

        # Keeps what a test showed: 1, or 0 where that was kept before, or -1 where another outcome was.
        def show(book: mutable HypothesisBook&, caller: py::Object, test: py::Object, outcome: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            _ =
                before: i64 = Hypotheses::shown_outcome(book, (try test_number(caller, test)))
                return (0 if (try number(caller, KeepingHeld.Outcomes, outcome)) == before else -1) if before >= 0
            entry: darray[u8] = try shown_entry(caller, test, outcome)
            try keep(book, caller, entry[:])
            try take_shown(book, caller, test, outcome)
            1

        # Keeps a rule, a dictionary, under a name: 1, or 0 where the name has just this rule, or -1 where it has another.
        def propose(book: mutable HypothesisBook&, caller: py::Object, name: py::Object, rule: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            pairs: darray[PythonPair] = try pairs_of(rule)
            _ =
                before: i64 = try number(caller, KeepingHeld.Names, name)
                return (0 if (try is_same(book, caller, before, pairs[:])) else -1) if before >= 0
            try take(book, caller, name, pairs[:])
            1

        # Keeps those hypotheses of an iterable that nothing shown denies and whose names are new, and adds these to a list.
        def wonder(book: mutable HypothesisBook&, caller: py::Object, made: py::Object, names: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            walk: py::Object = get PyObject_GetIter(made) else raise NumberingError.Raised
            defer block:
                Py_DecRef(walk)
            while true |book|:
                given: py::Object = get PyIter_Next(walk) else break
                defer block:
                    Py_DecRef(given)
                try consider(book, caller, given, names)
            raise NumberingError.Raised if PyErr_Occurred() != null

        # The outcomes of tests by their numbers, a dictionary, which is the caller's to let go.
        def shown_by(caller: py::Object, tests: view[i64], outcomes: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            try paired(caller, tests, outcomes)

        # The outcome of each test shown, a dictionary.
        def shown(book: HypothesisBook&, caller: py::Object) -> py::Object error[NumberingError] can[Abort.Panic]:
            try paired(caller, book.tests[:], book.outcomes[:])

        # Adds rules by their names to a dictionary: every rule, or those that nothing shown refutes.
        def rules(book: HypothesisBook&, caller: py::Object, only_open: bool, rules: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for rule, refuting in book.refuting.enumerate():
                continue if only_open and refuting >= 0
                try add_rule(book, caller, rule.i64(), rules)

        # Adds the outcomes that open rules foretell for a test to a dictionary, each with its share of these rules.
        def foretold(book: HypothesisBook&, caller: py::Object, test: py::Object, shares: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            told: darray[i64] = Hypotheses::foretell(book, (try test_number(caller, test)))
            for place, share in Hypotheses::shares(told[:]).enumerate():
                number: py::Object = get PyFloat_FromDouble(share) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(number)
                raise NumberingError.Raised if PyDict_SetItem(shares, (try valued(caller, KeepingHeld.Outcomes, told[2 * place])), number) != 0

        # The numbers of a test and of an outcome, which get one if they have none, and the values of such numbers.
        def new_test_number(caller: py::Object, test: py::Object) -> i64 error[NumberingError]:
            try numbered(caller, KeepingHeld.Tests, test)

        def new_outcome_number(caller: py::Object, outcome: py::Object) -> i64 error[NumberingError]:
            try numbered(caller, KeepingHeld.Outcomes, outcome)

        def test_of(caller: py::Object, number: i64) -> py::Object error[NumberingError]:
            try valued(caller, KeepingHeld.Tests, number)

        def outcome_of(caller: py::Object, number: i64) -> py::Object error[NumberingError]:
            try valued(caller, KeepingHeld.Outcomes, number)

        # Has the caller keep what a test showed at an address, before the book takes it in.
        def keep_shown(caller: py::Object, following: i64, test: i64, outcome: i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            entry: darray[u8] = try shown_entry(caller, (try test_of(caller, test)), (try outcome_of(caller, outcome)))
            try keep_at(caller, following, entry[:])

        # A hypothesis that a caller made up as a tuple of its name and a dictionary of its own, which is the caller's to let go.
        def proposal(caller: py::Object, given: py::Object) -> py::Object error[NumberingError]:
            pair: py::Object = try PythonPairs::unpacked(given, (try refusal(caller, 3)))
            defer block:
                Py_DecRef(pair)
            rule: py::Object = try copied(try PythonValues::item(pair, 1))
            defer block:
                Py_DecRef(rule)
            try PythonCalls::pair((try PythonValues::item(pair, 0)), rule)

        def rule_of(caller: py::Object, proposal: py::Object) -> ProposedRule error[NumberingError] can[Memory.Allocate]:
            values: py::Object = try PythonValues::item(proposal, 1)
            for pair in (try pairs_of(values)) |tests: darray[i64] = [], outcomes: darray[i64] = []| -> ProposedRule{tests: tests, outcomes: outcomes}:
                tests.push(try new_test_number(caller, pair.first))
                outcomes.push(try new_outcome_number(caller, pair.second))

        # Has the caller keep a hypothesis whose name is new, which then gets the next number. False for a known name.
        def keep_proposal(caller: py::Object, following: i64, proposal: py::Object) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            _ =
                name: py::Object = try PythonValues::item(proposal, 0)
                return false if (try number(caller, KeepingHeld.Names, name)) >= 0
                _ =
                    entry: darray[u8] =
                        pairs: darray[PythonPair] = try pairs_of(try PythonValues::item(proposal, 1))
                        try proposed_entry(caller, name, pairs[:])
                    try keep_at(caller, following, entry[:])
                try numbered(caller, KeepingHeld.Names, name)
            true

        # Leaves a test out of those worth making.
        def refuse_test(book: mutable HypothesisBook&, caller: py::Object, test: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            catch Hypotheses::refuse(book, (try numbered(caller, KeepingHeld.Tests, test))):
                _: return
                error _: raise NumberingError.Malformed

# What a caller says of a test that may be made.
module PythonTests:
    private:
        def asked(asked: py::Object, place: TestingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(asked, place.i64().isize())

        def number(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def price(tests: py::Object, test: py::Object) -> f64 error[NumberingError]:
            given: py::Object =
                price: py::Object = try asked(tests, TestingHeld.Price)
                return try number(price) if PyCallable_Check(price) == 0
                get PyObject_CallOneArg(price, test) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try number(given)

        # The chance that a test does harm and the harm, or nothing of either where the caller says none.
        def risk_of(tests: py::Object, test: py::Object) -> (risk: f64, harm: f64) error[NumberingError]:
            pair: py::Object =
                given: py::Object =
                    asking: py::Object = try asked(tests, TestingHeld.Risk)
                    return (0.0, 0.0) if Py_IsNone(asking) != 0
                    get PyObject_CallOneArg(asking, test) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(given)
                try PythonPairs::unpacked(given, (try asked(tests, TestingHeld.Unpaired)))
            defer block:
                Py_DecRef(pair)
            risk: f64 = try number(try PythonValues::item(pair, 0))
            (risk, try number(try PythonValues::item(pair, 1)))

    public:
        def tested(tests: py::Object) -> py::Object error[NumberingError]:
            try asked(tests, TestingHeld.Tested)

        # The price of a test, its chance of harm and the harm, of which the caller says the price last.
        def terms(tests: py::Object, place: i64) -> (cost: f64, risk: f64, harm: f64) error[NumberingError]:
            test: py::Object = try PythonCalls::listed((try tested(tests)), place)
            harmful: (risk: f64, harm: f64) = try risk_of(tests, test)
            (try price(tests, test), harmful.risk, harmful.harm)

handler static AskedTests(tests: py::Object) for TestPricing:
    def terms(place: usize, test: i64) -> TestTerms error[TestingError]:
        catch PythonTests::terms(tests, place.i64()):
            told: TestTerms{cost: told.cost, risk: told.risk, harm: told.harm}
            error _: raise TestingError.Stopped
