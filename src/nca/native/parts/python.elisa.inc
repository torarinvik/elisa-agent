"""
A Python caller's learners by parts: its cases, places and rules are kept in lists and numbered by dictionaries, equal ones
alike, and its functions are called here.
"""
include "./exchange.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyMapping_Items(value: py::Object) -> py::Object?
extern PyDict_Next(value: py::Object, place: mutable isize&, key: mutable py::Object&, item: mutable py::Object&) -> i32
extern PyObject_Type(value: py::Object) -> py::Object?
extern PyObject_GetIter(value: py::Object) -> py::Object?
extern PyIter_Next(iterator: py::Object) -> py::Object?
extern PyList_GetSlice(value: py::Object, low: isize, high: isize) -> py::Object?

# What the tuple of a learner holds.
const enum PartsHeld of i64:
    # The rules by their numbers. Each is a function, what says whether a value it gives is right or None for equality, and
    # the part it came in if a peer offered it.
    Rules = 0
    # The cases, each what was met and the value there, and the numbers of those that were compared with others: that of the
    # first of equal ones.
    Cases = 1
    CaseNumbers = 2
    # The numbers of what was met in a case that stands over a part.
    MetNumbers = 3
    # The places, their numbers, and their texts, which order them.
    Places = 4
    PlaceNumbers = 5
    Texts = 6
    # All whole answers with what was met, and the kept rules.
    Answers = 7
    Kept = 8
    # The caller's functions: `fit`, `asked`, `apart`, what says whether a value is right, and `bound`.
    Fit = 9
    Asked = 10
    Apart = 11
    Same = 12
    Bound = 13

module PartsObjects:
    private:
        def rule_of(learner: py::Object, rule: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try held(learner, PartsHeld.Rules)), rule)

        def case_of(learner: py::Object, case: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try held(learner, PartsHeld.Cases)), case)

        def set_rule(learner: py::Object, rule: i64, says: py::Object) -> void error[NumberingError]:
            entry: py::Object = try PythonCalls::pair(says, (try held(learner, PartsHeld.Same)))
            raise NumberingError.Raised if PyList_SetItem((try held(learner, PartsHeld.Rules)), rule.isize(), entry) != 0

        # A list of the cases of these numbers.
        def cases_of(learner: py::Object, cases: view[i64]) -> py::Object error[NumberingError]:
            held_cases: py::Object = try held(learner, PartsHeld.Cases)
            made: py::Object = get PyList_New(cases.len.isize()) else raise NumberingError.Raised
            for at, case in cases.enumerate():
                one: py::Object = try PythonCalls::listed(held_cases, case)
                Py_IncRef(one)
                raise NumberingError.Raised if PyList_SetItem(made, at.isize(), one) != 0
            made

        def fit(learner: py::Object, rule: i64, place: i64, cases: view[i64], nothing: py::Object) -> void error[NumberingError]:
            given: py::Object = try cases_of(learner, cases) if place >= 0 else try held(learner, PartsHeld.Answers)
            Py_IncRef(given) if place < 0
            defer block:
                Py_DecRef(given)
            at: py::Object = try PythonCalls::listed((try held(learner, PartsHeld.Places)), place) if place >= 0 else nothing
            made: py::Object = try PythonCalls::called((try held(learner, PartsHeld.Fit)), at, given)
            defer block:
                Py_DecRef(made)
            try set_rule(learner, rule, made)

        def bind(learner: py::Object, rule: i64, place: i64, kept: i64) -> void error[NumberingError]:
            bound: py::Object = try held(learner, PartsHeld.Bound)
            one: py::Object = try PythonCalls::listed((try held(learner, PartsHeld.Kept)), kept)
            at: py::Object = try PythonCalls::listed((try held(learner, PartsHeld.Places)), place)
            made: py::Object = try PythonCalls::called(bound, one, at)
            defer block:
                Py_DecRef(made)
            try set_rule(learner, rule, made)

        def questions(learner: py::Object, rule: i64) -> i64 error[NumberingError]:
            told: py::Object = get PyObject_CallOneArg((try held(learner, PartsHeld.Asked)), (try PythonValues::item((try rule_of(learner, rule)), 0))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            try PythonValues::whole(told)

        def take(learner: py::Object, rule: i64, other: py::Object, theirs: i64) -> void error[NumberingError]:
            entry: py::Object = try rule_of(other, theirs)
            Py_IncRef(entry)
            raise NumberingError.Raised if PyList_SetItem((try held(learner, PartsHeld.Rules)), rule.isize(), entry) != 0

    public:
        # An item of a learner's tuple.
        def held(learner: py::Object, what: PartsHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(learner, what.i64().isize())

        # Whether a value given is right for one held.
        def is_right(same: py::Object, given: py::Object, wanted: py::Object) -> bool error[NumberingError]:
            answer: py::Object = try PythonCalls::called(same, given, wanted) if Py_IsNone(same) == 0 else try PythonCalls::equality(given, wanted)
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)

        # Whether what a function says of a case is right.
        def says_right(says: py::Object, same: py::Object, case: py::Object) -> bool error[NumberingError]:
            given: py::Object = get PyObject_CallOneArg(says, (try PythonValues::item(case, 0))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try is_right(same, given, (try PythonValues::item(case, 1)))

        # The number of what was met, which it gets when it is new.
        def met_number(learner: py::Object, met: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try held(learner, PartsHeld.MetNumbers)
            try PythonValues::value_number(met, numbers, PyDict_Size(numbers).i64())

        # The number of a case, which it gets when it is new. `compare_cases` is asked before.
        def case_number(learner: py::Object, case: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try held(learner, PartsHeld.CaseNumbers)
            cases: py::Object = try held(learner, PartsHeld.Cases)
            try PythonCalls::numbered(case, numbers, cases)

        # Numbers the cases that came since, so that equal ones can be told by their numbers.
        def compare_cases(learner: mutable PartLearner&, held_by: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            region numbers_scope:
                firsts: darray[i64] =
                    numbers: py::Object = try held(held_by, PartsHeld.CaseNumbers)
                    cases: py::Object = try held(held_by, PartsHeld.Cases)
                    for case in learner.compared..<PyList_Size(cases).i64() |firsts: darray[i64] = []| -> firsts:
                        firsts.push(try PythonValues::value_number((try PythonCalls::listed(cases, case)), numbers, case))
                catch PartLearning::unify(learner, firsts[:]):
                    _: pass
                    error _: raise NumberingError.Malformed

        # Whether a rule is right on a case of another learner: 1 or 0.
        def right(learner: py::Object, rule: i64, other: py::Object, case: i64) -> i64 error[NumberingError]:
            told: bool =
                entry: py::Object = try rule_of(learner, rule)
                try says_right((try PythonValues::item(entry, 0)), (try PythonValues::item(entry, 1)), (try case_of(other, case)))
            1 if told else 0

        # Whether the value of one case is right for another where a rule would be judged: 1 or 0.
        def agree(learner: py::Object, rule: i64, one: i64, other: i64) -> i64 error[NumberingError]:
            told: bool =
                given: py::Object = try PythonValues::item((try case_of(learner, one)), 1)
                wanted: py::Object = try PythonValues::item((try case_of(learner, other)), 1)
                try is_right((try PythonValues::item((try rule_of(learner, rule)), 1)), given, wanted)
            1 if told else 0

        # A learner's number of a value in a list of another's, or -1.
        def known(learner: py::Object, numbers: PartsHeld, other: py::Object, values: PartsHeld, at: i64) -> i64 error[NumberingError]:
            number: i64 =
                own: py::Object = try held(learner, numbers)
                theirs: py::Object = try held(other, values)
                value: py::Object = try PythonCalls::listed(theirs, at)
                try PythonValues::number_held(own, value)
            number if number != PythonValues::Unnumbered else -1

        # What the caller answers to a question of a learner's.
        def answered(question: i64, learner: py::Object, rule: i64, other: py::Object, place: i64, cases: view[i64], nothing: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            if question == PartsQuestion.Fit.i64():
                try fit(learner, rule, place, cases, nothing)
                return 0
            return try questions(learner, rule) if question == PartsQuestion.Asked.i64()
            raise NumberingError.Malformed if cases.len != 1
            if question == PartsQuestion.Right.i64():
                return try right(learner, rule, other, cases[0])
            if question == PartsQuestion.Agree.i64():
                return try agree(learner, rule, place, cases[0])
            if question == PartsQuestion.Take.i64():
                try take(learner, rule, other, cases[0])
                return 0
            if question == PartsQuestion.Bind.i64():
                try bind(learner, rule, place, cases[0])
                return 0
            if question == PartsQuestion.Met.i64():
                return try met_number(learner, (try PythonValues::item((try case_of(learner, cases[0])), 0)))
            if question == PartsQuestion.Place.i64():
                return try known(learner, PartsHeld.PlaceNumbers, other, PartsHeld.Places, cases[0])
            if question == PartsQuestion.Known.i64():
                return try known(learner, PartsHeld.CaseNumbers, other, PartsHeld.Cases, cases[0])
            try case_number(learner, (try case_of(other, cases[0])))

        # The number of a place, which it gets when it is new.
        def place_number(learner: mutable PartLearner&, held_by: py::Object, place: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            numbers: py::Object = try held(held_by, PartsHeld.PlaceNumbers)
            _ =
                known: i64 = try PythonValues::number_held(numbers, place)
                return known if known != PythonValues::Unnumbered
            texts: py::Object = try held(held_by, PartsHeld.Texts)
            try PythonValues::append_text(texts, place)
            _ = |learner|
                at: usize = try PythonValues::text_place(texts, learner.order[:], PyList_Size(texts).i64() - 1)
                catch PartLearning::add_place(learner, at):
                    _: pass
                    error _: raise NumberingError.Malformed
            for _ in 0..<2:
                raise NumberingError.Raised if PyList_Append((try held(held_by, PartsHeld.Rules)), texts) != 0
            try PythonCalls::numbered(place, numbers, (try held(held_by, PartsHeld.Places)))

        # Adds the case that this value is at this place where this was met.
        def add_part(rows: mutable PlacedCases&, learner: mutable PartLearner&, held_by: py::Object, met: py::Object, place: py::Object, value: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            cases: py::Object = try held(held_by, PartsHeld.Cases)
            rows.places.push(try place_number(learner, held_by, place))
            rows.cases.push(PyList_Size(cases).i64())
            try PythonCalls::append_new(cases, (try PythonCalls::pair(met, value)))

        def is_dictionary(value: py::Object, dictionary: py::Object) -> bool error[NumberingError]:
            wanted: py::Object = get PyObject_Type(dictionary) else raise NumberingError.Raised
            Py_DecRef(wanted)
            found: py::Object = get PyObject_Type(value) else raise NumberingError.Raised
            Py_DecRef(found)
            found == wanted

        # Adds the cases of a dictionary from places to values.
        def add_parts(rows: mutable PlacedCases&, learner: mutable PartLearner&, held_by: py::Object, met: py::Object, parts: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            at: mutable isize = 0
            place: mutable py::Object = parts
            value: mutable py::Object = parts
            while PyDict_Next(parts, &at, &place, &value) != 0 |rows, learner, at, place, value|:
                Py_IncRef(place)
                Py_IncRef(value)
                defer block:
                    Py_DecRef(place)
                    Py_DecRef(value)
                try add_part(rows, learner, held_by, met, place, value)

        # Adds the places and the cases of a whole answer, which is what was met and the answer.
        def add_answer(rows: mutable PlacedCases&, learner: mutable PartLearner&, held_by: py::Object, answer: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            met: py::Object = try PythonValues::item(answer, 0)
            parts: py::Object = try PythonCalls::called((try held(held_by, PartsHeld.Apart)), met, (try PythonValues::item(answer, 1)))
            defer block:
                Py_DecRef(parts)
            return if not try PythonCalls::truth(parts)
            return try add_parts(rows, learner, held_by, met, parts) if try is_dictionary(parts, (try held(held_by, PartsHeld.CaseNumbers)))
            items: py::Object = get PyMapping_Items(parts) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            for at in 0..<PyList_Size(items).i64() |rows, learner|:
                item: py::Object = try PythonCalls::listed(items, at)
                try add_part(rows, learner, held_by, met, (try PythonValues::item(item, 0)), (try PythonValues::item(item, 1)))

        # Puts the answer of a place into a dictionary: that of a case that stands there, or what the rule says.
        def put_answer(held_by: py::Object, met: py::Object, place: i64, rule: i64, case: i64, answers: py::Object) -> void error[NumberingError]:
            named: py::Object = try PythonCalls::listed((try held(held_by, PartsHeld.Places)), place)
            if case >= 0:
                raise NumberingError.Raised if PyDict_SetItem(answers, named, (try PythonValues::item((try case_of(held_by, case)), 1))) != 0
                return
            said: py::Object = get PyObject_CallOneArg((try PythonValues::item((try rule_of(held_by, rule)), 0)), met) else raise NumberingError.Raised
            defer block:
                Py_DecRef(said)
            raise NumberingError.Raised if PyDict_SetItem(answers, named, said) != 0

        # Adds to a list the cases of another that a function answers wrongly, until it has `most`.
        def failing(says: py::Object, same: py::Object, cases: py::Object, most: i64, wrong: py::Object) -> void error[NumberingError]:
            for at in 0..<PyList_Size(cases).i64():
                continue if try says_right(says, same, (try PythonCalls::listed(cases, at)))
                raise NumberingError.Raised if PyList_Append(wrong, (try PythonCalls::listed(cases, at))) != 0
                return if PyList_Size(wrong).i64() >= most

        # Whether two functions give answers to an input that Python calls unequal.
        def differ(one: py::Object, other: py::Object, met: py::Object) -> bool error[NumberingError]:
            first: py::Object = get PyObject_CallOneArg(one, met) else raise NumberingError.Raised
            defer block:
                Py_DecRef(first)
            second: py::Object = get PyObject_CallOneArg(other, met) else raise NumberingError.Raised
            defer block:
                Py_DecRef(second)
            unequal: py::Object = get PyObject_RichCompare(first, second, 3) else raise NumberingError.Raised
            defer block:
                Py_DecRef(unequal)
            try PythonCalls::truth(unequal)

        # Adds to a list the first input on which two functions differ, if there is one. No input after it is taken.
        def tell_apart(one: py::Object, other: py::Object, inputs: py::Object, told: py::Object) -> void error[NumberingError]:
            source: py::Object = get PyObject_GetIter(inputs) else raise NumberingError.Raised
            defer block:
                Py_DecRef(source)
            while PyIter_Next(source) is met:
                defer block:
                    Py_DecRef(met)
                continue if not try differ(one, other, met)
                raise NumberingError.Raised if PyList_Append(told, met) != 0
                return
            raise NumberingError.Raised if PyErr_Occurred() is not null

        # The same where the learners are named by their places in a tuple.
        def answered_to(learners: py::Object, question: i64, learner: i64, rule: i64, other: i64, cases: view[i64], nothing: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            peer: i64 = other if question == PartsQuestion.Right.i64() or question == PartsQuestion.Take.i64() or question >= PartsQuestion.Place.i64() else learner
            try answered(question, (try PythonValues::item(learners, learner.isize())), rule, (try PythonValues::item(learners, peer.isize())), other, cases, nothing)

# Answers for the learners of a tuple, each named by its place there. What a function raises ends the learning.
handler static PythonParts(learners: py::Object, nothing: py::Object) for PartsCaller:
    def ask(question: i64, learner: i64, rule: i64, other: i64, cases: view[i64]) -> i64:
        catch PartsObjects::answered_to(learners, question, learner, rule, other, cases, nothing):
            answer: answer
            error _: PartsAnswers::Stopped
