"""Terms whose risks and values a Python caller's functions say. What such a function raises ends the call."""
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?

module PythonTerms:
    private:
        # A new list, and each number in it at once.
        def list_of[T](values: view[T], made: fn(T) -> py::Object?) -> py::Object error[NumberingError] can[Abort.Panic]:
            list: py::Object = get PyList_New(0) else raise NumberingError.Raised
            for value in values:
                try PythonCalls::append_new(list, (get made(value) else raise NumberingError.Raised))
            list

        def whole_object(value: i64) -> py::Object?:
            PyLong_FromLongLong(value)

        def real_object(value: f64) -> py::Object?:
            PyFloat_FromDouble(value)

        # What a function answers to a position and a number, which is the caller's to let go.
        def told(function: py::Object, position: i64, number: i64) -> py::Object error[NumberingError]:
            first: py::Object = try PythonCalls::integer(position)
            defer block:
                Py_DecRef(first)
            second: py::Object = try PythonCalls::integer(number)
            defer block:
                Py_DecRef(second)
            try PythonCalls::called(function, first, second)

        def real(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        # What the caller's functions stand for in a tuple: versions, chances, risks and what a value rests on.
        def function(host: py::Object, place: isize) -> py::Object error[NumberingError]:
            try PythonValues::item(host, place)

    public:
        def version(host: py::Object, position: i64) -> i64 error[NumberingError]:
            answer: py::Object = try told((try function(host, 0)), position, 0)
            defer block:
                Py_DecRef(answer)
            try PythonValues::whole(answer)

        def chances(host: py::Object, position: i64, row: mutable view[f64]) -> void error[NumberingError] can[Abort.Panic]:
            answer: py::Object = try told((try function(host, 1)), position, 0)
            defer block:
                Py_DecRef(answer)
            raise NumberingError.Malformed if PyTuple_Size(answer) != row.len.isize()
            for place in 0..<row.len |row|:
                row[place] <- try real(try PythonValues::item(answer, place.isize()))

        # The decision is the place of an arity, -1 for which arity it is, or -2 for which class.
        def risk(host: py::Object, position: i64, decision: TermDecision) -> f64 error[NumberingError]:
            answer: py::Object =
                number: i64 =
                    match decision:
                        TermDecision.Class: -2
                        TermDecision.Arity: -1
                        TermDecision.Among(place): place
                try told((try function(host, 2)), position, number)
            defer block:
                Py_DecRef(answer)
            try real(answer)

        def rests_on(host: py::Object, classes: view[i64], weights: view[f64], left_out: view[f64], marks: mutable view[bool]) -> void error[NumberingError] can[Abort.Panic]:
            first: py::Object = try list_of(classes, whole_object)
            defer block:
                Py_DecRef(first)
            second: py::Object = try list_of(weights, real_object)
            defer block:
                Py_DecRef(second)
            third: py::Object = try list_of(left_out, real_object)
            defer block:
                Py_DecRef(third)
            arguments: py::Object[3] = [first, second, third]
            answer: py::Object = try PythonCalls::applied((try function(host, 3)), arguments[:])
            defer block:
                Py_DecRef(answer)
            for at in 0..<PyTuple_Size(answer) |marks|:
                position: i64 = try PythonValues::whole(try PythonValues::item(answer, at))
                raise NumberingError.Malformed if position < 0 or position >= marks.len.i64()
                marks[position] <- true

        def value(meaning: py::Object, position: i64, class_number: i64, children: view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            first: py::Object = try PythonCalls::integer(position)
            defer block:
                Py_DecRef(first)
            second: py::Object = try PythonCalls::integer(class_number)
            defer block:
                Py_DecRef(second)
            third: py::Object = try list_of(children, whole_object)
            defer block:
                Py_DecRef(third)
            arguments: py::Object[3] = [first, second, third]
            Py_DecRef(try PythonCalls::applied(meaning, arguments[:]))

handler static CallerRisks(host: py::Object) for TermHost:
    def version(position: i64) -> i64 error[TermHostError]:
        try PythonTerms::version(host, position) else raise TermHostError.Failed

    def log_chances(position: i64, row: mutable view[f64]) -> void error[TermHostError]:
        try PythonTerms::chances(host, position, row) else raise TermHostError.Failed

    def risk(position: i64, decision: TermDecision) -> f64 error[TermHostError]:
        try PythonTerms::risk(host, position, decision) else raise TermHostError.Failed

    def rests_on(classes: view[i64], weights: view[f64], left_out: view[f64], marks: mutable view[bool]) -> void error[TermHostError]:
        try PythonTerms::rests_on(host, classes, weights, left_out, marks) else raise TermHostError.Failed

handler static CallerMeaning(meaning: py::Object) for TermMeaning:
    def value(position: i64, class_number: i64, children: view[i64]) -> void error[TermHostError]:
        try PythonTerms::value(meaning, position, class_number, children) else raise TermHostError.Failed

module TermBinding:
    private:
        # 0 for none, 1 for half of each risk, 2 for the smaller of that and pairs.
        def detection_of(number: i64) -> TermDetection error[DecodingError]:
            match number:
                0: TermDetection.Unused
                1: TermDetection.Markov
                2: TermDetection.Pairs
                _: raise DecodingError.Malformed

        def opened(class_arities: view[i64], automaton: Automaton?, corrected: bool, detection: i64, selective: bool, slack: f64) -> KeptEvaluation error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try KeptReaders::evaluation(class_arities, slack, automaton, EvaluationRule{corrected: corrected, detection: try detection_of(detection), selective: selective})

    public:
        def open(class_arities: view[i64], corrected: bool, detection: i64, selective: bool, slack: f64) -> KeptEvaluation error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try opened(class_arities, null, corrected, detection, selective, slack)

        # Terms that an automaton weighs.
        def open_weighed(class_arities: view[i64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, selective: bool) -> KeptEvaluation error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try opened(class_arities, Automaton{alphabet: alphabet, transitions: transitions, weights: edges, final: final, start: start}, true, 0, selective, 0.0)

        # The class of each position.
        def read(evaluation: mutable KeptEvaluation&, scores: view[f64], ranks: view[f64]) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            term: ReadTerm = try TermEvaluations::read(&evaluation.state, scores, ranks)
            term.classes

        def account(evaluation: mutable KeptEvaluation&, scores: view[f64], ranks: view[f64], host: py::Object, charges: mutable view[f64]) -> bool error[DecodingError, TermHostError] can[Memory.Allocate, Abort.Panic]:
            can TermHost with CallerRisks(host):
                return try TermEvaluations::account(&evaluation.state, scores, ranks, charges)

        def floor(evaluation: KeptEvaluation&, fixed: view[i64], host: py::Object) -> f64 error[TermHostError] can[Memory.Allocate, Abort.Panic]:
            can TermHost with CallerRisks(host):
                return try TermEvaluations::floor(&evaluation.state, fixed)

        def valued(evaluation: mutable KeptEvaluation&, scores: view[f64], ranks: view[f64], meaning: py::Object) -> bool error[DecodingError, TermHostError] can[Memory.Allocate, Abort.Panic]:
            can TermMeaning with CallerMeaning(meaning):
                return try TermEvaluations::valued(&evaluation.state, scores, ranks)

        def forget(evaluation: mutable KeptEvaluation&, chances: bool) -> void can[Abort.Panic]:
            TermEvaluations::forget(&evaluation.state, chances)
