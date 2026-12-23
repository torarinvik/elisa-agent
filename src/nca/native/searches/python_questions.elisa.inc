"""
Questions that a Python caller's oracle answers, by the account of questions.elisa.inc. An answer is kept once, with the inputs
that it is for, in a list of pairs, and has its place there for its number.
"""
include "./questions.elisa.inc"
include "./value_keys.elisa.inc"
include "../credit/python_refusals.elisa.inc"

module PythonQuestions:
    private:
        # Asks the next question of a batch that has no answer yet, or tells that all have one.
        def ask_next(account: mutable QuestionAccount&, batch: mutable QuestionBatch&, questions: py::Object, oracle: py::Object, answers: py::Object) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            _ = |account, batch|
                place: i64 = QuestionAccounts::next(account, batch)
                return false if place < 0
                QuestionAccounts::answered(account, batch, (try asked(oracle, (try PythonValues::item(questions, place.isize())), answers)))
            true

        # Asks all questions of a batch that have no answer yet, and gives back what it holds where the oracle fails.
        def ask_all(account: mutable QuestionAccount&, batch: mutable QuestionBatch&, questions: py::Object, oracle: py::Object, answers: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            defer block:
                QuestionAccounts::released(account, batch)
            while (try ask_next(account, batch, questions, oracle, answers)) |account, batch|:
                pass

        # Asks the oracle for some inputs and keeps the pair of these and the answer.
        def asked(oracle: py::Object, inputs: py::Object, answers: py::Object) -> i64 error[NumberingError]:
            answer: py::Object = get PyObject_CallOneArg(oracle, inputs) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            try PythonCalls::append_new(answers, (try PythonCalls::pair(inputs, answer)))
            PyList_Size(answers).i64() - 1

        # Adds the answer to each question of a batch to a list.
        def told(batch: QuestionBatch&, answers: py::Object, found: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for number in QuestionAccounts::answers(batch):
                raise NumberingError.Raised if PyList_Append(found, (try PythonValues::item((try PythonCalls::listed(answers, number)), 1))) != 0

    public:
        # The number of each question of a tuple, or -1 for one that cannot be told from others. One that has not `width` inputs
        # is refused as `refusal` says.
        def numbers(table: mutable ValueTable&, questions: py::Object, width: i64, kinds: view[py::Object], refusal: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(questions):
                if (try PythonCalls::size(try PythonValues::item(questions, at))).i64() != width:
                    try PythonRefusals::refuse(refusal)
            for at in 0..<PyTuple_Size(questions) |table, found: darray[i64] = []| -> found:
                found.push(ValueKeys::number(table, (try PythonValues::item(questions, at)), kinds))

        # Asks the next question of a batch, and gives the second of `ends`. Where all have an answer, these are added to `found`,
        # and the first of `ends` is given. Python takes a reference to what it is given.
        def step(account: mutable QuestionAccount&, batch: mutable QuestionBatch&, questions: py::Object, oracle: py::Object, answers: py::Object, found: py::Object, ends: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            return try PythonValues::item(ends, 1) if try ask_next(account, batch, questions, oracle, answers)
            try told(batch, answers, found)
            try PythonValues::item(ends, 0)

        # Has a batch of questions answered, and adds the answers to a list. Whether the batch was not refused.
        def ask(account: mutable QuestionAccount&, table: mutable ValueTable&, questions: py::Object, width: i64, kinds: view[py::Object], refusal: py::Object, oracle: py::Object, answers: py::Object, found: py::Object) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            batch: mutable QuestionBatch = |account, table|
                numbered: darray[i64] = try numbers(table, questions, width, kinds, refusal)
                return false if not QuestionAccounts::fits(account, numbered[:])
                QuestionAccounts::begun(account, numbered[:])
            _ = |account, batch|
                try ask_all(account, &batch, questions, oracle, answers)
                try told(&batch, answers, found)
            true
