"""
What was learned from vectors as a Python caller is told: lists that the caller gives get tuples. Where Python cannot make one it
has the error, and the call is stopped.
"""
include "./directions.elisa.inc"
include "./regressions.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_FromDouble(value: f64) -> py::Object?

module PythonAnswers:
    private:
        # Adds a value to a list, which then has it alone.
        def append(values: py::Object, value: py::Object) -> void error[VectorError]:
            defer block:
                Py_DecRef(value)
            raise VectorError.Stopped if PyList_Append(values, value) != 0

        def integer(number: i64) -> py::Object error[VectorError]:
            get PyLong_FromLongLong(number) else raise VectorError.Stopped

        # A tuple that has two new values alone.
        def pair(first: py::Object, second: py::Object) -> py::Object error[VectorError]:
            made: py::Object = get PyTuple_New(2) else raise VectorError.Stopped
            try place(made, 0, first)
            try place(made, 1, second)
            made

        def place(tuple: py::Object, at: isize, value: py::Object) -> void error[VectorError]:
            raise VectorError.Stopped if PyTuple_SetItem(tuple, at, value) != 0

        # A cut of a direction: the place of its degree, the direction, the boundary, and a case for either side.
        def cut_tuple(cuts: CutDirections&, at: usize) -> py::Object error[VectorError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(5) else raise VectorError.Stopped
            try place(made, 0, (try integer(cuts.degrees[at])))
            try place(made, 1, (try tuple_of(cuts.numbers[(cuts.ends[at - 1] if at > 0 else 0):cuts.ends[at]])))
            try place(made, 2, (try float_of(cuts.boundaries[at])))
            try place(made, 3, (try integer(cuts.sides[2 * at])))
            try place(made, 4, (try integer(cuts.sides[2 * at + 1])))
            made

        def integers(numbers: view[i64]) -> py::Object error[VectorError]:
            made: py::Object = get PyTuple_New(numbers.len.isize()) else raise VectorError.Stopped
            for at, number in numbers.enumerate():
                try place(made, at.isize(), (try integer(number)))
            made

        # Vectors of `width` numbers as a tuple of tuples: a single one without numbers where the width is nought.
        def vectors(numbers: view[f64], width: usize) -> py::Object error[VectorError]:
            made: py::Object = get PyTuple_New((numbers.len / width if width > 0 else 1).isize()) else raise VectorError.Stopped
            for at in 0..<PyTuple_Size(made).usize():
                try place(made, at.isize(), (try tuple_of(numbers[at * width:(at + 1) * width])))
            made

        def float_of(number: f64) -> py::Object error[VectorError]:
            get PyFloat_FromDouble(number) else raise VectorError.Stopped

        def tuple_of(numbers: view[f64]) -> py::Object error[VectorError]:
            made: py::Object = get PyTuple_New(numbers.len.isize()) else raise VectorError.Stopped
            for at, number in numbers.enumerate():
                try place(made, at.isize(), (try float_of(number)))
            made

    public:
        # Adds each `width` numbers as a tuple to a list.
        def give_vectors(numbers: view[f64], width: usize, given: py::Object) -> void error[VectorError]:
            try give_rows(numbers, numbers.len / width if width > 0 else 0, width, given)

        # The same for `rows` vectors, which may have no numbers.
        def give_rows(numbers: view[f64], rows: usize, width: usize, given: py::Object) -> void error[VectorError]:
            for at in 0..<rows:
                try append(given, (try tuple_of(numbers[at * width:(at + 1) * width])))

        # Adds a tuple of the places of its factors to a list for each product.
        def give_factors(basis: Monomials&, given: py::Object) -> void error[VectorError] can[Abort.Panic]:
            for term in 0..<MonomialBases::count(basis):
                try append(given, (try integers(basis.indices[basis.offsets[term]:basis.offsets[term + 1]])))

        def give_cuts(cuts: CutDirections&, given: py::Object) -> void error[VectorError] can[Abort.Panic]:
            for at in 0..<cuts.ends.count:
                try append(given, (try cut_tuple(cuts, at)))

        # Adds each degree with its direction to a list.
        def give_degrees(growth: PolynomialGrowth&, given: py::Object) -> void error[VectorError] can[Abort.Panic]:
            for at, end in growth.ends.enumerate():
                degree: py::Object = try integer(growth.degrees[at])
                direction: py::Object = try tuple_of(growth.directions[(growth.ends[at - 1] if at > 0 else 0):end])
                try append(given, (try pair(degree, direction)))

        def give_prototypes(prototypes: view[f64], width: usize, given: py::Object) -> void error[VectorError]:
            try append(given, (try vectors(prototypes, width)))

        # Adds the allowances of the categories and the prototypes of each candidate to a list.
        def give_growth(growth: PrototypeGrowth&, width: usize, given: py::Object) -> void error[VectorError] can[Abort.Panic]:
            for at, end in growth.ends.enumerate():
                allowances: py::Object = try integers(Rows::row(&growth.allowances, at.i64()))
                centers: py::Object = try vectors(growth.prototypes[(growth.ends[at - 1] if at > 0 else 0):end], width)
                try append(given, (try pair(allowances, centers)))
