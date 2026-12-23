"""What a Python caller has raised where it is refused: a tuple of a kind of error and a text."""
include "../credit/calls.elisa.inc"

extern PyErr_SetObject(kind: py::Object, value: py::Object) -> void

module PythonRefusals:
    public:
        def refuse(refusal: py::Object) -> void error[NumberingError]:
            PyErr_SetObject((try PythonValues::item(refusal, 0)), (try PythonValues::item(refusal, 1)))
            raise NumberingError.Raised
