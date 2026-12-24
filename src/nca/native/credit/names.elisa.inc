"""Names for a Python caller."""
include "./calls.elisa.inc"

extern PyUnicode_FromStringAndSize(text: cstr, size: isize) -> py::Object?

module PythonNames:
    public:
        # A new string, which the caller gives back.
        def named(name: sview) -> py::Object error[NumberingError]:
            get PyUnicode_FromStringAndSize(name.data, name.len.isize()) else raise NumberingError.Raised
