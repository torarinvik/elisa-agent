"""
Records of a Python caller, read here for one call. A record is any object with the attributes of a `MemoryRecord`. A text
counts by what it says, whatever its class adds. A whole number keeps all its digits, and a truth value stays one.
"""
include "../credit/calls.elisa.inc"
include "./records.elisa.inc"

extern PyUnicode_AsUTF8AndSize(value: py::Object, size: mutable isize&) -> uintptr
extern PyBytes_AsStringAndSize(value: py::Object, bytes: mutable uintptr&, size: mutable isize&) -> i32
extern PyIndex_Check(value: py::Object) -> i32
extern PyNumber_ToBase(value: py::Object, base: i32) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern Py_IsTrue(value: py::Object) -> i32
extern Py_IsFalse(value: py::Object) -> i32

module PythonRecords:
    private:
        def lent(address: uintptr, size: isize) -> view[u8] can[Unsafe.PointerCast]:
            DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast

        # An attribute that lives as long as the list HELD.
        def part(record: py::Object, name: cstr, held: py::Object) -> py::Object error[NumberingError]:
            value: py::Object = try PythonCalls::part(record, name)
            try PythonCalls::append_new(held, value)
            value

        def text(value: py::Object) -> view[u8] error[NumberingError] can[Unsafe.PointerCast]:
            size: mutable isize = 0
            address: uintptr = PyUnicode_AsUTF8AndSize(value, &size)
            raise NumberingError.Raised if address == 0
            lent(address, size)

        def bytes(value: py::Object) -> view[u8] error[NumberingError] can[Unsafe.PointerCast]:
            address: mutable uintptr = 0
            size: mutable isize = 0
            raise NumberingError.Raised if PyBytes_AsStringAndSize(value, &address, &size) != 0
            lent(address, size)

        # A number as a record's encoding spells it.
        def number(value: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return "null"[:].clone() if Py_IsNone(value) != 0
            return "true"[:].clone() if Py_IsTrue(value) != 0
            return "false"[:].clone() if Py_IsFalse(value) != 0
            if PyIndex_Check(value) != 0:
                digits: py::Object = get PyNumber_ToBase(value, 10) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(digits)
                return (try text(digits)).clone()
            real: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if real == -1.0 and PyErr_Occurred() != null
            RecordCodec::decimal(real)

        def parents(value: py::Object) -> darray[darray[u8]] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for place in 0..<PyTuple_Size(value) |parents: darray[darray[u8]] = []| -> parents:
                parents.push((try text(try PythonValues::item(value, place))).clone())

        def superseded(value: py::Object) -> view[u8] error[NumberingError] can[Unsafe.PointerCast]:
            return ""[:] if Py_IsNone(value) != 0
            try text(value)

    public:
        # What a record holds, for as long as the list HELD lives.
        def read(record: py::Object, held: py::Object) -> RecordInput error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            type_id: view[u8] = try text(try part(record, "type_id", held))
            payload: view[u8] = try bytes(try part(record, "payload", held))
            producer: view[u8] = try text(try part(record, "producer", held))
            observed: darray[u8] = try number(try part(record, "observed_at", held))
            confidence: darray[u8] = try number(try part(record, "confidence", held))
            ancestors: darray[darray[u8]] = try parents(try part(record, "parents", held))
            RecordInput{type_id: type_id.sview(), payload: payload, producer: producer.sview(), observed_at: observed[:].sview(), parents: ancestors, confidence: confidence[:].sview(), supersedes: try superseded(try part(record, "supersedes", held))}

        def read_all(records: py::Object, held: py::Object) -> darray[RecordInput] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for place in 0..<PyTuple_Size(records) |inputs: darray[RecordInput] = []| -> inputs:
                inputs.push(try read((try PythonValues::item(records, place)), held))
