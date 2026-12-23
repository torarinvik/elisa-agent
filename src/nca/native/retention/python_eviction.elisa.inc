"""Eviction for a Python caller, whose store and gates are its own objects."""
include "../credit/calls.elisa.inc"
include "../public/memory/eviction.elisa"

extern PyUnicode_FromStringAndSize(text: cstr, size: isize) -> py::Object?
extern PyBytes_FromStringAndSize(bytes: u8&, size: isize) -> py::Object?
extern PyErr_GetRaisedException() -> py::Object?
extern PyErr_SetRaisedException(raised: py::Object) -> void

# What the tuple of a caller holds: what removes records and what withdraws them, and an array for the bytes that were freed.
# `remove` takes the records, bytes that tell which are guarded, the bytes that are needed or -1, and the array.
const enum ShelfHeld of i64:
    Remove = 0
    Withdraw = 1
    Freed = 2

module PythonShelf:
    private:
        def held(caller: py::Object, place: ShelfHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def names(records: view[sview]) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(records.len.isize()) else raise NumberingError.Raised
            for place, record in records.enumerate():
                name: py::Object = get PyUnicode_FromStringAndSize(record.data, record.len.isize()) else raise NumberingError.Raised
                raise NumberingError.Raised if PyTuple_SetItem(made, place.isize(), name) != 0
            made

        def flags(guarded: view[bool]) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            bytes: darray[u8] = [1.u8() if flag else 0.u8() for flag in guarded]
            nothing: u8 = 0
            get PyBytes_FromStringAndSize(&bytes[0] if bytes.count > 0 else &nothing, bytes.count.isize()) else raise NumberingError.Raised

    public:
        def remove(caller: py::Object, records: view[sview], guarded: view[bool], needed: i64) -> usize error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            named: py::Object = try names(records)
            defer block:
                Py_DecRef(named)
            kept: py::Object = try flags(guarded)
            defer block:
                Py_DecRef(kept)
            target: py::Object = try PythonCalls::integer(needed)
            defer block:
                Py_DecRef(target)
            arguments: py::Object[4] = [named, kept, target, (try held(caller, ShelfHeld.Freed))]
            answer: py::Object = try PythonCalls::applied((try held(caller, ShelfHeld.Remove)), arguments[:])
            defer block:
                Py_DecRef(answer)
            count: i64 = try PythonValues::whole(answer)
            raise NumberingError.Malformed if count < 0 or count > records.len.i64()
            count.usize()

        def withdraw(caller: py::Object, gone: view[sview]) -> void error[NumberingError]:
            named: py::Object = try names(gone)
            defer block:
                Py_DecRef(named)
            answer: py::Object = get PyObject_CallOneArg((try held(caller, ShelfHeld.Withdraw)), named) else raise NumberingError.Raised
            Py_DecRef(answer)

# FREED is the array that the caller's `remove` fills.
handler static ShelfPython(caller: py::Object, freed: view[u64]) for RecordShelf:
    def remove(records: view[sview], guarded: view[bool], needed: u64?, charges: mutable view[u64]) -> usize error[EvictionError]:
        reached: i64 =
            target: u64 = get needed else 0xffffffffffffffff
            catch PythonShelf::remove(caller, records, guarded, -1 if target > 0x7fffffffffffffff else target.i64()):
                count: count.i64()
                error _: -1
        for place in 0..<records.len |charges|:
            charges[place] <- freed[place]
        raise EvictionError.Store if reached < 0
        reached.usize()

    # What stopped the removal is raised after the withdrawal.
    def withdraw(gone: view[sview]) -> void error[EvictionError]:
        stopped: py::Object? = PyErr_GetRaisedException()
        catch PythonShelf::withdraw(caller, gone):
            _: PyErr_SetRaisedException(get stopped else return)
            error _: raise EvictionError.Store
