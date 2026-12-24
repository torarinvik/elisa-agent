"""
Records of a store for a Python caller. A page is read without Python's lock and kept here, and its records become objects
of the caller's class when they are asked for. Records that follow one another share what they have in common.
"""
include "./python_records.elisa.inc"
include "../public/memory/records.elisa"

extern PyType_GenericAlloc(type: py::Object, items: isize) -> py::Object?
extern PyObject_GenericSetAttr(value: py::Object, name: py::Object, attribute: py::Object) -> i32
extern PyUnicode_InternFromString(text: cstr) -> py::Object?
extern PyUnicode_FromStringAndSize(text: u8&, size: isize) -> py::Object?
extern PyBytes_FromStringAndSize(bytes: u8&, size: isize) -> py::Object?
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyLong_FromString(text: cstr, end: uintptr, base: i32) -> py::Object?
extern PyBool_FromLong(value: isize) -> py::Object?
# With an empty format it gives `None`.
extern Py_BuildValue(format: cstr) -> py::Object?

# References that a caller asked for, and which of them come next.
struct KeptRequest:
    memory: owned region
    store: RecordStore @memory
    references: darray[darray[u8]] @memory
    # Of the bytes of each record, where these are asked for and not all.
    parts: darray[BytesPart] @memory
    window: mutable RecordWindow

struct PageRecords:
    # None for records that were asked for by reference.
    places: darray[u64]
    references: darray[darray[u8]]
    values: darray[RecordValue]
    # Whether the channel does not have the reference that was to come next.
    missing: bool

struct KeptPage:
    memory: owned region
    read: PageRecords @memory

# Parts of the bytes of a page's records.
struct KeptColumns:
    memory: owned region
    read: RecordColumns @memory

struct PageBytes:
    values: darray[darray[u8]]
    missing: bool

# What a record says besides its bytes, as objects that the list of those made in this call holds.
struct RecordObjects:
    kind: py::Object
    producer: py::Object
    observed_at: py::Object
    parents: py::Object
    confidence: py::Object
    supersedes: py::Object

# The names of a record's attributes, held in the same way.
struct RecordNames:
    kind: py::Object
    payload: py::Object
    producer: py::Object
    observed_at: py::Object
    parents: py::Object
    confidence: py::Object
    supersedes: py::Object

module PythonRecordPages:
    private:
        # A new object, which the list HELD has from now on.
        def holding(held: py::Object, value: py::Object?) -> py::Object error[NumberingError]:
            made: py::Object = get value else raise NumberingError.Raised
            # The list has it alone from here on.
            try PythonCalls::append_new(held, made)
            made

        def text(bytes: view[u8]) -> py::Object? can[Abort.Panic]:
            nothing: u8 = 0
            PyUnicode_FromStringAndSize(&bytes[0] if bytes.len > 0 else &nothing, bytes.len.isize())

        def bytes_of(bytes: view[u8]) -> py::Object? can[Abort.Panic]:
            nothing: u8 = 0
            PyBytes_FromStringAndSize(&bytes[0] if bytes.len > 0 else &nothing, bytes.len.isize())

        # A number of the kind that its spelling has. The store has checked the spelling.
        def number(token: view[u8]) -> py::Object? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Py_BuildValue("") if token.sview() == "null"
            return PyBool_FromLong(1) if token.sview() == "true"
            return PyBool_FromLong(0) if token.sview() == "false"
            if any byte in token where byte == '.' or byte == 'e':
                parsed: F64Parse = f64_parse(token.sview())
                PyFloat_FromDouble(parsed.value)
            else:
                spelling: darray[u8] = [(token[place] if place < token.len else 0) for place in 0..<(token.len + 1)]
                PyLong_FromString((&spelling[0]).cast[cstr], 0, 10)

        def parents(references: view[darray[u8]]) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(references.len.isize()) else raise NumberingError.Raised
            for place, reference in references.enumerate():
                raise NumberingError.Raised if PyTuple_SetItem(made, place.isize(), get text(reference[:]) else raise NumberingError.Raised) != 0
            made

        # The one of the parents that the record takes the place of.
        def superseded(value: RecordValue&, parents: py::Object, held: py::Object) -> py::Object error[NumberingError] can[Abort.Panic]:
            for place, reference in value.parents.enumerate():
                return try PythonValues::item(parents, place.isize()) if value.supersedes.count > 0 and reference[:].sview() == value.supersedes[:].sview()
            try holding(held, Py_BuildValue(""))

        def same(left: darray[u8]&, right: darray[u8]&) -> bool can[Abort.Panic]:
            left[:].sview() == right[:].sview()

        def same_parents(left: RecordValue&, right: RecordValue&) -> bool can[Abort.Panic]:
            left.parents.count == right.parents.count and all place, reference in left.parents.enumerate() where reference[:].sview() == right.parents[place][:].sview()

        def first(value: RecordValue&, held: py::Object) -> RecordObjects error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            ancestors: py::Object = try holding(held, try parents(value.parents[:]))
            RecordObjects{
                kind: try holding(held, text(value.type_id[:])), producer: try holding(held, text(value.producer[:])),
                observed_at: try holding(held, number(value.observed_at[:])), parents: ancestors,
                confidence: try holding(held, number(value.confidence[:])), supersedes: try superseded(value, ancestors, held)}

        # The objects of a record that comes after one with the objects EARLIER.
        def next(value: RecordValue&, before: RecordValue&, earlier: RecordObjects, held: py::Object) -> RecordObjects error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            related: bool = same_parents(value, before)
            ancestors: py::Object = earlier.parents if related else try holding(held, try parents(value.parents[:]))
            RecordObjects{
                kind: earlier.kind if same(&value.type_id, &before.type_id) else try holding(held, text(value.type_id[:])),
                producer: earlier.producer if same(&value.producer, &before.producer) else try holding(held, text(value.producer[:])),
                observed_at: earlier.observed_at if same(&value.observed_at, &before.observed_at) else try holding(held, number(value.observed_at[:])),
                parents: ancestors,
                confidence: earlier.confidence if same(&value.confidence, &before.confidence) else try holding(held, number(value.confidence[:])),
                supersedes: earlier.supersedes if related and same(&value.supersedes, &before.supersedes) else try superseded(value, ancestors, held)}

        def names(held: py::Object) -> RecordNames error[NumberingError]:
            RecordNames{
                kind: try holding(held, PyUnicode_InternFromString("type_id")), payload: try holding(held, PyUnicode_InternFromString("payload")),
                producer: try holding(held, PyUnicode_InternFromString("producer")), observed_at: try holding(held, PyUnicode_InternFromString("observed_at")),
                parents: try holding(held, PyUnicode_InternFromString("parents")), confidence: try holding(held, PyUnicode_InternFromString("confidence")),
                supersedes: try holding(held, PyUnicode_InternFromString("supersedes"))}

        def put(record: py::Object, name: py::Object, value: py::Object) -> void error[NumberingError]:
            raise NumberingError.Raised if PyObject_GenericSetAttr(record, name, value) != 0

        # A record of the caller's class. The store has checked what the class would check.
        def record(class_of: py::Object, names: RecordNames&, objects: RecordObjects&, payload: view[u8]) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyType_GenericAlloc(class_of, 0) else raise NumberingError.Raised
            bytes: py::Object = get bytes_of(payload) else raise NumberingError.Raised
            defer block:
                Py_DecRef(bytes)
            try put(made, names.kind, objects.kind)
            try put(made, names.payload, bytes)
            try put(made, names.producer, objects.producer)
            try put(made, names.observed_at, objects.observed_at)
            try put(made, names.parents, objects.parents)
            try put(made, names.confidence, objects.confidence)
            try put(made, names.supersedes, objects.supersedes)
            made

    public:
        # Adds the records to the list RECORDS.
        def add_records(values: view[RecordValue], class_of: py::Object, records: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return if values.len == 0
            held: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(held)
            spelled: RecordNames = try names(held)
            for place, value in values.enumerate() |objects: RecordObjects = try first(&values[0], held)|:
                objects <- try next(&value, &values[place - 1], objects, held) if place > 0 else objects
                try PythonCalls::append_new(records, try record(class_of, &spelled, &objects, value.payload[:]))

        # The place and the reference of a record, and the record.
        def row(place: u64, reference: view[u8], record: py::Object) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(3) else raise NumberingError.Raised
            Py_IncRef(record)
            raise NumberingError.Raised if PyTuple_SetItem(made, 0, try PythonCalls::integer(place.i64())) != 0
            raise NumberingError.Raised if PyTuple_SetItem(made, 1, get text(reference) else raise NumberingError.Raised) != 0
            raise NumberingError.Raised if PyTuple_SetItem(made, 2, record) != 0
            made

module RecordRequests:
    public:
        def records(request: mutable KeptRequest&) -> PageRecords error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            batch: RecordBatch =
                references: darray[darray[u8]] = wanted(request)
                try IndexedPages::lookup_records(file(&request.store), request.store.channel[:], &references, request.store.budget, request.store.room)
            request.window <- after(request, batch.values.count, batch.next_window)
            PageRecords{places: [], references: [], values: batch.values, missing: batch.missing}

        def payloads(request: mutable KeptRequest&) -> PageBytes error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            batch: RecordPayloadBatch =
                references: darray[darray[u8]] = wanted(request)
                try IndexedPages::lookup_payloads(file(&request.store), request.store.channel[:], &references, request.store.budget, request.store.room)
            request.window <- after(request, batch.values.count, batch.next_window)
            PageBytes{values: batch.values, missing: batch.missing}

        def columns(request: mutable KeptRequest&) -> RecordColumns error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            read: RecordColumns =
                texts: darray[sview] = [reference[:].sview() for reference in asked_for(request)]
                try IndexedPages::lookup_parts(file(&request.store), request.store.channel[:], texts[:], request.parts[:], request.store.budget, request.store.room)
            request.window <- after(request, read.count, read.next_window)
            read

        def replayed(path: cstr, query: RecordQuery, budget: usize, room: usize) -> PageRecords error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            rows: darray[ReplayRecord] = try IndexedPages::replay_records(path, query, budget, room)
            PageRecords{places: [row.position for row in rows], references: [row.reference for row in rows], values: [row.value for row in rows], missing: false}

    private:
        def file(store: RecordStore&) -> cstr can[Abort.Panic, Unsafe.PointerCast]:
            (&store.path[0]).cast[cstr]

        def asked_for[@request](request: KeptRequest& @request) -> view[darray[u8]] @request can[Abort.Panic]:
            request.references[request.window.next:request.window.next + min(request.window.width, request.references.count - request.window.next)]

        def wanted(request: KeptRequest&) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            [reference.clone() for reference in asked_for(request)]

        def after(request: KeptRequest&, count: usize, width: usize) -> RecordWindow:
            RecordWindow{next: request.window.next + count, width: width}
