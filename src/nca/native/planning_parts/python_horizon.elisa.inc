"""A Python caller's episodes of contexts and audits, by the numbers that dictionaries give contexts and depths."""
include "./python_pairs.elisa.inc"

extern PyObject_GetAttr(item: py::Object, field: py::Object) -> py::Object?
extern PyMapping_Items(mapping: py::Object) -> py::Object?
extern PyDict_Size(items: py::Object) -> isize
extern PyList_Size(items: py::Object) -> isize
extern PySequence_GetItem(items: py::Object, index: isize) -> py::Object?
extern PyFloat_AsDouble(number: py::Object) -> f64
extern PyErr_Occurred() -> py::Object?

struct HorizonRows:
    contexts: darray[i64]
    steps: darray[i64]
    best: darray[f64]
    values: darray[f64]

struct HorizonEpisode:
    memory: owned region
    rows: HorizonRows @memory

# Read only the supplied entries. Negative infinity is reserved for absent depths.
def read_choices(audit: py::Object, field: py::Object, columns: py::Object, row: mutable view[f64]) -> void error[HorizonError] can[Abort.Panic]:
    items: py::Object =
        mapping: py::Object = get PyObject_GetAttr(audit, field) else raise HorizonError.InvalidEpisode
        defer block:
            Py_DecRef(mapping)
        get PyMapping_Items(mapping) else raise HorizonError.InvalidEpisode
    defer block:
        Py_DecRef(items)
    for index in 0..<PyList_Size(items) |row|:
        item: py::Object = get PySequence_GetItem(items, index) else raise HorizonError.InvalidEpisode
        defer block:
            Py_DecRef(item)
        raise HorizonError.InvalidEpisode if PyTuple_Size(item) != 2
        column =
            depth: py::Object = get PyTuple_GetItem(item, 0) else raise HorizonError.InvalidEpisode
            label_code(columns, depth)
        raise HorizonError.InvalidEpisode if column < 0 or column.usize() >= row.len
        row[column] <-
            value =
                number: py::Object = get PyTuple_GetItem(item, 1) else raise HorizonError.InvalidEpisode
                PyFloat_AsDouble(number)
            raise HorizonError.InvalidEpisode if value == log(0.0) or (value == -1.0 and PyErr_Occurred() != null)
            value

def read_best(audit: py::Object, field: py::Object) -> f64 error[HorizonError]:
    number: py::Object = get PyObject_GetAttr(audit, field) else raise HorizonError.InvalidEpisode
    defer block:
        Py_DecRef(number)
    value = PyFloat_AsDouble(number)
    raise HorizonError.InvalidEpisode if value == -1.0 and PyErr_Occurred() != null
    value

def read_episode(iterator: py::Object, tuple_type: py::Object, unpack: py::Object, labels: py::Object, columns: py::Object, missing: py::Object, maximum: py::Object, choices: py::Object) -> HorizonRows error[HorizonError] can[Memory.Allocate, Abort.Panic]:
    width = PyDict_Size(columns)
    raise HorizonError.InvalidEpisode if width <= 0 or PyIter_Check(iterator) == 0
    while true |contexts: mutable darray[i64] = [], steps: mutable darray[i64] = [], best: mutable darray[f64] = [], values: mutable darray[f64] = []| -> HorizonRows{contexts: contexts, steps: steps, best: best, values: values}:
        pair: py::Object =
            item: py::Object = get PyIter_Next(iterator) else break
            get take_pair(item, tuple_type, unpack) else raise HorizonError.InvalidEpisode
        defer block:
            Py_DecRef(pair)
        raise HorizonError.InvalidEpisode if PyTuple_Size(pair) != 2
        contexts <-
            code =
                label: py::Object = get PyTuple_GetItem(pair, 0) else raise HorizonError.InvalidEpisode
                label_code(labels, label)
            raise HorizonError.InvalidEpisode if code < 0
            contexts.push(code)
        audit: py::Object = get PyTuple_GetItem(pair, 1) else raise HorizonError.InvalidEpisode
        if audit != missing:
            steps <- steps.push(contexts.len.i64() - 1)
            best <- best.push(try read_best(audit, maximum))
            start = values.len
            for _ in 0..<width |values|:
                values <- values.push(log(0.0))
            try read_choices(audit, choices, columns, values[start:]) can Abort.Panic

def pack_episode(iterator: py::Object, tuple_type: py::Object, unpack: py::Object, labels: py::Object, columns: py::Object, missing: py::Object, maximum: py::Object, choices: py::Object) -> HorizonEpisode error[HorizonError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    HorizonEpisode{memory: move memory, rows: try read_episode(iterator, tuple_type, unpack, labels, columns, missing, maximum, choices) can[Memory.Allocate, Abort.Panic]}

def episode_size(episode: HorizonEpisode&) -> usize:
    episode.rows.contexts.len

def run_packed(episode: HorizonEpisode&, depths: view[i64], costs: view[f64], rate: f64, settle: i64, check: i64, visits: mutable view[i64], losses: mutable view[f64], selected: mutable view[i64]) -> void error[HorizonError] can[Memory.Allocate, Abort.Panic]:
    try AdaptiveHorizon::run(depths, costs, rate, settle, check, episode.rows.contexts[:], episode.rows.steps[:], episode.rows.best[:], episode.rows.values[:], visits, losses, selected) can[Memory.Allocate, Abort.Panic]
