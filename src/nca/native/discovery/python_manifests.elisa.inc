"""What a Python caller's experts declare, and what one that is made of them declares then."""
include "../public/combined_experts.elisa"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyUnicode_AsUTF8AndSize(value: py::Object, size: mutable isize&) -> uintptr
extern PyUnicode_FromStringAndSize(text: cstr, size: isize) -> py::Object?

module PythonManifests:
    public:
        # What an expert made of a tuple of manifests declares, in a row: 1 if every part declares its effects and else 0, the
        # cost, the slots whose calls are declared, and for each two numbers, and then the expected calls. The names of the
        # effects are added to a list.
        def combined(manifests: py::Object, slots: usize, overhead: f64, effects: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            parts: darray[ExpertManifest] = [try described(try PythonValues::item(manifests, at)) for at in 0..<PyTuple_Size(manifests)]
            raise NumberingError.Malformed if any part in parts where part.contract.slots.count != 0 and part.contract.slots.count != slots
            declared: bool = try tell_effects(parts[:], effects)
            row_of(CombinedExperts::costs(parts[:], slots, overhead), declared)

    private:
        # Whether every part declares its effects, which are then added to a list.
        def tell_effects(parts: view[ExpertManifest], effects: py::Object) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try add_names((get CombinedExperts::effects(parts) else return false), effects)
            true

        def add_names(names: darray[sview], texts: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for name in names:
                text: py::Object = get PyUnicode_FromStringAndSize(name.data, name.len.isize()) else raise NumberingError.Raised
                try PythonCalls::append_new(texts, text)

        def row_of(costs: ManifestCosts, declared: bool) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            row: mutable darray[f64] = [1.0 if declared else 0.0, costs.cost, costs.calls.count.f64()]
            row.extend(numbers(costs.calls))
            row.extend(numbers(get costs.expected else []))
            row

        def numbers(calls: darray[ManifestCalls]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [count for counted in calls for count in [counted.fixed, counted.per_element]]

        def real_of(value: py::Object, name: cstr) -> f64 error[NumberingError]:
            held: py::Object = try PythonCalls::part(value, name)
            defer block:
                Py_DecRef(held)
            read: f64 = PyFloat_AsDouble(held)
            raise NumberingError.Raised if read == -1.0 and PyErr_Occurred() != null
            read

        # The bytes of a text, which last as long as it does.
        def name_of(value: py::Object) -> sview error[NumberingError] can[Abort.Panic]:
            bytes: view[u8] =
                size: mutable isize = 0
                address: uintptr = PyUnicode_AsUTF8AndSize(value, &size)
                raise NumberingError.Raised if address == 0
                DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast
            bytes.sview()

        # The items of an attribute, a tuple which is the caller's to let go, or null for none.
        def items(value: py::Object, name: cstr) -> py::Object? error[NumberingError]:
            held: py::Object = try PythonCalls::part(value, name)
            defer block:
                Py_DecRef(held)
            return null if Py_IsNone(held) != 0
            get PySequence_Tuple(held) else raise NumberingError.Raised

        def calls_of(manifest: py::Object, name: cstr) -> darray[ManifestCalls]? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held: py::Object = get (try items(manifest, name)) else return null
            defer block:
                Py_DecRef(held)
            for at in 0..<PyTuple_Size(held) |rows: darray[ManifestCalls] = []| -> rows:
                counted: py::Object = try PythonValues::item(held, at)
                rows.push(ManifestCalls{fixed: try real_of(counted, "fixed"), per_element: try real_of(counted, "per_element")})

        def effects_of(manifest: py::Object) -> darray[sview]? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held: py::Object = get (try items(manifest, "effects")) else return null
            defer block:
                Py_DecRef(held)
            for at in 0..<PyTuple_Size(held) |names: darray[sview] = []| -> names:
                names.push(try name_of(try PythonValues::item(held, at)))

        def slots_of(manifest: py::Object) -> isize error[NumberingError]:
            contract: py::Object = try PythonCalls::part(manifest, "contract")
            defer block:
                Py_DecRef(contract)
            slots: py::Object = get (try items(contract, "slots")) else raise NumberingError.Malformed
            defer block:
                Py_DecRef(slots)
            PyTuple_Size(slots)

        # Only what is combined is read: the slots are counted, and the names and types stay empty.
        def described(manifest: py::Object) -> ExpertManifest error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            costs: ManifestCosts =
                cost: f64 = try real_of(manifest, "cost")
                calls: darray[ManifestCalls]? = try calls_of(manifest, "calls")
                expected: darray[ManifestCalls]? = try calls_of(manifest, "expected_calls")
                ManifestCosts{cost: cost, calls: get calls else [], expected: expected}
            effects: darray[sview]? = try effects_of(manifest)
            contract: ManifestContract =
                slots: isize = try slots_of(manifest)
                ManifestContract{inputs: [], output: "", slots: [ManifestSlot{inputs: [], output: ""} for _ in 0..<slots]}
            ExpertManifest{identity: "", version: "", contract: contract, costs: costs, effects: effects, entries: []}
