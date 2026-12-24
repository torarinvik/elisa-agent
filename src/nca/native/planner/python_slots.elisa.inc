"""Plans of a Python caller as programs of the slotted runner."""
include "./slot_programs.elisa.inc"
include "../credit/python_refusals.elisa.inc"

extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PySequence_Index(values: py::Object, value: py::Object) -> isize

# What the caller gives of a plan. The program numbers what it comes to by its places in these lists.
struct SlottedHeld:
    # The kinds of a plan that is an input, and of one that applies an expert.
    kinds: py::Object
    # Refusals of an input that is not there, of a plan with too few or too many slots filled, and of any other kind of plan.
    refusals: py::Object
    # The plans, and the tuples of types that they run from.
    plans: py::Object
    given: py::Object
    # A function that is given the description of each expert that is called, once, when it is first met, and the numbers of
    # these experts by reference, a dictionary. The function raises where the expert cannot be called.
    accept: py::Object
    numbers: py::Object

const enum PlanKinds of i64:
    Given = 0
    Apply = 1

const enum SlottedRefusal of i64:
    Input = 0
    Slots = 1
    Kind = 2

module PythonSlots:
    private:
        # The most codes of a program, which is far more than any plan that fits in memory has.
        const MostCodes: i64 = 0x4000000000000000

        # Has the caller told why its plan is refused.
        def refused(held: SlottedHeld, refusal: SlottedRefusal) -> NumberingError:
            catch PythonRefusals::refuse(try PythonValues::item(held.refusals, refusal.i64().isize()) else return NumberingError.Raised):
                _: NumberingError.Raised
                error reason: reason

        def count_of(values: py::Object) -> isize error[NumberingError]:
            count: isize = PyTuple_Size(values)
            raise NumberingError.Raised if count < 0
            count

        def is_kind(held: SlottedHeld, plan: py::Object, kind: PlanKinds) -> bool error[NumberingError]:
            told: i32 = PyObject_IsInstance(plan, try PythonValues::item(held.kinds, kind.i64().isize()))
            raise NumberingError.Raised if told < 0
            told != 0

        # Adds a value to a list and gives its place there.
        def appended(values: py::Object, value: py::Object) -> i64 error[NumberingError]:
            raise NumberingError.Raised if PyList_Append(values, value) != 0
            PyList_Size(values).i64() - 1

        # The place that an input says, or the first of its type.
        def place_of(held: SlottedHeld, plan: py::Object, types: py::Object) -> i64 error[NumberingError]:
            wanted: py::Object = try PythonCalls::part(plan, "type_id")
            defer block:
                Py_DecRef(wanted)
            position: py::Object = try PythonCalls::part(plan, "position")
            defer block:
                Py_DecRef(position)
            if Py_IsNone(position) != 0:
                first: i64 = PySequence_Index(types, wanted).i64()
                raise refused(held, SlottedRefusal.Input) if first < 0
                return first
            place: i64 = try PythonValues::whole(position)
            raise refused(held, SlottedRefusal.Input) if place < 0 or place >= (try count_of(types)).i64()
            same: py::Object = try PythonCalls::equality(try PythonValues::item(types, place.isize()), wanted)
            defer block:
                Py_DecRef(same)
            raise refused(held, SlottedRefusal.Input) if not (try PythonCalls::truth(same))
            place

        # The number of an expert, by its reference.
        def number_of(held: SlottedHeld, plan: py::Object) -> i64 error[NumberingError]:
            expert: py::Object = try PythonCalls::part(plan, "module")
            defer block:
                Py_DecRef(expert)
            manifest: py::Object = try PythonCalls::part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            reference: py::Object = try PythonCalls::part(manifest, "ref")
            defer block:
                Py_DecRef(reference)
            _ =
                known: i64 = try PythonValues::number_held(held.numbers, reference)
                return known if known != PythonValues::Unnumbered
            Py_DecRef(get PyObject_CallOneArg(held.accept, manifest) else raise NumberingError.Raised)
            try PythonValues::value_number(reference, held.numbers, PyDict_Size(held.numbers).i64())

        def arguments_of(held: SlottedHeld, plan: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            plans: py::Object = try PythonCalls::part(plan, "args")
            defer block:
                Py_DecRef(plans)
            for place in 0..<(try count_of(plans)) |arguments: darray[i64] = []| -> arguments:
                arguments.push(try appended(held.plans, try PythonValues::item(plans, place)))

        # The plans that fill the slots of an application, each with the types that its slot is called with.
        def fillings_of(held: SlottedHeld, plan: py::Object) -> darray[ScopedPlan] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            plans: py::Object = try PythonCalls::part(plan, "slots")
            defer block:
                Py_DecRef(plans)
            contract: py::Object = try PythonCalls::part(plan, "contract")
            defer block:
                Py_DecRef(contract)
            slots: py::Object = try PythonCalls::part(contract, "slots")
            defer block:
                Py_DecRef(slots)
            raise refused(held, SlottedRefusal.Slots) if (try count_of(plans)) != (try count_of(slots))
            for place in 0..<(try count_of(plans)) |found: darray[ScopedPlan] = []| -> found:
                types: py::Object = try PythonValues::item(try PythonValues::item(slots, place), 0)
                found.push(ScopedPlan{plan: try appended(held.plans, try PythonValues::item(plans, place)), given: try appended(held.given, types), count: (try count_of(types)).i64()})

    public:
        def part(held: SlottedHeld, number: i64, given: i64) -> PlanPart error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            plan: py::Object = try PythonCalls::listed(held.plans, number)
            return PlanPart.Given(try place_of(held, plan, try PythonCalls::listed(held.given, given))) if try is_kind(held, plan, PlanKinds.Given)
            raise refused(held, SlottedRefusal.Kind) if not (try is_kind(held, plan, PlanKinds.Apply))
            PlanPart.Call(try number_of(held, plan), try arguments_of(held, plan), try fillings_of(held, plan))

        # The program of the first of the plans, which runs from the first of the tuples of types. A plan is refused for the first
        # thing that is wrong in the order of the program: a body before those that fill its slots, and in a body an application
        # before its arguments, the first of these first. Of one application the expert is looked at before its slots.
        def program(kinds: py::Object, refusals: py::Object, plans: py::Object, given: py::Object, accept: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            numbers: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(numbers)
            count: i64 = (try count_of(try PythonCalls::listed(given, 0))).i64()
            can PlanParts with PartsInPython(SlottedHeld{kinds: kinds, refusals: refusals, plans: plans, given: given, accept: accept, numbers: numbers}):
                return try SlotPrograms::of(ScopedPlan{plan: 0, given: 0, count: count}, MostCodes) else raise NumberingError.Raised

handler static PartsInPython(held: SlottedHeld) for PlanParts:
    def part(plan: i64, given: i64) -> PlanPart error[PlannerError]:
        catch PythonSlots::part(held, plan, given):
            part: part
            error _: raise PlannerError.Stopped
