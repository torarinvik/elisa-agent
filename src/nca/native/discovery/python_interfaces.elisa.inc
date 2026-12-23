"""
Bridges, heads, companions and quotients for a Python caller (THEORY §36.40 to §36.58), who has the experts, what fits them and
the cases. An expert is asked by the caller's `invoke`, a function of the expert and the inputs of a case.
"""
include "./bridging.elisa.inc"
include "./heads.elisa.inc"
include "./companions.elisa.inc"
include "./quotients.elisa.inc"
include "./python_experts.elisa.inc"
include "../credit/python_refusals.elisa.inc"
include "../packages/python_values.elisa.inc"
include "std:sha256.elisa"

extern log2(value: f64) -> f64
extern PyObject_GetAttrString(value: py::Object, name: cstr) -> py::Object?
extern PyObject_RichCompareBool(first: py::Object, second: py::Object, operation: i32) -> i32
extern PyObject_Size(value: py::Object) -> isize
extern PySequence_List(value: py::Object) -> py::Object?
extern PySequence_Tuple(value: py::Object) -> py::Object?
extern PyList_AsTuple(value: py::Object) -> py::Object?

# What the tuple of a caller holds who has bridges fitted.
const enum BridgesHeld of i64:
    # The proposals of sources and of teachers, and the consumers: tuples.
    Sources = 0
    Teachers = 1
    Consumers = 2
    # A function of a source, a teacher and the number of a way that gives a bridge.
    Fit = 3
    # A function of a source, a teacher, a bridge and a consumer that gives a route.
    Complete = 4
    # Lists for the bridges, each with its source and its teacher, and for the routes.
    Bridges = 5
    Routes = 6

# What the tuple of a caller holds who has heads fitted.
const enum HeadsHeld of i64:
    # The proposals of features, a list that grows, and the cases and what they should give: tuples.
    Features = 0
    Rows = 1
    Targets = 2
    Invoke = 3
    # Functions: of a feature, what it says of the cases and the most heads there may be, that gives a tuple of heads; of a feature and
    # a head, that gives a route; of an answer and a target, whether it is right; and of a feature, a head or None and
    # the most features there may be, that gives a tuple of features.
    Fit = 4
    Compose = 5
    Correct = 6
    Refine = 7
    # A list of two places for what the feature in hand says of the cases, and its heads. A list for the routes.
    InHand = 8
    Routes = 9

# What the tuple of a caller holds who has companions tried.
const enum CompanionsHeld of i64:
    # The feature, the companions and the cases with their labels: tuples but for the feature.
    Feature = 0
    Companions = 1
    Rows = 2
    Labels = 3
    Invoke = 4
    # A function that joins two proposals, and a list for those joined.
    Join = 5
    Joined = 6

# What the tuple of a caller holds who has a quotient fitted.
const enum QuotientHeld of i64:
    # The expert, the cases with their labels, and `invoke`.
    Expert = 0
    Rows = 1
    Labels = 2
    Invoke = 3
    # A dictionary for the code of each key, and a list for that of any other.
    Codes = 4
    Fallback = 5
    # What is raised for a key that is no value to store, that is not finite, and whose tuples lie in one another too deeply.
    Refusals = 6

# The parts of proposals and contracts.
module PythonProposals:
    private:
        const Equal: i32 = 2

        def alike(first: py::Object, second: py::Object, name: cstr) -> bool error[NumberingError]:
            one: py::Object = try part(first, name)
            defer block:
                Py_DecRef(one)
            other: py::Object = try part(second, name)
            defer block:
                Py_DecRef(other)
            try equal(one, other)

        def equal(first: py::Object, second: py::Object) -> bool error[NumberingError]:
            answer: i32 = PyObject_RichCompareBool(first, second, Equal)
            raise NumberingError.Raised if answer < 0
            answer != 0

    public:
        # An attribute, which is the caller's to let go.
        def part(value: py::Object, name: cstr) -> py::Object error[NumberingError]:
            get PyObject_GetAttrString(value, name) else raise NumberingError.Raised

        # The contract of an expert.
        def contract(expert: py::Object) -> py::Object error[NumberingError]:
            manifest: py::Object = try part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            try part(manifest, "contract")

        # The expert of a proposal.
        def expert(proposal: py::Object) -> py::Object error[NumberingError]:
            try part(proposal, "expert")

        # Whether two contracts are the same but for what they give.
        def same_inputs(contract: py::Object, other: py::Object) -> bool error[NumberingError]:
            (try alike(contract, other, "inputs")) and (try alike(contract, other, "slots")) and (try alike(contract, other, "relevant"))

        # Whether the expert of a proposal takes what a contract does.
        def preserves(proposal: py::Object, contract_wanted: py::Object) -> bool error[NumberingError]:
            held: py::Object = try expert(proposal)
            defer block:
                Py_DecRef(held)
            own: py::Object = try contract(held)
            defer block:
                Py_DecRef(own)
            try same_inputs(own, contract_wanted)

        # The number of the type that an expert gives.
        def given_type(proposal: py::Object, types: py::Object) -> i64 error[NumberingError]:
            held: py::Object = try expert(proposal)
            defer block:
                Py_DecRef(held)
            own: py::Object = try contract(held)
            defer block:
                Py_DecRef(own)
            output: py::Object = try part(own, "output")
            defer block:
                Py_DecRef(output)
            try PythonValues::value_number(output, types, PyDict_Size(types).i64())

        # The number of the type that a consumer takes, or less than 0 where it takes something else or more than one, or does not
        # give what the contract does.
        def taken_type(consumer: py::Object, contract_wanted: py::Object, types: py::Object) -> i64 error[NumberingError]:
            own: py::Object = try contract(consumer)
            defer block:
                Py_DecRef(own)
            return -1 if not (try alike(own, contract_wanted, "output")) or (try size_of_part(own, "slots")) != 0 or (try size_of_part(own, "relevant")) != 0
            inputs: py::Object = try part(own, "inputs")
            defer block:
                Py_DecRef(inputs)
            return -1 if PyTuple_Size(inputs) != 1
            number: i64 = try PythonValues::number_held(types, (try PythonValues::item(inputs, 0)))
            number if number >= 0 else -1

        def size_of_part(value: py::Object, name: cstr) -> i64 error[NumberingError]:
            held: py::Object = try part(value, name)
            defer block:
                Py_DecRef(held)
            PyObject_Size(held).i64()

        # Whether the experts of all proposals of a tuple take what a contract does.
        def all_preserve(proposals: py::Object, contract_wanted: py::Object) -> bool error[NumberingError]:
            for at in 0..<PyTuple_Size(proposals):
                return false if not (try preserves((try PythonValues::item(proposals, at)), contract_wanted))
            true

        # Adds a tuple of the rows, each as a tuple, to a list, or answers false where there are none or one has not `width` values.
        def level(rows: py::Object, width: i64, given: py::Object) -> bool error[NumberingError]:
            listed: py::Object = get PySequence_List(rows) else raise NumberingError.Raised
            defer block:
                Py_DecRef(listed)
            for at in 0..<PyList_Size(listed):
                raise NumberingError.Raised if PyList_SetItem(listed, at, (get PySequence_Tuple(try PythonCalls::listed(listed, at.i64())) else raise NumberingError.Raised)) != 0
                return false if PyTuple_Size(try PythonCalls::listed(listed, at.i64())).i64() != width
            try PythonCalls::append_new(given, (get PyList_AsTuple(listed) else raise NumberingError.Raised))
            PyList_Size(listed) > 0

module PythonInterfaces:
    private:
        # The numbers of what an expert says of each case, equal answers alike.
        def answered(invoke: py::Object, expert: py::Object, rows: py::Object, numbers: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(rows) |answers: darray[i64] = []| -> answers:
                answer: py::Object = try PythonCalls::said(invoke, expert, (try PythonValues::item(rows, at)))
                defer block:
                    Py_DecRef(answer)
                answers.push(try PythonValues::value_number(answer, numbers, PyDict_Size(numbers).i64()))

        def numbered(values: py::Object, numbers: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(values) |found: darray[i64] = []| -> found:
                found.push(try PythonValues::value_number((try PythonValues::item(values, at)), numbers, PyDict_Size(numbers).i64()))

        def new_numbers() -> py::Object error[NumberingError]:
            get PyDict_New() else raise NumberingError.Raised

        def integer(number: i64) -> py::Object error[NumberingError]:
            get PyLong_FromLongLong(number) else raise NumberingError.Raised

        def called_with_three(function: py::Object, first: py::Object, second: py::Object, number: i64) -> py::Object error[NumberingError]:
            third: py::Object = try integer(number)
            defer block:
                Py_DecRef(third)
            arguments: py::Object[3] = [first, second, third]
            get PyObject_Vectorcall(function, &arguments[0], 3, 0) else raise NumberingError.Raised

        def in_hand(caller: py::Object, place: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try PythonExperts::held(caller, HeadsHeld.InHand.i64())), place)

        def keep_in_hand(caller: py::Object, place: isize, value: py::Object) -> void error[NumberingError]:
            raise NumberingError.Raised if PyList_SetItem((try PythonExperts::held(caller, HeadsHeld.InHand.i64())), place, value) != 0

        # Keeps what a feature says of the cases as a tuple.
        def observe_feature(caller: py::Object, feature: py::Object) -> void error[NumberingError]:
            expert: py::Object = try PythonProposals::expert(feature)
            defer block:
                Py_DecRef(expert)
            answers: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answers)
            try PythonExperts::ask((try PythonExperts::held(caller, HeadsHeld.Invoke.i64())), expert, (try PythonExperts::held(caller, HeadsHeld.Rows.i64())), answers)
            try keep_in_hand(caller, 0, (get PyList_AsTuple(answers) else raise NumberingError.Raised))

        # Takes up the route of a feature with each of the heads in hand.
        def take_up(caller: py::Object, feature: py::Object) -> void error[NumberingError]:
            for at in 0..<PyTuple_Size(try in_hand(caller, 1)):
                route: py::Object = try PythonCalls::called((try PythonExperts::held(caller, HeadsHeld.Compose.i64())), feature, (try PythonValues::item((try in_hand(caller, 1)), at)))
                try PythonCalls::append_new((try PythonExperts::held(caller, HeadsHeld.Routes.i64())), route)

        # Adds a value to a list, which then has it alone, and gives its place.
        def keep(values: py::Object, value: py::Object) -> i64 error[NumberingError]:
            try PythonCalls::append_new(values, value)
            PyList_Size(values).i64() - 1

        # A tuple of three values.
        def three(first: py::Object, second: py::Object, third: py::Object) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(3) else raise NumberingError.Raised
            Py_IncRef(first)
            Py_IncRef(second)
            Py_IncRef(third)
            raise NumberingError.Raised if PyTuple_SetItem(made, 0, first) != 0 or PyTuple_SetItem(made, 1, second) != 0 or PyTuple_SetItem(made, 2, third) != 0
            made

        # A feature of the caller by its number.
        def feature_at(caller: py::Object, feature: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try PythonExperts::held(caller, HeadsHeld.Features.i64())), feature)

    public:
        def fit_bridge(caller: py::Object, source: i64, teacher: i64, way: i64) -> i64 error[NumberingError]:
            one: py::Object = try PythonValues::item((try PythonExperts::held(caller, BridgesHeld.Sources.i64())), source.isize())
            other: py::Object = try PythonValues::item((try PythonExperts::held(caller, BridgesHeld.Teachers.i64())), teacher.isize())
            bridge: py::Object = try called_with_three((try PythonExperts::held(caller, BridgesHeld.Fit.i64())), one, other, way)
            defer block:
                Py_DecRef(bridge)
            try keep((try PythonExperts::held(caller, BridgesHeld.Bridges.i64())), (try three(one, other, bridge)))

        def complete(caller: py::Object, bridge: i64, consumer: i64) -> i64 error[NumberingError]:
            route: py::Object =
                fitted: py::Object = try PythonCalls::listed((try PythonExperts::held(caller, BridgesHeld.Bridges.i64())), bridge)
                arguments: py::Object[4] = [(try PythonValues::item(fitted, 0)), (try PythonValues::item(fitted, 1)), (try PythonValues::item(fitted, 2)), (try PythonValues::item((try PythonExperts::held(caller, BridgesHeld.Consumers.i64())), consumer.isize()))]
                get PyObject_Vectorcall((try PythonExperts::held(caller, BridgesHeld.Complete.i64())), &arguments[0], 4, 0) else raise NumberingError.Raised
            try keep((try PythonExperts::held(caller, BridgesHeld.Routes.i64())), route)

        # Fits heads on a feature and takes up the route of each.
        def fit_heads(caller: py::Object, feature: i64, most: i64) -> i64 error[NumberingError]:
            _ =
                proposal: py::Object = try feature_at(caller, feature)
                try observe_feature(caller, proposal)
                try keep_in_hand(caller, 1, (try called_with_three((try PythonExperts::held(caller, HeadsHeld.Fit.i64())), proposal, (try in_hand(caller, 0)), most)))
                try take_up(caller, proposal)
            PyTuple_Size(try in_hand(caller, 1)).i64()

        def head_right(caller: py::Object, head: i64, case: i64) -> i64 error[NumberingError]:
            expert: py::Object = try PythonProposals::expert(try PythonValues::item((try in_hand(caller, 1)), head.isize()))
            defer block:
                Py_DecRef(expert)
            answer: py::Object = try PythonCalls::called((try PythonExperts::held(caller, HeadsHeld.Invoke.i64())), expert, (try PythonValues::item((try in_hand(caller, 0)), case.isize())))
            defer block:
                Py_DecRef(answer)
            told: py::Object = try PythonCalls::called((try PythonExperts::held(caller, HeadsHeld.Correct.i64())), answer, (try PythonValues::item((try PythonExperts::held(caller, HeadsHeld.Targets.i64())), case.isize())))
            defer block:
                Py_DecRef(told)
            1 if (try PythonCalls::truth(told)) else 0

        def head_cost(caller: py::Object, head: i64) -> f64 error[NumberingError]:
            expert: py::Object = try PythonProposals::expert(try PythonValues::item((try in_hand(caller, 1)), head.isize()))
            defer block:
                Py_DecRef(expert)
            manifest: py::Object = try PythonProposals::part(expert, "manifest")
            defer block:
                Py_DecRef(manifest)
            held: py::Object = try PythonProposals::part(manifest, "cost")
            defer block:
                Py_DecRef(held)
            cost: f64 = PyFloat_AsDouble(held)
            raise NumberingError.Raised if cost == -1.0 and PyErr_Occurred() != null
            cost

        # Adds the features that a caller proposes in place of one, from the best of the heads in hand or `nothing`.
        def refine(caller: py::Object, feature: i64, head: i64, most: i64, nothing: py::Object) -> i64 error[NumberingError]:
            best: py::Object = (try PythonValues::item((try in_hand(caller, 1)), head.isize())) if head >= 0 else nothing
            found: py::Object = try called_with_three((try PythonExperts::held(caller, HeadsHeld.Refine.i64())), (try feature_at(caller, feature)), best, most)
            defer block:
                Py_DecRef(found)
            for at in 0..<PyTuple_Size(found):
                raise NumberingError.Raised if PyList_Append((try PythonExperts::held(caller, HeadsHeld.Features.i64())), (try PythonValues::item(found, at))) != 0
            PyTuple_Size(found).i64()

        def observe_companion(caller: py::Object, companion: i64, answers: mutable view[i64]) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            expert: py::Object = try PythonProposals::expert(try PythonValues::item((try PythonExperts::held(caller, CompanionsHeld.Companions.i64())), companion.isize()))
            defer block:
                Py_DecRef(expert)
            numbers: py::Object = try new_numbers()
            defer block:
                Py_DecRef(numbers)
            found: darray[i64] = try answered((try PythonExperts::held(caller, CompanionsHeld.Invoke.i64())), expert, (try PythonExperts::held(caller, CompanionsHeld.Rows.i64())), numbers)
            for case, number in found.enumerate() |answers| -> 1:
                answers[case] <- number

        # Whether each source takes what a contract does.
        def fitting(proposals: py::Object, contract: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(proposals) |flags: darray[u8] = []| -> flags:
                flags.push(1 if (try PythonProposals::preserves((try PythonValues::item(proposals, at)), contract)) else 0)

        # What each teacher gives, by the number of its type, or -1 where it does not take what the contract does.
        def given_types(proposals: py::Object, contract: py::Object, types: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(proposals) |numbers: darray[i64] = []| -> numbers:
                proposal: py::Object = try PythonValues::item(proposals, at)
                numbers.push((try PythonProposals::given_type(proposal, types)) if (try PythonProposals::preserves(proposal, contract)) else -1)

        def taken_types(consumers: py::Object, contract: py::Object, types: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(consumers) |numbers: darray[i64] = []| -> numbers:
                numbers.push(try PythonProposals::taken_type((try PythonValues::item(consumers, at)), contract, types))

        # A proposal, which is let go, joined with a companion.
        def joined_with(caller: py::Object, together: py::Object, companion: i64) -> py::Object error[NumberingError]:
            defer block:
                Py_DecRef(together)
            try PythonCalls::called((try PythonExperts::held(caller, CompanionsHeld.Join.i64())), together, (try PythonValues::item((try PythonExperts::held(caller, CompanionsHeld.Companions.i64())), companion.isize())))

        # Gives the caller the feature with some companions, joined from the left.
        def give_joined(caller: py::Object, companions: view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            feature: py::Object = try PythonExperts::held(caller, CompanionsHeld.Feature.i64())
            Py_IncRef(feature)
            proposal: py::Object =
                for companion in companions |together: py::Object = feature| -> together:
                    together <- try joined_with(caller, together, companion)
            try PythonCalls::append_new((try PythonExperts::held(caller, CompanionsHeld.Joined.i64())), proposal)

        # The keys of a list as they are stored. `kinds` is as in `ValueTexts`.
        def written_keys(caller: py::Object, keys: py::Object, kinds: view[py::Object]) -> WrittenKeys error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyList_Size(keys).i64() |written: WrittenKeys = WrittenKeys{bytes: [], ends: []}| -> written:
                catch ValueTexts::add((try PythonCalls::listed(keys, at)), kinds, &written.bytes):
                    _: written.ends.push(written.bytes.count.i64())
                    error reason: try refuse_value(caller, reason)

        # Has Python raise why a value cannot be stored.
        def refuse_value(caller: py::Object, reason: ValueTextError) -> void error[NumberingError]:
            refusals: py::Object = try PythonExperts::held(caller, QuotientHeld.Refusals.i64())
            match reason:
                ValueTextError.Raised: raise NumberingError.Raised
                ValueTextError.Unsupported: try PythonRefusals::refuse(try PythonValues::item(refusals, 0))
                ValueTextError.Infinite: try PythonRefusals::refuse(try PythonValues::item(refusals, 1))
                ValueTextError.Deep: try PythonRefusals::refuse(try PythonValues::item(refusals, 2))

        # Gives the caller the code of each key.
        def give_codes(caller: py::Object, keys: py::Object, order: view[i64], quotient: Quotient&) -> void error[NumberingError] can[Abort.Panic]:
            for key in order:
                code: py::Object = try integer(quotient.codes[key])
                defer block:
                    Py_DecRef(code)
                raise NumberingError.Raised if PyDict_SetItem((try PythonExperts::held(caller, QuotientHeld.Codes.i64())), (try PythonCalls::listed(keys, key)), code) != 0

        # What the expert says of each case, by the numbers of those listed in `keys`.
        def listed_numbers(caller: py::Object, keys: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            numbers: py::Object = try new_numbers()
            defer block:
                Py_DecRef(numbers)
            rows: py::Object = try PythonExperts::held(caller, QuotientHeld.Rows.i64())
            for at in 0..<PyTuple_Size(rows) |found: darray[i64] = []| -> found:
                answer: py::Object = try PythonCalls::said((try PythonExperts::held(caller, QuotientHeld.Invoke.i64())), (try PythonExperts::held(caller, QuotientHeld.Expert.i64())), (try PythonValues::item(rows, at)))
                defer block:
                    Py_DecRef(answer)
                found.push(try PythonCalls::numbered(answer, numbers, keys))

        # Fits a quotient to the numbers of keys and labels, whose keys are listed, gives the caller the codes with that of any
        # other key, and answers with the SHA-256 of the quotient as it is stored.
        def quotient(caller: py::Object, keys: py::Object, key_numbers_held: view[i64], labels: view[i64], kinds: view[py::Object]) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            written: WrittenKeys = try written_keys(caller, keys, kinds)
            order: darray[i64] = Quotients::ordered(&written)
            catch Quotients::fitted(key_numbers_held, labels, order[:], labels.len.i64()):
                fitted:
                    try give_codes(caller, keys, order[:], &fitted)
                    try PythonCalls::append_new((try PythonExperts::held(caller, QuotientHeld.Fallback.i64())), (try integer(fitted.fallback)))
                    digest: u8[32] = Sha256::digest(Quotients::written(&written, order[:], &fitted)[:])
                    [byte for byte in digest]
                error _: raise NumberingError.Malformed

        # The numbers of what an expert says of the cases, by a dictionary that is let go.
        def key_numbers(invoke: py::Object, expert: py::Object, rows: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            numbers: py::Object = try new_numbers()
            defer block:
                Py_DecRef(numbers)
            try answered(invoke, expert, rows, numbers)

        def label_numbers(labels: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            numbers: py::Object = try new_numbers()
            defer block:
                Py_DecRef(numbers)
            try numbered(labels, numbers)

# What a function raises ends the call.
handler static AskedBridges(caller: py::Object) for BridgeCaller:
    def fit(source: i64, teacher: i64, way: i64) -> i64:
        catch PythonInterfaces::fit_bridge(caller, source, teacher, way):
            number: number
            error _: -1

    def complete(bridge: i64, consumer: i64) -> i64:
        catch PythonInterfaces::complete(caller, bridge, consumer):
            told: told
            error _: -1

# `nothing` is None.
handler static AskedHeads(caller: py::Object, nothing: py::Object) for HeadCaller:
    def fit(feature: i64, most: i64) -> i64:
        catch PythonInterfaces::fit_heads(caller, feature, most):
            count: count
            error _: -1

    def right(head: i64, case: i64) -> i64:
        catch PythonInterfaces::head_right(caller, head, case):
            told: told
            error _: -1

    def cost(head: i64) -> f64:
        catch PythonInterfaces::head_cost(caller, head):
            cost: cost
            error _: log2(0.0) - log2(0.0)

    def refine(feature: i64, head: i64, most: i64) -> i64:
        catch PythonInterfaces::refine(caller, feature, head, most, nothing):
            count: count
            error _: -1

handler static AskedCompanions(caller: py::Object) for CompanionCaller:
    def observe(companion: i64, answers: mutable view[i64]) -> i64:
        catch PythonInterfaces::observe_companion(caller, companion, answers):
            told: told
            error _: -1

module PythonBridging:
    public:
        # Completes the routes of sources, teachers and consumers that take and give the types of a contract.
        def routes(contract: py::Object, ways: i64, most: i64, shared: bool, types: py::Object, caller: py::Object) -> i64 error[BridgeError, NumberingError] can[Memory.Allocate, Abort.Panic]:
            sources: darray[u8] = try PythonInterfaces::fitting((try PythonExperts::held(caller, BridgesHeld.Sources.i64())), contract)
            said: darray[i64] = try PythonInterfaces::given_types((try PythonExperts::held(caller, BridgesHeld.Teachers.i64())), contract, types)
            taken: darray[i64] = try PythonInterfaces::taken_types((try PythonExperts::held(caller, BridgesHeld.Consumers.i64())), contract, types)
            offered: Bridgeable = Bridgeable{sources: sources[:], said: said[:], taken: taken[:]}
            rule: BridgeRule = BridgeRule{ways: ways, most: most, shared: shared}
            can BridgeCaller with AskedBridges(caller):
                return try Bridging::routes(&offered, &rule)

        # Adds what two experts say of each case to two lists.
        def observe(invoke: py::Object, source: py::Object, teacher: py::Object, rows: py::Object, said: py::Object, taught: py::Object) -> void error[NumberingError]:
            for at in 0..<PyTuple_Size(rows):
                try PythonCalls::append_new(said, (try PythonCalls::said(invoke, source, (try PythonValues::item(rows, at)))))
                try PythonCalls::append_new(taught, (try PythonCalls::said(invoke, teacher, (try PythonValues::item(rows, at)))))

        # Fits heads on features, of which more are proposed. How many features there were.
        def heads(most_features: i64, most_heads: i64, most_refinements: i64, nothing: py::Object, caller: py::Object) -> i64 error[HeadError, NumberingError]:
            rule: HeadRule =
                features: i64 = PyList_Size(try PythonExperts::held(caller, HeadsHeld.Features.i64())).i64()
                cases: i64 = PyTuple_Size(try PythonExperts::held(caller, HeadsHeld.Rows.i64())).i64()
                HeadRule{features: features, most_features: most_features, most_heads: most_heads, most_refinements: most_refinements, cases: cases}
            can HeadCaller with AskedHeads(caller, nothing):
                return try HeadSearch::searched(&rule)

        # Joins a feature with the sets of companions that tell most apart, the best first.
        def companions(together: i64, tried: i64, wanted: i64, early: bool, caller: py::Object) -> void error[CompanionError, NumberingError] can[Memory.Allocate, Abort.Panic]:
            keys: darray[i64] =
                expert: py::Object = try PythonProposals::expert(try PythonExperts::held(caller, CompanionsHeld.Feature.i64()))
                defer block:
                    Py_DecRef(expert)
                try PythonInterfaces::key_numbers((try PythonExperts::held(caller, CompanionsHeld.Invoke.i64())), expert, (try PythonExperts::held(caller, CompanionsHeld.Rows.i64())))
            labels: darray[i64] = try PythonInterfaces::label_numbers(try PythonExperts::held(caller, CompanionsHeld.Labels.i64()))
            sets: NumberRows =
                rule: CompanionRule =
                    count: i64 = PyTuple_Size(try PythonExperts::held(caller, CompanionsHeld.Companions.i64())).i64()
                    CompanionRule{companions: count, together: together, tried: tried, wanted: wanted, early: early}
                try worthy(keys[:], labels[:], &rule, caller)
            for number in 0..<sets.ends.count.i64():
                try PythonInterfaces::give_joined(caller, Rows::row(&sets, number))

        # Fits a quotient of what an expert says of the cases, and answers with the SHA-256 of it as it is stored.
        def quotient(kinds: view[py::Object], caller: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            keys: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(keys)
            numbers: darray[i64] = try PythonInterfaces::listed_numbers(caller, keys)
            labels: darray[i64] = try PythonInterfaces::label_numbers(try PythonExperts::held(caller, QuotientHeld.Labels.i64()))
            try PythonInterfaces::quotient(caller, keys, numbers[:], labels[:], kinds)

    private:
        def worthy(keys: view[i64], labels: view[i64], rule: CompanionRule&, caller: py::Object) -> NumberRows error[CompanionError] can[Memory.Allocate, Abort.Panic]:
            can CompanionCaller with AskedCompanions(caller):
                return try Companions::refined(keys, labels, rule)
