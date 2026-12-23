"""
The C interface of the keys that a history files attempts under.

`history_key` writes the key of an attempt at a contract, with all that its decision rests on. `context` is any text that
names the distribution, the loss and the experts that may be fitted: under another context a refusal does not stand.
`names` holds the types of the contract one after another, with where each ends in `ends`: its inputs and its output, and
then those of each of its slots. `inputs` says how many inputs the contract has and then each slot. `marks` holds the
places of the inputs that each slot depends on and `marked` how many there are for each; without any, both are empty.
`rates` are the loss that is accepted and the chance to exceed it. `screening` is what the screen may spend, an exact
fraction such as `1/40` in lowest terms, or empty without a screen. `size` receives how many bytes the key has.
"""
include "../written.elisa.inc"
include "../../retention/attempt_keys.elisa.inc"

module AttemptKeyInterface:
    private:
        const Shape: i32 = 20

        # Lists that lie one after another, as many of ALL to each as COUNTS says.
        def parts[T](all: view[T], counts: view[i64]) -> darray[view[T]]? can[Memory.Allocate, Abort.Panic]:
            for count in counts |parts: darray[view[T]] = [], first: usize = 0| -> (parts if first == all.len else null):
                return null if count < 0 or count.usize() > all.len - first
                parts.push(all[first:first + count.usize()])
                first <- first + count.usize()

        def names_in(names: view[u8], ends: view[i64]) -> darray[sview]? can[Memory.Allocate, Abort.Panic]:
            for end in ends |found: darray[sview] = [], first: i64 = 0| -> (found if first == names.len.i64() else null):
                return null if end < first or end > names.len.i64() or not Manifests::canonical_type(names[first:end].sview())
                found.push(names[first:end].sview())
                first <- end

        def contract_of(goals: darray[view[sview]]) -> ManifestContract can[Memory.Allocate, Abort.Panic]:
            requires goals.count != 0 and all goal in goals where goal.len != 0
            slots: darray[ManifestSlot] = [ManifestSlot{inputs: goal[0:goal.len - 1].clone(), output: goal[goal.len - 1]} for goal in goals[1:goals.count]]
            ManifestContract{inputs: goals[0][0:goals[0].len - 1].clone(), output: goals[0][goals[0].len - 1], slots: slots}

        def placed(marks: darray[view[u64]], contract: ManifestContract) -> bool can[Abort.Panic]:
            return false if marks.count != 0 and marks.count != contract.slots.count
            all row in marks where (all mark in row where mark < contract.inputs.count.u64())

    public:
        def key(context: view[u8], names: view[u8], ends: view[i64], inputs: view[i64], marks: view[u64], marked: view[i64], rates: view[f64], screening: view[u8], size: mutable view[i64], output: mutable view[u8]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if size.len != 1 or rates.len != 2 or context.len == 0 or inputs.len == 0 or any count in inputs where count < 0 or count >= ends.len.i64()
            types: darray[sview] = get names_in(names, ends) else return Shape
            goals: darray[view[sview]] =
                lengths: darray[i64] = [count + 1 for count in inputs]
                get parts[sview](types[:], lengths[:]) else return Shape
            rows: darray[view[u64]] = get parts[u64](marks, marked) else return Shape
            terms: AttemptTerms = AttemptTerms{context: context.sview(), contract: contract_of(goals), marks: [row.clone() for row in rows], tolerance: rates[0], confidence: rates[1], screening: screening.sview()}
            return Shape if not placed(rows, terms.contract) or not AttemptKeys::is_sound(&terms)
            Written::given(AttemptKeys::written(&terms)[:], size, output)

export fn elisa_agent_history_key(context: view[u8], names: view[u8], ends: view[i64], inputs: view[i64], marks: view[u64], marked: view[i64], rates: view[f64], screening: view[u8], size: mutable view[i64], key: mutable view[u8]) -> i32 = AttemptKeyInterface::key
