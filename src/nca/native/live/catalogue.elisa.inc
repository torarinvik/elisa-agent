"""
The expert libraries in a folder that take one value and give one, with every type they name, as routing
between types reads them. Types are the same only when their names are.
"""
include "../experts.elisa.inc"

struct ExpertCatalogue:
    # The experts as `PackedExperts` reads them.
    paths: darray[u8]
    columns: darray[i64]
    # The types' names one after another, and where each ends. A type's handle is its place.
    names: darray[u8]
    name_ends: darray[i64]

module Catalogues:
    public:
        # Whether an expert can be asked with one message and no permission: one input, no slots, a step of
        # version one, no effects and a whole cost of at least one.
        def askable(manifest: ExpertManifest&) -> bool can[Abort.Panic]:
            effects: usize = declared.count if manifest.effects is declared else 1
            manifest.contract.inputs.count == 1 and manifest.contract.slots.count == 0 and effects == 0 and whole(manifest.costs.cost) and (any entry in manifest.entries where entry == "nca_step_v1")

        # The askable experts in `folder`, in the byte order of their paths.
        def found(folder: cstr) -> ExpertCatalogue error[ManifestError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            discovery: Discovery = try ExpertRegistry::discovered(folder) can Global{Read,Write}
            for library, refusal in discovery.refusals.enumerate() |paths: mutable darray[u8] = [], columns: mutable darray[i64] = [], names: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> ExpertCatalogue{paths: paths, columns: columns, names: names, name_ends: ends}:
                continue if refusal != 0
                manifest: ExpertManifest = try Manifests::read(discovery.manifests[start_of(discovery.manifest_ends[:], library):discovery.manifest_ends[library].usize()])
                continue if not askable(&manifest)
                for name in [manifest.contract.inputs[0], manifest.contract.output] |names, ends|:
                    if handle(names[:], ends[:], name[:]) < 0:
                        names.extend(name[:])
                        ends.push(names.count.i64())
                paths.extend(discovery.paths[start_of(discovery.path_ends[:], library):discovery.path_ends[library].usize()])
                columns.extend([paths.count.i64(), handle(names[:], ends[:], manifest.contract.inputs[0][:]), handle(names[:], ends[:], manifest.contract.output[:]), manifest.costs.cost.i64()])

        # The handle of the type called `name`, or -1 where no expert names it.
        def handle(names: view[u8], ends: view[i64], name: view[u8]) -> i64 can[Abort.Panic]:
            (place.i64() if found < 0 and same(names[start_of(ends, place):end.usize()], name) else found for place, end in ends.enumerate() with found: i64 = -1)

        # Where part `index` starts among parts laid end to end.
        def start_of(ends: view[i64], index: usize) -> usize can[Abort.Panic]:
            ends[index - 1].usize() if index > 0 else 0

        # Whether a cost is a whole number of at least one that a column holds exactly.
        def whole(cost: f64) -> bool:
            cost >= 1.0 and cost <= LargestCost and cost.i64().f64() == cost

    private:
        # The longest cost a column holds exactly as a double.
        const LargestCost: f64 = 9007199254740992.0

        def same(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            left.len == right.len and (all index in 0..<left.len where left[index] == right[index])
