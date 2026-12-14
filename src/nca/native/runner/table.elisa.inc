"""
The runner's experts. Each configured expert is the library in the folder whose manifest claims
its reference `identity@version` (§93.4); its contract gives its input and output types and its
cost. Types are numbered in the order `NativeChooser` numbers them: each expert's input, then
its output, in the order the experts are configured.
"""

# The parts of an exploration that stay as configured.
struct Fixed:
    # The rate, cap, floor, pace and opportunities of each exploring.
    parameters: darray[f64]
    # The exploring of each group, or -1.
    groups: darray[i64]
    kinds: darray[i64]
    lasting: darray[f64]
    # The given values, a row of signals for each expert.
    given: darray[f64]

# What routing reads and never changes.
struct Table:
    # The NUL-terminated path of each expert's library, one after another.
    paths: darray[u8]
    # Six columns for each expert, as `run_routed` reads them.
    columns: darray[i64]
    describer: darray[u8]
    keys: darray[f64]
    owners: darray[i64]
    routing: Routing
    fixed: Fixed

# The names of the types met so far, one after another, and where each ends.
struct Types:
    names: mutable darray[u8]
    ends: mutable darray[i64]

# A configured expert's library: where its path is among the discovered, and its types and cost.
struct Matched:
    library: usize
    input_type: darray[u8]
    output_type: darray[u8]
    cost: i64

module Tables:
    public:
        const Columns: usize = 6

        def built(configuration: RunnerConfiguration&) -> Table error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            paths, columns, routing =
                discovery: Discovery =
                    folder: darray[u8] = terminated(configuration.folder)
                    catch (ExpertRegistry::discovered((&folder[0]).cast[cstr]) can Global{Read,Write}):
                        found:
                            found
                        error failure:
                            raise RunnerError.Folder
                matched: darray[Matched] =
                    for expert in configuration.experts |matched: mutable darray[Matched] = []| -> matched:
                        matched.push(try match_of(&discovery, &expert))
                types: Types =
                    for expert in matched |types: mutable Types = Types{names: [], ends: []}| -> types:
                        types <- with_type(with_type(types, expert.input_type[0:expert.input_type.count]), expert.output_type[0:expert.output_type.count])
                paths, columns =
                    for place, expert in matched.enumerate() |paths: mutable darray[u8] = [], columns: mutable darray[i64] = []| -> (paths, columns):
                        paths.extend([byte for byte in discovery.paths[start_of(&discovery.path_ends, expert.library):discovery.path_ends[expert.library].usize()]])
                        configured: ConfiguredExpert = configuration.experts[place]
                        columns.extend([paths.count.i64(), id_of(&types, expert.input_type[0:expert.input_type.count]), id_of(&types, expert.output_type[0:expert.output_type.count]), expert.cost, configured.group, configured.leads_to])
                terms: RunTerms = configuration.terms
                routing: Routing = Routing{input_type: id_of(&types, terms.input_type), output_type: id_of(&types, terms.output_type), budget: terms.budget, step_budget: terms.step_budget, confidence: terms.confidence, capacity: terms.capacity, situation_capacity: terms.capacity if terms.situation_capacity == -1 else terms.situation_capacity, sharpness: configuration.sharpness, width: configuration.width, offered: terms.offered}
                (paths, columns, routing)
            keys, owners =
                for place, expert in configuration.experts.enumerate() |keys: mutable darray[f64] = [], owners: mutable darray[i64] = []| -> (keys, owners):
                    keys.extend([value for value in expert.keys])
                    owners.extend([place.i64() for _ in 0..<(expert.keys.count / configuration.width.usize())])
            Table{paths: paths, columns: columns, describer: terminated(configuration.describer), keys: keys, owners: owners, routing: routing, fixed: fixed(configuration)}

        # What a chooser with these experts and explorings starts from.
        def fresh(configuration: RunnerConfiguration&) -> Learned can[Abort.Panic, Memory.Allocate]:
            experts: usize = configuration.experts.count
            trust: darray[f64] =
                for exploring in configuration.explorings |trust: mutable darray[f64] = []| -> trust:
                    trust.extend([greater(exploring.trust, exploring.floor) for _ in configuration.kinds])
            Learned{confirmed: [0 for _ in 0..<experts], paid: [0.0 for _ in 0..<experts], allowances: [lesser(exploring.start, exploring.cap) for exploring in configuration.explorings], given_up: [0.0 for _ in configuration.explorings], trust: trust, taken: [0 for _ in 0..<experts], last: [-1 for _ in 0..<experts], tally: [0, 0], usual: [0.0]}

        # Whether a saved state has the shape of what these experts and explorings learn.
        def fits(learned: Learned&, configuration: RunnerConfiguration&) -> bool can[Abort.Panic, Memory.Allocate]:
            shape: Learned = fresh(configuration)
            learned.confirmed.count == shape.confirmed.count and learned.paid.count == shape.paid.count and learned.allowances.count == shape.allowances.count and learned.given_up.count == shape.given_up.count and learned.trust.count == shape.trust.count and learned.taken.count == shape.taken.count and learned.last.count == shape.last.count and learned.tally.count == shape.tally.count and learned.usual.count == shape.usual.count

    private:
        # The longest cost a column holds exactly as a double.
        const LargestCost: f64 = 9007199254740992.0

        def greater(left: f64, right: f64) -> f64:
            left if left > right else right

        def lesser(left: f64, right: f64) -> f64:
            left if left < right else right

        def terminated(text: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            bytes: mutable darray[u8] = [byte for byte in text]
            bytes <- bytes.push(0)
            bytes

        def start_of(ends: darray[i64]&, index: usize) -> usize can[Abort.Panic]:
            ends[index - 1].usize() if index > 0 else 0

        def same(text: sview, bytes: view[u8]) -> bool can[Abort.Panic]:
            text.len == bytes.len.i64() and (equal and text[place] == byte for place, byte in bytes.enumerate() with equal: bool = true)

        # The accepted library whose manifest claims the expert's reference, if it can be routed:
        # one input, no slots, a step of version one and a whole cost of at least one.
        def match_of(discovery: Discovery&, expert: ConfiguredExpert&) -> Matched error[RunnerError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            for library, refusal in discovery.refusals.enumerate():
                continue if refusal != 0
                manifest: ExpertManifest =
                    bytes: view[u8] = discovery.manifests[start_of(&discovery.manifest_ends, library):discovery.manifest_ends[library].usize()]
                    catch Manifests::read(bytes):
                        decoded:
                            decoded
                        error failure:
                            raise RunnerError.UnknownExpert
                continue if not (same(manifest.identity, expert.identity) and same(manifest.version, expert.version))
                return try routed(library, manifest)
            raise RunnerError.UnknownExpert

        # This runner grants no effects. An omitted declaration cannot establish purity.
        def routed(library: usize, manifest: ExpertManifest) -> Matched error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            effects: darray[sview] = get manifest.effects else raise RunnerError.UnknownExpert
            raise RunnerError.UnknownExpert if effects.count != 0
            raise RunnerError.UnknownExpert if manifest.contract.inputs.count != 1 or manifest.contract.slots.count != 0 or not (any entry in manifest.entries where entry == "nca_step_v1")
            cost: f64 = manifest.costs.cost
            raise RunnerError.UnknownExpert if not (cost >= 1.0 and cost <= LargestCost and cost.i64().f64() == cost)
            return Matched{library: library, input_type: [byte for byte in manifest.contract.inputs[0]], output_type: [byte for byte in manifest.contract.output], cost: cost.i64()}

        def id_of(types: Types&, name: view[u8]) -> i64 can[Abort.Panic]:
            (place.i64() if found < 0 and same_bytes(types.names[start_of(&types.ends, place):types.ends[place].usize()], name) else found for place in 0..<types.ends.count with found: i64 = -1)

        def same_bytes(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            left.len == right.len and (equal and left[place] == byte for place, byte in right.enumerate() with equal: bool = true)

        def with_type(types: mutable Types, name: view[u8]) -> Types can[Abort.Panic, Memory.Allocate]:
            if id_of(&types, name) < 0:
                types.names.extend([byte for byte in name])
                types.ends.push(types.names.count.i64())
            types

        def fixed(configuration: RunnerConfiguration&) -> Fixed can[Abort.Panic, Memory.Allocate]:
            parameters: darray[f64] =
                for exploring in configuration.explorings |parameters: mutable darray[f64] = []| -> parameters:
                    parameters.extend([exploring.rate, exploring.cap, exploring.floor, exploring.pace, exploring.opportunities])
            groups: darray[i64] =
                reach: i64 = (greater_count(widest, exploring.groups) for exploring in configuration.explorings with widest: i64 = 0)
                for index, exploring in configuration.explorings.enumerate() |groups: mutable darray[i64] = [-1 for _ in 0..<reach]| -> groups:
                    for group in exploring.groups |groups|:
                        groups[group] <- index.i64()
            given: darray[f64] =
                for expert in configuration.experts |given: mutable darray[f64] = []| -> given:
                    _ =
                        for kind in configuration.kinds |given, used: mutable usize = 0| -> used:
                            given.push(expert.doubts[used] if kind == Configurations::GivenSignal else 0.0)
                            used <- used + (1 if kind == Configurations::GivenSignal else 0)
            Fixed{parameters: parameters, groups: groups, kinds: [kind for kind in configuration.kinds], lasting: [configuration.lasting for _ in configuration.kinds], given: given}

        # How many groups an exploring's numbers reach, or `widest` if that is more.
        def greater_count(widest: i64, groups: darray[i64]) -> i64 can[Abort.Panic]:
            (reach if reach > group + 1 else group + 1 for group in groups with reach: i64 = widest)
