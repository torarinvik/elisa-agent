"""
The runner's experts. Each configured expert is the library in the folder whose manifest claims its reference
`identity@version` (§93.4); its contract gives its input and output types and its cost. Together they are a `RoutedChooser`.
"""

# A configured expert's library: where its path is among the discovered, and its types and cost.
struct Matched:
    library: usize
    input_type: darray[u8]
    output_type: darray[u8]
    cost: i64

module ConfiguredChoosers:
    public:
        # A chooser with the configured experts and explorings, which has learned nothing yet.
        def opened(configuration: RunnerConfiguration&) -> RoutedChooser error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            discovery: Discovery =
                folder: darray[u8] = terminated(configuration.folder)
                catch (ExpertRegistry::discovered((&folder[0]).cast[cstr]) can Global{Read,Write}):
                    found: found
                    error _: raise RunnerError.Folder
            matched: darray[Matched] = [try match_of(&discovery, &expert) for expert in configuration.experts]
            catch joined(configuration, &discovery, matched[:]):
                chooser: chooser
                error _: raise RunnerError.Configuration

        # What every batch is run with.
        def terms(configuration: RunnerConfiguration&) -> ChoosingTerms:
            terms: RunTerms = configuration.terms
            ChoosingTerms{input_type: terms.input_type, output_type: terms.output_type, budget: terms.budget, step_budget: given(terms.step_budget), confidence: terms.confidence, capacity: terms.capacity, situation_capacity: terms.capacity if terms.situation_capacity == -1 else terms.situation_capacity, offered: given(terms.offered)}

        # Whether a saved state has the shape of what these experts and explorings learn.
        def fits(learned: ChooserLearned&, configuration: RunnerConfiguration&) -> bool:
            fits_experts(learned, configuration.experts.count) and fits_explorings(learned, configuration.explorings.count, configuration.kinds.count) and learned.tally.count == 2 and learned.usual.count == 1

    private:
        # The longest cost a column holds exactly as a double.
        const LargestCost: f64 = 9007199254740992.0

        def fits_experts(learned: ChooserLearned&, experts: usize) -> bool:
            learned.confirmed.count == experts and learned.paid.count == experts and learned.taken.count == experts and learned.last.count == experts

        def fits_explorings(learned: ChooserLearned&, explorings: usize, signals: usize) -> bool:
            learned.allowances.count == explorings and learned.given_up.count == explorings and learned.trust.count == explorings * signals

        # A configuration writes -1 for what it leaves open.
        def given(number: i64) -> i64?:
            return null if number == -1
            number

        def joined(configuration: RunnerConfiguration&, discovery: Discovery&, matched: view[Matched]) -> RoutedChooser error[ChooserError] can[Abort.Panic, Memory.Allocate]:
            chooser: mutable RoutedChooser =
                describer: darray[u8] = terminated(configuration.describer)
                try RoutedChoosers::opened(library_at(describer[:]), ChooserSetting{width: configuration.width, sharpness: configuration.sharpness, lasting: configuration.lasting}, configuration.kinds[:])
            _ = |chooser|
                try fill(&chooser, configuration, discovery, matched)
            chooser

        def fill(chooser: mutable RoutedChooser&, configuration: RunnerConfiguration&, discovery: Discovery&, matched: view[Matched]) -> void error[ChooserError] can[Abort.Panic, Memory.Allocate]:
            for place, expert in matched.enumerate() |chooser|:
                path: view[u8] = discovery.paths[start_of(&discovery.path_ends, expert.library):discovery.path_ends[expert.library].usize()]
                try add(chooser, configuration.experts[place], expert, library_at(path))
            for exploring in configuration.explorings |chooser|:
                _ = try RoutedChoosers::explored(chooser, exploring.groups[:], ExploringTerms{rate: exploring.rate, cap: exploring.cap, start: exploring.start, trust: exploring.trust, floor: exploring.floor, pace: exploring.pace, opportunities: exploring.opportunities})

        # The page of the configuration binds what the runner saves, so a path is name enough for a library within one run.
        def library_at(path: view[u8]) -> ChooserLibrary:
            ChooserLibrary{path: path, digest: path}

        def add(chooser: mutable RoutedChooser&, configured: ConfiguredExpert&, expert: Matched&, library: ChooserLibrary) -> void error[ChooserError] can[Abort.Panic, Memory.Allocate]:
            width: usize = chooser.setting.width.usize()
            number: i64 = try RoutedChoosers::installed(chooser, ChooserExpert{step: ChooserStep.Library(library), input_type: expert.input_type[:], output_type: expert.output_type[:], cost: expert.cost, group: configured.group, leads_to: given(configured.leads_to)}, configured.keys[0:min(width, configured.keys.count)], configured.doubts[:])
            for row in 1..<configured.keys.count / width |chooser|:
                try RoutedChoosers::key_added(chooser, number, configured.keys[row * width:(row + 1) * width])

        def terminated(text: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            bytes: mutable darray[u8] = text.clone()
            bytes <- bytes.push(0)
            bytes

        def start_of(ends: darray[i64]&, index: usize) -> usize can[Abort.Panic]:
            ends[index - 1].usize() if index > 0 else 0

        def same(text: sview, bytes: view[u8]) -> bool can[Abort.Panic]:
            text.len == bytes.len.i64() and (equal and text[place] == byte for place, byte in bytes.enumerate() with equal: bool = true)

        # The accepted library whose manifest claims the expert's reference, if it can be routed:
        # one input, no slots, a step of version one and a whole cost of at least one.
        def match_of(discovery: Discovery&, expert: ConfiguredExpert&) -> Matched error[RunnerError] can[Abort.Panic, Memory.Allocate]:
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
            raise RunnerError.UnknownExpert if:
                (get manifest.effects else raise RunnerError.UnknownExpert).count != 0
                manifest.contract.inputs.count != 1 or manifest.contract.slots.count != 0 or not (any entry in manifest.entries where entry == "nca_step_v1")
            cost: f64 = manifest.costs.cost
            raise RunnerError.UnknownExpert if not (cost >= 1.0 and cost <= LargestCost and cost.i64().f64() == cost)
            Matched{library: library, input_type: manifest.contract.inputs[0].clone(), output_type: manifest.contract.output.clone(), cost: cost.i64()}
