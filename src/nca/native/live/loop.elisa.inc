"""
The live loop (THEORY §94): the agent stepped by a host while it runs.

A host names the channels it writes each step and the channels it takes answers from,
and gives each the type of what it carries. The loop finds the expert libraries in a
folder and keeps a route for every pair of an input and an output channel that one of
them joins: an expert whose contract takes the input's type and gives the output's.
Each step the host hands over the entries its input channels have. The loop writes them
to working memory under the step's number (§64), asks each route whose input has an
entry, and hands back what was answered, route by route. A route keeps its last answer
and gives it to the expert it asks next as the answer before (§42).

The loop names no channel and no type of its own, and reads no entry: both are the
host's. It grants no effects, so an expert that declares any is left out.
"""

include "std:collections.elisa"
include "../experts.elisa.inc"
include "../storage/directory.elisa.inc"
include "../storage/channel_writes.elisa.inc"

error LiveError:
    # A channel lacks a name or a type, two inputs share a name, or a term is out of range.
    Configuration
    # The folder of expert libraries could not be read.
    Folder
    # The working memory could not be opened, or refused a step.
    Memory
    # A step's entries do not fit its channels, or its buffers the answers.
    Step

# A channel the host writes an entry to in a step, or leaves without one.
struct LiveInput:
    name: sview
    type_name: sview
    # How many steps working memory keeps an entry, or nought to keep every one.
    retention: i64

# A channel the host takes answers from.
struct LiveOutput:
    name: sview
    type_name: sview
    # The most bytes of one answer.
    capacity: i64

# What every route is asked with.
struct LiveTerms:
    # What one route may spend in one step.
    budget: i64
    # How sure an answer must be to be handed back.
    confidence: f64

# An input and an output channel that an expert joins.
struct LiveRoute:
    input: usize
    output: usize
    # The handles of the two channels' types.
    input_type: i64
    output_type: i64
    # Where the route's answer starts in a step's answers, and how long it may be.
    offset: usize
    capacity: usize

struct StreamSupport:
    fitted: bool
    enabled: bool
    reviewed: bool

# An expert a loop can ask, with its capabilities, type handles and cost.
struct LiveExpert:
    streaming: StreamSupport
    input_type: i64
    output_type: i64
    cost: i64

# What a loop asks with and never changes.
struct LiveTable:
    # The experts as `PackedExperts` reads them.
    paths: darray[u8]
    columns: darray[i64]
    routes: darray[LiveRoute]
    terms: LiveTerms
    inputs: usize

# The working memory a loop writes its inputs to.
struct LiveMemory:
    path: cstr
    receipt: PageReceipt
    names: darray[sview]
    limits: darray[i64]

struct LiveLoop:
    table: LiveTable
    # How often each expert was confirmed and what it was paid (§32).
    confirmed: darray[i64]
    paid: darray[f64]
    # Two cells for each route, as `Native::advance` keeps them, and each route's last answer.
    states: darray[i64]
    carries: darray[u8]
    streams: darray[LiveStream]
    memory: mutable LiveMemory?
    # How many steps the loop has taken.
    steps: mutable u64

module Live:
    public:
        # A route's length in a step's `lengths` when the expert asked for it failed.
        const Failed: i64 = -1

        # A loop over the experts in `folder`. With `memory`, the path of a store of named
        # channels a host has made, every input is written there and the count of steps goes
        # on from the store's clock.
        def opened(folder: cstr, inputs: darray[LiveInput]&, outputs: darray[LiveOutput]&, terms: LiveTerms, memory: cstr?, stream_bytes: usize = 0) -> LiveLoop error[LiveError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try checked(inputs, outputs, terms)
            paths, columns, streaming = try experts_of(folder, inputs, outputs) can Global{Read,Write}
            routes: darray[LiveRoute] = routes_of(columns[0:columns.count], inputs, outputs)
            kept: LiveMemory? =
                if memory is path:
                    receipt: PageReceipt =
                        catch IndexedPages::inspect(path, DirectoryBudget):
                            found:
                                found
                            error failure:
                                raise LiveError.Memory
                    LiveMemory{path: path, receipt: receipt, names: [input.name for input in inputs], limits: [input.retention for input in inputs]}
                else:
                    null
            steps: u64 = held.receipt.clock if kept is held else 0
            experts: usize = columns.count / PackedExperts::Columns
            answers: usize = (total + route.capacity for route in routes with total: usize = 0)
            streams: darray[LiveStream] =
                for route in routes |result: mutable darray[LiveStream] = []| -> result:
                    result.push(try stream_for(route, columns[:], streaming[:], stream_bytes))
            LiveLoop{streams: streams, table: LiveTable{paths: paths, columns: columns, routes: routes, terms: terms, inputs: inputs.count}, confirmed: [0 for _ in 0..<experts], paid: [0.0 for _ in 0..<experts], states: [0 for _ in 0..<(2 * routes.count)], carries: [0 for _ in 0..<answers], memory: kept, steps: steps}

        # How many bytes a step's answers take: every route's capacity, one after another.
        def answer_bytes(loop: LiveLoop&) -> usize can[Abort.Panic]:
            (total + route.capacity for route in loop.table.routes with total: usize = 0)

        # Take one step. `sizes` has the length of each input channel's entry, or -1 where
        # it has none this step, and `entries` the entries one after another. Each route's
        # answer is written to `answers` at the route's offset and its length to `lengths`:
        # nought where no chunk was accepted, `Failed`
        # where the expert asked failed.
        def stepped(loop: mutable LiveLoop, sizes: view[i64], entries: view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> LiveLoop error[LiveError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            loop.memory <- try remembered(loop.memory, sizes, entries)
            loop.steps <- loop.steps + 1
            starts: darray[usize] = try starts_of(&loop, sizes, entries, lengths, answers)
            experts: darray[Expert] =
                catch PackedExperts::unpacked(loop.table.paths[0:loop.table.paths.count], loop.table.columns[0:loop.table.columns.count]):
                    unpacked:
                        unpacked
                    error failure:
                        raise LiveError.Configuration
            for place in 0..<loop.table.routes.count |loop, lengths, answers| -> loop:
                route: LiveRoute = loop.table.routes[place]
                size: i64 = sizes[route.input]
                lengths[place] <- 0
                if loop.streams[place].expert is index:
                    if size > 0 or loop.streams[place].pending:
                        length, pending = |loop, answers|
                            start = starts[route.input]
                            stop = start + size.usize() if size > 0 else start
                            streamed(experts[index], loop.table.terms, &loop.streams[place].parameters, entries[start:stop], loop.streams[place].state[:], answers[route.offset:route.offset + route.capacity]) can Global{Read,Write}
                        lengths[place] <- length
                        loop.streams[place].pending <- pending
                elif size > 0:
                    loop <- asked(loop, &experts, place, entries[starts[route.input]:starts[route.input] + size.usize()], lengths, answers) can Global{Read,Write}

    private:
        # Ask route `place` with `entry` and write its answer and the answer's length.
        def asked(loop: mutable LiveLoop, experts: darray[Expert]&, place: usize, entry: view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> LiveLoop can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires entry.len > 0 and place < loop.table.routes.count and place < lengths.len
            route: LiveRoute = loop.table.routes[place]
            # A step's budget is its own: what a route spent in the steps before is forgotten.
            loop.states[2 * place] <- 0
            _ = |loop, lengths, answers|
                answered: bool =
                    episode: Episode = Episode{input_type: route.input_type, output_type: route.output_type, budget: loop.table.terms.budget, confidence: loop.table.terms.confidence, capacity: route.capacity.i64()}
                    ends: i64[1] = [entry.len.i64()]
                    # No one has judged the answer yet.
                    feedback: f64[1] = [-1.0]
                    choices: mutable i64[1] = []
                    catch (Native::advance(loop.states[2 * place:2 * place + 2], loop.carries[route.offset:route.offset + route.capacity], false, route.capacity.i64(), experts, loop.confirmed[0:loop.confirmed.count], loop.paid[0:loop.paid.count], episode, [], entry, ends[0:1], feedback[0:1], answers[route.offset:route.offset + route.capacity], lengths[place:place + 1], choices[0:1]) can Global{Read,Write}):
                        outcome:
                            true
                        error failure:
                            false
                if not answered:
                    lengths[place] <- Failed
            loop

        const DirectoryBudget: usize = 67108864
        const StagingBudget: usize = 67108864

        def checked(inputs: darray[LiveInput]&, outputs: darray[LiveOutput]&, terms: LiveTerms) -> void error[LiveError] can[Abort.Panic]:
            raise LiveError.Configuration if terms.budget < 1 or not (terms.confidence >= 0.0 and terms.confidence <= 1.0)
            for place, input in inputs.enumerate():
                raise LiveError.Configuration if input.name.len == 0 or input.type_name.len == 0 or input.retention < 0
                raise LiveError.Configuration if any earlier in inputs[0:place] where earlier.name == input.name
            for output in outputs:
                raise LiveError.Configuration if output.name.len == 0 or output.type_name.len == 0 or output.capacity < 1

        # The handle of the type `name`: the place of the first channel that carries it, the
        # inputs before the outputs, or -1 where no channel does.
        def type_handle(inputs: darray[LiveInput]&, outputs: darray[LiveOutput]&, name: sview) -> i64 can[Abort.Panic]:
            among_inputs: i64 = (place.i64() if found < 0 and input.type_name == name else found for place, input in inputs.enumerate() with found: i64 = -1)
            if among_inputs >= 0:
                among_inputs
            else:
                (inputs.count.i64() + place.i64() if found < 0 and output.type_name == name else found for place, output in outputs.enumerate() with found: i64 = -1)

        # The libraries in `folder` that can join an input channel to an output channel, as
        # `PackedExperts` reads them: one input, no slots, a step of version one, no effects
        # and a whole cost of at least one.
        def experts_of(folder: cstr, inputs: darray[LiveInput]&, outputs: darray[LiveOutput]&) -> (paths: darray[u8], columns: darray[i64], streaming: darray[StreamSupport]) error[LiveError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            discovery: Discovery =
                catch (ExpertRegistry::discovered(folder) can Global{Read,Write}):
                    found:
                        found
                    error failure:
                        raise LiveError.Folder
            for library, refusal in discovery.refusals.enumerate() |paths: mutable darray[u8] = [], columns: mutable darray[i64] = [], streaming: mutable darray[StreamSupport] = []| -> (paths, columns, streaming):
                continue if refusal != 0
                found: LiveExpert? = try joining(discovery.manifests[start_of(&discovery.manifest_ends, library):discovery.manifest_ends[library].usize()], inputs, outputs)
                if found is expert:
                    paths.extend([byte for byte in discovery.paths[start_of(&discovery.path_ends, library):discovery.path_ends[library].usize()]])
                    streaming.push(expert.streaming)
                    columns.extend([paths.count.i64(), expert.input_type, expert.output_type, expert.cost])

        # What the manifest in `bytes` says of an expert that a loop can ask, or nothing where
        # it is not one or its types are no channel's.
        def joining(bytes: view[u8], inputs: darray[LiveInput]&, outputs: darray[LiveOutput]&) -> LiveExpert? error[LiveError] can[Abort.Panic, Memory.Allocate]:
            expert: LiveExpert =
                manifest: ExpertManifest =
                    catch Manifests::read(bytes):
                        decoded:
                            decoded
                        error failure:
                            raise LiveError.Folder
                return null if manifest.contract.inputs.count != 1 or manifest.contract.slots.count != 0 or not (any entry in manifest.entries where entry == "nca_step_v1")
                return null if not (manifest.effects is declared and declared.count == 0)
                return null if not whole(manifest.costs.cost)
                LiveExpert{streaming: StreamSupport{fitted: (any entry in manifest.entries where entry == "nca_accept_f64_v1") and (any entry in manifest.entries where entry == "nca_stream_f64_v1"), enabled: (any entry in manifest.entries where entry == "nca_stream_v1"), reviewed: (any entry in manifest.entries where entry == "nca_review_v1")}, input_type: type_handle(inputs, outputs, manifest.contract.inputs[0]), output_type: type_handle(inputs, outputs, manifest.contract.output), cost: manifest.costs.cost.i64()}
            expert if expert.input_type >= 0 and expert.output_type >= 0 else null

        # Whether a cost is a whole number of at least one that a column holds exactly.
        def whole(cost: f64) -> bool:
            cost >= 1.0 and cost <= LargestCost and cost.i64().f64() == cost

        # The longest cost a column holds exactly as a double.
        const LargestCost: f64 = 9007199254740992.0

        def start_of(ends: darray[i64]&, index: usize) -> usize can[Abort.Panic]:
            ends[index - 1].usize() if index > 0 else 0

        # A route for every input and output that an expert joins, inputs first.
        def routes_of(columns: view[i64], inputs: darray[LiveInput]&, outputs: darray[LiveOutput]&) -> darray[LiveRoute] can[Abort.Panic, Memory.Allocate]:
            for place, input in inputs.enumerate() |routes: mutable darray[LiveRoute] = [], offset: mutable usize = 0| -> routes:
                input_type: i64 = type_handle(inputs, outputs, input.type_name)
                for target, output in outputs.enumerate() |routes, offset|:
                    output_type: i64 = type_handle(inputs, outputs, output.type_name)
                    joined: bool = (found or (columns[PackedExperts::Columns * row + 1] == input_type and columns[PackedExperts::Columns * row + 2] == output_type) for row in 0..<(columns.len / PackedExperts::Columns) with found: bool = false)
                    if joined:
                        routes.push(LiveRoute{input: place, output: target, input_type: input_type, output_type: output_type, offset: offset, capacity: output.capacity.usize()})
                        offset += output.capacity.usize()

        # Where each input's entry starts in a step's entries, once the step is known to fit.
        def starts_of(loop: LiveLoop&, sizes: view[i64], entries: view[u8], lengths: mutable view[i64], answers: mutable view[u8]) -> darray[usize] error[LiveError] can[Abort.Panic, Memory.Allocate]:
            raise LiveError.Step if sizes.len != loop.table.inputs or lengths.len != loop.table.routes.count or answers.len < loop.carries.count
            for size in sizes |starts: mutable darray[usize] = [], used: mutable usize = 0| -> starts:
                raise LiveError.Step if size < -1 or (size > 0 and size.usize() > entries.len - used)
                starts.push(used)
                used += size.usize() if size > 0 else 0

        # Write a step's entries to working memory, each under the step's number.
        def remembered(memory: LiveMemory?, sizes: view[i64], entries: view[u8]) -> LiveMemory? error[LiveError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            held: LiveMemory = get memory else return null
            # A value's length and its key's for each channel; no entry is written under a key.
            pairs: darray[i64] =
                for size in sizes |pairs: mutable darray[i64] = []| -> pairs:
                    pairs.extend([size, -1])
            receipt: PageReceipt =
                used: usize = (total + (size.usize() if size > 0 else 0) for size in sizes with total: usize = 0)
                transaction: u64 = 1 if held.receipt.transaction == 0xffffffffffffffff else held.receipt.transaction + 1
                catch IndexedPages::advance_channels_encoded(held.path, held.receipt, transaction, &held.names, held.limits[0:held.limits.count], pairs[0:pairs.count], entries[0:used], DirectoryBudget, StagingBudget, false):
                    written:
                        written
                    error failure:
                        raise LiveError.Memory
            LiveMemory{path: held.path, receipt: receipt, names: held.names, limits: held.limits}

include "./stream.elisa.inc"
