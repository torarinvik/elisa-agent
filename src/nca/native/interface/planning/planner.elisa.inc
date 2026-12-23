"""
A planner over installed experts that keeps what it finds (THEORY §2, §12), as C calls it.

`planner_open` makes one without experts. A request may take `most_steps` steps and nest `most_nested` deep,
each level of which needs about 2 KB of stack: 200 suit a thread with half a megabyte. A planner is used by one
thread at a time. It keeps its routes, and until that has grown to some hundred
megabytes what it worked out on the way to them.

`planner_add` installs experts after those before. `contracts` has a line for each: its inputs, an
arrow and its output, as in `image seq[text] -> label`. One space parts the types, and `?a` is a type variable. An
input that is itself a way from some types to another, a slot, comes first and in parentheses: `(?a -> ?b)
seq[?a] -> seq[?b]`. `costs` has what a call of each costs, and `calls` four numbers for each slot: how often a call
of the expert calls it at worst, a fixed count and one for each element of a sequence, and the two expected.
`count` receives how many experts there are. Either all are installed or none. `planner_add_folder` installs the
described expert libraries of a folder in the byte order of their paths, all or none, and `sizes` receives the
experts installed and the bytes of their paths, each ended by a zero. With too little room for these it answers 7
and installs nothing. An expert's number is its place among all installed, from 0.

`planner_route` answers a request written like a contract without slots or variables: a plan from the types before the
arrow to the one after it, within `depth`. The inputs whose places are in `required` must all be used, and the experts
in `excluded` must not. It is the first plan of the least depth, and with `stable` nonzero the one of the shortest run
of experts from the first on that has any, which no later installation changes. `found` receives how many experts that
run has, the number of the plan's node or -1 where there is none, and the words of `nodes` it takes. If that is
too few it answers 7, and asking again costs little.

`nodes` lists each node after those it is made of: its number, how many words follow, and these. They are -1, a type
and the place of the input, or -1 for the first of that type; or -2, an element's type, the node of a body and that of
a source, for a map over a sequence; or an expert, the nodes of its inputs, those of its slots and the types its
variables stand for in the order of their names. `planner_type` writes a type's name.

`planner_routes` answers a line of `requests` after the other in one call. Request r must use the inputs in
`required` up to `required_ends[r]`, or none must where there are no ends. `runs`, `plans` and `statuses` have a
place for each request, the last for 0 or why it was refused, which stops no other. `nodes` lists the nodes of all
plans together, each once, and `words` receives how many words these take.

`planner_call` plans a call of one expert on all of a request's types in their order, with a route for each slot of it.
`found` receives the plan's number, or -1 where the expert does not fit or a slot has no route, and the words of `nodes`.

`planner_price` finds the cheapest plan instead, where a sequence has `length` elements and slots are called
as often as at worst, or with `expected` nonzero as expected. If `rates` has every expert's error rate, not
a number where it is unknown and the expert may not be used, it finds all plans none of which another beats in both cost
and the bound on its error rate, the cheapest first. `sizes` receives how many there are and the words they take.

`planner_prices` prices a line of `requests` after the other as `planner_price` does, for each of `lengths`. `rates`
has a row of every expert's error rates for each length, or nothing. Where `limit` is not negative, only the cheapest plan
whose error bound is at most that is wanted. Cell c, whose request comes before its length, has the plans, costs and
risks up to `ends[c]`, and none where the request was refused, for which `statuses` has the reason. `sizes` receives how
many plans there are and the words of `nodes`.

`planner_subsets` writes what the cheapest plan of one request costs for each subset of the inputs at the places
`optional`: subset r has the length `lengths[r]` and a byte for each of them in `masks`, zero where the input is missing.
A subset without a plan gets a cost that is not a number. The ways to the goal are looked for once with every input
there. Where the output of an expert is a bare variable, that can find a way that a request of its own does not.

`planner_gaps` says what is missing where a request has no plan: each contract with up to `arity` inputs such that an
expert with it would give the request one. `contracts` lists for each how many inputs it has, their types and its
output's; `sizes` receives how many contracts there are and their words. Each may take `most_steps` steps to confirm.
`planner_connectors` instead writes the fewest new experts of one input, at most `most`, that a way from the types to
the goal lacks: a source and a target for each, none a pair of `refused`, and in `count` how many, or -1 where there is
no such way. It follows experts without slots and variables alone, so ask for a route again once they are installed.
"""
include "../../planner/gaps.elisa.inc"
include "../../planner/batches.elisa.inc"
include "../../libraries/descriptions.elisa.inc"
include "../../libraries/resident.elisa.inc"
include "../../libraries/manifests.elisa.inc"
include "../../libraries/registry.elisa.inc"
include "../library_turns.elisa.inc"

extern calloc(count: usize, size: usize) -> uintptr

module PlannerInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
        const Shape: i32 = 20
        const Folder: i32 = 31

        def refused(reason: PlannerError) -> i32:
            match reason:
                PlannerError.Malformed: 100
                PlannerError.Open: 101
                PlannerError.Exceeded: 102
                PlannerError.Unknown: 103
                PlannerError.Price: 104
                PlannerError.Unsupported: 105
                PlannerError.Stopped: 309

        def at(handle: uintptr) -> mutable RoutePlanner& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable RoutePlanner&] can Unsafe.PointerCast

        def settled(planner: RoutePlanner, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(RoutePlanner))
                assert address != 0
                _ =
                    place: mutable RoutePlanner& = at(address)
                    place[0] <- move planner
                address
            Success

        def dropped(planner: RoutePlanner) -> void can[Memory.Release]:
            destroy planner

        # Where part `index` starts among parts laid end to end.
        def start_of(ends: view[i64], index: usize) -> usize can[Abort.Panic]:
            ends[index - 1].usize() if index > 0 else 0

        def discovered(folder: cstr) -> Discovery error[ManifestError] can[Memory.Allocate, Abort.Panic, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            LibraryTurns::begun() can Global{Read,Write}
            catch (ExpertRegistry::discovered(folder) can Global{Read,Write}):
                discovery:
                    LibraryTurns::ended() can Global{Read,Write}
                    discovery
                error reason:
                    LibraryTurns::ended() can Global{Read,Write}
                    raise reason

        def added_libraries(planner: mutable RoutePlanner&, found: Discovery&, paths: mutable view[u8], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            accepted: darray[usize] = [library for library, refusal in found.refusals.enumerate() if refusal == 0]
            sizes[0] <- accepted.count.i64()
            sizes[1] <- (total + found.path_ends[library] - start_of(found.path_ends[:], library).i64() for library in accepted with total: i64 = 0)
            return Small if sizes[1].usize() > paths.len
            _ = |planner|
                status: i32 = added(planner, found, accepted[:])
                return status if status != Success
            for library in accepted |paths, written: usize = 0| -> Success:
                for byte in found.paths[start_of(found.path_ends[:], library):found.path_ends[library].usize()] |paths, written|:
                    paths[written] <- byte
                    written <- written + 1

        def added_contracts(planner: mutable RoutePlanner&, contracts: view[u8], costs: view[f64], calls: view[f64]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            try RoutePlans::installed(&planner.state, contracts, costs, calls)

        # What the libraries say about themselves.
        def descriptions(found: Discovery&, libraries: view[usize]) -> darray[ExpertManifest] error[ManifestError] can[Memory.Allocate, Abort.Panic]:
            for library in libraries |described: darray[ExpertManifest] = []| -> described:
                described.push(try Manifests::read(found.manifests[start_of(found.manifest_ends[:], library):found.manifest_ends[library].usize()]))

        def added(planner: mutable RoutePlanner&, found: Discovery&, libraries: view[usize]) -> i32 can[Memory.Allocate, Abort.Panic]:
            described: darray[ExpertManifest] =
                catch descriptions(found, libraries):
                    read: read
                    error _: return refused(PlannerError.Malformed)
            catch RoutePlans::installed_as_described(&planner.state, described[:]):
                _: Success
                error reason: refused(reason)

        # The gaps of a request, found in a planner of their own, as numbers of this one's types.
        def missing(planner: mutable RoutePlanner&, text: view[u8], required: view[i64], excluded: view[i64], depth: i64, arity: i64) -> RouteGaps error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            raise PlannerError.Unknown if not installed(planner, excluded)
            # The twin starts with every type the request names.
            _ = try RoutePlans::requested(&planner.state, text, depth, required)
            gaps: mutable RouteGaps = Gaps::none()
            _ = |gaps|
                try missing_in(RoutePlans::twin(&planner.state), text, required, excluded, depth, arity, &gaps)
            gaps

        def missing_in(twin: mutable RoutePlanner, text: view[u8], required: view[i64], excluded: view[i64], depth: i64, arity: i64, gaps: mutable RouteGaps&) -> void error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            goal: Goal = try RoutePlans::requested(&twin.state, text, depth, required)
            try Gaps::single(&twin.state, excluded, goal, arity, gaps)

        def contract_words(gaps: RouteGaps&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for output, gap in gaps.outputs.enumerate() |words: darray[i64] = []| -> words:
                words.push(Rows::size(&gaps.inputs, output.i64()))
                words.extend(Rows::row(&gaps.inputs, output.i64()))
                words.push(gap)

        # The pairs of a way with the fewest new connectors, or one -1 where there is none.
        def connected(planner: mutable RoutePlanner&, text: view[u8], excluded: view[i64], most: i64, refused: view[i64]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            raise PlannerError.Unknown if not installed(planner, excluded)
            goal: Goal = try RoutePlans::requested(&planner.state, text, 1, excluded[0:0])
            get Gaps::connectors(&planner.state, excluded, goal, most, refused) else return [-1]

        # Whether all are numbers of installed experts.
        def installed(planner: RoutePlanner&, experts: view[i64]) -> bool can[Abort.Panic]:
            all expert in experts where expert >= 0 and expert < Rules::count(&planner.state.rules)

        def named(types: TypeTable&, term: i64, name: mutable view[u8], length: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return refused(PlannerError.Unknown) if term < 0 or term >= types.spans.count.i64() or not TypeTerms::ground(types, term)
            spelled: darray[u8] = TypeTerms::spelling(types, term, types.spans[0:0])
            length[0] <- spelled.count.i64()
            return Small if spelled.count > name.len
            for index, byte in spelled.enumerate() |name| -> Success:
                name[index] <- byte

        def copied(words: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Small if words.len > output.len
            for index, word in words.enumerate() |output| -> Success:
                output[index] <- word

        def routed(planner: mutable RoutePlanner&, text: view[u8], required: view[i64], excluded: view[i64], depth: i64, stable: bool) -> FoundRoute error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            raise PlannerError.Unknown if not installed(planner, excluded)
            goal: Goal = try RoutePlans::requested(&planner.state, text, depth, required)
            if stable:
                try RoutePlans::stable(&planner.state, excluded, goal)
            else:
                FoundRoute{run: Rules::count(&planner.state.rules), plan: try RoutePlans::direct(&planner.state, excluded, goal)}

        def answered(planner: mutable RoutePlanner&, requests: RequestRows, excluded: view[i64], stable: bool) -> RouteAnswers? error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            raise PlannerError.Unknown if not installed(planner, excluded)
            RouteBatches::answered(planner, requests, excluded, stable)

        def answered_prices(planner: mutable RoutePlanner&, requests: RequestRows, excluded: view[i64], queries: PriceQueries) -> PriceAnswers? error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            raise PlannerError.Unknown if not installed(planner, excluded)
            RouteBatches::priced(planner, requests, excluded, queries)

        def status_of(reason: i64) -> i32:
            99 + reason.i32() if reason > 0 else Success

        def called(planner: mutable RoutePlanner&, expert: i64, text: view[u8], excluded: view[i64], depth: i64) -> i64 error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            asked: i64[1] = [expert]
            raise PlannerError.Unknown if not installed(planner, excluded) or not installed(planner, asked[:])
            goal: Goal = try RoutePlans::requested(&planner.state, text, depth, excluded[0:0])
            try RoutePlans::bound(&planner.state, excluded, expert, goal)

        def priced(planner: mutable RoutePlanner&, text: view[u8], required: view[i64], excluded: view[i64], depth: i64, pricing: Pricing) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            raise PlannerError.Unknown if not installed(planner, excluded)
            RoutePlans::priced(&planner.state, excluded, try RoutePlans::requested(&planner.state, text, depth, required), pricing)

    public:
        def open(most_steps: i64, most_nested: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            settled(RoutePlans::created(most_steps, most_nested), handle)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable RoutePlanner& = at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def add(handle: uintptr, contracts: view[u8], costs: view[f64], calls: view[f64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or count.len != 1
            catch added_contracts(at(handle), contracts, costs, calls):
                total:
                    count[0] <- total
                    Success
                error reason:
                    refused(reason)

        def add_folder(handle: uintptr, folder: cstr, paths: mutable view[u8], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or sizes.len != 2
            catch discovered(folder) can Global{Read,Write}:
                found: added_libraries(at(handle), &found, paths, sizes)
                error _: Folder

        def route(handle: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, stable: u32, nodes: mutable view[i64], found: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or found.len != 3
            catch routed(at(handle), request, required, excluded, depth, stable != 0):
                best:
                    words: darray[i64] =
                        plans: i64[1] = [best.plan]
                        RoutePlans::described(&at(handle).state, plans[:])
                    found[0] <- best.run
                    found[1] <- best.plan
                    found[2] <- words.count.i64()
                    copied(words[:], nodes)
                error reason:
                    refused(reason)

        def routes(handle: uintptr, requests: view[u8], required: view[i64], required_ends: view[i64], excluded: view[i64], depth: i64, stable: u32, runs: mutable view[i64], plans: mutable view[i64], statuses: mutable view[i32], nodes: mutable view[i64], words: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or words.len != 1 or runs.len != plans.len or statuses.len != plans.len
            catch answered(at(handle), RequestRows{text: requests, inputs: required[0:0], required: required, required_ends: required_ends, called: required[0:0], depth: depth}, excluded, stable != 0):
                kept:
                    answers: RouteAnswers = get kept else return Shape
                    return Shape if answers.plans.count != plans.len
                    for index, plan in answers.plans.enumerate() |runs, plans, statuses|:
                        runs[index] <- answers.runs[index]
                        plans[index] <- plan
                        statuses[index] <- status_of(answers.statuses[index])
                    described: darray[i64] = RoutePlans::described(&at(handle).state, answers.plans[:])
                    words[0] <- described.count.i64()
                    copied(described[:], nodes)
                error reason:
                    refused(reason)

        def call(handle: uintptr, expert: i64, request: view[u8], excluded: view[i64], depth: i64, nodes: mutable view[i64], found: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or found.len != 2
            catch called(at(handle), expert, request, excluded, depth):
                plan:
                    words: darray[i64] =
                        plans: i64[1] = [plan]
                        RoutePlans::described(&at(handle).state, plans[:])
                    found[0] <- plan
                    found[1] <- words.count.i64()
                    copied(words[:], nodes)
                error reason:
                    refused(reason)

        def price(handle: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, length: i64, expected: u32, rates: view[f64], plans: mutable view[i64], costs: mutable view[f64], risks: mutable view[f64], nodes: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or sizes.len != 2 or costs.len != plans.len or risks.len != plans.len
            catch priced(at(handle), request, required, excluded, depth, Pricing{length: length, expected: expected != 0, rates: rates}):
                kept:
                    words: darray[i64] =
                        best: darray[i64] = [found.plan for found in kept]
                        RoutePlans::described(&at(handle).state, best[:])
                    sizes[0] <- kept.count.i64()
                    sizes[1] <- words.count.i64()
                    return Small if kept.count > plans.len
                    for index, found in kept.enumerate() |plans, costs, risks|:
                        plans[index] <- found.plan
                        costs[index] <- found.cost
                        risks[index] <- found.risk
                    copied(words[:], nodes)
                error reason:
                    refused(reason)

        def prices(handle: uintptr, requests: view[u8], required: view[i64], required_ends: view[i64], excluded: view[i64], depth: i64, lengths: view[i64], rates: view[f64], limit: f64, expected: u32, ends: mutable view[i64], plans: mutable view[i64], costs: mutable view[f64], risks: mutable view[f64], statuses: mutable view[i32], nodes: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or sizes.len != 2 or costs.len != plans.len or risks.len != plans.len
            catch answered_prices(at(handle), RequestRows{text: requests, inputs: required[0:0], required: required, required_ends: required_ends, called: required[0:0], depth: depth}, excluded, PriceQueries{lengths: lengths, rates: rates, limit: limit, expected: expected != 0}):
                kept:
                    answers: PriceAnswers = get kept else return Shape
                    return Shape if answers.ends.count != ends.len or answers.statuses.count != statuses.len
                    words: darray[i64] =
                        numbers: darray[i64] = [found.plan for found in answers.plans]
                        RoutePlans::described(&at(handle).state, numbers[:])
                    sizes[0] <- answers.plans.count.i64()
                    sizes[1] <- words.count.i64()
                    for index, reason in answers.statuses.enumerate() |statuses|:
                        statuses[index] <- status_of(reason)
                    for index, end in answers.ends.enumerate() |ends|:
                        ends[index] <- end
                    return Small if answers.plans.count > plans.len
                    for index, found in answers.plans.enumerate() |plans, costs, risks|:
                        plans[index] <- found.plan
                        costs[index] <- found.cost
                        risks[index] <- found.risk
                    copied(words[:], nodes)
                error reason:
                    refused(reason)

        def subsets(handle: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, optional: view[i64], masks: view[u8], lengths: view[i64], expected: u32, costs: mutable view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or masks.len != optional.len * lengths.len or costs.len != lengths.len
            return refused(PlannerError.Unknown) if not installed(at(handle), excluded)
            ends: i64[1] = [required.len.i64()]
            catch RouteBatches::subsets(at(handle), RequestRows{text: request, inputs: required[0:0], required: required, required_ends: ends[:], called: required[0:0], depth: depth}, excluded, SubsetRows{optional: optional, masks: masks, lengths: lengths, expected: expected != 0}, costs):
                _: Success
                error reason: refused(reason)

        def gaps(handle: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, arity: i64, contracts: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or sizes.len != 2
            catch missing(at(handle), request, required, excluded, depth, arity):
                found:
                    words: darray[i64] = contract_words(&found)
                    sizes[0] <- found.outputs.count.i64()
                    sizes[1] <- words.count.i64()
                    copied(words[:], contracts)
                error reason:
                    refused(reason)

        def connectors(handle: uintptr, request: view[u8], excluded: view[i64], most: i64, refused_pairs: view[i64], pairs: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or count.len != 1 or refused_pairs.len % 2 != 0
            catch connected(at(handle), request, excluded, most, refused_pairs):
                found:
                    count[0] <- found.count.i64() / 2 if found.count % 2 == 0 else -1
                    copied(found[:], pairs) if found.count % 2 == 0 else Success
                error reason:
                    refused(reason)

        def type_name(handle: uintptr, term: i64, name: mutable view[u8], length: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or length.len != 1
            named(&at(handle).state.search.tables.types, term, name, length)

export fn elisa_agent_planner_open(most_steps: i64, most_nested: i64, planner: mutable view[uintptr]) -> i32 = PlannerInterface::open
export fn elisa_agent_planner_close(planner: uintptr) -> void = PlannerInterface::close
export fn elisa_agent_planner_add(planner: uintptr, contracts: view[u8], costs: view[f64], calls: view[f64], count: mutable view[i64]) -> i32 = PlannerInterface::add
export fn elisa_agent_planner_add_folder(planner: uintptr, folder: cstr, paths: mutable view[u8], sizes: mutable view[i64]) -> i32 = PlannerInterface::add_folder
export fn elisa_agent_planner_route(planner: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, stable: u32, nodes: mutable view[i64], found: mutable view[i64]) -> i32 = PlannerInterface::route
export fn elisa_agent_planner_routes(planner: uintptr, requests: view[u8], required: view[i64], required_ends: view[i64], excluded: view[i64], depth: i64, stable: u32, runs: mutable view[i64], plans: mutable view[i64], statuses: mutable view[i32], nodes: mutable view[i64], words: mutable view[i64]) -> i32 = PlannerInterface::routes
export fn elisa_agent_planner_call(planner: uintptr, expert: i64, request: view[u8], excluded: view[i64], depth: i64, nodes: mutable view[i64], found: mutable view[i64]) -> i32 = PlannerInterface::call
export fn elisa_agent_planner_price(planner: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, length: i64, expected: u32, rates: view[f64], plans: mutable view[i64], costs: mutable view[f64], risks: mutable view[f64], nodes: mutable view[i64], sizes: mutable view[i64]) -> i32 = PlannerInterface::price
export fn elisa_agent_planner_prices(planner: uintptr, requests: view[u8], required: view[i64], required_ends: view[i64], excluded: view[i64], depth: i64, lengths: view[i64], rates: view[f64], limit: f64, expected: u32, ends: mutable view[i64], plans: mutable view[i64], costs: mutable view[f64], risks: mutable view[f64], statuses: mutable view[i32], nodes: mutable view[i64], sizes: mutable view[i64]) -> i32 = PlannerInterface::prices
export fn elisa_agent_planner_subsets(planner: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, optional: view[i64], masks: view[u8], lengths: view[i64], expected: u32, costs: mutable view[f64]) -> i32 = PlannerInterface::subsets
export fn elisa_agent_planner_gaps(planner: uintptr, request: view[u8], required: view[i64], excluded: view[i64], depth: i64, arity: i64, contracts: mutable view[i64], sizes: mutable view[i64]) -> i32 = PlannerInterface::gaps
export fn elisa_agent_planner_connectors(planner: uintptr, request: view[u8], excluded: view[i64], most: i64, refused: view[i64], pairs: mutable view[i64], count: mutable view[i64]) -> i32 = PlannerInterface::connectors
export fn elisa_agent_planner_type(planner: uintptr, type: i64, name: mutable view[u8], length: mutable view[i64]) -> i32 = PlannerInterface::type_name
