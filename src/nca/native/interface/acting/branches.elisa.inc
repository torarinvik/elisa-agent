"""
The C interface of plans that branch on what is seen (THEORY §89.2).

A belief weighs places, each a world with a state in it. Places, actions and outcomes are the caller's numbers from 0 on,
below 2^31. The worlds are functions of the caller's, which must not unwind and answer 0, or another number to end the
call, which then answers 281:

    int32_t moved(void *context, int64_t place, int64_t action, int64_t leads[2], double *paid)
    int32_t horizon(void *context, const int64_t *places, size_t n, const double *weights, size_t m, double *said)

`moved` writes the place that an action leads to and the outcome that it shows, and what it pays, and is asked once for
each place and action. `horizon` writes what a belief is worth where the plan ends.

`branches_plan` gives the node of the best plan looking `depth` steps ahead, and `branches_read` its action, -1 for none,
its worth, and for each outcome that it may show the chance and the node of the plan that follows. If those do not fit it
answers 87, and `count` has how many there are. Of two plans that bring the same the sooner wins if `discount` is below 1.
The places weighed by all actions tried are limited by `budget`: past it a call answers 91. Nodes are kept until
`branches_close`, and equal beliefs with as many steps to go share one.

`policy_worth` gives what following a policy is worth over some steps: in each world weighed it acts on the belief that it
would then hold. Its function answers the action, or a number below 0 to end the call:

    int64_t followed(void *context, const int64_t *places, size_t n, const double *weights, size_t m)
"""
include "../../acting/branches.elisa.inc"

struct ElisaAgentBranchCaller layout(c):
    moved: uintptr
    # The value at the horizon for a plan, and the policy for `policy_worth`.
    belief: uintptr
    context: uintptr

module BranchInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87

        handler static CalledMoves(caller: ElisaAgentBranchCaller) for BranchingWorld:
            def moved(place: usize, action: usize) -> ShownMove error[BranchingError]:
                leads: mutable i64[2] = [-1, -1]
                paid: mutable f64[1] = [0.0]
                _ = |leads, paid|
                    entry: void& = caller.moved.cast[void&] can Unsafe.PointerCast
                    raise BranchingError.Stopped if entry.call_as[fn(uintptr, i64, i64, mutable i64&, mutable f64&) -> i32](caller.context, place.i64(), action.i64(), &leads[0], &paid[0]) != 0 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                raise BranchingError.Malformed if leads[0] < 0 or leads[1] < 0
                ShownMove{leads: leads[0].usize(), outcome: leads[1].usize(), paid: paid[0]}

        handler static CalledHorizon(caller: ElisaAgentBranchCaller) for BranchingHorizon:
            def worth(places: view[usize], weights: view[f64]) -> f64 error[BranchingError]:
                said: mutable f64[1] = [0.0]
                _ = |said|
                    entry: void& = caller.belief.cast[void&] can Unsafe.PointerCast
                    nothing: usize = 0
                    no_weight: f64 = 0.0
                    raise BranchingError.Stopped if entry.call_as[fn(uintptr, usize&, usize, f64&, usize, mutable f64&) -> i32](caller.context, (&places[0] if places.len > 0 else &nothing), places.len, (&weights[0] if weights.len > 0 else &no_weight), weights.len, &said[0]) != 0 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                said[0]

        handler static CalledPolicy(caller: ElisaAgentBranchCaller) for BranchingPolicy:
            def action(places: view[usize], weights: view[f64]) -> usize error[BranchingError]:
                act: i64 =
                    entry: void& = caller.belief.cast[void&] can Unsafe.PointerCast
                    entry.call_as[fn(uintptr, usize&, usize, f64&, usize) -> i64](caller.context, &places[0], places.len, &weights[0], weights.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                raise BranchingError.Stopped if act < 0
                act.usize()

        # The places of a belief, or null where a number is below 0.
        def places_of(numbers: view[i64]) -> darray[usize]? can[Memory.Allocate]:
            return null if any number in numbers where number < 0
            [number.usize() for number in numbers]

        def status(reason: BranchingError) -> i32:
            match reason:
                BranchingError.Malformed: 280
                BranchingError.Stopped: 281
                BranchingError.Exhausted: 91

        def read_node(branches: Branches&, node: i64, act: mutable view[i64], worth: mutable view[f64], outcomes: mutable view[i64], chances: mutable view[f64], nodes: mutable view[i64], count: mutable view[usize]) -> i32 can[Abort.Panic]:
            return Shape if node < 0 or node >= branches.nodes.best.count.i64() or branches.nodes.best[node] == BranchPlans::Open
            act[0] <- branches.nodes.best[node]
            worth[0] <- branches.nodes.worths[node]
            shown = BranchPlans::shown_after(branches, node)
            count[0] <- (shown.end - shown.first).usize()
            return Small if outcomes.len < count[0]
            for edge in shown.first..<shown.end |outcomes, chances, nodes| -> Success:
                outcomes[edge - shown.first] <- branches.edges.outcomes[edge]
                chances[edge - shown.first] <- branches.edges.chances[edge]
                nodes[edge - shown.first] <- branches.edges.children[edge]

        def complete(caller: ElisaAgentBranchCaller&) -> bool:
            caller.moved != 0 and caller.belief != 0

    public:
        def open(actions: i64, budget: i64, discount: f64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch BranchPlans::opened(actions, budget, discount):
                made: Handles::settled[Branches](move made, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[Branches](handle)

        def plan(handle: uintptr, caller: ElisaAgentBranchCaller&, places: view[i64], weights: view[f64], depth: i64, node: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or node.len != 1 or not complete(caller)
            weighed: darray[usize] = get places_of(places) else return status(BranchingError.Malformed)
            can BranchingWorld with CalledMoves(caller[0]):
                can BranchingHorizon with CalledHorizon(caller[0]):
                    node[0] <- catch BranchPlans::planned(Handles::at[Branches](handle), weighed[:], weights, depth):
                        found: found
                        error reason: return status(reason)
            Success

        def read(handle: uintptr, node: i64, act: mutable view[i64], worth: mutable view[f64], outcomes: mutable view[i64], chances: mutable view[f64], nodes: mutable view[i64], count: mutable view[usize]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or act.len != 1 or worth.len != 1 or count.len != 1 or chances.len != outcomes.len or nodes.len != outcomes.len
            read_node(Handles::at[Branches](handle), node, act, worth, outcomes, chances, nodes, count)

        def policy_worth(caller: ElisaAgentBranchCaller&, places: view[i64], weights: view[f64], steps: i64, discount: f64, worth: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if worth.len != 1 or not complete(caller)
            weighed: darray[usize] = get places_of(places) else return status(BranchingError.Malformed)
            can BranchingWorld with CalledMoves(caller[0]):
                can BranchingPolicy with CalledPolicy(caller[0]):
                    worth[0] <- catch BranchPlans::followed(weighed[:], weights, steps, discount):
                        found: found
                        error reason: return status(reason)
            Success

export fn elisa_agent_branches_open(actions: i64, budget: i64, discount: f64, branches: mutable view[uintptr]) -> i32 = BranchInterface::open
export fn elisa_agent_branches_close(branches: uintptr) -> void = BranchInterface::close
export fn elisa_agent_branches_plan(branches: uintptr, caller: ElisaAgentBranchCaller&, places: view[i64], weights: view[f64], depth: i64, node: mutable view[i64]) -> i32 = BranchInterface::plan
export fn elisa_agent_branches_read(branches: uintptr, node: i64, act: mutable view[i64], worth: mutable view[f64], outcomes: mutable view[i64], chances: mutable view[f64], nodes: mutable view[i64], count: mutable view[usize]) -> i32 = BranchInterface::read
export fn elisa_agent_policy_worth(caller: ElisaAgentBranchCaller&, places: view[i64], weights: view[f64], steps: i64, discount: f64, worth: mutable view[f64]) -> i32 = BranchInterface::policy_worth
