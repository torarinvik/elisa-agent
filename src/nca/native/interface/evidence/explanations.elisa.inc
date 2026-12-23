"""
The C interface of competing explanations (THEORY §88). `explanations_open` takes the weight of each at the start, the open
explanation's first, "none of these", which gives every observation one broad likelihood; they sum to one. `share` is what
of each weight is spread over the others before an observation, so that one the evidence turned against can be taken up
again. They keep their places in that order. For each step call `explanations_spread` and, where something was observed,
`explanations_observe` with the log of how likely each explanation finds it: `surprise` receives how unlikely it was in
all, in nats, and `best` the places of the greatest weight before and after. Where no explanation allows it the call
answers 173 and changes nothing. `explanations_propose` lets a newcomer in behind the others with a share of the open
explanation's weight, and `explanations_drop` lets one go, whose weight goes to the open one; those behind it move up.
Where the open explanation weighs much, look for a new one.
"""
include "../handles.elisa.inc"
include "../../evidence/explanations.elisa.inc"

struct HostExplanations:
    memory: owned region
    state: mutable WeighedExplanations @memory

module ExplanationsInterface:
    private:
        const Shape: i32 = 20
        const Setting: i32 = 23

        def status(reason: ExplanationError) -> i32:
            match reason:
                ExplanationError.Setting: Setting
                ExplanationError.Impossible: 173

        # Whether weights are not below nought and sum to one.
        def shared_out(weights: view[f64]) -> bool:
            whole: f64 = (sum + weight for weight in weights with sum: f64 = 0.0)
            whole > 0.999999 and whole < 1.000001 and not (any weight in weights where weight < 0.0)

        def weighed(share: f64, logs: view[f64]) -> HostExplanations can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            HostExplanations{memory: move memory, state: ExplanationBooks::weighed(share, logs)}

        def observed(held: mutable HostExplanations&, likely: view[f64], surprise: mutable view[f64], best: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if likely.len != held.state.logs.count
            catch ExplanationBooks::observed(&held.state, likely):
                found:
                    surprise[0] <- found.surprise
                    best[0] <- found.before
                    best[1] <- found.after
                    0
                error reason:
                    status(reason)

        def told(held: HostExplanations&, weights: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if weights.len != held.state.logs.count
            for place, weight in ExplanationBooks::weights(&held.state).enumerate() |weights| -> 0:
                weights[place] <- weight

        def spread_out(held: mutable HostExplanations&) -> i32 can[Memory.Allocate, Abort.Panic]:
            ExplanationBooks::spread(&held.state)
            0

        def entered(held: mutable HostExplanations&, share: f64) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Setting if not (share > 0.0 and share < 1.0)
            ExplanationBooks::proposed(&held.state, share)
            0

        def left(held: mutable HostExplanations&, place: usize) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if place == 0 or place >= held.state.logs.count
            ExplanationBooks::dropped(&held.state, place)
            0

    public:
        def open(share: f64, weights: view[f64], explanations: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if explanations.len != 1 or weights.len == 0
            return Setting if not (share >= 0.0 and share < 1.0) or not shared_out(weights)
            logs: darray[f64] = [log(weight) for weight in weights]
            Handles::settled[HostExplanations](weighed(share, logs[:]), explanations)

        def close(explanations: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HostExplanations](explanations)

        def spread(explanations: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if explanations == 0 else spread_out(Handles::at[HostExplanations](explanations))

        def observe(explanations: uintptr, likely: view[f64], surprise: mutable view[f64], best: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if explanations == 0 or surprise.len != 1 or best.len != 2 else observed(Handles::at[HostExplanations](explanations), likely, surprise, best)

        def weights(explanations: uintptr, weights: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if explanations == 0 else told(Handles::at[HostExplanations](explanations), weights)

        def propose(explanations: uintptr, share: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if explanations == 0 else entered(Handles::at[HostExplanations](explanations), share)

        def drop(explanations: uintptr, place: u64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if explanations == 0 else left(Handles::at[HostExplanations](explanations), place.usize())

export fn elisa_agent_explanations_open(share: f64, weights: view[f64], explanations: mutable view[uintptr]) -> i32 = ExplanationsInterface::open
export fn elisa_agent_explanations_close(explanations: uintptr) -> void = ExplanationsInterface::close
export fn elisa_agent_explanations_spread(explanations: uintptr) -> i32 = ExplanationsInterface::spread
export fn elisa_agent_explanations_observe(explanations: uintptr, likely: view[f64], surprise: mutable view[f64], best: mutable view[i64]) -> i32 = ExplanationsInterface::observe
export fn elisa_agent_explanations_weights(explanations: uintptr, weights: mutable view[f64]) -> i32 = ExplanationsInterface::weights
export fn elisa_agent_explanations_propose(explanations: uintptr, share: f64) -> i32 = ExplanationsInterface::propose
export fn elisa_agent_explanations_drop(explanations: uintptr, place: u64) -> i32 = ExplanationsInterface::drop
