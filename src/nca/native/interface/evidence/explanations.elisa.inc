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
include "../../public/beliefs/competing_explanations.elisa"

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
                ExplanationError.Damaged: Setting

        def weighed(share: f64, weights: view[f64]) -> HostExplanations error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            HostExplanations{memory: move memory, state: try ExplanationBooks::weighed(weights, share, null)}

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
            catch ExplanationBooks::proposed(&held.state, share):
                _: 0
                error reason: status(reason)

        def left(held: mutable HostExplanations&, place: usize) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if place == 0 or place >= held.state.logs.count
            catch ExplanationBooks::dropped(&held.state, place.i64()):
                _: 0
                error reason: status(reason)

    public:
        def open(share: f64, weights: view[f64], explanations: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if explanations.len != 1 or weights.len == 0
            catch weighed(share, weights):
                held: Handles::settled[HostExplanations](move held, explanations)
                error reason: status(reason)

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
