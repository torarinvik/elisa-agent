"""
The C interface of looking where it matters (THEORY §89.1). A belief has a weight for each world. `worths` has a row over
the worlds for each action. A look shows one of some outcomes: its chances have a row over the outcomes for each world.

`action_best` gives the first action of greatest worth under the belief, and what it is worth. `look_gain` gives what a
look adds to acting over as many choices as it serves, less its price. `look_best` gives the first of several looks that
adds most, or -1 where none adds more than it costs: their chances follow one another, and `outcomes` and `prices` have
each one's. `look_after` writes the belief once a look has shown an outcome, from the outcome's chance in each world, and
answers 92 where it had none.
"""
include "../../acting/laid_looks.elisa.inc"

module LookingInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def status(reason: LookingError) -> i32:
            match reason:
                LookingError.Shape: Shape
                LookingError.Chances: 289
                LookingError.Impossible: 92

    public:
        def best_action(belief: view[f64], worths: view[f64], act: mutable view[i64], worth: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if act.len != 1 or worth.len != 1
            catch Looking::best(belief, worths):
                found:
                    act[0] <- found.act
                    worth[0] <- found.worth
                    Success
                error reason: status(reason)

        def look_gain(belief: view[f64], worths: view[f64], chances: view[f64], price: f64, opportunities: i64, gain: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if gain.len != 1 or belief.len == 0
            gain[0] <- catch Looking::gain(belief, worths, WorldLook{chances: chances, outcomes: chances.len / belief.len, price: price}, opportunities):
                found: found
                error reason: return status(reason)
            Success

        def best_look(belief: view[f64], worths: view[f64], chances: view[f64], outcomes: view[i64], prices: view[f64], opportunities: i64, look: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if look.len != 1
            look[0] <- catch LaidLooks::chosen(belief, worths, chances, outcomes, prices, opportunities):
                found: found
                error reason: return status(reason)
            Success

        def look_after(belief: view[f64], chances: view[f64], left: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if left.len != belief.len
            left[:] <- catch Looking::after(belief, chances):
                found: found
                error reason: return status(reason)
            Success

export fn elisa_agent_action_best(belief: view[f64], worths: view[f64], act: mutable view[i64], worth: mutable view[f64]) -> i32 = LookingInterface::best_action
export fn elisa_agent_look_gain(belief: view[f64], worths: view[f64], chances: view[f64], price: f64, opportunities: i64, gain: mutable view[f64]) -> i32 = LookingInterface::look_gain
export fn elisa_agent_look_best(belief: view[f64], worths: view[f64], chances: view[f64], outcomes: view[i64], prices: view[f64], opportunities: i64, look: mutable view[i64]) -> i32 = LookingInterface::best_look
export fn elisa_agent_look_after(belief: view[f64], chances: view[f64], left: mutable view[f64]) -> i32 = LookingInterface::look_after
