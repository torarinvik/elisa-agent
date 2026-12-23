"""
Looking where it matters (THEORY §89.1). A belief weighs worlds, and each action is worth something in each world. A look
shows an outcome with a chance that depends on the world. It is worth what acting after it adds over acting now, over as
many choices as it serves, less its price.
"""
include "estimation/exact_sum.elisa"

error LookingError:
    # A number of weights, worths or chances does not fit the others.
    Shape
    # Chances are no distribution, a price is not a finite number from 0 on, or a count is below 0.
    Chances
    # The outcome has no chance in any world believed in.
    Impossible

# What a look shows: a row of chances over its outcomes for each world, and its price.
struct WorldLook:
    chances: view[f64]
    outcomes: usize
    price: f64

module Looking:
    private:
        const Close: f64 = 1e-9

        def distribution(chances: view[f64]) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if any chance in chances where not (chance >= 0.0) or chance - chance != 0.0
            total: f64 = ExactSum::of(chances)
            greatest: f64 = total if total > 1.0 else 1.0
            total - 1.0 <= Close * greatest and 1.0 - total <= Close * greatest

        def fits(belief: view[f64], worths: view[f64]) -> bool can[Abort.Panic]:
            belief.len > 0 and worths.len > 0 and worths.len % belief.len == 0

        # The belief once an outcome was shown, times the chance of the outcome.
        def joint(belief: view[f64], look: WorldLook, outcome: usize) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [belief[world] * look.chances[world * look.outcomes + outcome] for world in 0..<belief.len]

        def checked(belief: view[f64], look: WorldLook) -> void error[LookingError] can[Memory.Allocate, Abort.Panic]:
            raise LookingError.Shape if look.chances.len != belief.len * look.outcomes
            raise LookingError.Chances if not (look.price >= 0.0) or look.price - look.price != 0.0
            for world in 0..<belief.len:
                raise LookingError.Chances if not distribution(look.chances[world * look.outcomes:(world + 1) * look.outcomes])

        # What acting is worth once an outcome was shown, from its chance in each world and in all.
        def worth_after(shown: view[f64], chance: f64, worths: view[f64]) -> f64 error[LookingError] can[Memory.Allocate, Abort.Panic]:
            found =
                held: darray[f64] = [part / chance for part in shown]
                try best(held[:], worths)
            found.worth

    public:
        # What an action is worth under a belief. `worths` has a row over the worlds for each action.
        def worth(belief: view[f64], worths: view[f64], act: usize) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires (act + 1) * belief.len <= worths.len
            terms: darray[f64] = [belief[world] * worths[act * belief.len + world] for world in 0..<belief.len]
            ExactSum::of(terms[:])

        # The first action of greatest worth, and what it is worth.
        def best(belief: view[f64], worths: view[f64]) -> (act: i64, worth: f64) error[LookingError] can[Memory.Allocate, Abort.Panic]:
            raise LookingError.Shape if not fits(belief, worths)
            for act in 1..<worths.len / belief.len |best: i64 = 0, most: f64 = worth(belief, worths, 0)| -> (best, most):
                found: f64 = worth(belief, worths, act)
                if found > most:
                    best <- act.i64()
                    most <- found

        # What a look adds to acting, less its price.
        def gain(belief: view[f64], worths: view[f64], look: WorldLook, opportunities: i64) -> f64 error[LookingError] can[Memory.Allocate, Abort.Panic]:
            raise LookingError.Shape if not fits(belief, worths)
            raise LookingError.Chances if opportunities < 0 or not distribution(belief)
            try checked(belief, look)
            return -look.price if opportunities == 0
            gains: darray[f64] =
                now = try best(belief, worths)
                for outcome in 0..<look.outcomes |gains: darray[f64] = []| -> gains:
                    shown: darray[f64] = joint(belief, look, outcome)
                    chance: f64 = ExactSum::of(shown[:])
                    gains.push(chance * ((try worth_after(shown[:], chance, worths)) - now.worth)) if chance != 0.0
            opportunities.f64() * ExactSum::of(gains[:]) - look.price

        # The first look that adds most to acting for its price, or -1 where none adds more than it costs. The rows of
        # chances of the looks follow one another.
        def chosen(belief: view[f64], worths: view[f64], chances: view[f64], outcomes: view[i64], prices: view[f64], opportunities: i64) -> i64 error[LookingError] can[Memory.Allocate, Abort.Panic]:
            raise LookingError.Shape if outcomes.len != prices.len
            raise LookingError.Shape if belief.len == 0
            for place, count in outcomes.enumerate() |best: i64 = -1, most: f64 = 0.0, start: usize = 0| -> best:
                raise LookingError.Shape if count < 0 or count.usize() > (chances.len - start) / belief.len
                found: f64 = |start|
                    first: usize = start
                    start <- start + belief.len * count.usize()
                    try gain(belief, worths, WorldLook{chances: chances[first:start], outcomes: count.usize(), price: prices[place]}, opportunities)
                if found > most:
                    best <- place.i64()
                    most <- found

        # Writes the belief once a look has shown an outcome.
        def after(belief: view[f64], chances: view[f64], output: mutable view[f64]) -> void error[LookingError] can[Memory.Allocate, Abort.Panic]:
            raise LookingError.Shape if chances.len != belief.len or output.len != belief.len
            for world in 0..<belief.len |output|:
                output[world] <- belief[world] * chances[world]
            total: f64 = ExactSum::of(output)
            raise LookingError.Impossible if not (total > 0.0)
            for world in 0..<belief.len |output|:
                output[world] <- output[world] / total
