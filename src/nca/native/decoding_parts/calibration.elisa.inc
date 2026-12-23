include "./log_weights.elisa.inc"
include "estimation/temperature.elisa"

# Whether one integer exceeds another, both taken as unsigned where UNSIGNED says so.
@inline(always)
def exceeds(value: i64, other: i64, unsigned: bool) -> bool:
    (value < 0 and other >= 0) or ((value < 0) == (other < 0) and value > other) if unsigned else value > other

# How far below a row's largest integer another one lies, as a binary64 number that is zero or negative.
@inline(always)
def shifted_integer(value: i64, maximum: i64, unsigned: bool) -> f64:
    minimum: i64 = -9223372036854775807 - 1
    if unsigned and maximum < 0 and value >= 0:
        0.0 - ((maximum - minimum).f64() + (9223372036854775807 - value).f64() + 1.0)
    elif not unsigned and maximum > 0 and value < minimum + maximum:
        value.f64() - maximum.f64()
    else:
        (value - maximum).f64()

module WeightedRisk:
    private:
        # A share of zero that some weight stands behind stays distinguishable from none.
        def visible(share: f64, outside: f64) -> f64:
            nextafter(0.0, 1.0) if share == 0.0 and outside > 0.0 else share

        # All weight over SCALE, and the part of it outside group CHOSEN.
        def summed(weights: view[f64], groups: view[i64], chosen: i64, scale: f64) -> (total: f64, outside: f64) can[Abort.Panic]:
            for index, weight in weights.enumerate() |total: f64 = 0.0, outside: f64 = 0.0| -> (total, outside):
                total += weight / scale
                outside += weight / scale if groups[index] != chosen else 0.0

    public:
        # Risk of a selected entry under nonnegative, not necessarily normalized weights.
        # A negative result signals invalid weights, group ids or a selected index.
        def of_selected(weights: view[f64], groups: view[i64], entries: i64, selected: i64) -> f64 can[Abort.Panic]:
            return -1.0 if weights.len == 0 or weights.len != groups.len or entries <= 0 or selected < -1 or selected >= weights.len.i64()
            return -1.0 if (any weight in weights where weight != weight or weight < 0.0 or weight == -UNREACHABLE) or any group in groups where group < 0 or group >= entries
            largest, top =
                for index, weight in weights.enumerate() |largest: f64 = 0.0, top: i64 = 0| -> (largest, top):
                    largest, top <- (weight, index.i64()) if weight > largest else (largest, top)
            return -1.0 if largest == 0.0
            plain, scaled =
                chosen: i64 = groups[top if selected == -1 else selected]
                plain: (total: f64, outside: f64) = summed(weights, groups, chosen, 1.0)
                (plain, plain if plain.total != -UNREACHABLE else summed(weights, groups, chosen, largest))
            return visible(plain.outside / plain.total, plain.outside) if plain.total != -UNREACHABLE
            visible((plain.outside / largest) / scaled.total if plain.outside != -UNREACHABLE else scaled.outside / scaled.total, plain.outside)
