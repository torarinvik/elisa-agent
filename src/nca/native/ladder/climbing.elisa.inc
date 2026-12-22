"""
Refining readings within a budget of risk (THEORY §20, §22). Each item is read
by the experts of its ladder, cheapest first. While the charges of the items
sum to more than the target, one item goes a rung up: the one charged most, or
charged most for the cost of its next reading, the first of equals.

A climb is two arrays its caller owns, which outlive every call. The caller
reads and charges; everything else is decided here.
"""
include "estimation/confidence/probability.elisa"
include "../evidence/dyadics.elisa.inc"

error ClimbError:
    # The arrays are not a climb, or do not belong together.
    Shape
    # The target or a charge is not a number from nought, or the charges have no finite sum.
    Charge
    # A climb by cost meets a cost that is not a finite number from nought.
    Cost
    # Charges were given that nobody asked for.
    Order

struct Climb:
    # Items, rungs in all, whether by cost, whether to give up early, what is awaited, and the item climbing.
    # Then each item's rung, the rungs of its ladder, and where their costs begin.
    places: mutable view[u64]
    # The target and what was spent, then each item's charge, then each rung's cost.
    numbers: mutable view[f64]

struct ClimbStep:
    state: ClimbState
    # The item to read, and the rung to read it with.
    item: usize
    rung: usize
    # The sum of the charges, infinite while one is unknown.
    bound: f64
    spent: f64

const enum ClimbState of i64:
    Reading = 0
    Answered = 1
    Abstained = 2

module Climbing:
    private:
        const Fixed: usize = 6
        const Leading: usize = 2
        const Unknown: f64 = -1.0

        const Beginning: u64 = 0
        const Climbing: u64 = 1
        const Ended: u64 = 2

        def items(climb: Climb) -> usize can[Abort.Panic]:
            climb.places[0].usize()

        def rung(climb: Climb, item: usize) -> usize can[Abort.Panic]:
            climb.places[Fixed + item].usize()

        def height(climb: Climb, item: usize) -> usize can[Abort.Panic]:
            climb.places[Fixed + items(climb) + item].usize()

        def cost(climb: Climb, item: usize, level: usize) -> f64 can[Abort.Panic]:
            climb.numbers[Leading + items(climb) + climb.places[Fixed + 2 * items(climb) + item].usize() + level]

        def charge(climb: Climb, item: usize) -> f64 can[Abort.Panic]:
            climb.numbers[Leading + item]

        # What an item counts for when one is chosen: an unknown charge counts as certain failure.
        def weight(climb: Climb, item: usize) -> f64 can[Abort.Panic]:
            1.0 if charge(climb, item) == Unknown else charge(climb, item)

        def topped(climb: Climb, item: usize) -> bool can[Abort.Panic]:
            rung(climb, item) + 1 >= height(climb, item)

        def checked(climb: Climb) -> void error[ClimbError] can[Abort.Panic]:
            raise ClimbError.Shape if climb.places.len < Fixed or climb.numbers.len < Leading
            raise ClimbError.Shape if climb.places.len != places_for(climb.places[0].usize()) or climb.numbers.len != numbers_for(climb.places[0].usize(), climb.places[1].usize())

        def acceptable(charge: f64) -> bool:
            charge == Unknown or (charge >= 0.0 and charge - charge == 0.0)

        # The sum of the charges, never below the exact one.
        def bound(climb: Climb) -> f64 error[ClimbError] can[Abort.Panic]:
            return -log(0.0) if any item in 0..<items(climb) where charge(climb, item) == Unknown
            total = (ProbabilityBound::add_above(total, charge(climb, item)) for item in 0..<items(climb) with total: f64 = 0.0)
            raise ClimbError.Charge if total - total != 0.0
            total

        def add_below(total: f64, value: f64) -> f64:
            rounded = total + value
            dropped =
                part = rounded - total
                (total - (rounded - part)) + (value - part)
            nextafter(rounded, 0.0) if dropped < 0.0 or rounded == -log(0.0) else rounded

        # What the items without a further rung are charged at least, which no climb can lower.
        def floor(climb: Climb) -> f64 can[Abort.Panic]:
            (add_below(total, charge(climb, item)) if topped(climb, item) else total for item in 0..<items(climb) with total: f64 = 0.0)

        # Whether ITEM goes before BEST.
        def preferred(climb: Climb, item: usize, best: usize) -> bool error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            return weight(climb, item) > weight(climb, best) if climb.places[2] == 0
            price = try next_cost(climb, item)
            held = try next_cost(climb, best)
            return held != 0.0 if price == 0.0
            return false if held == 0.0
            score = weight(climb, item) / price
            other = weight(climb, best) / held
            score > other or (score == other and Dyadics::ratio_above(weight(climb, item), price, weight(climb, best), held))

        def next_cost(climb: Climb, item: usize) -> f64 error[ClimbError] can[Abort.Panic]:
            price = cost(climb, item, rung(climb, item) + 1)
            raise ClimbError.Cost if not (price >= 0.0 and price - price == 0.0)
            price

        # The item that climbs next, or -1 where every item is at its last rung.
        def chosen(climb: Climb) -> i64 error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            for item in 0..<items(climb) |best: mutable i64 = -1| -> best:
                continue if topped(climb, item)
                _ = try next_cost(climb, item) if climb.places[2] != 0 else 0.0
                best <- item.i64() if best < 0 or (try preferred(climb, item, best.usize())) else best

        # ITEM was read a rung further up and is now charged CHARGE.
        def climbed(climb: Climb, item: usize, charge: f64) -> void can[Abort.Panic]:
            climb.places[Fixed + item] <- climb.places[Fixed + item] + 1
            climb.numbers[1] <- climb.numbers[1] + cost(climb, item, rung(climb, item))
            climb.numbers[Leading + item] <- charge

        def ended(climb: Climb, state: ClimbState, sum: f64) -> ClimbStep can[Abort.Panic]:
            climb.places[4] <- Ended
            ClimbStep{state: state, item: 0, rung: 0, bound: sum, spent: climb.numbers[1]}

        # Decide from the charges as they stand.
        def decided(climb: Climb) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            sum = try bound(climb)
            return ended(climb, ClimbState.Answered, sum) if sum <= climb.numbers[0] and sum != -log(0.0)
            return ended(climb, ClimbState.Abstained, sum) if climb.places[3] != 0 and sum != -log(0.0) and floor(climb) > climb.numbers[0]
            item =
                place = try chosen(climb)
                return ended(climb, ClimbState.Abstained, sum) if place < 0
                place.usize()
            climb.places[4] <- Climbing
            climb.places[5] <- item.u64()
            ClimbStep{state: ClimbState.Reading, item: item, rung: rung(climb, item) + 1, bound: sum, spent: climb.numbers[1]}

    public:
        def places_for(items: usize) -> usize:
            Fixed + 3 * items

        def numbers_for(items: usize, rungs: usize) -> usize:
            Leading + items + rungs

        # Begin a climb over items whose ladders have HEIGHTS rungs, whose COSTS follow one another. Every item
        # starts at rung START, or at its last, and is to be read at each rung up to there.
        def begin(climb: Climb, heights: view[i64], costs: view[f64], start: usize, target: f64, by_cost: bool, early: bool) -> void error[ClimbError] can[Abort.Panic]:
            raise ClimbError.Shape if:
                climb.places.len != places_for(heights.len) or climb.numbers.len != numbers_for(heights.len, costs.len)
                any height in heights where height < 1 or height > costs.len.i64()
                (sum + height for height in heights with sum: i64 = 0) != costs.len.i64()
            raise ClimbError.Charge if not (target >= 0.0)
            leading: u64[Fixed] = [heights.len.u64(), costs.len.u64(), 1 if by_cost else 0, 1 if early else 0, Beginning, 0]
            for index in 0..<Fixed:
                climb.places[index] <- leading[index]
            for index, price in costs.enumerate():
                climb.numbers[Leading + heights.len + index] <- price
            for item, height in heights.enumerate() |climb, first: mutable usize = 0|:
                climb.places[Fixed + item] <- (start if start < height.usize() else height.usize() - 1).u64()
                climb.places[Fixed + heights.len + item] <- height.u64()
                climb.places[Fixed + 2 * heights.len + item] <- first.u64()
                climb.numbers[Leading + item] <- Unknown
                first <- first + height.usize()
            climb.numbers[0] <- target
            climb.numbers[1] <- for item in 0..<heights.len |spent: mutable f64 = 0.0| -> spent:
                spent <- (total + cost(climb, item, level) for level in 0..<rung(climb, item) + 1 with total: f64 = spent)

        # Give the charges of the readings asked for, one an item at first and one after each climb, and learn what
        # to read next. A charge of -1 is unknown: the climb goes on, but gives no answer while one is.
        def advance(climb: Climb, charges: view[f64]) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            try checked(climb)
            raise ClimbError.Order if climb.places[4] == Ended
            raise ClimbError.Shape if charges.len != (items(climb) if climb.places[4] == Beginning else 1)
            raise ClimbError.Charge if any charge in charges where not acceptable(charge)
            if climb.places[4] == Beginning:
                for item, charge in charges.enumerate() |climb|:
                    climb.numbers[Leading + item] <- charge
            else:
                climbed(climb, climb.places[5].usize(), charges[0])
            try decided(climb)
