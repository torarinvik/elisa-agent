"""
Refining readings within a budget of risk (THEORY §20, §22). Each item is read
by the experts of its ladder, cheapest first. While the charges of the items
sum to more than the target, one item goes a rung up: the one charged most, or
charged most for the cost of its next reading, the first of equals.

A climb is two arrays its caller owns, which outlive every call. The caller
reads and charges; everything else is decided here. A climb may also ask its
caller: for a floor that no further reading can lower, whether to stop, or for
a score of each item that can climb. It then goes on with the answer.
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
    # A score is not a number.
    Score
    # What a climb asked its host for did not come.
    Host

struct Climb:
    # Items, rungs in all, the order of climbing, what else is asked for, what is awaited, the item climbing and how many
    # items are charged. Then each item's rung, the rungs of its ladder, where their costs begin, and the charged items.
    places: mutable view[u64]
    # The target and what was spent, then each item's charge, then each rung's cost.
    numbers: mutable view[f64]

const enum ClimbOrder of u64:
    ByCharge = 0
    ByCost = 1
    ByScore = 2

# What a climb asks for or does beside readings and charges.
struct ClimbHabits:
    order: ClimbOrder
    # Give up once the items at their last rung are charged too much by themselves.
    early: bool
    # Ask for a floor, or whether to stop.
    floor: bool
    stop: bool

# The items an account charges, each once, in the account's order. UNSETTLED accounts have no sum.
struct ClimbAccount:
    items: view[i64]
    charges: view[f64]
    settled: bool

struct ClimbStep:
    state: ClimbState
    # The item to read, and the rung to read it with.
    item: usize
    rung: usize
    # The sum of the charges, infinite while one is unknown.
    bound: f64
    spent: f64
    # The plain sum of the charges of the items that can still climb.
    open: f64

struct ClimbCandidate:
    item: usize
    charge: f64
    cost: f64

const enum ClimbState of i64:
    Reading = 0
    Answered = 1
    Abstained = 2
    # Answer with a number below which no further reading can bring the sum of the charges.
    Floor = 3
    # Answer with nought to go on and with another number to stop.
    Stop = 4
    # Answer with a score for each charged item that can climb, in the order of the account.
    Scores = 5

module Climbing:
    private:
        const Fixed: usize = 7
        const Leading: usize = 2
        const Unknown: f64 = -1.0

        # What `places[4]` awaits.
        const Beginning: u64 = 0
        const Climbing: u64 = 1
        const Ended: u64 = 2
        const Flooring: u64 = 3
        const Stopping: u64 = 4
        const Scoring: u64 = 5

        # What `places[3]` says is asked for.
        const Early: u64 = 1
        const AskFloor: u64 = 2
        const AskStop: u64 = 4
        # The account that was given last has no sum.
        const Unsettled: u64 = 8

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

        def charged(climb: Climb) -> usize can[Abort.Panic]:
            climb.places[6].usize()

        # The item at a place of the account.
        def listed(climb: Climb, place: usize) -> usize can[Abort.Panic]:
            climb.places[Fixed + 3 * items(climb) + place].usize()

        def asks(climb: Climb, habit: u64) -> bool can[Abort.Panic]:
            climb.places[3] & habit != 0

        def ordered(climb: Climb, order: ClimbOrder) -> bool can[Abort.Panic]:
            climb.places[2] == order.u64()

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

        def unknown(climb: Climb) -> bool can[Abort.Panic]:
            any place in 0..<charged(climb) where charge(climb, listed(climb, place)) == Unknown

        # The sum of the charges, never below the exact one.
        def bound(climb: Climb) -> f64 error[ClimbError] can[Abort.Panic]:
            return -log(0.0) if unknown(climb) or asks(climb, Unsettled)
            total = (ProbabilityBound::add_above(total, charge(climb, listed(climb, place))) for place in 0..<charged(climb) with total: f64 = 0.0)
            raise ClimbError.Charge if total - total != 0.0
            total

        def add_below(total: f64, value: f64) -> f64:
            rounded = total + value
            dropped =
                part = rounded - total
                (total - (rounded - part)) + (value - part)
            nextafter(rounded, 0.0) if dropped < 0.0 or rounded == -log(0.0) else rounded

        # What the items without a further rung are charged at least, which no climb can lower.
        def least(climb: Climb) -> f64 can[Abort.Panic]:
            (add_below(total, charge(climb, listed(climb, place))) if topped(climb, listed(climb, place)) else total for place in 0..<charged(climb) with total: f64 = 0.0)

        # The plain sum over the items that can climb, corrected for what each addition drops.
        def open(climb: Climb) -> f64 can[Abort.Panic]:
            sum, dropped =
                for place in 0..<charged(climb) |sum: f64 = 0.0, dropped: f64 = 0.0| -> (sum, dropped):
                    continue if topped(climb, listed(climb, place))
                    value: f64 = weight(climb, listed(climb, place))
                    dropped <- dropped + ((sum - (sum + value)) + value if sum >= value else (value - (sum + value)) + sum)
                    sum <- sum + value
            sum + dropped

        # Whether ITEM goes before BEST.
        def preferred(climb: Climb, item: usize, best: usize) -> bool error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            return weight(climb, item) > weight(climb, best) if not ordered(climb, ClimbOrder.ByCost)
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
            for place in 0..<charged(climb) |best: i64 = -1| -> best:
                item: usize = listed(climb, place)
                continue if topped(climb, item)
                _ = try next_cost(climb, item) if ordered(climb, ClimbOrder.ByCost) else 0.0
                best <- item.i64() if best < 0 or (try preferred(climb, item, best.usize())) else best

        # The item climbing was read a rung further up.
        def climbed(climb: Climb) -> void can[Abort.Panic]:
            item: usize = climb.places[5].usize()
            climb.places[Fixed + item] <- climb.places[Fixed + item] + 1
            climb.numbers[1] <- climb.numbers[1] + cost(climb, item, rung(climb, item))

        def stepped(climb: Climb, state: ClimbState, awaited: u64, sum: f64) -> ClimbStep can[Abort.Panic]:
            climb.places[4] <- awaited
            ClimbStep{state: state, item: 0, rung: 0, bound: sum, spent: climb.numbers[1], open: open(climb)}

        def ended(climb: Climb, state: ClimbState, sum: f64) -> ClimbStep can[Abort.Panic]:
            stepped(climb, state, Ended, sum)

        def climbing(climb: Climb, item: usize, sum: f64) -> ClimbStep can[Abort.Panic]:
            climb.places[4] <- Climbing
            climb.places[5] <- item.u64()
            ClimbStep{state: ClimbState.Reading, item: item, rung: rung(climb, item) + 1, bound: sum, spent: climb.numbers[1], open: open(climb)}

        # Decide from the charges as they stand.
        def decided(climb: Climb) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            sum: f64 = try bound(climb)
            return ended(climb, ClimbState.Answered, sum) if sum <= climb.numbers[0] and sum != -log(0.0)
            return stepped(climb, ClimbState.Floor, Flooring, sum) if asks(climb, AskFloor) and not unknown(climb)
            return ended(climb, ClimbState.Abstained, sum) if asks(climb, Early) and not unknown(climb) and least(climb) > climb.numbers[0]
            try floored(climb, sum)

        # No floor forbids going on.
        def floored(climb: Climb, sum: f64) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            return ended(climb, ClimbState.Abstained, sum) if not (any place in 0..<charged(climb) where not topped(climb, listed(climb, place)))
            return stepped(climb, ClimbState.Stop, Stopping, sum) if asks(climb, AskStop)
            try continued(climb, sum)

        def continued(climb: Climb, sum: f64) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            return stepped(climb, ClimbState.Scores, Scoring, sum) if ordered(climb, ClimbOrder.ByScore)
            climbing(climb, (try chosen(climb)).usize(), sum)

        # The item with the first greatest score climbs.
        def scored(climb: Climb, scores: view[f64], sum: f64) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            raise ClimbError.Score if any score in scores where score != score
            item: usize =
                best: usize = (place if scores[place] > scores[best] else best for place in 0..<scores.len with best: usize = 0)
                open_items(climb)[best].item
            climbing(climb, item, sum)

        def open_items(climb: Climb) -> darray[ClimbCandidate] can[Abort.Panic, Memory.Allocate]:
            [ClimbCandidate{item: listed(climb, place), charge: weight(climb, listed(climb, place)), cost: cost(climb, listed(climb, place), rung(climb, listed(climb, place)) + 1)} for place in 0..<charged(climb) if not topped(climb, listed(climb, place))]

        def is_account(climb: Climb, account: ClimbAccount) -> bool can[Abort.Panic, Memory.Allocate]:
            return false if account.items.len != account.charges.len or account.items.len > items(climb)
            for item in account.items |met: darray[bool] = [false for _ in 0..<items(climb)]| -> true:
                return false if item < 0 or item >= items(climb).i64() or met[item]
                met[item] <- true

        def recorded(climb: Climb, account: ClimbAccount) -> void can[Abort.Panic]:
            climb.places[6] <- account.items.len.u64()
            climb.places[3] <- climb.places[3] & (Early + AskFloor + AskStop) | (0 if account.settled else Unsettled)
            for place, item in account.items.enumerate() |climb|:
                climb.places[Fixed + 3 * items(climb) + place] <- item.u64()
                climb.numbers[Leading + item.usize()] <- account.charges[place]

    public:
        def places_for(items: usize) -> usize:
            Fixed + 4 * items

        def numbers_for(items: usize, rungs: usize) -> usize:
            Leading + items + rungs

        # Begin a climb over items whose ladders have HEIGHTS rungs, whose COSTS follow one another. Every item
        # starts at rung START, or at its last, and is to be read at each rung up to there.
        def begin(climb: Climb, heights: view[i64], costs: view[f64], start: usize, target: f64, habits: ClimbHabits) -> void error[ClimbError] can[Abort.Panic]:
            raise ClimbError.Shape if:
                climb.places.len != places_for(heights.len) or climb.numbers.len != numbers_for(heights.len, costs.len)
                any height in heights where height < 1 or height > costs.len.i64()
                (sum + height for height in heights with sum: i64 = 0) != costs.len.i64()
            raise ClimbError.Charge if not (target >= 0.0)
            leading: u64[Fixed] =
                asked: u64 = (Early if habits.early else 0) + (AskFloor if habits.floor else 0) + (AskStop if habits.stop else 0)
                [heights.len.u64(), costs.len.u64(), habits.order.u64(), asked, Beginning, 0, heights.len.u64()]
            for index in 0..<Fixed:
                climb.places[index] <- leading[index]
            for index, price in costs.enumerate():
                climb.numbers[Leading + heights.len + index] <- price
            for item, height in heights.enumerate() |climb, first: usize = 0|:
                climb.places[Fixed + item] <- (start if start < height.usize() else height.usize() - 1).u64()
                climb.places[Fixed + heights.len + item] <- height.u64()
                climb.places[Fixed + 2 * heights.len + item] <- first.u64()
                climb.places[Fixed + 3 * heights.len + item] <- item.u64()
                climb.numbers[Leading + item] <- Unknown
                first <- first + height.usize()
            climb.numbers[0] <- target
            climb.numbers[1] <- for item in 0..<heights.len |spent: f64 = 0.0| -> spent:
                spent <- (total + cost(climb, item, level) for level in 0..<rung(climb, item) + 1 with total: f64 = spent)

        # Give the charges of the readings asked for, one an item at first and one after each climb, and learn what
        # to read next. A charge of -1 is unknown: the climb goes on, but gives no answer while one is. After another
        # question, give its answer.
        def advance(climb: Climb, answer: view[f64]) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            try checked(climb)
            awaited: u64 = climb.places[4]
            raise ClimbError.Order if awaited == Ended
            raise ClimbError.Shape if answer.len != (items(climb) if awaited == Beginning else open_items(climb).count if awaited == Scoring else 1)
            if awaited == Beginning or awaited == Climbing:
                raise ClimbError.Charge if any charge in answer where not acceptable(charge)
                if awaited == Climbing:
                    climbed(climb)
                    climb.numbers[Leading + climb.places[5].usize()] <- answer[0]
                else:
                    for item, charge in answer.enumerate() |climb|:
                        climb.numbers[Leading + item] <- charge
                return try decided(climb)
            sum: f64 = try bound(climb)
            return try scored(climb, answer, sum) if awaited == Scoring
            return ended(climb, ClimbState.Abstained, sum) if (answer[0] > climb.numbers[0] if awaited == Flooring else answer[0] != 0.0)
            try floored(climb, sum) if awaited == Flooring else (try continued(climb, sum))

        # Give a whole account in place of the charges that a reading asks for. Items that it does not charge do not climb.
        def account(climb: Climb, account: ClimbAccount) -> ClimbStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            try checked(climb)
            raise ClimbError.Order if climb.places[4] != Beginning and climb.places[4] != Climbing
            raise ClimbError.Shape if not is_account(climb, account)
            raise ClimbError.Charge if any charge in account.charges where not acceptable(charge)
            if climb.places[4] == Climbing:
                climbed(climb)
            recorded(climb, account)
            try decided(climb)

        # The rung that each item was read at last, or at first is to be read up to.
        def rungs(climb: Climb) -> darray[i64] error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            try checked(climb)
            [rung(climb, item).i64() for item in 0..<items(climb)]

        # The items at the last rung of their ladder.
        def settled(climb: Climb) -> darray[i64] error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            try checked(climb)
            [item.i64() for item in 0..<items(climb) if topped(climb, item)]

        # The charged items that can climb, in the order of the account, with their charges and the costs of their next
        # readings.
        def candidates(climb: Climb) -> darray[ClimbCandidate] error[ClimbError] can[Abort.Panic, Memory.Allocate]:
            try checked(climb)
            open_items(climb)
