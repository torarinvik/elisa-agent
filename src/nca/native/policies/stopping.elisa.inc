"""
When refining stops paying, learned from runs of it (THEORY §22.4), and which open item is refined next.

States are put into bins by the decimal logarithm of their bound over the target. A rule abstains in a bin where the runs
that came through it and answered are fewer than its weight times what they still spent.
"""
include "../evidence/dyadics.elisa.inc"

extern log10(value: f64) -> f64
extern rint(value: f64) -> f64

error PolicyError:
    # Numbers do not fit together or are outside what they may be.
    Malformed

# After a step of refining: the bound, the charges of the items that can still climb and what was spent.
struct RefiningState layout(c):
    bound: f64
    open_charge: f64
    cost: f64

struct StoppingWay:
    target: f64
    weight: f64
    width: f64
    # Whether bins are split by the share of the bound that open items have.
    by_charge: bool

struct StoppingBin:
    bound: f64
    share: f64
    answered: mutable f64
    remaining: mutable f64

# The bins in ascending order.
struct StoppingRule:
    memory: owned region
    way: StoppingWay
    bins: mutable darray[StoppingBin] @memory

module Stopping:
    private:
        const Infinite: f64 = 1.0e308 * 10.0
        const Smallest: f64 = 2.2250738585072014e-308

        def finite(number: f64) -> bool:
            number - number == 0.0

        def rounded(scaled: f64) -> f64:
            rint(scaled) if finite(scaled) else scaled

        # The bin of a bound or a charge by itself.
        def bin(way: StoppingWay, value: f64) -> f64:
            return Infinite if not finite(value) or way.target == 0.0
            return -Infinite if value <= 0.0
            ratio: f64 = value / way.target
            # The quotient may overflow or lose digits where the logarithms do not.
            rounded((log10(value) - log10(way.target)) / way.width if ratio < Smallest or not finite(ratio) else log10(ratio) / way.width)

        # The bin of the share that open items have in the bound.
        def share_bin(way: StoppingWay, state: RefiningState) -> f64:
            return 0.0 if not way.by_charge
            return bin(way, state.open_charge) if not finite(state.bound)
            return -Infinite if state.bound <= 0.0
            share: f64 = state.open_charge / state.bound
            rounded((share if share > 0.0 and share < 1.0 else 1.0 if share >= 1.0 else 0.0) / way.width)

        def key(way: StoppingWay, state: RefiningState) -> StoppingBin:
            StoppingBin{bound: bin(way, state.bound), share: share_bin(way, state), answered: 0.0, remaining: 0.0}

        def before(left: StoppingBin, right: StoppingBin) -> bool:
            left.bound < right.bound or (left.bound == right.bound and left.share < right.share)

        # Where a bin stands or belongs.
        def place_of(bins: view[StoppingBin], wanted: StoppingBin) -> usize can[Abort.Panic]:
            while low < high |low: usize = 0, high: usize = bins.len| -> low:
                middle: usize = (low + high) / 2
                if before(bins[middle], wanted):
                    low <- middle + 1
                else:
                    high <- middle

        # Adds a state of a run to its bin.
        def add(bins: mutable darray[StoppingBin]&, wanted: StoppingBin, answered: f64, remaining: f64) -> void can[Memory.Allocate, Abort.Panic]:
            place: usize = place_of(bins[:], wanted)
            if place == bins.count or before(wanted, bins[place]):
                bins.push(wanted)
                for back in 0..<bins.count - 1 - place |bins|:
                    bins[bins.count - 1 - back] <- bins[bins.count - 2 - back]
                bins[place] <- wanted
            bins[place].answered <- bins[place].answered + answered
            bins[place].remaining <- bins[place].remaining + remaining

        # Takes in runs one after another.
        def learn_runs(rule: mutable StoppingRule&, states: view[RefiningState], ends: view[i64], answered: view[f64], costs: view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            for run, end in ends.enumerate() |rule|:
                for state in states[(ends[run - 1] if run > 0 else 0):end] |rule|:
                    learn(rule, state, answered[run], costs[run])

        # The place of a bin, or -1 where there is none like it.
        def held_place(rule: StoppingRule&, wanted: StoppingBin) -> i64 can[Abort.Panic]:
            place: usize = place_of(rule.bins[:], wanted)
            -1 if place == rule.bins.count or before(wanted, rule.bins[place]) else place.i64()

        def unlearned(way: StoppingWay) -> StoppingRule can[Memory.Allocate]:
            region memory(1024)
            StoppingRule{memory: move memory, way: way, bins: []}

    public:
        # A rule that no run was learned by, which never abstains.
        def opened(way: StoppingWay) -> StoppingRule error[PolicyError] can[Memory.Allocate]:
            raise PolicyError.Malformed if not (way.target >= 0.0) or not (way.weight >= 0.0 and finite(way.weight)) or not (way.width > 0.0 and finite(way.width))
            unlearned(way)

        # Learns by a state of a run that answered, with 1, or did not, with 0, and what the run cost in all.
        def learn(rule: mutable StoppingRule&, state: RefiningState, answered: f64, cost: f64) -> void can[Memory.Allocate, Abort.Panic]:
            add(&rule.bins, key(rule.way, state), answered, cost - state.cost)

        # A rule from runs: the states of each up to where it ends in `states`, 1 where it answered, and what it cost.
        def fitted(way: StoppingWay, states: view[RefiningState], ends: view[i64], answered: view[f64], costs: view[f64]) -> StoppingRule error[PolicyError] can[Memory.Allocate, Abort.Panic]:
            raise PolicyError.Malformed if answered.len != ends.len or costs.len != ends.len or (states.len > 0 and ends.len == 0)
            raise PolicyError.Malformed if any run in 0..<ends.len where ends[run] < (ends[run - 1] if run > 0 else 0) or ends[run] > states.len.i64()
            rule: mutable StoppingRule = try opened(way)
            _ = |rule|
                learn_runs(&rule, states, ends, answered, costs)
            move rule

        # Whether to abstain now. In a bin that no run came through refining goes on.
        def stops(rule: StoppingRule&, state: RefiningState) -> bool can[Abort.Panic]:
            place: i64 = held_place(rule, key(rule.way, state))
            place >= 0 and rule.bins[place].answered < rule.way.weight * rule.bins[place].remaining

module RefiningOrder:
    private:
        def finite(number: f64) -> bool:
            number - number == 0.0

        # Whether an item has more charge for its cost than another, exactly. What costs nothing comes first.
        def preferred(charge: f64, cost: f64, best_charge: f64, best_cost: f64) -> bool can[Abort.Panic, Memory.Allocate]:
            return best_cost != 0.0 if cost == 0.0
            return false if best_cost == 0.0
            return charge / cost > best_charge / best_cost if charge / cost != best_charge / best_cost
            return finite(best_charge) and not finite(charge) if not finite(charge) or not finite(best_charge)
            Dyadics::ratio_above(charge, cost, best_charge, best_cost)

    public:
        # Whether first/second is above third/fourth, exactly.
        def ratio_above(first: f64, second: f64, third: f64, fourth: f64) -> bool error[PolicyError] can[Abort.Panic, Memory.Allocate]:
            raise PolicyError.Malformed if not (first >= 0.0 and second > 0.0 and third >= 0.0 and fourth > 0.0 and finite(first) and finite(second) and finite(third) and finite(fourth))
            Dyadics::ratio_above(first, second, third, fourth)

        # The first item with the most charge for the cost of its next step.
        def chosen(charges: view[f64], costs: view[f64]) -> i64 error[PolicyError] can[Abort.Panic, Memory.Allocate]:
            raise PolicyError.Malformed if charges.len == 0 or costs.len != charges.len or (any cost in costs where not (cost >= 0.0 and finite(cost))) or (any charge in charges where not (charge >= 0.0))
            for item in 1..<charges.len |best: usize = 0| -> best.i64():
                best <- item if preferred(charges[item], costs[item], charges[best], costs[best]) else best
