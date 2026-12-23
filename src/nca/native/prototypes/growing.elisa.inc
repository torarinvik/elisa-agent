"""
Growing a set of prototypes until few cases lie nearest to one that mostly stands for another category (THEORY §36.52 to §36.54).

Each category has an allowance of prototypes. A candidate fits these for every category by itself, and says of each case the
category that most cases of its nearest prototype have. Then allowances grow: all of them, or that of the category with the
most cases said wrongly, or the best of those not tried in a search over allowances.
"""
include "estimation/prototypes.elisa"
include "../planner/rows.elisa.inc"

error GrowthError:
    # Numbers do not fit together or are outside what they may be.
    Malformed
    # A mean or a distance is no finite number.
    Numeric

struct GrowthLimits:
    # The prototypes that one category and all of them may have, and the cases that may be said wrongly.
    of_category: i64
    of_all: i64
    wrong: i64
    steps: i64
    # Whether only the category with the most wrong cases grows, and the most candidates of a search, or 0 for none.
    by_wrong: bool
    trials: i64

# The candidates: the allowances of each, and where its prototypes end among all of them.
struct PrototypeGrowth:
    memory: owned region
    allowances: mutable NumberRows @memory
    prototypes: mutable darray[f64] @memory
    ends: mutable darray[i64] @memory

# The cases with those of a category together, and the place of each category's first among them.
struct GroupedCases:
    values: darray[f64]
    starts: darray[i64]
    width: usize

# Allowances not tried yet.
struct WaitingAllowances:
    wrong: i64
    own: i64
    state: i64

struct AllowanceSearch:
    # Every set of allowances met, also by a number made from it.
    states: mutable NumberRows
    found: mutable ChainTable
    waiting: mutable darray[WaitingAllowances]

module PrototypeGrowing:
    private:
        def counted(labels: view[i64], categories: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for label in labels |counts: darray[i64] = [0 for _ in 0..<categories]| -> counts:
                counts[label] <- counts[label] + 1

        # Where each category begins, and at the end how many cases there are.
        def started(counts: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for count in counts |starts: darray[i64] = [0]| -> starts:
                starts.push(starts[starts.count - 1] + count)

        def together(values: view[f64], width: usize, labels: view[i64], starts: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            free: mutable darray[i64] = starts.clone()
            for case, label in labels.enumerate() |grouped: darray[f64] = [0.0 for _ in values], free| -> grouped:
                for column in 0..<width |grouped|:
                    grouped[free[label].usize() * width + column] <- values[case * width + column]
                free[label] <- free[label] + 1

        def grouped(values: view[f64], width: usize, labels: view[i64], categories: i64) -> GroupedCases can[Memory.Allocate, Abort.Panic]:
            starts: darray[i64] =
                counts: darray[i64] = counted(labels, categories)
                started(counts[:])
            GroupedCases{values: together(values, width, labels, starts[:]), starts: starts, width: width}

        def alike(left: view[f64], right: view[f64]) -> bool can[Abort.Panic]:
            not (any column in 0..<left.len where left[column] != right[column])

        # Adds the prototypes from `first` on that are not among those before them.
        def add_new(prototypes: mutable darray[f64]&, first: usize, fitted: view[f64], width: usize) -> void can[Memory.Allocate, Abort.Panic]:
            for one in 0..<fitted.len / width |prototypes|:
                wanted: view[f64] = fitted[one * width:(one + 1) * width]
                continue if any at in 0..<(prototypes.count - first) / width where alike(prototypes[first + at * width:first + (at + 1) * width], wanted)
                prototypes.extend(wanted)

        # The prototypes of one category.
        def fitted(values: view[f64], width: usize, allowance: i64, steps: i64) -> darray[f64] error[GrowthError] can[Memory.Allocate, Abort.Panic]:
            centers: mutable darray[f64] =
                cases: i64 = (values.len / width).i64()
                [0.0 for _ in 0..<(allowance if allowance < cases else cases).usize() * width]
            count: usize =
                catch Prototypes::fit(values, width, allowance.usize(), steps.usize(), centers[:]):
                    count: count
                    error _: raise GrowthError.Numeric
            centers[:count * width].clone()

        # Fits a candidate and adds its prototypes.
        def add_candidate(growth: mutable PrototypeGrowth&, cases: GroupedCases&, allowances: view[i64], steps: i64) -> void error[GrowthError] can[Memory.Allocate, Abort.Panic]:
            _ = |growth|
                first: usize = growth.prototypes.count
                for category, allowance in allowances.enumerate() |growth|:
                    break if cases.width == 0
                    centers: darray[f64] = try fitted(cases.values[cases.starts[category].usize() * cases.width:cases.starts[category + 1].usize() * cases.width], cases.width, allowance, steps)
                    add_new(&growth.prototypes, first, centers[:], cases.width)
            Rows::add(&growth.allowances, allowances)
            growth.ends.push(growth.prototypes.count.i64())

        def nearest(value: view[f64], prototypes: view[f64]) -> i64 error[GrowthError] can[Abort.Panic]:
            return 0 if value.len == 0
            catch Prototypes::closest(value, prototypes):
                place: place.i64()
                error _: raise GrowthError.Numeric

        # How many cases come to each prototype from each category, in the order in which they first do: a number for the
        # two together, and the count.
        def tallied(values: view[f64], width: usize, labels: view[i64], categories: i64, prototypes: view[f64]) -> darray[i64] error[GrowthError] can[Memory.Allocate, Abort.Panic]:
            for case, label in labels.enumerate() |tally: darray[i64] = [], places: NumberMap = NumberMaps::empty()| -> tally:
                key: i64 = (try nearest(values[case * width:(case + 1) * width], prototypes)) * categories + label
                place: i64 = NumberMaps::found(&places, key, -1)
                if place >= 0:
                    tally[place] <- tally[place] + 1
                else:
                    NumberMaps::put(&places, key, tally.count.i64() + 1)
                    tally.push(key)
                    tally.push(1)

        # Where in a tally the category with the most cases of each prototype stands, the first of those that tie.
        def commonest(tally: view[i64], categories: i64) -> NumberMap can[Memory.Allocate, Abort.Panic]:
            for entry in 0..<tally.len / 2 |best: NumberMap = NumberMaps::empty()| -> best:
                prototype: i64 = tally[2 * entry] / categories
                before: i64 = NumberMaps::found(&best, prototype, -1)
                NumberMaps::put(&best, prototype, entry.i64()) if before < 0 or tally[2 * entry + 1] > tally[2 * before + 1]

        # How many cases of each category come to a prototype that mostly has another.
        def wrong_of(tally: view[i64], categories: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            best: NumberMap = commonest(tally, categories)
            for entry in 0..<tally.len / 2 |wrong: darray[i64] = [0 for _ in 0..<categories]| -> wrong:
                continue if NumberMaps::found(&best, tally[2 * entry] / categories, -1) == entry.i64()
                wrong[tally[2 * entry] % categories] <- wrong[tally[2 * entry] % categories] + tally[2 * entry + 1]

        def summed(numbers: view[i64]) -> i64 can[Abort.Panic]:
            for number in numbers |sum: i64 = 0| -> sum:
                sum <- sum + number

        # Allowances with that of one category raised.
        def raised(allowances: view[i64], category: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            grown: mutable darray[i64] = allowances.clone()
            grown[category] <- grown[category] + 1
            grown

        # A number below 2^62 made from allowances, by which equal ones are found again.
        def mixed(allowances: view[i64]) -> i64 can[Abort.Panic]:
            for allowance in allowances |state: u64 = 14695981039346656037| -> (state >> 2).i64():
                state <- (state ^ allowance.u64()) * 1099511628211

        def met(search: AllowanceSearch&, allowances: view[i64]) -> bool can[Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(&search.found, mixed(allowances)), same: bool = false| -> same:
                same <- same or not (any place in 0..<allowances.len where Rows::at(&search.states, search.found.items[cell], place.i64()) != allowances[place])
                cell <- search.found.next[cell]

        def add_state(search: mutable AllowanceSearch&, allowances: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            Chains::add(&search.found, mixed(allowances), search.states.ends.count.i64())
            Rows::add(&search.states, allowances)

        # Adds the allowances with one more prototype for a category, each once.
        def spread(search: mutable AllowanceSearch&, allowances: view[i64], wrong: view[i64], limits: GrowthLimits&) -> void can[Memory.Allocate, Abort.Panic]:
            every: i64 = summed(wrong)
            for category, allowance in allowances.enumerate() |search|:
                continue if allowance >= limits.of_category
                grown: darray[i64] = raised(allowances, category)
                continue if met(search, grown[:])
                search.waiting.push(WaitingAllowances{wrong: every, own: wrong[category], state: search.states.ends.count.i64()})
                add_state(search, grown[:])

        def sooner(left: WaitingAllowances, right: WaitingAllowances) -> bool:
            return left.wrong < right.wrong if left.wrong != right.wrong
            left.own > right.own or (left.own == right.own and left.state < right.state)

        def soonest(waiting: view[WaitingAllowances]) -> usize can[Abort.Panic]:
            for place in 0..<waiting.len |next: usize = 0| -> next:
                next <- place if sooner(waiting[place], waiting[next]) else next

        # Takes away what waits at a place, and gives its state.
        def removed(search: mutable AllowanceSearch&, place: usize) -> i64 can[Memory.Allocate, Abort.Panic]:
            state: i64 = search.waiting[place].state
            search.waiting[place] <- search.waiting[search.waiting.count - 1]
            search.waiting.resize(search.waiting.count - 1)
            state

        # Takes the allowances to try next, or none.
        def taken(search: mutable AllowanceSearch&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if search.waiting.count == 0
            Rows::row(&search.states, removed(search, soonest(search.waiting[:]))).clone()

        # The category with the most wrong cases that can still grow, or -1.
        def worst(allowances: view[i64], wrong: view[i64], limits: GrowthLimits&) -> i64 can[Abort.Panic]:
            for category, count in wrong.enumerate() |worst: i64 = -1| -> worst:
                worst <- category.i64() if count > 0 and allowances[category] < limits.of_category and (worst < 0 or count > wrong[worst]) else worst

        # The allowances of the next candidate, or none where growing ends.
        def following(search: mutable AllowanceSearch&, allowances: view[i64], wrong: view[i64], candidates: i64, limits: GrowthLimits&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if summed(wrong) <= limits.wrong or (limits.trials > 0 and candidates >= limits.trials)
            if limits.trials > 0:
                spread(search, allowances, wrong, limits) if summed(allowances) < limits.of_all
                return taken(search)
            return [allowance + 1 for allowance in allowances] if not limits.by_wrong
            category: i64 = worst(allowances, wrong, limits)
            return [] if category < 0
            raised(allowances, category.usize())

        def allowed(allowances: view[i64], limits: GrowthLimits&) -> bool can[Abort.Panic]:
            allowances.len > 0 and summed(allowances) <= limits.of_all and not (any allowance in allowances where allowance > limits.of_category)

        # Whether every category has a case.
        def every_one(labels: view[i64], categories: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            counts: darray[i64] = counted(labels, categories)
            not (any count in counts where count == 0)

        def opened() -> PrototypeGrowth can[Memory.Allocate]:
            region memory(4096)
            PrototypeGrowth{memory: move memory, allowances: Rows::empty(), prototypes: [], ends: []}

        def sound(values: view[f64], width: usize, labels: view[i64], categories: i64, limits: GrowthLimits&) -> bool can[Abort.Panic]:
            labels.len > 0 and values.len == labels.len * width and categories > 0 and categories <= labels.len.i64() and not (any label in labels where label < 0 or label >= categories) and limits.of_category > 0 and limits.of_all > 0 and limits.wrong >= 0 and limits.steps >= 0 and limits.trials >= 0

    public:
        # The prototypes of each category by itself, at most `allowance` for one, one after another.
        def of_each(values: view[f64], width: usize, labels: view[i64], categories: i64, allowance: i64, steps: i64) -> darray[f64] error[GrowthError] can[Memory.Allocate, Abort.Panic]:
            raise GrowthError.Malformed if width == 0 or values.len != labels.len * width or allowance < 1 or steps < 0
            raise GrowthError.Malformed if (any label in labels where label < 0 or label >= categories) or not every_one(labels, categories)
            cases: GroupedCases = grouped(values, width, labels, categories)
            for category in 0..<categories |prototypes: darray[f64] = []| -> prototypes:
                centers: darray[f64] = try fitted(cases.values[cases.starts[category].usize() * width:cases.starts[category + 1].usize() * width], width, allowance, steps)
                prototypes.extend(centers[:])

        # Prototypes without those that are like an earlier one.
        def distinct(prototypes: view[f64], width: usize) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            requires width > 0
            for one in 0..<prototypes.len / width |kept: darray[f64] = []| -> kept:
                add_new(&kept, 0, prototypes[one * width:(one + 1) * width], width)

        # Grows prototypes of cases, a row of `width` numbers each, whose categories are numbered in the order in which they
        # come.
        def grown(values: view[f64], width: usize, labels: view[i64], categories: i64, limits: GrowthLimits&) -> PrototypeGrowth error[GrowthError] can[Memory.Allocate, Abort.Panic]:
            raise GrowthError.Malformed if not sound(values, width, labels, categories, limits) or not every_one(labels, categories)
            raise GrowthError.Numeric if any value in values where value - value != 0.0
            growth: mutable PrototypeGrowth = opened()
            _ = |growth|
                cases: GroupedCases = grouped(values, width, labels, categories)
                allowances: mutable darray[i64] = [1 for _ in 0..<categories]
                search: mutable AllowanceSearch = AllowanceSearch{states: Rows::empty(), found: Chains::empty(), waiting: []}
                add_state(&search, allowances[:])
                while allowed(allowances[:], limits) |growth, allowances, search|:
                    wrong: darray[i64] = |growth|
                        tally: darray[i64] = |growth|
                            first: usize = growth.prototypes.count
                            try add_candidate(&growth, &cases, allowances[:], limits.steps)
                            try tallied(values, width, labels, categories, growth.prototypes[first:])
                        wrong_of(tally[:], categories)
                    allowances <- following(&search, allowances[:], wrong[:], growth.ends.count.i64(), limits)
            move growth
