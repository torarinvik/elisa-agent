"""
What a route is charged for the experts in it (THEORY §31), whatever keeps the route: a table of its steps, each after those
that it takes from.

A step is charged what it costs itself, what its inputs were charged, and so many times what a filled slot or the body of a map
was charged. With `StepDemands` only what the answer depends on is charged (§31.6).
"""
include "../planning.elisa.inc"
include "../route_risk.elisa.inc"
include "./decisions.elisa.inc"

struct ChargeTable:
    # How many columns of rates there are.
    width: mutable i64
    # What a step is charged itself: -1 for nothing, -2 for something unknown, -3 less the column of a rate, or the
    # number of an earlier step for what that was charged.
    sources: mutable darray[i64]
    # Whether the step runs the body among its slots on every element of its input.
    maps: mutable darray[bool]
    # For each step first its slots, up to its split, and then its inputs, up to its end.
    splits: mutable darray[i64]
    ends: mutable darray[i64]
    inputs: mutable darray[i64]
    # How often each is asked: so many times, and so many for each element.
    fixed: mutable darray[f64]
    per_element: mutable darray[f64]

# How often something is asked: so many times, and so many for each element of a sequence.
struct AskedTimes:
    fixed: f64
    per_element: f64

# Two numbers that something is known by.
struct NumberPair:
    first: i64
    second: i64

impl Eq for NumberPair:
    def __eq__(self: NumberPair, other: NumberPair) -> bool:
        self.first == other.first and self.second == other.second

impl Hash for NumberPair:
    def __hash__(self: NumberPair) -> u64:
        mixed: u64 = (self.first.u64() * 0x9E3779B97F4A7C15 ^ self.second.u64()) * 0xBF58476D1CE4E5B9
        mixed ^ (mixed >> 32)

effect StepDemands:
    # What matters of a step's input where this much of what the step gives does.
    def of_input(step: i64, input: i64, wanted: AnswerDemand) -> AnswerDemand
    # What matters of the element at a place where this part of a map's sequence of `length` elements does.
    def of_element(part: i64, place: i64, length: i64) -> AnswerDemand

# What is known of the columns of a table whose rates are bounded from outcomes.
effect ColumnProofs:
    # Whether what the column stands for never fails, by its construction.
    def exact(column: i64) -> bool
    # A bound on its rate that is wrong with at most this chance, or null where nothing is known.
    def bound(column: i64, chance: f64) -> f64?

# How often a part of what a step gives is asked for, and the place of the one before it for the same step, or -1.
struct PartAsked:
    part: i64
    times: mutable f64
    before: i64

# What is wanted of each step: how often all of it, and the newest of the parts, or -1.
struct StepsAsked:
    whole: mutable darray[f64]
    newest: mutable darray[i64]
    parts: mutable darray[PartAsked]
    # Where each part of each step stands. One that is asked again stands there once, with all its times, so that steps which many others
    # share are followed once for each part and not once for each way to them.
    places: mutable dict[NumberPair, i64]

module StepRisks:
    public:
        const Unknown: f64 = -1.0

        def nothing_charged(width: i64) -> ChargeTable can[Memory.Allocate]:
            ChargeTable{width: width, sources: [], maps: [], splits: [], ends: [], inputs: [], fixed: [], per_element: []}

        # Gives the step to come something that it takes from `step`.
        def with_input(table: mutable ChargeTable, step: i64, fixed: f64, per_element: f64) -> ChargeTable can[Memory.Allocate, Abort.Panic]:
            table.inputs.push(step)
            table.fixed.push(fixed)
            table.per_element.push(per_element)
            table

        # Ends a step, whose slots are in the table already.
        def ended(table: mutable ChargeTable, inputs: view[i64], source: i64, is_map: bool = false) -> ChargeTable can[Memory.Allocate, Abort.Panic]:
            table.splits.push(table.inputs.count.i64())
            for input in inputs |table|:
                table <- with_input(table, input, 1.0, 0.0)
            table.ends.push(table.inputs.count.i64())
            table.sources.push(source)
            table.maps.push(is_map)
            table

        # What the last step is charged at these rates, one for each column and `Unknown` where none is known, or null where
        # that is asked.
        def total(table: ChargeTable&, rates: view[f64], length: i64) -> f64? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            try charged_at(table, last(table), rates, length)

        # The same for any step.
        def charged_at(table: ChargeTable&, step: i64, rates: view[f64], length: i64) -> f64? error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            charge: mutable f64[1] = [0.0 for _ in 0..<1]
            root: i64[1] = [step]
            lengths: i64[1] = [length]
            catch RouteRisk::evaluate(rates.len.i64(), table.sources[:], table.splits[:], table.ends[:], table.inputs[:], table.fixed[:], table.per_element[:], root[:], lengths[:], rates, charge[:]):
                _: known(charge[0])
                error _: raise EvidenceError.Setting

        # How often each column is asked.
        def times(table: ChargeTable&, length: i64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            times: mutable darray[f64] = [0.0 for _ in 0..<table.width]
            root: i64[1] = [last(table)]
            catch RouteRisk::counts(table.width, table.sources[:], table.splits[:], table.ends[:], table.inputs[:], table.fixed[:], table.per_element[:], root[:], length, times[:]):
                _: times
                error _: raise EvidenceError.Setting

        # The same for every length, or null for a column whose times do not grow evenly with it, as in a map within a map.
        def times_by_length(table: ChargeTable&) -> darray[AskedTimes?] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            none, one, two = (try times(table, 0), try times(table, 1), try times(table, 2))
            [grown_evenly(fixed, one[column], two[column]) for column, fixed in none.enumerate()]

        # A bound on what the last step is charged that is wrong with a chance of `level` at most, or null where nothing is known
        # of a column that is asked. The columns share the level by how often they are asked, before any outcome is looked at. One
        # that is exact or never asked needs none of it.
        def bounded(table: ChargeTable&, level: f64, length: i64) -> f64? error[EvidenceError] can[ColumnProofs, Memory.Allocate, Abort.Panic]:
            rates: darray[f64] =
                chances: darray[f64] =
                    weights: mutable darray[f64] = [(0.0 if ColumnProofs.exact(column.i64()) else count) for column, count in (try times(table, length)).enumerate()]
                    return null if any weight in weights where weight < 0.0
                    try shares(weights, level)
                for chance in chances |rates: mutable darray[f64] = []| -> rates:
                    rates.push(0.0 if chance == 0.0 else (get ColumnProofs.bound(rates.count.i64(), chance) else return null))
            try total(table, rates[:], length)

        # What the last step is charged for what its answer depends on. A step whose answer does not matter costs nothing. What
        # matters flows from the last step back to the first, since each lies after all that it takes from.
        def depended(table: ChargeTable&, rates: view[f64], length: i64) -> f64? error[EvidenceError] can[StepDemands, Memory.Allocate, Abort.Panic]:
            charge: f64 =
                whole: darray[f64] = try whole_charges(table, rates, length)
                demands: mutable StepsAsked = StepsAsked{whole: [0.0 for _ in table.sources], newest: [-1 for _ in table.sources], parts: [], places: {}}
                demands.whole[last(table)] <- 1.0
                for back in 0..<table.sources.count.i64() |demands, sum: f64 = 0.0| -> sum:
                    sum <- joined(sum, own_charges(table, rates, whole[:], &demands, length, last(table) - back))
                    return null if sum < 0.0
            raise EvidenceError.Setting if charge - charge != 0.0
            charge

    private:
        # Shares of a level in proportion to these weights, as least numbers.
        def shares(weights: mutable darray[f64], level: f64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            catch RouteRisk::allocate(level, weights[:]):
                _: weights
                error _: raise EvidenceError.Setting

        def last(table: ChargeTable&) -> i64:
            table.sources.count.i64() - 1

        # What is asked so many times for sequences of no element, of one and of two.
        def grown_evenly(none: f64, one: f64, two: f64) -> AskedTimes?:
            return null if two - one != one - none
            AskedTimes{fixed: none, per_element: one - none}

        def known(charge: f64) -> f64?:
            null if charge < 0.0 else charge

        # What every step is charged where all of each answer matters.
        def whole_charges(table: ChargeTable&, rates: view[f64], length: i64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            charges: mutable darray[f64] = [0.0 for _ in table.sources]
            roots: darray[i64] = [step.i64() for step in 0..<table.sources.count]
            lengths: i64[1] = [length]
            catch RouteRisk::evaluate(table.width, table.sources[:], table.splits[:], table.ends[:], table.inputs[:], table.fixed[:], table.per_element[:], roots[:], lengths[:], rates, charges[:]):
                _: charges
                error _: raise EvidenceError.Setting

        # What a step is charged itself and for its slots, for all that is wanted of it, after it has asked what it takes from.
        def own_charges(table: ChargeTable&, rates: view[f64], whole: view[f64], demands: mutable StepsAsked&, length: i64, step: i64) -> f64 can[StepDemands, Memory.Allocate, Abort.Panic]:
            times: f64 = times_asked(table, demands, length, step)
            return 0.0 if times == 0.0
            unit: f64 = joined(own_rate(table, demands, step, times, rates), 0.0 if table.maps[step] else slot_charge(table, whole, length, step))
            Unknown if unit < 0.0 else times * unit

        # How often a step is asked for anything, after it has asked its inputs for what that depends on.
        def times_asked(table: ChargeTable&, demands: mutable StepsAsked&, length: i64, step: i64) -> f64 can[StepDemands, Memory.Allocate, Abort.Panic]:
            ask_inputs(table, demands, length, step, AnswerDemand.Everything, demands.whole[step]) if demands.whole[step] > 0.0
            while place >= 0 |demands, place: i64 = demands.newest[step], times: f64 = demands.whole[step]| -> times:
                part: PartAsked = demands.parts[place]
                ask_inputs(table, demands, length, step, AnswerDemand.Part(part.part), part.times)
                times <- times + part.times
                place <- part.before

        def ask_inputs(table: ChargeTable&, demands: mutable StepsAsked&, length: i64, step: i64, wanted: AnswerDemand, times: f64) -> void can[StepDemands, Memory.Allocate, Abort.Panic]:
            if table.maps[step]:
                ask(demands, table.inputs[table.splits[step]], AnswerDemand.Everything, times)
                ask_elements(demands, table.inputs[slots_from(table, step)], length, wanted, times)
            else:
                for place in table.splits[step]..<table.ends[step] |demands|:
                    ask(demands, table.inputs[place], StepDemands.of_input(step, place - table.splits[step], wanted), times)

        # Asks the body of a map for each element that matters.
        def ask_elements(demands: mutable StepsAsked&, body: i64, length: i64, wanted: AnswerDemand, times: f64) -> void can[StepDemands, Memory.Allocate, Abort.Panic]:
            match wanted:
                AnswerDemand.Part(part):
                    for place in 0..<length |demands|:
                        ask(demands, body, StepDemands.of_element(part, place, length), times)
                _: ask(demands, body, wanted, times * length.f64())

        # Notes that a step is asked for this so many times more.
        def ask(demands: mutable StepsAsked&, step: i64, wanted: AnswerDemand, times: f64) -> void can[Memory.Allocate, Abort.Panic]:
            match wanted:
                AnswerDemand.Everything: demands.whole[step] <- demands.whole[step] + times
                AnswerDemand.Nothing: pass
                AnswerDemand.Part(part): ask_part(demands, step, part, times)

        def ask_part(demands: mutable StepsAsked&, step: i64, part: i64, times: f64) -> void can[Memory.Allocate, Abort.Panic]:
            wanted: NumberPair = NumberPair{first: step, second: part}
            place: i64 = get demands.places[wanted] else demands.parts.count.i64()
            if place < demands.parts.count.i64():
                demands.parts[place].times <- demands.parts[place].times + times
            else:
                demands.places.put(wanted, place)
                demands.parts.push(PartAsked{part: part, times: times, before: demands.newest[step]})
                demands.newest[step] <- place

        # What a step is charged itself each time. One that has the charge of an earlier step asks that one instead.
        def own_rate(table: ChargeTable&, demands: mutable StepsAsked&, step: i64, times: f64, rates: view[f64]) -> f64 can[Abort.Panic]:
            source: i64 = table.sources[step]
            if source >= 0:
                demands.whole[source] <- demands.whole[source] + times
                0.0
            elif source <= -3:
                rates[-3 - source]
            else:
                Unknown if source == -2 else 0.0

        # A sum in which one unknown part leaves all unknown.
        def joined(left: f64, right: f64) -> f64:
            Unknown if left < 0.0 or right < 0.0 else left + right

        # What fills a slot is charged for all that it gives, as often as it may be asked.
        def slot_charge(table: ChargeTable&, whole: view[f64], length: i64, step: i64) -> f64 can[Abort.Panic]:
            for place in slots_from(table, step)..<table.splits[step] |sum: f64 = 0.0| -> sum:
                charge: f64 = whole[table.inputs[place]]
                sum <- joined(sum, Unknown if charge < 0.0 else (table.fixed[place] + table.per_element[place] * length.f64()) * charge)

        def slots_from(table: ChargeTable&, step: i64) -> i64 can[Abort.Panic]:
            table.ends[step - 1] if step > 0 else 0
