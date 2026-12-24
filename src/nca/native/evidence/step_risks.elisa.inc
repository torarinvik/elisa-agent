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
    width: i64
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

effect StepDemands:
    # What matters of a step's input where this much of what the step gives does.
    def of_input(step: i64, input: i64, wanted: AnswerDemand) -> AnswerDemand
    # What matters of the element at a place where this part of a map's sequence of `length` elements does.
    def of_element(part: i64, place: i64, length: i64) -> AnswerDemand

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
            charge: mutable f64[1] = [0.0 for _ in 0..<1]
            root: i64[1] = [last(table)]
            lengths: i64[1] = [length]
            catch RouteRisk::evaluate(table.width, table.sources[:], table.splits[:], table.ends[:], table.inputs[:], table.fixed[:], table.per_element[:], root[:], lengths[:], rates, charge[:]):
                _: known(charge[0])
                error _: raise EvidenceError.Setting

        # How often each column is asked.
        def times(table: ChargeTable&, length: i64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            times: mutable darray[f64] = [0.0 for _ in 0..<table.width]
            root: i64[1] = [last(table)]
            catch RouteRisk::counts(table.width, table.sources[:], table.splits[:], table.ends[:], table.inputs[:], table.fixed[:], table.per_element[:], root[:], length, times[:]):
                _: times
                error _: raise EvidenceError.Setting

        # Shares of a level by how often each column is asked, as least numbers. An exact one needs none.
        def shares(times: view[f64], exact: view[bool], level: f64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            weights: mutable darray[f64] = [(0.0 if exact[column] else count) for column, count in times.enumerate()]
            catch RouteRisk::allocate(level, weights[:]):
                _: weights
                error _: raise EvidenceError.Setting

        # What the last step is charged for what its answer depends on. A step whose answer does not matter costs nothing.
        def depended(table: ChargeTable&, rates: view[f64], length: i64) -> f64? error[EvidenceError] can[StepDemands, Memory.Allocate, Abort.Panic]:
            charge: f64 =
                whole: darray[f64] = try whole_charges(table, rates, length)
                wanted: mutable darray[f64] = [Unasked for _ in table.sources]
                charge_of(table, rates, whole[:], wanted[:], length, last(table), AnswerDemand.Everything)
            raise EvidenceError.Setting if charge - charge != 0.0
            known(charge)

    private:
        # A step that was not charged for everything that it gives yet.
        const Unasked: f64 = -2.0

        def last(table: ChargeTable&) -> i64:
            table.sources.count.i64() - 1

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

        # A step is asked again for each step that takes from it. `wanted` keeps what it is charged where all of it matters.
        def charge_of(table: ChargeTable&, rates: view[f64], whole: view[f64], wanted: mutable view[f64], length: i64, step: i64, demand: AnswerDemand) -> f64 can[StepDemands, Memory.Allocate, Abort.Panic]:
            match demand:
                AnswerDemand.Nothing: return 0.0
                AnswerDemand.Everything: return wanted[step] if wanted[step] != Unasked
                AnswerDemand.Part(_): pass
            charge: f64 =
                if table.maps[step]:
                    joined(body_charge(table, rates, whole, wanted, length, step, demand), charge_of(table, rates, whole, wanted, length, table.inputs[table.splits[step]], AnswerDemand.Everything))
                else:
                    expert_charge(table, rates, whole, wanted, length, step, demand)
            if demand is AnswerDemand.Everything:
                wanted[step] <- charge
            charge

        # A sum in which one unknown part leaves all unknown.
        def joined(left: f64, right: f64) -> f64:
            Unknown if left < 0.0 or right < 0.0 else left + right

        def body_charge(table: ChargeTable&, rates: view[f64], whole: view[f64], wanted: mutable view[f64], length: i64, step: i64, demand: AnswerDemand) -> f64 can[StepDemands, Memory.Allocate, Abort.Panic]:
            return 0.0 if length == 0
            body: i64 = table.inputs[slots_from(table, step)]
            match demand:
                AnswerDemand.Part(part):
                    for place in 0..<length |wanted, sum: f64 = 0.0| -> sum:
                        sum <- joined(sum, charge_of(table, rates, whole, wanted, length, body, StepDemands.of_element(part, place, length)))
                _: joined(length.f64() * charge_of(table, rates, whole, wanted, length, body, demand), 0.0)

        def expert_charge(table: ChargeTable&, rates: view[f64], whole: view[f64], wanted: mutable view[f64], length: i64, step: i64, demand: AnswerDemand) -> f64 can[StepDemands, Memory.Allocate, Abort.Panic]:
            own: f64 = joined(own_charge(table, rates, whole, wanted, length, step), slot_charge(table, whole, length, step))
            for place in table.splits[step]..<table.ends[step] |wanted, sum: f64 = own| -> sum:
                matters: AnswerDemand = StepDemands.of_input(step, place - table.splits[step], demand)
                sum <- joined(sum, charge_of(table, rates, whole, wanted, length, table.inputs[place], matters))

        def own_charge(table: ChargeTable&, rates: view[f64], whole: view[f64], wanted: mutable view[f64], length: i64, step: i64) -> f64 can[StepDemands, Memory.Allocate, Abort.Panic]:
            source: i64 = table.sources[step]
            if source >= 0:
                charge_of(table, rates, whole, wanted, length, source, AnswerDemand.Everything)
            elif source <= -3:
                rates[-3 - source]
            else:
                0.0 if source == -1 else Unknown

        # What fills a slot is charged for all that it gives, as often as it may be asked.
        def slot_charge(table: ChargeTable&, whole: view[f64], length: i64, step: i64) -> f64 can[Abort.Panic]:
            for place in slots_from(table, step)..<table.splits[step] |sum: f64 = 0.0| -> sum:
                charge: f64 = whole[table.inputs[place]]
                sum <- joined(sum, Unknown if charge < 0.0 else (table.fixed[place] + table.per_element[place] * length.f64()) * charge)

        def slots_from(table: ChargeTable&, step: i64) -> i64 can[Abort.Panic]:
            table.ends[step - 1] if step > 0 else 0
