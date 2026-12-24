"""
An expert's place on a ladder: its output is read through temperatures, one for all of it and one for each decision it
serves (THEORY §20, §37). A decision's temperature is fitted when it is first needed, to the observations whose class
the decision ranges over and is known.
"""
include "./decisions.elisa.inc"

struct FittedDecision:
    hash: u64
    # Where the decision's sizes and then its classes begin, and how many there are of each.
    first: usize
    sizes: usize
    classes: usize

struct NumberedDecision:
    decision: AskedDecision
    number: usize

struct RungState:
    width: usize
    logs: darray[f64]
    labels: darray[i64]
    # How many observations each class was right for.
    met: darray[i64]
    decisions: mutable darray[FittedDecision]
    numbers: mutable darray[i64]
    temperatures: mutable darray[f64]

# Observations with their right classes: a row of WIDTH log weights each.
struct HeldOut:
    logs: view[f64]
    width: usize
    labels: view[i64]

module Rungs:
    private:
        def hashed(numbers: view[i64], start: u64) -> u64:
            (ctx_hash_u64(hash ^ number.u64()) for number in numbers with hash: u64 = start)

        def hash_of(decision: AskedDecision) -> u64:
            hashed(decision.classes, hashed(decision.sizes, decision.sizes.len.u64()))

        def same(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and all place in 0..<left.len where left[place] == right[place]

        # What a class counts for among the observations.
        def met(rung: RungState&, class: i64) -> i64 can[Abort.Panic]:
            rung.met[class] if class >= 0 and class < rung.met.count.i64() else 0

        # Which of two rows of numbers comes first: below nought for LEFT, and nought where they are the same.
        def compared(left: view[i64], right: view[i64]) -> i64 can[Abort.Panic]:
            for place in 0..<(left.len if left.len < right.len else right.len):
                return -1 if left[place] < right[place]
                return 1 if left[place] > right[place]
            left.len.i64() - right.len.i64()

        def before(left: NumberedDecision, right: NumberedDecision) -> bool can[Abort.Panic]:
            classes: i64 = compared(left.decision.classes, right.decision.classes)
            classes < 0 or classes == 0 and compared(left.decision.sizes, right.decision.sizes) < 0

        # Whether an observation is known whose class DECISION ranges over.
        def matched(rung: RungState&, decision: AskedDecision) -> bool can[Abort.Panic]:
            any class in decision.classes where met(rung, class) != 0

        # Fit a temperature to the observations whose class DECISION ranges over.
        def fitted(rung: RungState&, decision: AskedDecision) -> f64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            served: ResolvedDecision = try AskedDecisions::resolved(decision, rung.width)
            catch Calibration::temperature(rung.logs[:], rung.width, rung.labels[:], ServedDecision{columns: served.columns[:], groups: served.groups[:], entries: served.entries}):
                fit: fit.temperature
                error _: raise RungError.Mass

    public:
        def empty() -> RungState can[Memory.Allocate]:
            RungState{width: 0, logs: [], labels: [], met: [], decisions: [], numbers: [], temperatures: []}

        def is_held_out(observed: HeldOut) -> bool can[Abort.Panic]:
            return observed.logs.len == 0 if observed.labels.len == 0
            observed.width != 0 and observed.logs.len % observed.width == 0 and observed.logs.len / observed.width == observed.labels.len

        # A rung that knows these observations and no temperature. Log weights are finite, as `DecidedRows::observed`
        # gives them.
        def observing(observed: HeldOut) -> RungState error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if not is_held_out(observed)
            raise RungError.Mass if any weight in observed.logs where not (weight - weight == 0.0)
            raise RungError.Label if any label in observed.labels where label < 0 or label >= observed.width.i64()
            met: darray[i64] =
                for label in observed.labels |met: darray[i64] = [0 for _ in 0..<observed.width]| -> met:
                    met[label] <- met[label] + 1
            RungState{width: observed.width, logs: observed.logs.clone(), labels: observed.labels.clone(), met: met, decisions: [], numbers: [], temperatures: []}

        def asked(rung: RungState&, number: usize) -> AskedDecision can[Abort.Panic]:
            requires number < rung.decisions.count
            at: FittedDecision = rung.decisions[number]
            AskedDecision{sizes: rung.numbers[at.first:at.first + at.sizes], classes: rung.numbers[at.first + at.sizes:at.first + at.sizes + at.classes]}

        # The number of a decision whose temperature is known, or -1.
        def number(rung: RungState&, decision: AskedDecision) -> i64 can[Abort.Panic]:
            for place in 0..<rung.decisions.count |hash: u64 = hash_of(decision)|:
                if rung.decisions[place].hash == hash:
                    known: AskedDecision = asked(rung, place)
                    return place.i64() if same(known.sizes, decision.sizes) and same(known.classes, decision.classes)
            -1

        # State a decision's temperature.
        def stated(rung: mutable RungState&, decision: AskedDecision, temperature: f64) -> void can[Memory.Allocate, Abort.Panic]:
            if number(rung, decision) >= 0:
                rung.temperatures[number(rung, decision)] <- temperature
                return
            rung.decisions.push(FittedDecision{hash: hash_of(decision), first: rung.numbers.count, sizes: decision.sizes.len, classes: decision.classes.len})
            rung.numbers.extend(decision.sizes)
            rung.numbers.extend(decision.classes)
            rung.temperatures.push(temperature)

        # The temperature a decision is read with, fitted now if need be. Without observations it is one.
        def temperature(rung: mutable RungState&, decision: AskedDecision) -> f64 error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            _ =
                known: i64 = number(rung, decision)
                return rung.temperatures[known] if known >= 0
            return 1.0 if rung.labels.count == 0 or AskedDecisions::whole(decision)
            if not matched(rung, decision):
                # A single entry leaves nothing to decide.
                return 1.0 if decision.sizes.len == 1 and AskedDecisions::is_partition(decision)
                raise (RungError.Unmatched if AskedDecisions::is_partition(decision) else RungError.Partition)
            found: f64 = try fitted(rung, decision)
            stated(rung, decision, found)
            found

        # Read what an expert gave as weights: their logarithms, the chances of all classes and the risk of a decision, or
        # null where no observation tells how to calibrate that. RANKED decides by the weights themselves, and otherwise
        # the chances decide.
        def read(rung: mutable RungState&, weights: view[f64], decision: AskedDecision, ranked: bool, logs: mutable view[f64], chances: mutable view[f64]) -> f64? error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            whole: AskedDecision = AskedDecision{classes: decision.classes[0:0], sizes: decision.sizes[0:0]}
            try DecidedRows::observed(weights, logs)
            try DecidedRows::shares[f64](LogRows[f64]{values: logs, width: weights.len}, whole, try temperature(rung, whole), false, chances)
            found: f64 = |rung|
                catch temperature(rung, decision):
                    found: found
                    error reason:
                        return null if reason == RungError.Unmatched
                        raise reason
            try DecidedRows::row_risk(logs, weights if ranked else chances, decision, found)

        # Fit the temperature of the whole output.
        def fit_whole(rung: mutable RungState&) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Label if rung.labels.count == 0
            found: f64 =
                catch Calibration::temperature(rung.logs[:], rung.width, rung.labels[:], ServedDecision{columns: rung.labels[0:0], groups: rung.labels[0:0], entries: 0}):
                    fit: fit.temperature
                    error _: raise RungError.Mass
            stated(rung, AskedDecision{classes: rung.labels[0:0], sizes: rung.labels[0:0]}, found)

        # The numbers of the decisions whose temperatures are known, in the order of their classes, the whole output first.
        def in_order(rung: RungState&) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            known: mutable darray[NumberedDecision] = [NumberedDecision{decision: asked(rung, number), number: number} for number in 0..<rung.decisions.count]
            sort[NumberedDecision](known, before)
            [decision.number for decision in known]
