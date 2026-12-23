# Rungs and what they read as Python calls them. CLASSES and SIZES are the parts of an `AskedDecision`.
include "./rungs.elisa.inc"
include "./claims.elisa.inc"

struct KeptRung:
    memory: owned region
    state: mutable RungState @memory

struct KnownTemperatures:
    # How many entries each decision has, then the sizes and the classes of all of them.
    entries: darray[i64]
    sizes: darray[i64]
    classes: darray[i64]
    temperatures: darray[f64]

struct KnownObservations:
    logs: darray[f64]
    labels: darray[i64]
    width: i64

def open_rung() -> KeptRung can[Memory.Allocate]:
    region memory(4096)
    KeptRung{memory: move memory, state: Rungs::empty()}

# A rung whose whole output is calibrated to observations.
def fit_rung(logs: view[f64], width: usize, labels: view[i64]) -> KeptRung error[RungError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    state: mutable RungState = try Rungs::observing(HeldOut{logs: logs, width: width, labels: labels})
    try Rungs::fit_whole(&state)
    KeptRung{memory: move memory, state: state}

# A rung with the temperatures of another and other observations.
def observing_rung(kept: KeptRung&, logs: view[f64], width: usize, labels: view[i64]) -> KeptRung error[RungError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    state: mutable RungState = try Rungs::observing(HeldOut{logs: logs, width: width, labels: labels})
    for number in 0..<kept.state.temperatures.count |state|:
        Rungs::stated(&state, Rungs::asked(&kept.state, number), kept.state.temperatures[number])
    KeptRung{memory: move memory, state: state}

# A rung with the observations of another and no temperature.
def forgetting_rung(kept: KeptRung&) -> KeptRung error[RungError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    state: mutable RungState = try Rungs::observing(HeldOut{logs: kept.state.logs[:], width: kept.state.width, labels: kept.state.labels[:]})
    KeptRung{memory: move memory, state: state}

def rung_observations(kept: KeptRung&) -> KnownObservations can[Memory.Allocate]:
    KnownObservations{logs: kept.state.logs.clone(), labels: kept.state.labels.clone(), width: kept.state.width.i64()}

# The temperature that is known for a decision, or nothing.
def known_temperature(kept: KeptRung&, classes: view[i64], sizes: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    number: i64 = Rungs::number(&kept.state, AskedDecision{classes: classes, sizes: sizes})
    return [] if number < 0
    [kept.state.temperatures[number]]

def state_temperature(kept: mutable KeptRung&, classes: view[i64], sizes: view[i64], temperature: f64) -> void can[Memory.Allocate, Abort.Panic]:
    Rungs::stated(&kept.state, AskedDecision{classes: classes, sizes: sizes}, temperature)

def rung_temperature(kept: mutable KeptRung&, classes: view[i64], sizes: view[i64]) -> f64 error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    try Rungs::temperature(&kept.state, AskedDecision{classes: classes, sizes: sizes})

# All that are known, in the order of the classes of their decisions, the whole output first.
def rung_temperatures(kept: KeptRung&) -> KnownTemperatures can[Memory.Allocate, Abort.Panic]:
    for number in Rungs::in_order(&kept.state) |entries: darray[i64] = [], sizes: darray[i64] = [], classes: darray[i64] = [], temperatures: darray[f64] = []| -> KnownTemperatures{entries: entries, sizes: sizes, classes: classes, temperatures: temperatures}:
        entries.push(Rungs::asked(&kept.state, number).sizes.len.i64())
        sizes.extend(Rungs::asked(&kept.state, number).sizes)
        classes.extend(Rungs::asked(&kept.state, number).classes)
        temperatures.push(kept.state.temperatures[number])

# What a calibration claims about these temperatures, as `RungClaims::written` says it.
def rung_claim(kept: KeptRung&) -> darray[u8] error[RungError] can[Memory.Allocate, Abort.Panic]:
    try RungClaims::written(&kept.state)

# A rung with the temperatures that such a claim states.
def claimed_rung(claim: view[u8]) -> KeptRung error[RungError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptRung{memory: move memory, state: try RungClaims::read(claim)}

# Read an expert's weights, as `Rungs::read` does. The risk is -1 where it has none.
def rung_read(kept: mutable KeptRung&, weights: view[f64], classes: view[i64], sizes: view[i64], ranked: bool, logs: mutable view[f64], chances: mutable view[f64]) -> f64 error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    risk: f64? = try Rungs::read(&kept.state, weights, AskedDecision{classes: classes, sizes: sizes}, ranked, logs, chances)
    get risk else -1.0

def observed_logs(weights: view[f64], logs: mutable view[f64]) -> void error[RungError] can[Abort.Panic]:
    try DecidedRows::observed(weights, logs)

def rung_shares(kept: mutable KeptRung&, logs: view[f64], width: usize, classes: view[i64], sizes: view[i64], logarithmic: bool, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    decision: AskedDecision = AskedDecision{classes: classes, sizes: sizes}
    try DecidedRows::shares[f64](LogRows[f64]{values: logs, width: width}, decision, try Rungs::temperature(&kept.state, decision), logarithmic, output)

def rung_log_shares_f32(kept: mutable KeptRung&, logs: view[f32], width: usize, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    decision: AskedDecision = AskedDecision{classes: classes, sizes: sizes}
    try DecidedRows::shares[f32](LogRows[f32]{values: logs, width: width}, decision, try Rungs::temperature(&kept.state, decision), true, output)

def rung_shares_f32(kept: mutable KeptRung&, logs: view[f32], width: usize, classes: view[i64], sizes: view[i64], output: mutable view[f32]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    decision: AskedDecision = AskedDecision{classes: classes, sizes: sizes}
    try DecidedRows::narrow_shares(LogRows[f32]{values: logs, width: width}, decision, try Rungs::temperature(&kept.state, decision), output)

def rung_risks(kept: mutable KeptRung&, logs: view[f64], weights: view[f64], width: usize, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    decision: AskedDecision = AskedDecision{classes: classes, sizes: sizes}
    try DecidedRows::risks[f64](LogRows[f64]{values: logs, width: width}, RowChoice.Weights(weights), decision, try Rungs::temperature(&kept.state, decision), output)

# Each row's risk where the rung's own reading of the row decides, without the reading being written down.
def own_risks[T](kept: mutable KeptRung&, rows: LogRows[T], narrow: bool, decision: AskedDecision, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    whole: f64 = try Rungs::temperature(&kept.state, AskedDecision{classes: decision.classes[:0], sizes: decision.sizes[:0]})
    try DecidedRows::risks[T](rows, RowChoice.Reading(RowReading{temperature: whole, narrow: narrow}), decision, try Rungs::temperature(&kept.state, decision), output)

# Each row's risk where WEIGHTS decide or, without any, the rung's reading of the row.
def decided_risks(kept: mutable KeptRung&, rows: LogRows[f64], weights: view[f64], decision: AskedDecision, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    if weights.len == 0:
        try own_risks[f64](kept, rows, false, decision, output)
    else:
        try rung_risks(kept, rows.values, weights, rows.width, decision.classes, decision.sizes, output)

def rung_own_risks(kept: mutable KeptRung&, logs: view[f64], width: usize, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    try own_risks[f64](kept, LogRows[f64]{values: logs, width: width}, false, AskedDecision{classes: classes, sizes: sizes}, output)

def rung_own_risks_f32(kept: mutable KeptRung&, logs: view[f32], width: usize, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    try own_risks[f32](kept, LogRows[f32]{values: logs, width: width}, true, AskedDecision{classes: classes, sizes: sizes}, output)

# One row's risk.
def rung_risk(kept: mutable KeptRung&, logs: view[f64], weights: view[f64], classes: view[i64], sizes: view[i64]) -> f64 error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    decision: AskedDecision = AskedDecision{classes: classes, sizes: sizes}
    try DecidedRows::row_risk(logs, weights, decision, try Rungs::temperature(&kept.state, decision))

def shares_back(logs: view[f64], width: usize, classes: view[i64], sizes: view[i64], temperature: f64, wanted: view[f64], logarithmic: bool, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
    try DecidedRows::shares_back(LogRows[f64]{values: logs, width: width}, AskedDecision{classes: classes, sizes: sizes}, temperature, wanted, logarithmic, output)

def risks_back(logs: view[f64], weights: view[f64], width: usize, classes: view[i64], sizes: view[i64], temperature: f64, wanted: view[f64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
    try DecidedRows::risks_back(LogRows[f64]{values: logs, width: width}, weights, AskedDecision{classes: classes, sizes: sizes}, temperature, wanted, output)

def whole_logs(values: view[i64], width: usize, unsigned: bool, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
    try DecidedRows::shifted(values, width, unsigned, AskedDecision{classes: classes, sizes: sizes}, output)

def whole_marks(weights: view[i64], width: usize, unsigned: bool, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
    try DecidedRows::marks(weights, width, unsigned, AskedDecision{classes: classes, sizes: sizes}, output)

# The share of WEIGHTS outside the entry that CHOOSERS decide for by their first largest one.
def weights_risk(weights: view[f64], choosers: view[f64], classes: view[i64], sizes: view[i64]) -> f64 error[RungError] can[Memory.Allocate, Abort.Panic]:
    raise RungError.Shape if choosers.len != weights.len
    risk: f64 =
        found: ResolvedDecision = try AskedDecisions::resolved(AskedDecision{classes: classes, sizes: sizes}, weights.len)
        chosen: i64 = try DecidedRows::top(choosers, found.columns[:])
        mass: darray[f64] = [weights[column] for column in found.columns]
        WeightedRisk::of_selected(mass[:], found.groups[:], found.entries.i64(), chosen)
    raise RungError.Mass if risk < 0.0
    risk

# The mean of rows of WIDTH numbers.
def mean_row(values: view[f64], width: usize) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
    raise RungError.Shape if width == 0 or values.len == 0 or values.len % width != 0
    rows: f64 = (values.len / width).f64()
    [(sum + values[row * width + column] for row in 0..<values.len / width with sum: f64 = 0.0) / rows for column in 0..<width]
