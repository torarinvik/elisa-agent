"""
Experts read through temperatures (THEORY §20). A rung keeps what an expert said of cases whose right class is known, and
the temperature fitted to them for each decision that it was asked, fitted when the decision is asked first.

A decision is given as `classes`, those of one entry after another, and `sizes`, how many each entry has. Without sizes
every class is an entry. It picks the entry of its first largest weight.

`rung_open` begins a rung without observations, whose temperatures are one. `rung_fit` takes `logs`, one row of
`width` log weights for each of `labels`, and fits the whole output to them; `rung_observe` makes a rung with the
temperatures of another and other observations. `rung_temperature` gives a decision's temperature and `rung_state`
sets it. 247 says that the decision ranges over the right class of no observation.

`rung_read` reads an expert's weights: their logarithms, the chances of all classes, and in `risk` the chance that the
decision is wrong, or -1 where 247 would be. With RANKED the weights themselves decide, and otherwise the chances.
`rung_shares` gives the chances of a decision's entries for each row of log weights, or their logarithms, and `rung_risks`
the chance that each row's decision is wrong where `weights` decide; without any, the chances of all classes decide, which
need not be asked for first. `rung_shares_back` and `rung_risks_back` carry `wanted`, how a result depends on what those
two gave, back to the log weights.

`rung_claim` writes the temperatures that a rung knows as a calibration claims them, as `RungClaims` says, and tells how
many bytes that has. `rung_claimed` begins a rung without observations that knows what such a claim states. A rung takes one call at a time.
"""
include "../../decoding_parts/calibration.elisa.inc"
include "../../ladder/reading.elisa.inc"
include "../handles.elisa.inc"
include "../written.elisa.inc"

module RungInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def refused(reason: RungError) -> i32:
            match reason:
                RungError.Shape: Shape
                RungError.Partition: 40
                RungError.Column: 40
                RungError.Temperature: 40
                RungError.Label: 40
                RungError.Mass: 41
                RungError.Weight: 41
                RungError.Output: 41
                RungError.Unmatched: 247

        def told(value: f64, output: mutable view[f64]) -> i32 can[Abort.Panic]:
            output[0] <- value
            Success

        def asked(classes: view[i64], sizes: view[i64]) -> bool can[Abort.Panic]:
            AskedDecisions::is_laid_out(AskedDecision{classes: classes, sizes: sizes})

    public:
        def open(rung: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung.len != 1
            Handles::settled[KeptRung](open_rung(), rung)

        def fit(logs: view[f64], width: u64, labels: view[i64], rung: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung.len != 1
            catch fit_rung(logs, width.usize(), labels):
                kept: Handles::settled[KeptRung](move kept, rung)
                error reason: refused(reason)

        def observe(known: uintptr, logs: view[f64], width: u64, labels: view[i64], rung: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if known == 0 or rung.len != 1
            catch observing_rung(Handles::at[KeptRung](known), logs, width.usize(), labels):
                kept: Handles::settled[KeptRung](move kept, rung)
                error reason: refused(reason)

        def temperature(rung: uintptr, classes: view[i64], sizes: view[i64], found: mutable view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung == 0 or found.len != 1 or not asked(classes, sizes)
            catch rung_temperature(Handles::at[KeptRung](rung), classes, sizes):
                value: told(value, found)
                error reason: refused(reason)

        def state(rung: uintptr, classes: view[i64], sizes: view[i64], temperature: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung == 0 or not asked(classes, sizes)
            return refused(RungError.Temperature) if not (temperature > 0.0 and temperature - temperature == 0.0)
            state_temperature(Handles::at[KeptRung](rung), classes, sizes, temperature)
            Success

        def read(rung: uintptr, weights: view[f64], classes: view[i64], sizes: view[i64], ranked: u32, logs: mutable view[f64], chances: mutable view[f64], risk: mutable view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung == 0 or risk.len != 1 or not asked(classes, sizes)
            catch rung_read(Handles::at[KeptRung](rung), weights, classes, sizes, ranked != 0, logs, chances):
                value: told(value, risk)
                error reason: refused(reason)

        def shares(rung: uintptr, logs: view[f64], width: u64, classes: view[i64], sizes: view[i64], logarithmic: u32, output: mutable view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung == 0 or not asked(classes, sizes)
            catch rung_shares(Handles::at[KeptRung](rung), logs, width.usize(), classes, sizes, logarithmic != 0, output):
                _: Success
                error reason: refused(reason)

        def risks(rung: uintptr, logs: view[f64], weights: view[f64], width: u64, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung == 0 or not asked(classes, sizes)
            catch decided_risks(Handles::at[KeptRung](rung), LogRows[f64]{values: logs, width: width.usize()}, weights, AskedDecision{classes: classes, sizes: sizes}, output):
                _: Success
                error reason: refused(reason)

        def carried_shares(logs: view[f64], width: u64, classes: view[i64], sizes: view[i64], temperature: f64, wanted: view[f64], logarithmic: u32, output: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if not asked(classes, sizes)
            catch shares_back(logs, width.usize(), classes, sizes, temperature, wanted, logarithmic != 0, output):
                _: Success
                error reason: refused(reason)

        def carried_risks(logs: view[f64], weights: view[f64], width: u64, classes: view[i64], sizes: view[i64], temperature: f64, wanted: view[f64], output: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if not asked(classes, sizes)
            catch risks_back(logs, weights, width.usize(), classes, sizes, temperature, wanted, output):
                _: Success
                error reason: refused(reason)

        def claim(rung: uintptr, size: mutable view[i64], text: mutable view[u8]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung == 0 or size.len != 1
            catch rung_claim(Handles::at[KeptRung](rung)):
                claim: Written::given(claim[:], size, text)
                error reason: refused(reason)

        def claimed(claim: view[u8], rung: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if rung.len != 1
            catch claimed_rung(claim):
                kept: Handles::settled[KeptRung](move kept, rung)
                error reason: refused(reason)

        def close(rung: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[KeptRung](rung)

export fn elisa_agent_rung_open(rung: mutable view[uintptr]) -> i32 = RungInterface::open
export fn elisa_agent_rung_fit(logs: view[f64], width: u64, labels: view[i64], rung: mutable view[uintptr]) -> i32 = RungInterface::fit
export fn elisa_agent_rung_observe(known: uintptr, logs: view[f64], width: u64, labels: view[i64], rung: mutable view[uintptr]) -> i32 = RungInterface::observe
export fn elisa_agent_rung_temperature(rung: uintptr, classes: view[i64], sizes: view[i64], found: mutable view[f64]) -> i32 = RungInterface::temperature
export fn elisa_agent_rung_state(rung: uintptr, classes: view[i64], sizes: view[i64], temperature: f64) -> i32 = RungInterface::state
export fn elisa_agent_rung_read(rung: uintptr, weights: view[f64], classes: view[i64], sizes: view[i64], ranked: u32, logs: mutable view[f64], chances: mutable view[f64], risk: mutable view[f64]) -> i32 = RungInterface::read
export fn elisa_agent_rung_shares(rung: uintptr, logs: view[f64], width: u64, classes: view[i64], sizes: view[i64], logarithmic: u32, output: mutable view[f64]) -> i32 = RungInterface::shares
export fn elisa_agent_rung_risks(rung: uintptr, logs: view[f64], weights: view[f64], width: u64, classes: view[i64], sizes: view[i64], output: mutable view[f64]) -> i32 = RungInterface::risks
export fn elisa_agent_rung_shares_back(logs: view[f64], width: u64, classes: view[i64], sizes: view[i64], temperature: f64, wanted: view[f64], logarithmic: u32, output: mutable view[f64]) -> i32 = RungInterface::carried_shares
export fn elisa_agent_rung_risks_back(logs: view[f64], weights: view[f64], width: u64, classes: view[i64], sizes: view[i64], temperature: f64, wanted: view[f64], output: mutable view[f64]) -> i32 = RungInterface::carried_risks
export fn elisa_agent_rung_claim(rung: uintptr, size: mutable view[i64], text: mutable view[u8]) -> i32 = RungInterface::claim
export fn elisa_agent_rung_claimed(claim: view[u8], rung: mutable view[uintptr]) -> i32 = RungInterface::claimed
export fn elisa_agent_rung_close(rung: uintptr) -> void = RungInterface::close
