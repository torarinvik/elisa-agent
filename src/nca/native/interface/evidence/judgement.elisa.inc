"""
The C interface of trust, calibration and the charges of routes.

`trust_accepts` answers 1 if KEY, 32 bytes, is among the TRUSTED keys, which
follow one another, and SIGNATURE is its Ed25519 signature of MESSAGE.

`calibration` calls read an expert's log weights through a temperature. `logs`
takes the logarithms of an expert's weights. `temperature` fits one to rows of
WIDTH log weights with their right columns, for a decision which ranges over
`columns` and puts each in one of ENTRIES `groups`; both empty is the choice
among all columns. `matched` receives how many rows the decision covers: where
that is none the temperature is 1. `grouped` fits one for each group of inputs
that `members` names, 0 for a group without rows. `risks` gives each row's
chance that the group of its largest weight is wrong, and `shares` the chances
of the groups or their logarithms; their rows hold the decision's columns only,
and empty `groups` in `risks` are the columns themselves.

`charges` calls work on routes as a table of rows, each after those it uses.
`sources` is a row whose charge it repeats, -1 for none, -2 for an unknown one
and -3 - c for evidence column c. Its `inputs` end at `ends`, those before
`splits` being slots called `fixed` + `rates` × length times. `evaluate` gives
the charge of each root for each length, -1 where evidence is missing, `counts`
how often one route calls each column, and `levels` turns such counts into
shares of LEVEL whose weighted sum is not above it.
"""
include "../../evidence/signatures.elisa.inc"
include "../../evidence/calibration.elisa.inc"
include "../../planning.elisa.inc"
include "../../route_risk.elisa.inc"

module JudgementInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Range: i32 = 40
        const Unfitted: i32 = 41
        const Graph: i32 = 42
        const Charge: i32 = 43

        def reading(reason: CalibrationError) -> i32:
            match reason:
                CalibrationError.Shape: Shape
                CalibrationError.Setting: Range
                CalibrationError.Unfitted: Unfitted

        def charging(reason: PlanningError) -> i32:
            match reason:
                PlanningError.InvalidWorkspace: Shape
                PlanningError.InvalidCost: Charge
                _: Graph

    public:
        def accepts(trusted: view[u8], key: view[u8], message: view[u8], signature: view[u8]) -> u32 can[Abort.Panic, Memory.Allocate]:
            1 if Issuers::accepts(trusted, key, message, signature) else 0

        def logs(weights: view[f64], output: mutable view[f64]) -> i32 can[Abort.Panic]:
            catch Calibration::logs(weights, output):
                _: Success
                error reason: reading(reason)

        def temperature(logits: view[f64], width: u64, labels: view[i64], columns: view[i64], groups: view[i64], entries: u64, matched: mutable view[u64], fitted: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if matched.len != 1 or fitted.len != 1
            catch Calibration::temperature(logits, width.usize(), labels, ServedDecision{columns: columns, groups: groups, entries: entries.usize()}):
                found:
                    matched[0] <- found.matched.u64()
                    fitted[0] <- found.temperature
                    Success
                error reason:
                    reading(reason)

        def grouped(logits: view[f64], width: u64, labels: view[i64], members: view[i64], temperatures: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Calibration::grouped(logits, width.usize(), labels, members, temperatures):
                _: Success
                error reason: reading(reason)

        def risks(logits: view[f64], weights: view[f64], groups: view[i64], entries: u64, temperature: f64, output: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Calibration::risks(logits, weights, groups, entries.usize(), temperature, output):
                _: Success
                error reason: reading(reason)

        def shares(logits: view[f64], groups: view[i64], entries: u64, temperature: f64, logarithmic: u32, output: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Calibration::shares(logits, groups, entries.usize(), temperature, logarithmic != 0, output):
                _: Success
                error reason: reading(reason)

        def evaluate(columns: u64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], roots: view[i64], lengths: view[i64], bounds: view[f64], charges: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if inputs.len != fixed.len or inputs.len != rates.len
            catch RouteRisk::evaluate(columns.i64(), sources, splits, ends, inputs, fixed, rates, roots, lengths, bounds, true, charges):
                _: Success
                error reason: charging(reason)

        def counts(columns: u64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], root: i64, length: i64, output: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if inputs.len != fixed.len or inputs.len != rates.len
            roots: i64[1] = [root]
            catch RouteRisk::counts(columns.i64(), sources, splits, ends, inputs, fixed, rates, roots[:], length, true, output):
                _: Success
                error reason: charging(reason)

        def levels(level: f64, weights: mutable view[f64]) -> i32 can[Abort.Panic]:
            catch RouteRisk::allocate(level, weights):
                _: Success
                error reason: charging(reason)

export fn elisa_agent_trust_accepts(trusted: view[u8], key: view[u8], message: view[u8], signature: view[u8]) -> u32 = JudgementInterface::accepts
export fn elisa_agent_calibration_logs(weights: view[f64], logs: mutable view[f64]) -> i32 = JudgementInterface::logs
export fn elisa_agent_calibration_temperature(logits: view[f64], width: u64, labels: view[i64], columns: view[i64], groups: view[i64], entries: u64, matched: mutable view[u64], temperature: mutable view[f64]) -> i32 = JudgementInterface::temperature
export fn elisa_agent_calibration_grouped(logits: view[f64], width: u64, labels: view[i64], members: view[i64], temperatures: mutable view[f64]) -> i32 = JudgementInterface::grouped
export fn elisa_agent_calibration_risks(logits: view[f64], weights: view[f64], groups: view[i64], entries: u64, temperature: f64, risks: mutable view[f64]) -> i32 = JudgementInterface::risks
export fn elisa_agent_calibration_shares(logits: view[f64], groups: view[i64], entries: u64, temperature: f64, logarithmic: u32, shares: mutable view[f64]) -> i32 = JudgementInterface::shares
export fn elisa_agent_charges_evaluate(columns: u64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], roots: view[i64], lengths: view[i64], bounds: view[f64], charges: mutable view[f64]) -> i32 = JudgementInterface::evaluate
export fn elisa_agent_charges_counts(columns: u64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], root: i64, length: i64, counts: mutable view[f64]) -> i32 = JudgementInterface::counts
export fn elisa_agent_charges_levels(level: f64, weights: mutable view[f64]) -> i32 = JudgementInterface::levels
