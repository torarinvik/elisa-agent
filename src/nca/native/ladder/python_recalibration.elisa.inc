# Rungs fitted to some cases and audited on others, and one for each group of cases, as Python calls them.
include "../public/evidence/calibrations.elisa"
include "./reading.elisa.inc"

struct KeptGroups:
    memory: owned region
    grouped: GroupedRungs @memory

module RungRecalibrations:
    public:
        # A rung fitted to the first half of the cases, which `recalibration_audit` audits on the others.
        def recalibrated_rung(weights: view[f64], width: usize, labels: view[i64]) -> KeptRung error[RungError, EvidenceError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptRung{memory: move memory, state: try Calibrations::fitted((try Calibrations::halved(LabelledWeights{weights: weights, width: width, labels: labels})).fitted)}

        def recalibration_audit(kept: KeptRung&, weights: view[f64], width: usize, labels: view[i64], independent: bool) -> RiskAudit error[RungError, EvidenceError] can[Memory.Allocate, Abort.Panic]:
            halves: HalvedCases = try Calibrations::halved(LabelledWeights{weights: weights, width: width, labels: labels})
            get (try Calibrations::audited(&kept.state, halves.audited, independent)) else raise EvidenceError.Shape

        # A rung for each of so many groups, fitted to the group's own cases, which have one width.
        def fit_groups(weights: view[f64], widths: view[i64], labels: view[i64], groups: view[i64], count: i64) -> KeptGroups error[RungError, EvidenceError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            cases: GroupedCases = GroupedCases{weights: weights, widths: widths.clone(), labels: labels, groups: groups, count: count}
            KeptGroups{memory: move memory, grouped: try GroupedCalibrations::fitted(&cases)}

        # The rung of one group, as a rung by itself.
        def group_rung(kept: KeptGroups&, group: usize) -> KeptRung can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptRung{memory: move memory, state: kept.grouped.rungs[group].clone()}
