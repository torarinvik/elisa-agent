# Judgements of evidence as Python calls them: flat records, and -1 for no challenger.
include "./decisions.elisa.inc"
include "./signatures.elisa.inc"
include "./signing.elisa.inc"
include "./calibration.elisa.inc"
include "../public/beliefs/competing_explanations.elisa"
include "./voting.elisa.inc"
include "../public/evidence/risk_ledger.elisa"

struct TestedPair:
    accepted: bool
    wins: i64
    losses: i64
    chance: f64

struct TestedFamily:
    challenger: i64
    wins: i64
    losses: i64
    chance: f64
    level: f64

struct AuditedRisk:
    failures: i64
    reported: f64
    chance: f64

# What the ledger of a caller holds after another report, a finite number that is not negative.
def ledger_charged(charge: f64, risk: f64) -> f64:
    RiskLedgers::charged(RiskLedger{charge: charge, unreported: 0}, risk).charge

# Whether an answer with this ledger may be given under a limit.
def ledger_allows(charge: f64, unreported: i64, limit: f64) -> bool:
    RiskLedgers::verdict(RiskLedger{charge: charge, unreported: unreported}, limit) == RiskVerdict.Within

def rate_interval(successes: i64, cases: i64, deviations: f64) -> Interval:
    requires successes >= 0 and successes <= cases and deviations >= 0.0
    Statistics::wilson(successes.u64(), cases.u64(), deviations)

# The mean gain of the second outcomes over the first, and the ends of its interval.
def rate_difference(first: view[u8], second: view[u8], deviations: f64, numbers: mutable view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
    requires numbers.len == 3 and first.len == second.len and first.len >= 2 and deviations >= 0.0
    found: PairedDifference = Statistics::paired(first, second, deviations)
    numbers[0] <- found.mean
    numbers[1] <- found.interval.low
    numbers[2] <- found.interval.high

def evidence_sign_test(current: view[u8], candidate: view[u8], level: f64) -> TestedPair error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
    tested = try EvidenceDecisions::sign_test(current, candidate, level)
    TestedPair{accepted: tested.test.accepted, wins: tested.counts.wins.i64(), losses: tested.counts.losses.i64(), chance: tested.test.chance}

def evidence_promotion(incumbent: view[u8], found: view[u8], level: f64) -> TestedFamily error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
    best = try EvidenceDecisions::promotion(incumbent, found, level)
    TestedFamily{challenger: EvidenceDecisions::place_of(best), wins: best.counts.wins.i64(), losses: best.counts.losses.i64(), chance: best.chance, level: best.level}

def evidence_audit(reports: view[f64], failures: view[u8], independent: bool) -> AuditedRisk error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
    audited = try EvidenceDecisions::audit(reports, failures, independent)
    AuditedRisk{failures: audited.failures.i64(), reported: audited.reported, chance: audited.chance}

def evidence_failure_bound(outcomes: view[u8], level: f64) -> f64 error[EvidenceError]:
    try EvidenceDecisions::failure_bound(outcomes, level)

def evidence_verifier_rates(accepted: view[u8], correct: view[u8], level: f64) -> VerifierRates error[EvidenceError]:
    try EvidenceDecisions::verifier_rates(accepted, correct, level)

def evidence_verified_risk(risk: f64, miss: f64, false_reject: f64) -> f64:
    EvidenceDecisions::verified_risk(risk, VerifierRates{miss: miss, false_reject: false_reject})

def vote_risk_independent(risks: view[f64]) -> f64 error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
    raise EvidenceError.Setting if not VoteRisks::fit(risks)
    VoteRisks::independent(risks)

def vote_risk_dependent(risks: view[f64]) -> f64 error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
    raise EvidenceError.Setting if not VoteRisks::fit(risks)
    VoteRisks::dependent(risks)

error SignerError:
    Length

struct FittedReading:
    matched: i64
    temperature: f64

def trust_verifies(key: view[u8], message: view[u8], signature: view[u8]) -> bool can[Memory.Allocate, Abort.Panic]:
    Ed25519::verified(key, message, signature)

# A signer is an address that Python holds and gives to `signer_close` once.
def signer_open(seed: view[u8]) -> uintptr error[SignerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    raise SignerError.Length if seed.len != 32
    KeptSigners::from_seed(seed)

def signer_draw() -> uintptr error[RandomnessError] can[Randomness.Draw, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
    try KeptSigners::fresh()

def calibration_temperature(logits: view[f64], width: i64, labels: view[i64], columns: view[i64], groups: view[i64], entries: i64) -> FittedReading error[CalibrationError] can[Memory.Allocate, Abort.Panic]:
    raise CalibrationError.Shape if width <= 0 or entries < 0
    fit = try Calibration::temperature(logits, width.usize(), labels, ServedDecision{columns: columns, groups: groups, entries: entries.usize()})
    FittedReading{matched: fit.matched.i64(), temperature: fit.temperature}

struct KeptExplanations:
    memory: owned region
    state: mutable WeighedExplanations @memory

# From the weight of each named explanation. A room of nought is no limit.
def open_explanations(named: view[f64], share: f64, room: i64) -> KeptExplanations error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptExplanations{memory: move memory, state: try ExplanationBooks::opened(named, share, null if room == 0 else room)}

def open_even_explanations(named: i64, open: f64, share: f64, room: i64) -> KeptExplanations error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptExplanations{memory: move memory, state: try ExplanationBooks::even(named, open, share, null if room == 0 else room)}

def explanations_saved(kept: KeptExplanations&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
    ExplanationImages::saved(&kept.state)

def explanations_opened(image: view[u8]) -> KeptExplanations error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptExplanations{memory: move memory, state: try ExplanationImages::opened(image)}

def explanation_numbers(kept: KeptExplanations&) -> darray[i64] can[Memory.Allocate]:
    kept.state.numbers.clone()

def explanation_weights(kept: KeptExplanations&) -> darray[f64] can[Memory.Allocate]:
    ExplanationBooks::weights(&kept.state)

# The logs of the weights, which tell apart weights too small for a f64.
def explanation_logs(kept: KeptExplanations&) -> darray[f64] can[Memory.Allocate]:
    kept.state.logs.clone()

def explanation_best(kept: KeptExplanations&) -> i64 can[Abort.Panic]:
    ExplanationBooks::greatest_of(&kept.state)

def explanations_observed(kept: KeptExplanations&) -> i64:
    kept.state.observed

def explanations_surprise(kept: KeptExplanations&) -> f64:
    kept.state.surprise

# At which observation the greatest weight went from which number to which, three numbers for each time.
def explanation_revisions(kept: KeptExplanations&) -> darray[i64] can[Memory.Allocate]:
    for revision in kept.state.revisions |rows: darray[i64] = []| -> rows:
        rows.extend([revision.at, revision.before, revision.after])

def explanations_spread(kept: mutable KeptExplanations&) -> void can[Memory.Allocate, Abort.Panic]:
    ExplanationBooks::spread(&kept.state)

def explanations_observe(kept: mutable KeptExplanations&, likely: view[f64]) -> f64 error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
    found: WeighedObservation = try ExplanationBooks::observed(&kept.state, likely)
    found.surprise

def explanations_miss(kept: mutable KeptExplanations&) -> void:
    ExplanationBooks::missed(&kept.state)

# The newcomer's number, and that of the explanation dropped to make room or -1.
def explanations_propose(kept: mutable KeptExplanations&, share: f64) -> darray[i64] error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
    entered: EnteredExplanation = try ExplanationBooks::proposed(&kept.state, share)
    [entered.number, get entered.dropped else -1]

def explanations_drop(kept: mutable KeptExplanations&, number: i64) -> void error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
    _ = try ExplanationBooks::dropped(&kept.state, ExplanationBooks::place_of(&kept.state, number))
