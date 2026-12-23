"""
Choosing among experts that were proposed by how they do on cases kept from whoever proposed them (THEORY §36.3).

Each is compared with the one in use on the cases where they differ, at its share of the level, without rounding.
"""
include "../evidence/sign_test.elisa.inc"

error SelectionError:
    # There are no cases, the level is no chance or an output has the wrong size.
    Malformed
    # The caller could not go on.
    Stopped

effect ExpertJudge:
    # Whether an expert is right on a case, 1 or 0, or less to stop.
    def right(expert: i64, case: i64) -> i64

# The chance of outcomes at least as good if neither expert is better: outcomes / 2^cases.
struct WinOdds:
    outcomes: BigInt
    cases: u64

extend SignTests:
    public:
        def odds(counts: PairedCounts) -> WinOdds can[Abort.Panic, Memory.Allocate]:
            WinOdds{outcomes: favourable(counts.wins, counts.wins + counts.losses), cases: counts.wins + counts.losses}

        def rarer(odds: WinOdds&, other: WinOdds&) -> bool can[Abort.Panic, Memory.Allocate]:
            (odds.outcomes << other.cases) < (other.outcomes << odds.cases)

        # Whether a chance times `tests` is below a level.
        def supported(odds: WinOdds&, tests: i64, level: f64) -> bool can[Abort.Panic, Memory.Allocate]:
            requires level > 0.0 and level < 1.0 and tests > 0
            below(odds.outcomes * tests, odds.cases, Dyadics::taken_apart(level))

        def chance(odds: WinOdds&) -> f64 can[Abort.Panic, Memory.Allocate]:
            nearest(&odds.outcomes, odds.cases)

module Selections:
    private:
        def judge(expert: i64, outcomes: mutable view[u8]) -> void error[SelectionError] can[ExpertJudge, Abort.Panic]:
            for case in 0..<outcomes.len |outcomes|:
                told: i64 = ExpertJudge.right(expert, case.i64())
                raise SelectionError.Stopped if told < 0
                outcomes[case] <- 1 if told != 0 else 0

    public:
        # The proposed expert with the smallest chance among those that the evidence supports, the first of equals, or -1.
        # Expert 0 is the one in use, and those proposed follow. `outcomes` gets a row for each: on which cases it is right.
        # `chances` and `accepted` get a number for each proposed.
        def selected(cases: i64, level: f64, outcomes: mutable view[u8], chances: mutable view[f64], accepted: mutable view[u8]) -> i64 error[SelectionError] can[ExpertJudge, Memory.Allocate, Abort.Panic]:
            raise SelectionError.Malformed if cases < 1 or not (level > 0.0 and level < 1.0) or accepted.len != chances.len or outcomes.len != (chances.len + 1) * cases.usize()
            count: usize = cases.usize()
            try judge(0, outcomes[0:count])
            for proposed in 0..<chances.len |outcomes, chances, accepted, chosen: i64 = -1, best: WinOdds = WinOdds{outcomes: BigInt(1), cases: 0}| -> chosen:
                try judge(proposed.i64() + 1, outcomes[(proposed + 1) * count:(proposed + 2) * count])
                odds: WinOdds = SignTests::odds(SignTests::counted(outcomes[0:count], outcomes[(proposed + 1) * count:(proposed + 2) * count]))
                chances[proposed] <- SignTests::chance(&odds)
                accepted[proposed] <- 1 if SignTests::supported(&odds, chances.len.i64(), level) else 0
                if accepted[proposed] != 0 and (chosen < 0 or SignTests::rarer(&odds, &best)):
                    chosen <- proposed.i64()
                    best <- odds
