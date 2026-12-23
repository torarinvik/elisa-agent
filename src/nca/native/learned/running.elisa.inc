"""
Runs experts of which some are learned. The caller handles `LearnedHost`: its own experts and its values.
"""
include "../public/learned_experts.elisa"

module LearnedRuns:
    private:
        # Hands the host's experts on to the caller, and does the learned work here.
        handler static PartsAndWork(learned: LearnedParts&) for ExpertHost:
            def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64 can[LearnedHost]:
                LearnedHost.run(expert, cases, answers, asks)

            def work(operation: OperationNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64 can[LearnedHost]:
                LearnedExperts::work(learned, operation, cases, answers)

            def choose(operation: OperationNumber, cases: CaseTable, choices: mutable view[i64]) -> i64 can[LearnedHost]:
                LearnedExperts::choose(learned, operation, cases, choices)

    public:
        # As `Dispatch::run`.
        def run(learned: LearnedParts&, catalog: CatalogState&, revision: i64, expert: ExpertNumber, granted: DeclaredEffects, allowed: Allowance, cases: CaseTable, answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport error[DispatchError] can[LearnedHost, Memory.Allocate, Abort.Panic]:
            can ExpertHost with PartsAndWork(learned):
                return try Dispatch::run(catalog, revision, expert, granted, allowed, cases, answers, ends)
