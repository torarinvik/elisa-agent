"""
A test of a fixed candidate on fresh cases (THEORY §20.22): it is admitted once CASES of them were tried with at most
MOST errors, and rejected at the error after. Cases are drawn in batches that double, none above LIMIT where it is not
nought, so that few are drawn in vain for a bad candidate.
"""

struct LossTest:
    cases: i64
    most: i64
    limit: i64
    tested: mutable i64
    batch: mutable i64
    drawn: mutable i64
    errors: mutable i64

module LossTests:
    public:
        def fits(cases: i64, most: i64, limit: i64) -> bool:
            cases > 0 and most >= 0 and most < cases and limit >= 0

        def begun(cases: i64, most: i64, limit: i64) -> LossTest:
            requires fits(cases, most, limit)
            LossTest{cases: cases, most: most, limit: limit, tested: 0, batch: 1, drawn: 0, errors: 0}

        # How many cases to draw now: none once the test is over.
        def wanted(test: LossTest&) -> i64:
            return 0 if test.errors > test.most
            count: i64 = test.batch if test.batch < test.cases - test.tested else test.cases - test.tested
            test.limit if test.limit > 0 and test.limit < count else count

        # Cases came, which count as drawn whether they are as many as wanted or not. Gives whether they are.
        def came(test: mutable LossTest&, count: i64) -> bool:
            requires count >= 0
            enough: bool = count == wanted(test)
            test.drawn <- test.drawn + count
            enough

        # A drawn case was answered right or wrong. Gives whether the test goes on with the next.
        def noted(test: mutable LossTest&, right: bool) -> bool:
            test.errors <- test.errors + (0 if right else 1)
            test.errors <= test.most

        # A whole batch was tried.
        def finished(test: mutable LossTest&) -> void:
            count: i64 = wanted(test)
            test.tested <- test.tested + count
            test.batch <- 2 * count
