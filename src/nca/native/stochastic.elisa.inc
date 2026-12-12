extern fabs(x: f64) -> f64

module Stochastic:
    public:
        def finite(value: f64) -> bool:
            value - value == 0.0

        # Compensate signed sums, including cancellations in feature rewards.
        @inline(always)
        def residual(before: f64, term: f64, total: f64) -> f64:
            if fabs(before) >= fabs(term):
                (before - total) + term
            else:
                (term - total) + before

        # A row is a half-open slice of the shared edge arrays. Partial
        # horizon snapshots can omit rows unused by the solver.
        def validate_rows(states: i64, ends: view[i64], targets: view[i64], chances: view[f64], allow_empty: bool) -> void error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if targets.len != chances.len or (any target in targets where target < 0 or target >= states)
            consumed: i64 =
                for end in ends |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if end < start or end > targets.len.i64() or (end == start and not allow_empty)
                    if end > start:
                        mass: f64 =
                            for chance in chances[start:end] |total: mutable f64 = 0.0| -> total:
                                raise PlanningError.InvalidGraph if not (chance >= 0.0 and chance <= 1.0)
                                total += chance
                        raise PlanningError.InvalidGraph if mass < 0.999999999999 or mass > 1.000000000001
                    start <- end
            raise PlanningError.InvalidGraph if consumed != targets.len.i64()
