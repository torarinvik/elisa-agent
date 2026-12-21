include "estimation/log_weights.elisa"

# Both partition evaluators enforce the posterior normalization tolerance.
const PARTITION_TOLERANCE: f64 = 1.01e-8

@inline(always)
def partition_log_add(x: f64, y: f64) -> f64:
    LogWeights::checked_add(x, y, PARTITION_TOLERANCE)

@inline(always)
def partition_log_product(x: f64, y: f64) -> f64:
    LogWeights::checked_product(x, y, PARTITION_TOLERANCE)
