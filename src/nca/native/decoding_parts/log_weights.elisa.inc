include "estimation/log_weights.elisa"

# The log of no weight at all. The literal lies beyond every finite number, which makes it minus infinity.
const UNREACHABLE: f64 = -1.0e999

# Both partition evaluators enforce the posterior normalization tolerance.
const PARTITION_TOLERANCE: f64 = 1.01e-8

@inline(always)
def partition_log_add(x: f64, y: f64) -> f64:
    LogWeights::checked_add(x, y, PARTITION_TOLERANCE)

@inline(always)
def partition_log_product(x: f64, y: f64) -> f64:
    LogWeights::checked_product(x, y, PARTITION_TOLERANCE)

# Whether adding finite log weights left a finite one.
@inline(always)
def finite(value: f64) -> bool:
    value - value == 0.0

# A sum of finite log weights, or what is not a number where it is not finite.
@inline(always)
def finite_sum(value: f64) -> f64:
    value if finite(value) else UNREACHABLE - UNREACHABLE

# What is not above it is no weight in linear space.
const FLOOR: f64 = -1.0e308

# Compare flat matrix dimensions without multiplying signed lengths.
def matrix_shape(size: i64, rows: i64, columns: i64) -> bool:
    size >= 0 and rows > 0 and columns > 0 and size / columns == rows and size % columns == 0
