"""Sums that keep what rounding loses."""

module Sums:
    public:
        # The sum of the values with what rounding lost added back at the end where that is finite, as Python adds them.
        def compensated(values: view[f64]) -> f64:
            for value in values |total: f64 = 0.0, lost: f64 = 0.0| -> (total + lost if lost - lost == 0.0 else total):
                next: f64 = total + value
                lost <-
                    larger: bool = (total if total >= 0.0 else -total) >= (value if value >= 0.0 else -value)
                    lost + ((total - next) + value if larger else (value - next) + total)
                total <- next
