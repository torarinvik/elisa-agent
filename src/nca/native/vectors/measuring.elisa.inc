"""
Cases that are measured as vectors of finite numbers, from which representations are learned (THEORY §36.19 to §36.54). The
caller has the cases and says what each measures.
"""

error VectorError:
    # Numbers do not fit together, or a limit is not positive.
    Malformed
    # The caller could not go on.
    Stopped
    # A case measures another number of values than the first.
    Uneven
    # A measured number, or one worked out of these, is not finite.
    Infinite
    # A mean of prototypes or a distance to one is not finite.
    Distant
    # What a direction says of a case is not finite.
    Unprojected
    # There are more prototypes or monomials than there may be.
    Crowded
    # No finite solution of least squares was found.
    Unfitted
    # A boundary is not above the lower number of its gap and at most the upper one.
    Misplaced

effect VectorCaller:
    # Adds what a case measures to VALUES. Answers 0, 1 where that is not a vector of finite numbers, or less to stop.
    def measure(row: i64, values: mutable darray[f64]&) -> i64

struct MeasuredVectors:
    memory: owned region
    values: mutable darray[f64] @memory
    width: mutable usize
    rows: i64

module Vectors:
    private:
        def opened(rows: i64) -> MeasuredVectors can[Memory.Allocate]:
            region memory(4096)
            MeasuredVectors{memory: move memory, values: [], width: 0, rows: rows}

        # Adds what a case measures and gives how many numbers that is.
        def added(values: mutable darray[f64]&, row: i64) -> usize error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            before: usize = values.count
            _ = |values|
                answer: i64 = VectorCaller.measure(row, values)
                raise VectorError.Stopped if answer < 0 or values.count < before
                raise VectorError.Infinite if answer > 0 or not finite(values[before:])
            values.count - before

    public:
        def finite(values: view[f64]) -> bool:
            not any value in values where value - value != 0.0

        # What the first cases measure, whose vectors must be equally long. Where the first is longer than `most` only its length
        # is kept, and the others need only be finite.
        def measured(cases: i64, most: usize) -> MeasuredVectors error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            held: mutable MeasuredVectors = opened(cases)
            for row in 0..<cases |held|:
                held.width <- |held|
                    width: usize = try added(&held.values, row)
                    raise VectorError.Uneven if row > 0 and held.width <= most and width != held.width
                    width if row == 0 else held.width
                held.values.resize(0) if held.width > most
            move held

        # What the first cases measure now, each a vector of `width` numbers.
        def anew(cases: i64, width: usize) -> darray[f64] error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            for row in 0..<cases |values: darray[f64] = []| -> values:
                raise VectorError.Uneven if (try added(&values, row)) != width
