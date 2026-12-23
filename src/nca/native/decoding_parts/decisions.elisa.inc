# Choosing and weighing classes within the rows and groups a caller declares.
module Decisions:
    private:
        # Whether positive lengths add up to SIZE, decided without adding beyond it.
        def tiles(lengths: view[i64], size: i64) -> bool can[Abort.Panic]:
            return false if size < 0
            remaining: i64 =
                for length in lengths |remaining: i64 = size| -> remaining:
                    return false if length <= 0 or length > remaining
                    remaining -= length
            remaining == 0

    public:
        # Sum nonnegative finite row masses into caller-declared groups. Compensated
        # additions match Python's floating-point sum on the runtime's float tuples.
        def grouped_masses(scores: view[f64], groups: view[i64], entries: i64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            sums, corrections =
                rows: i64 = scores.len.i64() / groups.len.i64()
                for k in 0..<rows |sums: darray[f64] = [0.0 for _ in 0..<(rows * entries)], corrections: darray[f64] = [0.0 for _ in 0..<(rows * entries)]| -> (sums, corrections):
                    for class_index, group in groups.enumerate() |sums, corrections|:
                        cell: i64 = k * entries + group
                        sums[cell], corrections[cell] <-
                            weight: f64 = scores[k * groups.len.i64() + class_index.i64()]
                            total: f64 = sums[cell] + weight
                            (total, corrections[cell] + ((sums[cell] - total) + weight if sums[cell] >= weight else (weight - total) + sums[cell]))
            [sum + corrections[cell] for cell, sum in sums.enumerate()]

        # Expand a validated partition's group sizes into per-class group IDs.
        def partition_group_ids(lengths: view[i64], size: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if not tiles(lengths, size)
            for group, length in lengths.enumerate() |groups: darray[i64] = [0 for _ in 0..<size], filled: i64 = 0| -> groups:
                for place in filled..<(filled + length) |groups|:
                    groups[place] <- group.i64()
                filled += length

        # First maximum among finite, nonnegative weights; -1 signals invalid input.
        def ranked_argmax_checked(weights: view[f64]) -> i64 can[Abort.Panic]:
            return -1 if weights.len == 0
            for place, value in weights.enumerate() |top: i64 = 0| -> top:
                return -1 if not (value >= 0.0) or value == -UNREACHABLE
                top <- place.i64() if value > weights[top] else top

        # Return the first maximum at caller-supplied indices; negative results report
        # invalid indices (-1) or invalid selected weights (-2).
        def ranked_argmax_indices_checked(weights: view[f64], indices: view[i64]) -> i64 can[Abort.Panic]:
            return -1 if indices.len == 0 or any index in indices where index < 0 or index >= weights.len.i64()
            for index in indices |best: f64 = -1.0, top: i64 = -1| -> top:
                value: f64 = weights[index]
                return -2 if not (value >= 0.0) or value == -UNREACHABLE
                best, top <- (value, index) if value > best else (best, top)

        # First maximum in each row, matching NumPy's first-NaN behavior as well.
        def row_argmax(scores: view[f64], width: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if width <= 0 or scores.len.i64() % width != 0
            [first_maximum(scores[row * width:(row + 1) * width]) for row in 0..<scores.len.i64() / width]

        # Argmax within each row's declared group, or -1. Strict comparison keeps the first
        # class on ties. Group ids are supplied by the caller, not tied to a vocabulary.
        def grouped_argmax(scores: view[f64], groups: view[i64], decisions: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [first_of_group(scores[row * groups.len:(row + 1) * groups.len], groups, decision) for row, decision in decisions.enumerate()]

    private:
        def first_maximum(row: view[f64]) -> i64 can[Abort.Panic]:
            for place, value in row.enumerate() |top: usize = 0| -> top.i64():
                top <- place if row[top] == row[top] and (value != value or value > row[top]) else top

        def first_of_group(row: view[f64], groups: view[i64], decision: i64) -> i64 can[Abort.Panic]:
            for place, group in groups.enumerate() |chosen: i64 = -1| -> chosen:
                chosen <- place.i64() if group == decision and (chosen < 0 or row[place] > row[chosen]) else chosen

# Sharing one risk among items in proportion to their priorities (THEORY §23.4, Theorem 23.11).
module RiskShares:
    private:
        # The largest priority, or -1 where one is not a finite number from nought.
        def largest(priorities: view[f64]) -> f64 can[Abort.Panic]:
            for value in priorities |largest: f64 = 0.0| -> largest:
                return -1.0 if not (value >= 0.0) or value == -UNREACHABLE
                largest <- value if value > largest else largest

        def compensated_sum(values: view[f64]) -> f64 can[Abort.Panic]:
            for value in values |total: f64 = 0.0, correction: f64 = 0.0| -> total:
                total, correction <-
                    adjusted: f64 = value - correction
                    next: f64 = total + adjusted
                    (next, (next - total) - adjusted)

        def place_of_largest(values: view[f64]) -> usize can[Abort.Panic]:
            for place, value in values.enumerate() |top: usize = 0| -> top:
                top <- place if value > values[top] else top

        # A lower bound on the exact sum of the shares, infinite where they have no finite sum.
        def sum_below(shares: view[f64]) -> f64 can[Abort.Panic]:
            total, correction =
                for share in shares |total: f64 = 0.0, correction: f64 = 0.0| -> (total, correction):
                    continue if not (share > 0.0)
                    total, correction <-
                        next: f64 = total + share
                        return next if next == -UNREACHABLE
                        residual: f64 =
                            virtual: f64 = next - total
                            (total - (next - virtual)) + (share - virtual)
                        (next, nextafter(correction + residual, UNREACHABLE) if residual != 0.0 else correction)
            nextafter(total + correction, 0.0) if total + correction > 0.0 else 0.0

        # BOUND in proportion to the weights. Where every share vanishes, the heaviest item gets all of it.
        def proportional(bound: f64, weights: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            shares: mutable darray[f64] =
                total: f64 = compensated_sum(weights)
                [bound * (weight / total) for weight in weights]
            if bound > 0.0 and shares.count > 0 and not any share in shares where share > 0.0:
                shares[place_of_largest(weights)] <- bound
            shares

    public:
        # Validate priorities and allocate risk (23.11), so that the exact sum of the shares is at least BOUND.
        # Rescale before summing and compensate additions to preserve small weights.
        def covering(bound: f64, priorities: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            shares: mutable darray[f64] =
                weights: darray[f64] =
                    scale: f64 = largest(priorities)
                    return [] if scale < 0.0
                    [value / scale if scale > 0.0 else 1.0 for value in priorities]
                proportional(bound, weights[:])
            return shares if not (bound > 0.0) or shares.count == 0
            _ = |shares|
                lower: f64 = sum_below(shares[:])
                top: usize = place_of_largest(shares[:])
                if shares[top] < bound and lower < bound:
                    increased: f64 = shares[top] + nextafter(bound - lower, -UNREACHABLE)
                    shares[top] <- bound if increased >= bound else nextafter(increased, -UNREACHABLE)
            shares
