# Sums and products of finite nonnegative numbers, each step rounded towards the safe side (THEORY §19, §21.6).
module RoundedSums:
    private:
        # What rounding TOTAL + X to ROUNDED dropped.
        @inline(always)
        def dropped(total: f64, x: f64, rounded: f64) -> f64:
            part = rounded - total
            (total - (rounded - part)) + (x - part)

        def lower_product(a: f64, b: f64) -> f64:
            product = a * b
            nextafter(product, 0.0) if product > 0.0 else 0.0

        def lower_half(x: f64) -> f64:
            half = x * 0.5
            nextafter(half, 0.0) if half + half > x else half

        def upper_product(a: f64, b: f64) -> f64:
            product = a * b
            product if a == 0.0 or b == 0.0 or product == -UNREACHABLE else nextafter(product, -UNREACHABLE)

        def upper_half(x: f64) -> f64:
            half = x * 0.5
            nextafter(half, -UNREACHABLE) if half + half < x else half

    public:
        def upper_add(total: f64, x: f64) -> f64:
            rounded = total + x
            nextafter(rounded, -UNREACHABLE) if dropped(total, x, rounded) > 0.0 else rounded

        def lower_add(total: f64, x: f64) -> f64:
            rounded = total + x
            nextafter(rounded, 0.0) if dropped(total, x, rounded) < 0.0 or rounded == -UNREACHABLE else rounded

        def upper_sum(values: view[f64]) -> f64:
            (upper_add(total, value) for value in values with total: f64 = 0.0)

        def lower_sum(values: view[f64]) -> f64:
            (lower_add(total, value) for value in values with total: f64 = 0.0)

        # Lower bounds for half the sum and the sum of unordered pair products.
        def detection_floors(risks: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            sum, pairs = (lower_add(sum, risk), lower_add(pairs, lower_product(sum, risk)) for risk in risks with sum: f64 = 0.0, pairs: f64 = 0.0)
            [lower_half(sum), pairs]

        def markov_shares(risks: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [upper_half(risk) for risk in risks]

        def combine_shares(shares: view[f64], within: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [upper_add(share, within[place]) for place, share in shares.enumerate()]

        # Half of each item's risk times the sum of all other risks, without subtraction.
        def pair_shares(risks: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            before, after =
                for place in 0..<risks.len |before: darray[f64] = [0.0 for _ in 0..<(risks.len + 1)], after: darray[f64] = [0.0 for _ in 0..<(risks.len + 1)]| -> (before, after):
                    before[place + 1] <- upper_add(before[place], risks[place])
                    after[risks.len - place - 1] <- upper_add(after[risks.len - place], risks[risks.len - place - 1])
            [upper_product(upper_product(risk, upper_add(before[place], after[place + 1])), 0.5) for place, risk in risks.enumerate()]

# The logarithms of what experts gave as weights.
module Observations:
    private:
        # Weights are finite and not negative, and one at least is positive.
        def valid(values: view[f64]) -> bool can[Abort.Panic]:
            (all value in values where value >= 0.0 and value != -UNREACHABLE) and (any value in values where value > 0.0)

        @inline(always)
        def floored(value: f64) -> f64:
            log(value if value > 0.0 else nextafter(0.0, 1.0))

    public:
        # Validate nonnegative finite weights and produce their floored logarithms.
        # An empty result signals an invalid vector (including an all-zero vector).
        def logs(values: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            return [] if not valid(values)
            [floored(value) for value in values]

        def logs_into(values: view[f64], output: mutable view[f64]) -> i64 can[Abort.Panic]:
            return -1 if output.len != values.len or not valid(values)
            for place, value in values.enumerate() |output|:
                output[place] <- floored(value)
            0

# Arities and rows as callers give them.
module FormatSymbols:
    public:
        # Return indices of rows with any unequal values, preserving row order.
        def changed_rows(left: view[f64], right: view[f64], output: mutable view[i64], width: i64) -> i64 can[Abort.Panic]:
            return -1 if width <= 0 or left.len != right.len or left.len.i64() % width != 0 or output.len.i64() < left.len.i64() / width
            for row in 0..<left.len.i64() / width |output, count: i64 = 0| -> count:
                if any place in row * width..<(row + 1) * width where left[place] != right[place]:
                    output[count] <- row
                    count += 1

        # Map arities outside the usable range to its two sentinel boundaries.
        def clamp(symbols: mutable view[i64], length: i64) -> i64 can[Abort.Panic]:
            for place, symbol in symbols.enumerate() |symbols|:
                symbols[place] <- -1 if symbol < -1 else (length if symbol > length else symbol)
            0

        # Reinterpreted unsigned values with the high bit set are above any i64 length.
        def clamp_unsigned(symbols: mutable view[i64], length: i64) -> i64 can[Abort.Panic]:
            for place, symbol in symbols.enumerate() |symbols|:
                symbols[place] <- length if symbol < 0 or symbol > length else symbol
            0

        # Validate the signed integer representation of a nonnegative arity sequence.
        def nonnegative(symbols: view[i64]) -> bool can[Abort.Panic]:
            all symbol in symbols where symbol >= 0

# Whether rows of probabilities, or of their logs, are normalized.
module NormalizedRows:
    private:
        const POSTERIOR_TOLERANCE: f64 = 1.01e-8

        def posterior_row(row: view[f64]) -> bool can[Abort.Panic]:
            total: f64 =
                for value in row |total: f64 = 0.0| -> total:
                    return false if not (value >= 0.0 and value <= 1.0 + POSTERIOR_TOLERANCE)
                    total += value
            total - 1.0 >= -POSTERIOR_TOLERANCE and total - 1.0 <= POSTERIOR_TOLERANCE

        def log_row(row: view[f64], base: view[f64]) -> bool can[Abort.Panic]:
            total: f64 =
                for place, value in row.enumerate() |total: f64 = 0.0| -> total:
                    return false if not (value <= 0.0) or (base[place] == UNREACHABLE and value != UNREACHABLE)
                    total += exp(value)
            total >= 1.0 - 9.0e-13 and total <= 1.0 + 9.0e-13

    public:
        # Accept only rows comfortably inside the normalization tolerance. A false
        # result asks the caller to run its full validator, including boundary cases.
        def fast(rows: view[f64], base: view[f64]) -> bool can[Abort.Panic]:
            return false if base.len < 1 or base.len > 3 or rows.len % base.len != 0
            all row in 0..<rows.len / base.len where log_row(rows[row * base.len:(row + 1) * base.len], base)

        # Detect invalid posterior rows without claiming a floating-point error bound.
        def posterior(rows: view[f64], width: i64) -> bool can[Abort.Panic]:
            return false if width < 1 or rows.len.i64() % width != 0
            all row in 0..<rows.len.i64() / width where posterior_row(rows[row * width:(row + 1) * width])
