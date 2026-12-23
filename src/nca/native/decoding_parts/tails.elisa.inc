# Masses off a reference sequence and the bound S^j / j! on what lies at least j changes away from it (THEORY §23.2).
struct TailMass:
    # The log of S, all rows' weight off the reference, and the sum of the logs of max(1, row weight).
    log_off: f64
    log_scale: f64

module FormatTail:
    private:
        # A sum of logs of row weights with what rounding has dropped so far.
        struct TailScale:
            total: f64
            correction: f64

        @inline(always)
        def add_scale(scale: TailScale, excess: f64) -> TailScale:
            adjusted = excess - scale.correction
            next = scale.total + adjusted
            TailScale{total: next, correction: (next - scale.total) - adjusted}

        # Sum off-reference masses and log(max(1, row mass)) without cancellation.
        @inline(always)
        def of_rows(log_probs: view[f64], reference: view[i64], width: i64) -> TailMass can[Abort.Panic]:
            requires width > 0 and log_probs.len.i64() == reference.len.i64() * width
            # A singleton has no alternative and needs no logarithmic reduction.
            if width == 1:
                scale =
                    for value in log_probs |scale: TailScale = TailScale{total: 0.0, correction: 0.0}| -> scale:
                        scale <- add_scale(scale, value if value > 0.0 else 0.0)
                return TailMass{log_off: UNREACHABLE, log_scale: scale.total}
            off, scale =
                for k, selected in reference.enumerate() |off: f64 = UNREACHABLE, scale: TailScale = TailScale{total: 0.0, correction: 0.0}| -> (off, scale):
                    row =
                        weights = log_probs[k.i64() * width:(k.i64() + 1) * width]
                        other = LogWeights::excluding(weights, selected.usize())
                        off <- LogWeights::add(off, other)
                        LogWeights::add(weights[selected], other)
                    scale <- add_scale(scale, row if row > 0.0 else 0.0)
            TailMass{log_off: off, log_scale: scale.total}

        def names_classes(reference: view[i64], width: i64) -> bool can[Abort.Panic]:
            all selected in reference where selected >= 0 and selected < width

        def combined(blocks: view[f64]) -> TailMass can[Abort.Panic]:
            total, scale =
                for block in 0..<(blocks.len / 2) |total: f64 = UNREACHABLE, scale: TailScale = TailScale{total: 0.0, correction: 0.0}| -> (total, scale):
                    total <- LogWeights::add(total, blocks[block * 2])
                    scale <- add_scale(scale, blocks[block * 2 + 1])
            TailMass{log_off: total, log_scale: scale.total}

    public:
        # Null where the arrays do not belong together or a reference names no class.
        def summary(log_probs: view[f64], reference: view[i64]) -> TailMass? can[Abort.Panic]:
            if reference.len == 0:
                return null if log_probs.len != 0
                return TailMass{log_off: UNREACHABLE, log_scale: 0.0}
            return null if log_probs.len == 0 or log_probs.len % reference.len != 0
            return null if not names_classes(reference, (log_probs.len / reference.len).i64())
            of_rows(log_probs, reference, (log_probs.len / reference.len).i64())

        # The rows of one block, chosen so that changing one row costs about as much in its block as over the blocks.
        def block_size(length: i64, width: i64) -> i64:
            requires length > 0 and width > 0
            each: i64 = length / width if length > width else 1
            1 + (root + 1 for _ in 0..<each while (root + 1) * (root + 1) <= each with root: i64 = 0)

        def blocks_for(length: i64, block_size: i64) -> i64:
            requires length > 0 and block_size > 0
            (length - 1) / block_size + 1

        # Refresh the block of one row, or every block for index -1, then combine their summaries.
        # The caller owns a pair of f64 values per block: log off-mass and log scale.
        def block_summary(log_probs: view[f64], reference: view[i64], blocks: mutable view[f64], block_size: i64, index: i64) -> TailMass? can[Abort.Panic]:
            return null if reference.len == 0 or block_size <= 0 or index < -1 or index >= reference.len.i64() or log_probs.len == 0 or log_probs.len % reference.len != 0
            return null if blocks.len.i64() / 2 != blocks_for(reference.len.i64(), block_size) or blocks.len % 2 != 0
            _ = |blocks|
                width: i64 = (log_probs.len / reference.len).i64()
                first: i64 = 0 if index == -1 else index / block_size
                last: i64 = blocks.len.i64() / 2 - 1 if index == -1 else first
                # Check every affected reference before publishing the first block.
                return null if not names_classes(reference[first * block_size:end_of(reference, block_size, last)], width)
                for block in first..=last |blocks|:
                    mass: TailMass = of_rows(log_probs[block * block_size * width:end_of(reference, block_size, block) * width], reference[block * block_size:end_of(reference, block_size, block)], width)
                    blocks[block * 2] <- mass.log_off
                    blocks[block * 2 + 1] <- mass.log_scale
            combined(blocks)

        # The mass off a reference, summed in blocks as a cursor keeps it, so that both decide alike.
        def of_sequence(rows: ReadRows, reference: view[i64]) -> TailMass? can[Memory.Allocate, Abort.Panic]:
            requires reference.len > 0 and rows.alphabet.len > 0
            size: i64 = block_size(reference.len.i64(), SequenceRows::width(rows))
            blocks: mutable darray[f64] = [0.0 for _ in 0..<(2 * blocks_for(reference.len.i64(), size))]
            block_summary(rows.weights, reference, blocks[:], size, -1)

        # The log of C * S^j / j!, which bounds the weight at least CHANGES positions from the reference. Not a number
        # where finite terms have no finite sum.
        def log_bound(mass: TailMass, changes: i64) -> f64 can[Abort.Panic]:
            return UNREACHABLE if mass.log_off == UNREACHABLE
            finite_sum(changes.f64() * mass.log_off - log_factorial(changes) + mass.log_scale)

        # The least number of changes whose bound is at most LOG_SLACK, or one more than LENGTH, beyond which the tail
        # is empty. -1 where a bound is not finite.
        def initial_changes(mass: TailMass, log_slack: f64, length: i64) -> i64 can[Abort.Panic]:
            # Reserve a representable sentinel for a tail beyond the final position.
            return -1 if length < 0 or length == 9223372036854775807
            return 1 if mass.log_off == UNREACHABLE or length == 0
            return -1 if not finite(mass.log_off + mass.log_scale)
            return 1 if log_bound(mass, 1) <= log_slack
            # Above a threshold below one, C*S^j/j! is first increasing and then
            # decreasing. Since j=1 failed, its qualifying indices form a suffix.
            for _ in 0..<64 |low: i64 = 1, high: i64 = length + 1|:
                return high if high - low <= 1
                middle: i64 = low + (high - low) / 2
                bound: f64 = log_bound(mass, middle)
                return -1 if bound != bound
                low, high <- (low, middle) if bound <= log_slack else (middle, high)
            length + 1

    private:
        # Where the rows of a block end.
        def end_of(reference: view[i64], block_size: i64, block: i64) -> i64:
            reference.len.i64() if (block + 1) * block_size > reference.len.i64() else (block + 1) * block_size

        # log(count!) by Lanczos' approximation with 13 terms. The steps are those of Python's `math.lgamma`, fused
        # as compilers fuse them on ARM, so that both choose the same band.
        def log_factorial(count: i64) -> f64 can[Abort.Panic]:
            requires count < 9223372036854775807
            return 0.0 if count <= 1
            x: f64 = (count + 1).f64()
            fma(x - 0.5, log(x + LANCZOS_G - 0.5) - 1.0, log(lanczos_sum(x)) - LANCZOS_G)

        const LANCZOS_G: f64 = 6.024680040776729583740234375

        def lanczos_sum(x: f64) -> f64 can[Abort.Panic]:
            above, below =
                numerators: f64[13] = [23531376880.410759688572007674451636754734846804940, 42919803642.649098768957899047001988850926355848959, 35711959237.355668049440185451547166705960488635843, 17921034426.037209699919755754458931112671403265390, 6039542586.3520280050642916443072979210699388420708, 1439720407.3117216736632230727949123939715485786372, 248874557.86205415651146038641322942321632125127801, 31426415.585400194380614231628318205362874684987640, 2876370.6289353724412254090516208496135991145378768, 186056.26539522349504029498971604569928220784236328, 8071.6720023658162106380029022722506138218516325024, 210.82427775157934587250973392071336271166969580291, 2.5066282746310002701649081771338373386264310793408]
                denominators: f64[13] = [0.0, 39916800.0, 120543840.0, 150917976.0, 105258076.0, 45995730.0, 13339535.0, 2637558.0, 357423.0, 32670.0, 1925.0, 66.0, 1.0]
                for term in 0..<13 |above: f64 = 0.0, below: f64 = 0.0| -> (above, below):
                    # Large arguments go through 1 / x, small ones through x, so that no power overflows.
                    if x < 5.0:
                        above <- fma(above, x, numerators[12 - term])
                        below <- fma(below, x, denominators[12 - term])
                    else:
                        above <- above / x + numerators[term]
                        below <- below / x + denominators[term]
            above / below
