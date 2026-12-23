# A band of counter values around a reference sequence (THEORY §23.2-23.3): within `half` of `centre` before each
# position, which holds every sequence that differs from the reference in fewer than `changes` places.
struct BandShape:
    centre: darray[i64]
    # The largest arity, which is how far one change can move the counter.
    reach: i64
    # From this half-width on the band holds every state a sequence can pass.
    cover: i64

struct BandLimits:
    low: darray[i64]
    high: darray[i64]

# The most probable sequence in a band, its risk with all weight outside the band counted against it, and whether no
# sequence outside can weigh more.
struct BandAnswer:
    arities: darray[i64]
    risk: f64
    exact: bool
    changes: i64
    half: i64

module BandShapes:
    private:
        def larger(a: i64, b: i64) -> i64:
            a if a > b else b

        def smaller(a: i64, b: i64) -> i64:
            a if a < b else b

    public:
        # Beyond this, sums of arities along a sequence could leave the range of whole numbers.
        const LargestArity: i64 = 2147483647

        # The largest counter value and half-width a caller may ask for.
        const Widest: i64 = 1152921504606846976

        # The likeliest class at each position, the first where several are.
        def reference(rows: ReadRows) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            Decisions::row_argmax(rows.weights, SequenceRows::width(rows))

        def around(rows: ReadRows, reference: view[i64]) -> BandShape can[Memory.Allocate, Abort.Panic]:
            centre: darray[i64] =
                for k, column in reference.enumerate() |centre: darray[i64] = [1 for _ in 0..<(reference.len + 1)]| -> centre:
                    centre[k + 1] <- centre[k] + rows.alphabet[column] - 1
            cover: i64 =
                for k, value in centre.enumerate() |cover: i64 = 0| -> cover:
                    cover <- larger(cover, larger(value, reference.len.i64() - k.i64() - value))
            BandShape{centre: centre, reach: (
                larger(reach, arity) for arity in rows.alphabet with reach: i64 = 0), cover: cover}

        # Which states the band admits before each position, among those from which the sequence can still end and
        # which it can have reached.
        def limits(centre: view[i64], half: i64, reach: i64) -> BandLimits can[Memory.Allocate, Abort.Panic]:
            length: i64 = centre.len.i64() - 1
            growth: i64 = reach - 1 if reach > 1 else 0
            BandLimits{low: [larger(0, smaller(length - k.i64() + 1, value - half)) for k, value in centre.enumerate()], high: [larger(-1, smaller(smaller(length - k.i64(), value + half), 1 + k.i64() * growth)) for k, value in centre.enumerate()]}

        # Whether rows hold log probabilities whose sum is at most one.
        def probable(rows: ReadRows) -> bool can[Abort.Panic]:
            all k in 0..<SequenceRows::length(rows) where probable_row(rows.weights[k * SequenceRows::width(rows):(k + 1) * SequenceRows::width(rows)])

        def probable_row(row: view[f64]) -> bool can[Abort.Panic]:
            total: f64 =
                for value in row |total: f64 = 0.0| -> total:
                    return false if not (value <= 0.0)
                    total += exp(value)
            total <= 1.0 + 1.0e-12

# How many changes from a reference a band excludes at least, and a bound on the weight of what has as many.
struct ExcludedChanges:
    changes: i64
    weight: f64

module BandDecoder:
    private:
        # The answer that the band of fewer than CHANGES changes gives, or null where the weight inside it is not
        # enough against the bound LOG_TAIL on the rest.
        def within(rows: ReadRows, shape: BandShape&, log_tail: f64, slack: f64, changes: i64) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            half: i64 = shape.reach * (changes - 1)
            found: BandPass =
                limits: BandLimits = BandShapes::limits(shape.centre[:], half, shape.reach)
                get (try BandedFormat::passed(rows, limits.low[:], limits.high[:])) else return null
            return null if log_tail > log(slack) + found.log_z
            risk: f64 = try settled_risk(rows, found.arities[:], found.log_x, LogWeights::add(found.log_z, log_tail))
            BandAnswer{arities: found.arities, risk: risk, exact: found.log_x >= log_tail, changes: changes, half: half}

        # The fewest changes to begin with.
        def initial(mass: TailMass, slack: f64, length: i64) -> i64 error[DecodingError] can[Abort.Panic]:
            changes: i64 = FormatTail::initial_changes(mass, log(slack), length)
            raise DecodingError.Overflow if changes < 0
            changes

    public:
        # The log of a bound on the weight of what differs from the reference in at least CHANGES places and lies
        # outside the band.
        def tail_weight(mass: TailMass, shape: BandShape&, changes: i64, length: i64) -> f64 error[DecodingError] can[Abort.Panic]:
            return UNREACHABLE if shape.reach * (changes - 1) >= shape.cover or changes > length
            log_tail: f64 = FormatTail::log_bound(mass, changes)
            raise DecodingError.Overflow if log_tail != log_tail
            log_tail

        # The risk of SELECTED from its log weight and a bound on all weight, or summed anew where the two are too
        # close to tell apart.
        def settled_risk(rows: ReadRows, selected: view[i64], log_weight: f64, log_upper: f64) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            risk: f64 = try SequenceRisk::from_log_weight(log_weight, log_upper)
            return try SequenceRisk::of_counted(rows, selected) if risk == 0.0
            risk

        # The fewest changes from REFERENCE that carry at most SLACK of the weight, or one more than there are rows, where
        # nothing is left. A bound too small for a number above zero is the least such number. This is no bound on rounding.
        def excluded(rows: ReadRows, reference: view[i64], slack: f64) -> ExcludedChanges error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if not (slack > 0.0 and slack < 1.0) or not BandShapes::probable(rows)
            return ExcludedChanges{changes: 1, weight: 0.0} if reference.len == 0
            changes, log_tail =
                mass: TailMass = get FormatTail::of_sequence(rows, reference) else raise DecodingError.Shape
                changes: i64 = try initial(mass, slack, reference.len.i64())
                (changes, FormatTail::log_bound(mass, changes) if changes <= reference.len.i64() else UNREACHABLE)
            raise DecodingError.Overflow if log_tail != log_tail
            ExcludedChanges{changes: changes, weight: exp(log_tail) if log_tail == UNREACHABLE or exp(log_tail) > 0.0 else nextafter(0.0, 1.0)}

        # Decode within a band that widens until what lies outside is at most SLACK times the weight inside. Null where
        # no prefix term has any weight. Rows must hold log probabilities over distinct arities.
        def decoded(rows: ReadRows, slack: f64) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if not (slack > 0.0 and slack < 1.0) or not BandShapes::probable(rows) or any arity in rows.alphabet where arity > BandShapes::LargestArity
            return null if rows.weights.len == 0
            shape, mass =
                reference: darray[i64] = BandShapes::reference(rows)
                mass: TailMass = get FormatTail::of_sequence(rows, reference[:]) else raise DecodingError.Shape
                (BandShapes::around(rows, reference[:]), mass)
            for changes in (try initial(mass, slack, SequenceRows::length(rows)))..<(SequenceRows::length(rows) + 2) |answer: BandAnswer? = null| -> answer:
                log_tail: f64 = try tail_weight(mass, &shape, changes, SequenceRows::length(rows))
                answer <- try within(rows, &shape, log_tail, slack, changes)
                break if answer != null or log_tail == UNREACHABLE
