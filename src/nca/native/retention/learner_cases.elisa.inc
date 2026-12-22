# Keeping, screening and evicting a learner's cases.
include "./learner.elisa.inc"
include "../evidence/sign_test.elisa.inc"

# How a case comes: with no known outcome, or with a trusted earlier version's.
enum CaseStanding:
    Experience
    Failed
    Passed

# What a screening found: how many pairs of its cases no single rule can both answer, and the
# least number that refutes every rule, or -1 where these many cases can refute none.
struct Screened:
    refuted: bool
    pairs: i64
    threshold: i64

struct Evicted:
    removed: i64
    freed: i64
    # Named cases left in place, being evidence.
    kept: i64

extend SignTests:
    public:
        # The least r with C(cases, r) × tolerance^r at most confidence / ((index + 1)(index + 2)), decided
        # exactly, or -1 where no r up to half the cases has it (THEORY §20.16).
        def contradictions_needed(cases: u64, tolerance: f64, confidence: f64, index: u64) -> i64 can[Abort.Panic, Memory.Allocate]:
            requires tolerance > 0.0 and tolerance < 1.0 and confidence > 0.0 and confidence < 1.0
            for count in 1.u64()..<cases / 2 + 1 |term: mutable BigInt = bigint_from_u64(1), needed: mutable i64 = -1| -> needed:
                _ = |term|
                    bigint_mul_small_assign(&term, cases - count + 1)
                    _ = bigint_divmod_small_assign(&term, count)
                scaled: BigInt = powered(Dyadics::taken_apart(tolerance).digits, count) * term
                if not (level_above(Dyadics::taken_apart(confidence), Dyadics::taken_apart(tolerance).exponent * count.i64()) < shared(scaled, Dyadics::taken_apart(tolerance).exponent * count.i64() - Dyadics::taken_apart(confidence).exponent, index)):
                    needed <- count.i64()
                    break

    private:
        def powered(base: u64, exponent: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            for _ in 0..<exponent |power: mutable BigInt = bigint_from_u64(1)| -> power:
                bigint_mul_small_assign(&power, base)

        # The two sides of the comparison, both times the same power of two.
        def level_above(level: Dyadic, exponent: i64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            Dyadics::raised(bigint_from_u64(level.digits), above_zero(level.exponent - exponent))

        def shared(term: BigInt, exponent: i64, index: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            Dyadics::raised(term * bigint_from_u64(index + 1) * bigint_from_u64(index + 2), above_zero(exponent))

module LearnerCases:
    private:
        def added(pool: mutable CasePool&, number: i64, route: i64, input: view[u8], label: view[u8], right: bool) -> void can[Memory.Allocate, Abort.Panic]:
            pool.numbers.push(number)
            pool.owners.push(route)
            pool.inputs.extend(input)
            pool.input_ends.push(pool.inputs.count.i64())
            pool.labels.extend(label)
            pool.label_ends.push(pool.labels.count.i64())
            pool.baseline.push(1.u8() if right else 0.u8())

        def same(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            left.len == right.len and (all index in 0..<left.len where left[index] == right[index])

        # The route's first COUNT cases numbered from FIRST on.
        def fresh(pool: CasePool&, route: i64, first: i64, count: usize) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<pool.numbers.count |chosen: mutable darray[usize] = []| -> chosen:
                break if chosen.count == count
                chosen.push(place) if pool.owners[place] == route and pool.numbers[place] >= first

        # The first of CHOSEN before POSITION, not yet in a pair, whose input is the same and whose label is not.
        def opposite(pool: CasePool&, chosen: view[usize], paired: view[bool], position: usize) -> usize? can[Abort.Panic]:
            for earlier in 0..<position |found: mutable usize? = null| -> found:
                if not paired[earlier] and same(LearnerParts::input_of(pool, chosen[earlier]), LearnerParts::input_of(pool, chosen[position])) and not same(LearnerParts::label_of(pool, chosen[earlier]), LearnerParts::label_of(pool, chosen[position])):
                    found <- earlier
                    break

        # Disjoint pairs of cases that ask the same and want different answers. Any rule fails one of each.
        def contradictions(pool: CasePool&, chosen: view[usize]) -> i64 can[Memory.Allocate, Abort.Panic]:
            for position in 0..<chosen.len |paired: mutable darray[bool] = [false for _ in chosen], pairs: mutable i64 = 0| -> pairs:
                if opposite(pool, chosen, paired[:], position) is earlier:
                    paired[earlier] <- true
                    paired[position] <- true
                    pairs <- pairs + 1

        def size_at(pool: CasePool&, place: usize) -> i64 can[Abort.Panic]:
            (LearnerParts::input_of(pool, place).len + LearnerParts::label_of(pool, place).len).i64()

        # Keep the bytes of the cases not GONE, moved to the front.
        def compacted(data: mutable darray[u8]&, ends: mutable darray[i64]&, gone: view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            cases, bytes =
                for place in 0..<gone.len |data, ends, cases: mutable usize = 0, bytes: mutable usize = 0, start: mutable usize = 0| -> (cases, bytes):
                    stop = ends[place].usize()
                    if not gone[place]:
                        for index in start..<stop |data|:
                            data[bytes + index - start] <- data[index]
                        bytes <- bytes + stop - start
                        ends[cases] <- bytes.i64()
                        cases <- cases + 1
                    start <- stop
            data.resize(bytes)
            ends.resize(cases)

        def numbered(values: mutable darray[i64]&, gone: view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            cases =
                for place in 0..<gone.len |values, cases: mutable usize = 0| -> cases:
                    continue if gone[place]
                    values[cases] <- values[place]
                    cases <- cases + 1
            values.resize(cases)

        def flagged(values: mutable darray[u8]&, gone: view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            cases =
                for place in 0..<gone.len |values, cases: mutable usize = 0| -> cases:
                    continue if gone[place]
                    values[cases] <- values[place]
                    cases <- cases + 1
            values.resize(cases)

        def without(pool: mutable CasePool&, gone: view[bool]) -> void can[Memory.Allocate, Abort.Panic]:
            numbered(&pool.numbers, gone)
            numbered(&pool.owners, gone)
            compacted(&pool.inputs, &pool.input_ends, gone)
            compacted(&pool.labels, &pool.label_ends, gone)
            flagged(&pool.baseline, gone)

        # Which cases an eviction takes, and what it leaves.
        struct Chosen:
            experience: darray[bool]
            evidence: darray[bool]
            counts: Evicted

        def oldest(learner: RetainedLearner&, needed: i64) -> Chosen can[Memory.Allocate, Abort.Panic]:
            for place in 0..<learner.experience.numbers.count |experience: mutable darray[bool] = [false for _ in learner.experience.numbers], counts: mutable Evicted = Evicted{removed: 0, freed: 0, kept: 0}| -> Chosen{experience: experience, evidence: [false for _ in learner.evidence.numbers], counts: counts}:
                break if needed >= 0 and counts.freed >= needed
                experience[place] <- true
                counts <- Evicted{removed: counts.removed + 1, freed: counts.freed + size_at(&learner.experience, place), kept: 0}

        def named(learner: RetainedLearner&, cases: view[i64], needed: i64, forced: bool) -> Chosen error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Unknown if any number in cases where LearnerParts::place_of(&learner.experience, number) == null and LearnerParts::place_of(&learner.evidence, number) == null
            for number in cases |experience: mutable darray[bool] = [false for _ in learner.experience.numbers], evidence: mutable darray[bool] = [false for _ in learner.evidence.numbers], met: mutable darray[bool] = [false for _ in learner.evidence.numbers], counts: mutable Evicted = Evicted{removed: 0, freed: 0, kept: 0}| -> Chosen{experience: experience, evidence: evidence, counts: counts}:
                break if needed >= 0 and counts.freed >= needed
                if LearnerParts::place_of(&learner.experience, number) is place:
                    counts <- counts if experience[place] else Evicted{removed: counts.removed + 1, freed: counts.freed + size_at(&learner.experience, place), kept: counts.kept}
                    experience[place] <- true
                elif LearnerParts::place_of(&learner.evidence, number) is place:
                    continue if met[place]
                    met[place] <- true
                    counts <- Evicted{removed: counts.removed + 1, freed: counts.freed + size_at(&learner.evidence, place), kept: counts.kept} if forced else Evicted{removed: counts.removed, freed: counts.freed, kept: counts.kept + 1}
                    evidence[place] <- forced

        def taken(learner: RetainedLearner&, cases: view[i64], needed: i64, forced: bool) -> Chosen error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            return oldest(learner, needed) if cases.len == 0
            try named(learner, cases, needed, forced)

    public:
        # Keep a case and give its number. Numbers grow and are never used again.
        def recorded(learner: mutable RetainedLearner&, route: i64, input: view[u8], label: view[u8], standing: CaseStanding) -> i64 error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Unknown if not LearnerParts::is_route(&learner.routes, route)
            raise LearnerError.Shape if input.len == 0 or label.len == 0
            raise LearnerError.Full if input.len.i64() > learner.settings.case_bytes or label.len.i64() > learner.settings.case_bytes - input.len.i64() - LearnerParts::held(&learner.evidence) - LearnerParts::held(&learner.experience)
            number = learner.progress.cases
            match standing:
                CaseStanding.Experience:
                    added(&learner.experience, number, route, input, label, false)
                _:
                    added(&learner.evidence, number, route, input, label, standing == CaseStanding.Passed)
                    learner.known.push(0)
                    learner.outcomes.push(0)
                    learner.routes.lost[route] <- learner.routes.lost[route] - 1 if learner.routes.lost[route] > 0 else 0
            learner.progress.cases <- number + 1
            number

        # Whether COUNT cases of a route that no screening saw before refute every fixed rule from
        # inputs to labels that errs with at most chance TOLERANCE. The cases must be independent
        # draws from use. Each screening spends its own share of the learner's `screening` chance.
        # A judge may accept several labels, so a judged route cannot be screened by its labels.
        def screened(learner: mutable RetainedLearner&, route: i64, count: i64, tolerance: f64) -> Screened error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Unknown if not LearnerParts::is_route(&learner.routes, route)
            raise LearnerError.Setting if count < 2 or not (tolerance > 0.0 and tolerance < 1.0) or learner.routes.places[2 * route + 1] >= 0
            chosen: darray[usize] = fresh(&learner.experience, route, learner.routes.screened[route], count.usize())
            raise LearnerError.Few if chosen.count < count.usize()
            learner.routes.screened[route] <- learner.experience.numbers[chosen[chosen.count - 1]] + 1
            learner.progress.screenings <- learner.progress.screenings + 1
            pairs = contradictions(&learner.experience, chosen[:])
            threshold = SignTests::contradictions_needed(count.u64(), tolerance, learner.settings.screening, (learner.progress.screenings - 1).u64())
            Screened{refuted: threshold > 0 and pairs >= threshold, pairs: pairs, threshold: threshold}

        # Remove the named cases in turn, or with none named the oldest experience first, until NEEDED
        # bytes are free or, where it is negative, all of them. Evidence goes only if FORCED. LOST
        # receives how much evidence each route lost, which it must replace before it may change.
        def evicted(learner: mutable RetainedLearner&, cases: view[i64], needed: i64, forced: bool, lost: mutable view[i64]) -> Evicted error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Shape if lost.len != learner.routes.lost.count
            chosen: Chosen = try taken(learner, cases, needed, forced)
            for route in 0..<lost.len |lost|:
                lost[route] <- (count + 1 for place in 0..<chosen.evidence.count if chosen.evidence[place] and learner.evidence.owners[place] == route.i64() with count: i64 = 0)
            for route in 0..<lost.len |learner|:
                learner.routes.lost[route] <- learner.routes.lost[route] + lost[route]
            without(&learner.experience, chosen.experience[:])
            without(&learner.evidence, chosen.evidence[:])
            flagged(&learner.known, chosen.evidence[:])
            flagged(&learner.outcomes, chosen.evidence[:])
            chosen.counts
