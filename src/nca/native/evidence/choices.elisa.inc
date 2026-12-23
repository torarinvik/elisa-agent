"""
Choices that evidence makes among experts, answers and tests (THEORY §30, §31.7, §33.3, §36, §38, §39, §41, §65). Experts,
answers, rules and outcomes are the caller's numbers.
"""
include "std:elisacore_rng.elisa"
include "./decisions.elisa.inc"
include "estimation/exact_sum.elisa"

# What stands beside a challenger that takes an incumbent's place: how many cases only it got right, and only the other.
struct Exchange:
    incumbent: i64
    challenger: i64
    wins: i64
    losses: i64
    chance: f64
    level: f64

struct Exchanges:
    made: mutable darray[Exchange]
    # The experts in their new order.
    order: mutable darray[i64]

struct Charged:
    expert: i64
    total: mutable f64

# An answer some alternatives lead to, and the chance that these give it.
struct Supported:
    answer: i64
    support: mutable f64

struct Chosen:
    # The answer, or -1 where its bound is too high; the bound; and how many alternatives there were.
    answer: i64
    bound: f64
    alternatives: i64

struct Ranked:
    number: f64
    place: usize

module ExpertChoices:
    private:
        def before(left: Ranked, right: Ranked) -> bool:
            left.number > right.number or (left.number == right.number and left.place < right.place)

        def has_outcomes(starts: view[i64], expert: usize) -> bool can[Abort.Panic]:
            starts[expert] >= 0

        # The later experts with the first one's contract that were evaluated.
        def challengers(contracts: view[i64], starts: view[i64], order: view[i64], first: usize) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            [place for place in first + 1..<order.len if contracts[order[place]] == contracts[order[first]] and has_outcomes(starts, order[place].usize())]

        def outcomes_of(starts: view[i64], lengths: view[i64], outcomes: view[u8], expert: i64) -> view[u8] can[Abort.Panic]:
            outcomes[starts[expert].usize():(starts[expert] + lengths[expert]).usize()]

        def tested(starts: view[i64], lengths: view[i64], outcomes: view[u8], order: view[i64], first: usize, rivals: view[usize], level: f64) -> Promoted error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if any place in rivals where lengths[order[place]] != lengths[order[first]]
            found: darray[u8] =
                for place in rivals |found: darray[u8] = []| -> found:
                    found.extend(outcomes_of(starts, lengths, outcomes, order[place]))
            # With no case there is nothing to tell them apart.
            return Promoted{challenger: null, counts: PairedCounts{wins: 0, losses: 0}, chance: 1.0, level: level} if lengths[order[first]] == 0
            try EvidenceDecisions::promotion(outcomes_of(starts, lengths, outcomes, order[first]), found[:], level)

    public:
        # Of the experts with one contract the first is the incumbent. The best challenger that the outcomes support takes
        # its place. An expert whose start is -1 was not evaluated.
        def exchanged(contracts: view[i64], starts: view[i64], lengths: view[i64], outcomes: view[u8], level: f64) -> Exchanges error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if starts.len != contracts.len or lengths.len != contracts.len or (any expert in 0..<starts.len where has_outcomes(starts, expert) and (lengths[expert] < 0 or starts[expert] + lengths[expert] > outcomes.len.i64()))
            for first in 0..<contracts.len |found: Exchanges = Exchanges{made: [], order: [expert.i64() for expert in 0..<contracts.len]}, decided: set[i64] = {}| -> found:
                incumbent: i64 = found.order[first]
                continue if decided.contains(contracts[incumbent])
                decided.add(contracts[incumbent])
                continue if not has_outcomes(starts, incumbent.usize())
                rivals: darray[usize] = challengers(contracts, starts, found.order[:], first)
                continue if rivals.count == 0
                best: Promoted = try tested(starts, lengths, outcomes, found.order[:], first, rivals[:], level)
                if best.challenger is chosen:
                    found.order[first] <- found.order[rivals[chosen]]
                    found.made.push(Exchange{incumbent: incumbent, challenger: found.order[first], wins: best.counts.wins.i64(), losses: best.counts.losses.i64(), chance: best.chance, level: best.level})
                    found.order[rivals[chosen]] <- incumbent

        # Each expert's total charge, the greatest first and of equals the one met first.
        def hotspots(experts: view[i64], reports: view[f64]) -> darray[Charged] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if reports.len != experts.len
            totals: darray[Charged] =
                for row, expert in experts.enumerate() |totals: darray[Charged] = [], places: dict[i64, usize] = {}| -> totals:
                    if not places.contains(expert):
                        places <- places.put(expert, totals.count)
                        totals.push(Charged{expert: expert, total: 0.0})
                    place: usize = get places[expert] else 0
                    totals[place].total <- totals[place].total + reports[row]
            sums: darray[f64] = [charged.total for charged in totals]
            [totals[place] for place in greatest_first(sums[:])]

        # The places of numbers, the greatest first and equals in the order they came.
        def greatest_first(numbers: view[f64]) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            rows: mutable darray[Ranked] = [Ranked{number: number, place: place} for place, number in numbers.enumerate()]
            sort[Ranked](rows, before)
            [row.place for row in rows]

        # Keep each of COUNT with chance RATE, by the draws of Python's generator in this state.
        def sampled(state: view[u32], rate: f64, count: usize) -> darray[u8] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Setting if state.len != MT_N + 1 or state[MT_N] > MT_N.u32() or not (rate >= 0.0 and rate <= 1.0)
            generator: mutable MT19937 =
                for index in 0..<MT_N |generator: MT19937 = MT19937{mt: [], mti: state[MT_N].usize()}| -> generator:
                    generator.mt[index] <- state[index]
            [1.u8() if mt_random_res53(&generator) < rate else 0.u8() for _ in 0..<count]

module AnswerChoices:
    private:
        def certain(charge: f64) -> f64:
            # A charge that is nothing certain is given as a negative one.
            return 1.0 if charge < 0.0 or charge >= 1.0
            charge

        def supported(answers: view[i64], weights: view[f64], charges: view[f64]) -> darray[Supported] can[Memory.Allocate, Abort.Panic]:
            for place, answer in answers.enumerate() |found: darray[Supported] = []| -> found:
                known: usize? = place_of(found[:], answer)
                if known is row:
                    found[row].support <- found[row].support + weights[place] * (1.0 - certain(charges[place]))
                else:
                    found.push(Supported{answer: answer, support: 0.0 + weights[place] * (1.0 - certain(charges[place]))})

        def place_of(found: view[Supported], answer: i64) -> usize? can[Abort.Panic]:
            for place, row in found.enumerate():
                return place if row.answer == answer
            null

    public:
        # The answer that most of a case's alternatives support, if its bound is at most LIMIT. ENDS says where each
        # case's alternatives end; CHARGES are what the routes to them were charged, and BEFORE what each case was
        # charged before it had alternatives. A negative charge is one that nothing bounds.
        def over_alternatives(ends: view[i64], answers: view[i64], weights: view[f64], charges: view[f64], before: view[f64], limit: f64) -> darray[Chosen] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if before.len != ends.len or weights.len != answers.len or charges.len != answers.len
            for case, stop in ends.enumerate() |chosen: darray[Chosen] = [], first: usize = 0| -> chosen:
                raise EvidenceError.Shape if stop < first.i64() or stop > answers.len.i64()
                chosen.push(best_of(supported(answers[first:stop.usize()], weights[first:stop.usize()], charges[first:stop.usize()])[:], before[case], stop - first.i64(), limit))
                first <- stop.usize()

        # An accepted answer by the bound its verifier gives it; a refused one has none.
        def verified(accepted: view[u8], charges: view[f64], rates: VerifierRates, limit: f64) -> darray[Chosen] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if charges.len != accepted.len
            [judged(case.i64(), EvidenceDecisions::verified_risk(certain(charges[case]), rates), limit) if accepted[case] != 0 else Chosen{answer: -1, bound: 1.0, alternatives: 1} for case in 0..<accepted.len]

        # The answer most routes gave and how many did, or -1 where no more than half of ROUTES agree.
        def majority(answers: view[i64], routes: i64) -> (answer: i64, agreeing: i64) can[Memory.Allocate, Abort.Panic]:
            best: Supported =
                counts: darray[Supported] =
                    ones: darray[f64] = [1.0 for _ in answers]
                    nothing: darray[f64] = [0.0 for _ in answers]
                    supported(answers, ones[:], nothing[:])
                (row if row.support > best.support else best for row in counts with best: Supported = Supported{answer: -1, support: 0.0})
            (best.answer, best.support.i64()) if 2.0 * best.support > routes.f64() else (-1, 0)

        # A lower bound on how often each rank's candidate is right in each stratum, all holding but for a chance of LEVEL:
        # RANKS of them for each stratum. RIGHT has RANKS flags a case, and strata are numbered from nought.
        def tabled(strata: view[i64], right: view[u8], ranks: usize, level: f64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if right.len != strata.len * ranks or (any stratum in strata where stratum < 0 or stratum >= strata.len.i64())
            count: usize = (stratum.usize() + 1 if stratum.usize() + 1 > count else count for stratum in strata with count: usize = 0)
            return [] if count * ranks == 0
            share: f64 = level / (count * ranks).f64()
            raise EvidenceError.Setting if not (share > 0.0 and share < 1.0)
            cases, wrong =
                for case, stratum in strata.enumerate() |cases: darray[u64] = [0 for _ in 0..<count], wrong: darray[u64] = [0 for _ in 0..<count * ranks]| -> (cases, wrong):
                    cases[stratum] <- cases[stratum] + 1
                    for rank in 0..<ranks |wrong|:
                        wrong[ranks * stratum.usize() + rank] <- wrong[ranks * stratum.usize() + rank] + (1 if right[ranks * case + rank] == 0 else 0)
            [1.0 - EvidenceDecisions::failure_rate(wrong[cell], cases[cell / ranks], share) for cell in 0..<count * ranks]

    private:
        def judged(answer: i64, bound: f64, limit: f64) -> Chosen:
            Chosen{answer: answer if bound <= limit else -1, bound: bound, alternatives: 1}

        def best_of(found: view[Supported], before: f64, alternatives: i64, limit: f64) -> Chosen can[Abort.Panic]:
            best: Supported = (row if best.answer < 0 or row.support > best.support else best for row in found with best: Supported = Supported{answer: -1, support: 0.0})
            bound: f64 = certain(before) + 1.0 - best.support
            Chosen{answer: best.answer if (bound if bound < 1.0 else 1.0) <= limit else -1, bound: bound if bound < 1.0 else 1.0, alternatives: alternatives}

# Rules give every test an outcome. OUTCOMES has a row for each rule and a column for each test.
module TestChoices:
    private:
        def distribution(chances: view[f64]) -> bool can[Abort.Panic]:
            total: f64 = ExactSum::of(chances)
            (all chance in chances where chance >= 0.0 and chance - chance == 0.0) and fabs(total - 1.0) <= 1.0e-9 * (fabs(total) if fabs(total) > 1.0 else 1.0)

        # How many rules share the outcome that most of them give a test.
        def largest_part(outcomes: view[i64], tests: usize, test: usize) -> i64 can[Memory.Allocate, Abort.Panic]:
            column: darray[i64] = [outcomes[row * tests + test] for row in 0..<outcomes.len / tests]
            for outcome in column |largest: i64 = 0, counts: dict[i64, i64] = {}| -> largest:
                count: i64 = 1 + (get counts[outcome] else 0)
                counts <- counts.put(outcome, count)
                largest <- count if count > largest else largest

    public:
        # Which rules give every test the outcome it showed.
        def fitting(outcomes: view[i64], shown: view[i64]) -> darray[u8] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if shown.len == 0 or outcomes.len % shown.len != 0
            [1.u8() if (all test in 0..<shown.len where outcomes[row * shown.len + test] == shown[test]) else 0.u8() for row in 0..<outcomes.len / shown.len]

        # The test whose largest part of the rules is smallest, the first of equals, or -1 where none tells two apart.
        def splitting(outcomes: view[i64], tests: usize) -> i64 error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            return -1 if tests == 0
            raise EvidenceError.Shape if outcomes.len % tests != 0
            for test in 0..<tests |best: i64 = -1, least: i64 = (outcomes.len / tests).i64()| -> best:
                part: i64 = largest_part(outcomes, tests, test)
                best, least <- (test.i64(), part) if part < least else (best, least)

        # What each outcome of a test leaves of a belief: its chance and then every hypothesis's, a row for each outcome
        # that can come. LIKELIHOODS has a row for each hypothesis.
        def posteriors(prior: view[f64], likelihoods: view[f64], outcomes: usize) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if likelihoods.len != prior.len * outcomes
            raise EvidenceError.Setting if not distribution(prior) or (any row in 0..<prior.len where not distribution(likelihoods[outcomes * row:outcomes * (row + 1)]))
            for outcome in 0..<outcomes |rows: darray[f64] = []| -> rows:
                joint: darray[f64] = [prior[row] * likelihoods[outcomes * row + outcome] for row in 0..<prior.len]
                chance: f64 = ExactSum::of(joint[:])
                if chance != 0.0:
                    rows.push(chance)
                    for part in joint |rows|:
                        rows.push(part / chance)

        # What a test is worth over OPPORTUNITIES later choices, whose best is worth BEFORE now and AFTER once an outcome of
        # these CHANCES is seen.
        def gain(chances: view[f64], after: view[f64], before: f64, opportunities: f64, price: f64) -> f64 error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if after.len != chances.len
            gains: darray[f64] = [chances[place] * (after[place] - before) for place in 0..<chances.len]
            opportunities * ExactSum::of(gains[:]) - price
