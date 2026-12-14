"""
An inquiring learner run against a world library with no host in the loop (§54).

Each step the world offers actions, each with the readings of its situation, one code per
probe. The learner reads each offer through its view, takes the one its judgements believe
good by the widest majority, or else a guess avoiding bad majorities, and the world gives
its verdict. The judgement is counted, the view grows by the probes the judgements call for,
and where it grew the counts are made afresh over the new view, as `Inquiry` does with a
single turn, coded readings and plain growth.

A world library exports `nca_world_v1(step, chosen, rows, room) -> i64`. With `chosen`
negative it writes the step's offers into `rows`, each an action number followed by one
code per probe, and returns how many: -1 when the world has ended, or -2 minus the entries
it needs when `room` is short. With `chosen` the index of an offer it returns 1 when that
offer is good, 0 when it is bad and -1 on failure. Action numbers and codes are non-negative.
"""

module InquiryLoop:
    public:
        struct Inquirer:
            probes: usize
            largest: i64
            keep: f64
            odds: bool
            price: f64
            limit: i64

        # What each step chose: the offer's action number and the verdict on it.
        struct ChosenSteps:
            actions: mutable view[i64]
            verdicts: mutable view[u8]

        const WorldEnded: i64 = -1

        # Runs the learner for one step per entry of `steps`, from the first `length` probes
        # of `view` held, and returns how many the view holds at the end; the steps run
        # before the world ended are filled in and their count returned beside it.
        def run(world: void&, settings: Inquirer&, seed: u64, view: mutable view[i64], length: usize, steps: mutable ChosenSteps&) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for step in 0..<steps.verdicts.len |view, steps, held: mutable usize = length, taken: mutable usize = 0, state: mutable Inquiring = fresh(settings, length, seed)| -> (held, taken):
                offers: Offered = try offered(world, step.i64(), settings.probes)
                break if offers.count == 0
                state <- try stepped(world, settings, state, view[0..<held], offers, step, steps)
                held, state <- try grow(settings, state, view, held)
                taken <- step + 1

    # The offers of one step: an action number and a row of codes for each.
    struct Offered:
        count: usize
        actions: darray[i64]
        codes: darray[i64]

    # The learner's judgements, its counts over the view and its scratch.
    struct Inquiring:
        codes: mutable darray[i64]
        actions: mutable darray[i64]
        good: mutable darray[u8]
        numbers: mutable darray[i64]
        counted: mutable RelevanceCounts
        offers: mutable darray[f64]
        scratch: mutable darray[i64]
        random: mutable u64

    # The arrays of RelevanceState's records and class table.
    struct RelevanceCounts:
        alive: mutable darray[u8]
        predicted: mutable darray[u8]
        contradicted: mutable darray[i64]
        right: mutable darray[i64]
        weight: mutable darray[f64]
        keys: mutable darray[i64]
        counts: mutable darray[i64]
        used: mutable darray[i64]

    const FirstSlots: usize = 64

    def fresh(settings: Inquirer&, width: usize, seed: u64) -> Inquiring can[Memory.Allocate, Abort.Panic]:
        Inquiring{codes: [], actions: [], good: [], numbers: [], counted: empty_counts(settings, width), offers: [0.0 for _ in 0..<settings.probes], scratch: [0], random: seed}

    # One step: the offer chosen, the world's verdict on it written into `steps`, and the
    # learner with the judgement kept.
    def stepped(world: void&, settings: Inquirer&, given: Inquiring, view: view[i64], offers: Offered&, step: usize, steps: mutable ChosenSteps&) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
        state: mutable Inquiring = given
        chosen: usize = choice(settings, state, view, offers)
        verdict: i64 = world.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step.i64(), chosen.i64(), &state.scratch[0], 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
        raise EpisodeError.InvalidResponse if verdict != 0 and verdict != 1
        steps.actions[step] <- offers.actions[chosen]
        steps.verdicts[step] <- verdict.u8()
        try recorded(settings, state, view, offers.codes[chosen * settings.probes..<(chosen + 1) * settings.probes], offers.actions[chosen], verdict == 1)

    # The view grown by the probes the judgements call for, and the learner, its counts made
    # afresh where the view grew.
    def grow(settings: Inquirer&, state: mutable Inquiring, view: mutable view[i64], held: usize) -> (held: usize, state: Inquiring) error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        grown: usize = ViewGrowth::grown(judgements(settings, state), view, held, settings.largest, settings.price, settings.limit, state.offers[0..<state.offers.count])
        (grown, try relearned(settings, state, view[0..<grown]) if grown != held else state)

    def relevance(settings: Inquirer&, width: usize) -> RelevanceState::Settings:
        RelevanceState::Settings{width: width, largest: settings.largest.usize(), keep: settings.keep, negligible: 1e-9, odds: settings.odds}

    def empty_counts(settings: Inquirer&, width: usize) -> RelevanceCounts can[Memory.Allocate, Abort.Panic]:
        RelevanceCounts{alive: [], predicted: [], contradicted: [], right: [], weight: [], keys: [-1 for _ in 0..<FirstSlots * (2 + settings.largest.usize())], counts: [0 for _ in 0..<2 * FirstSlots], used: [0]}

    # The world's offers for `step`, asking again with more room when it needs it.
    def offered(world: void&, step: i64, probes: usize) -> Offered error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
        count, rows =
            while true |room: mutable usize = 8 * (1 + probes), rows: mutable darray[i64] = [], status: mutable i64 = 0| -> (status, rows):
                rows <- [0 for _ in 0..<room]
                status <- world.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step, -1, &rows[0], room) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                break if status >= -1
                room <- ((-2 - status).usize() if (-2 - status).usize() > room else 2 * room)
        return Offered{count: 0, actions: [], codes: []} if count == WorldEnded
        raise EpisodeError.InvalidResponse if count < 1 or count.usize() * (1 + probes) > rows.count
        raise EpisodeError.InvalidResponse if any entry in rows[0..<count.usize() * (1 + probes)] where entry < 0
        actions: darray[i64] = [rows[offer * (1 + probes)] for offer in 0..<count.usize()]
        codes: darray[i64] = [rows[offer * (1 + probes) + 1 + probe] for offer in 0..<count.usize() for probe in 0..<probes]
        Offered{count: count.usize(), actions: actions, codes: codes}

    # The offer chosen: the one believed good by the widest majority, the earliest among
    # equals; failing any, a guess among those no bad majority judges, or among all.
    def choice(settings: Inquirer&, state: mutable Inquiring&, view: view[i64], offers: Offered&) -> usize can[Memory.Allocate, Abort.Panic]:
        tallies: darray[f64] = votes(settings, state, view, offers)
        ranked: usize = widest(tallies)
        ranked if ranked < offers.count else guessed(state, tallies)

    # The offer believed good by the widest majority, or the offer count if none is.
    def widest(tallies: darray[f64]&) -> usize can[Abort.Panic]:
        (offer if tallies[2 * offer] > tallies[2 * offer + 1] and (best >= tallies.count / 2 or tallies[2 * offer] - tallies[2 * offer + 1] > tallies[2 * best] - tallies[2 * best + 1]) else best for offer in 0..<tallies.count / 2 with best: usize = tallies.count / 2)

    # A guess among the offers no bad majority judges, or among all, drawn by the learner's
    # generator.
    def guessed(state: mutable Inquiring&, tallies: darray[f64]&) -> usize can[Memory.Allocate, Abort.Panic]:
        kept: darray[usize] =
            calm: darray[usize] = [offer for offer in 0..<tallies.count / 2 if tallies[2 * offer + 1] <= tallies[2 * offer]]
            calm if calm.count > 0 else [offer for offer in 0..<tallies.count / 2]
        state.random <- mixed(state.random)
        kept[(state.random % kept.count.u64()).usize()]

    # SplitMix64, the guesses' generator: a reference reproduces them from the seed.
    def mixed(state: u64) -> u64:
        shaken: u64 =
            stirred: u64 =
                moved: u64 = state + 0x9E3779B97F4A7C15
                (moved ^ (moved >> 30)) * 0xBF58476D1CE4E5B9
            (stirred ^ (stirred >> 27)) * 0x94D049BB133111EB
        shaken ^ (shaken >> 31)

    # Each offer's weight judged good and judged bad, two to an offer.
    def votes(settings: Inquirer&, state: mutable Inquiring&, view: view[i64], offers: Offered&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
        tallies: mutable darray[f64] = [0.0 for _ in 0..<2 * offers.count]
        return tallies if state.good.count == 0
        _ =
            queries: darray[i64] = [offers.codes[offer * settings.probes + probe.usize()] for offer in 0..<offers.count for probe in view]
            asked: darray[i64] = [number_of(state.numbers, offers.actions[offer]) for offer in 0..<offers.count]
            RelevanceState::votes(relevance(settings, view.len), records_of(state.counted), classes_of(state.counted), queries[0..<queries.count], asked[0..<asked.count], tallies[0..<tallies.count])
        tallies

    # The learner's number for a world's action: by first judgement, or one past the highest if unjudged.
    def number_of(numbers: darray[i64]&, action: i64) -> i64 can[Abort.Panic]:
        return numbers[action.usize()] if action.usize() < numbers.count and numbers[action.usize()] >= 0
        (number + 1 if number + 1 > highest else highest for number in numbers with highest: i64 = 0)

    # The learner with one more judgement kept and counted over the view.
    def recorded(settings: Inquirer&, state: mutable Inquiring, view: view[i64], row: view[i64], action: i64, good: bool) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        try kept(settings, state, view, row, action, number_of(state.numbers, action), 1.u8() if good else 0.u8())

    def kept(settings: Inquirer&, state: mutable Inquiring, view: view[i64], row: view[i64], action: i64, number: i64, verdict: u8) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        state.numbers <-
            numbers: darray[i64] = [(number if place == action.usize() else state.numbers[place]) if place < state.numbers.count else (number if place == action.usize() else -1) for place in 0..<(state.numbers.count if state.numbers.count > action.usize() else action.usize() + 1)]
            numbers
        for code in row |state|:
            state.codes.push(code)
        state.actions.push(number)
        state.good.push(verdict)
        state.counted <-
            seen: darray[i64] = [row[probe.usize()] for probe in view]
            judged: darray[i64] = [number]
            verdicts: darray[u8] = [verdict]
            try counted_into(settings, state.counted, view.len, seen, judged, verdicts, highest_number(state.numbers) + 1)
        state

    def highest_number(numbers: darray[i64]&) -> i64 can[Abort.Panic]:
        (number if number > highest else highest for number in numbers with highest: i64 = -1)

    # The counts with judgements added, the class table and records grown as they need.
    def counted_into(settings: Inquirer&, counted: mutable RelevanceCounts, width: usize, codes: darray[i64]&, actions: darray[i64]&, good: darray[u8]&, kinds: i64) -> RelevanceCounts error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        rules: RelevanceState::Settings = relevance(settings, width)
        sets: usize = RelevanceState::family(width, settings.largest.usize()).ends.count - 1
        while true |counted| -> counted:
            status: i64 = RelevanceState::judge(rules, records_of(counted), classes_of(counted), codes[0..<codes.count], actions[0..<actions.count], good[0..<good.count])
            break if status == RelevanceState::Judged
            raise EpisodeError.ResourceLimit if status != RelevanceState::TableFull and status != RelevanceState::RecordsFull
            counted <- (regrown(settings, rules, counted, 2 * (counted.used[0].usize() + sets * actions.count)) if status == RelevanceState::TableFull else widened(settings, counted, kinds.usize() * sets))

    # The counts with a class table of at least `needed` slots, a power of two.
    def regrown(settings: Inquirer&, rules: RelevanceState::Settings&, counted: mutable RelevanceCounts, needed: usize) -> RelevanceCounts can[Memory.Allocate, Abort.Panic]:
        fresh: mutable RelevanceCounts =
            slots: usize =
                while true |slots: mutable usize = counted.counts.count / 2| -> slots:
                    break if slots >= needed
                    slots <- 2 * slots
            RelevanceCounts{alive: counted.alive, predicted: counted.predicted, contradicted: counted.contradicted, right: counted.right, weight: counted.weight, keys: [-1 for _ in 0..<slots * (2 + settings.largest.usize())], counts: [0 for _ in 0..<2 * slots], used: [0]}
        RelevanceState::regrow(rules, classes_of(counted), classes_of(fresh))
        fresh

    # The counts with records for `size` action-and-set pairs, the new ones fresh.
    def widened(settings: Inquirer&, counted: mutable RelevanceCounts, size: usize) -> RelevanceCounts can[Memory.Allocate, Abort.Panic]:
        held: usize = counted.alive.count
        RelevanceCounts{alive: [counted.alive[place] if place < held else 1.u8() for place in 0..<size], predicted: [counted.predicted[place] if place < held else 0.u8() for place in 0..<size], contradicted: [counted.contradicted[place] if place < held else 0 for place in 0..<size], right: [counted.right[place] if place < held else 0 for place in 0..<size], weight: [counted.weight[place] if place < held else (0.0 if settings.odds else 1.0) for place in 0..<size], keys: counted.keys, counts: counted.counts, used: counted.used}

    # The learner with its counts made afresh over a grown view.
    def relearned(settings: Inquirer&, state: mutable Inquiring, view: view[i64]) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        state.counted <- try recounted(settings, state, view)
        state

    # Every judgement counted afresh over `view`.
    def recounted(settings: Inquirer&, state: Inquiring&, view: view[i64]) -> RelevanceCounts error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        codes: darray[i64] = [state.codes[judgement * settings.probes + probe.usize()] for judgement in 0..<state.good.count for probe in view]
        try counted_into(settings, empty_counts(settings, view.len), view.len, codes, state.actions, state.good, highest_number(state.numbers) + 1)

    # The judgements as view growth reads them.
    def judgements(settings: Inquirer&, state: Inquiring&) -> ProbeCosts::Judgements:
        values: i64 = (code if code > high else high for code in state.codes with high: i64 = 0) + 1
        ProbeCosts::Judgements{codes: state.codes[0..<state.codes.count], actions: state.actions[0..<state.actions.count], good: state.good[0..<state.good.count], probes: settings.probes, values: values.usize(), kinds: (highest_number(state.numbers) + 1).usize()}

    def records_of(counted: mutable RelevanceCounts&) -> RelevanceState::Records:
        RelevanceState::Records{alive: counted.alive[0..<counted.alive.count], predicted: counted.predicted[0..<counted.predicted.count], contradicted: counted.contradicted[0..<counted.contradicted.count], right: counted.right[0..<counted.right.count], weight: counted.weight[0..<counted.weight.count]}

    def classes_of(counted: mutable RelevanceCounts&) -> RelevanceState::Classes:
        RelevanceState::Classes{keys: counted.keys[0..<counted.keys.count], counts: counted.counts[0..<counted.counts.count], used: counted.used[0..<counted.used.count]}

extend Native:
    public:
        # Opens the world library at `path` and runs the learner against it (InquiryLoop::run).
        def inquire_world(path: view[u8], settings: InquiryLoop::Inquirer&, seed: u64, view: mutable view[i64], length: usize, steps: mutable InquiryLoop::ChosenSteps&) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            world: Loaded =
                found: Loaded? = load(try library_path(path), "nca_world_v1") can Global{Read,Write}
                get found else raise EpisodeError.Unavailable
            try InquiryLoop::run(world.step, settings, seed, view, length, steps)
