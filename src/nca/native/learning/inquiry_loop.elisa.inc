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
            pairs: bool
            coarsest: bool
            # Whether the view keeps only each action's cheapest set when the frames change (§54.9).
            sheds: bool
            # Turns of the probes, `probes` places each, the first the identity (§54.8).
            turns: view[i64]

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
        # Each numbered action's group (the action it joined, or itself) and turn.
        frames: mutable darray[i64]
        realigned: mutable bool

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
        Inquiring{codes: [], actions: [], good: [], numbers: [], counted: empty_counts(settings, width), offers: [0.0 for _ in 0..<settings.probes], scratch: [0], random: seed, frames: [], realigned: false}

    # One step: the offer chosen, the world's verdict on it written into `steps`, and the
    # learner with the judgement kept.
    def stepped(world: void&, settings: Inquirer&, given: Inquiring, view: view[i64], offers: Offered&, step: usize, steps: mutable ChosenSteps&) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
        state: mutable Inquiring = given
        chosen: usize = choice(settings, state, view, offers)
        verdict: i64 = world.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step.i64(), chosen.i64(), &state.scratch[0], 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
        raise EpisodeError.InvalidResponse if verdict != 0 and verdict != 1
        steps.actions[step] <- offers.actions[chosen]
        steps.verdicts[step] <- verdict.u8()
        aligned(settings, try recorded(settings, state, view, offers.codes[chosen * settings.probes..<(chosen + 1) * settings.probes], offers.actions[chosen], verdict == 1))

    # The learner with each action's frame chosen afresh where the probes have turns.
    def aligned(settings: Inquirer&, given: Inquiring) -> Inquiring can[Memory.Allocate, Abort.Panic]:
        return given if settings.turns.len == settings.probes
        fresh: darray[i64] = frames_of(settings, given)
        with_frames(given, fresh)

    # Each numbered action's frame as TurnAlignment chooses it from the judgements.
    def frames_of(settings: Inquirer&, state: Inquiring&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        frames: mutable darray[i64] = [0 for _ in state.frames]
        _ =
            judged: TurnAlignment::AlignedJudgements = TurnAlignment::AlignedJudgements{raw: state.codes[:], probes: settings.probes, actions: state.actions[:], good: state.good[:], turns: settings.turns, values: ((code if code > high else high for code in state.codes with high: i64 = 0) + 1).usize()}
            TurnAlignment::aligned(judged, false, settings.price, state.frames[:], frames[:])
        frames

    def with_frames(given: Inquiring, frames: darray[i64]) -> Inquiring can[Memory.Allocate, Abort.Panic]:
        state: mutable Inquiring = given
        state.realigned <- any place in 0..<frames.count where frames[place] != state.frames[place]
        state.frames <- frames
        state

    # The view grown by the probes the judgements call for, and the learner, its counts made
    # afresh where the view grew.
    def grow(settings: Inquirer&, state: mutable Inquiring, view: mutable view[i64], held: usize) -> (held: usize, state: Inquiring) error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        grown: usize =
            sharing: Shared = shared(settings, state)
            kept: usize = (ProbeCosts::shed(judgements(settings, sharing, state), view, held, settings.largest.usize(), settings.price) if settings.sheds and state.realigned else held)
            ViewGrowth::grown_by(judgements(settings, sharing, state), view, kept, ViewGrowth::Growth{largest: settings.largest, price: settings.price, limit: settings.limit, pairs: settings.pairs, coarsest: settings.coarsest}, state.offers[:])
        (grown, try relearned(settings, state, view[0..<grown]) if grown != held or state.realigned else state)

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
            asked: darray[i64] =
                sharing: Shared = shared(settings, state)
                [kind_of(sharing, state, offers.actions[offer]) for offer in 0..<offers.count]
            queries: darray[i64] = [offers.codes[offer * settings.probes + settings.turns[turn_of(state, offers.actions[offer]) * settings.probes + probe.usize()].usize()] for offer in 0..<offers.count for probe in view]
            RelevanceState::votes(relevance(settings, view.len), records_of(state.counted), classes_of(state.counted), queries[:], asked[:], tallies[:])
        tallies

    # The learner's number for a world's action: by first judgement, or one past the highest if unjudged.
    def number_of(numbers: darray[i64]&, action: i64) -> i64 can[Abort.Panic]:
        return numbers[action.usize()] if action.usize() < numbers.count and numbers[action.usize()] >= 0
        (number + 1 if number + 1 > highest else highest for number in numbers with highest: i64 = 0)

    # The learner with one more judgement kept and counted over the view.
    def recorded(settings: Inquirer&, state: mutable Inquiring, view: view[i64], row: view[i64], action: i64, good: bool) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        judging: Judging =
            sharing: Shared = shared(settings, state)
            kind: i64 = kind_of(sharing, state, action)
            Judging{kind: kind, turn: turn_of(state, action), kinds: (sharing.count.i64() + 1 if kind == sharing.count.i64() else sharing.count.i64()), verdict: 1.u8() if good else 0.u8()}
        try kept(settings, state, view, row, action, number_of(state.numbers, action), judging)

    # How one judgement is counted: under its group's kind, read through its action's turn,
    # with `kinds` kinds in all.
    struct Judging:
        kind: i64
        turn: usize
        kinds: i64
        verdict: u8

    def kept(settings: Inquirer&, state: mutable Inquiring, view: view[i64], row: view[i64], action: i64, number: i64, judging: Judging&) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        state.numbers <-
            numbers: darray[i64] = [(number if place == action.usize() else state.numbers[place]) if place < state.numbers.count else (number if place == action.usize() else -1) for place in 0..<(state.numbers.count if state.numbers.count > action.usize() else action.usize() + 1)]
            numbers
        for code in row |state|:
            state.codes.push(code)
        state.actions.push(number)
        state.good.push(judging.verdict)
        if number.usize() * 2 == state.frames.count:
            state.frames.push(number)
            state.frames.push(0)
        state.counted <-
            seen: darray[i64] = [row[settings.turns[judging.turn * settings.probes + probe.usize()].usize()] for probe in view]
            judged: darray[i64] = [judging.kind]
            verdicts: darray[u8] = [judging.verdict]
            try counted_into(settings, state.counted, view.len, seen, judged, verdicts, judging.kinds)
        state.realigned <- false
        state

    # The counts with judgements added, the class table and records grown as they need.
    def counted_into(settings: Inquirer&, counted: mutable RelevanceCounts, width: usize, codes: darray[i64]&, actions: darray[i64]&, good: darray[u8]&, kinds: i64) -> RelevanceCounts error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        rules: RelevanceState::Settings = relevance(settings, width)
        sets: usize = RelevanceState::family(width, settings.largest.usize()).ends.count - 1
        while true |counted| -> counted:
            status: i64 = RelevanceState::judge(rules, records_of(counted), classes_of(counted), codes[:], actions[:], good[:])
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
        state.counted <-
            sharing: Shared = shared(settings, state)
            codes: darray[i64] = [sharing.codes[judgement * settings.probes + probe.usize()] for judgement in 0..<state.good.count for probe in view]
            try counted_into(settings, empty_counts(settings, view.len), view.len, codes, sharing.kinds, state.good, sharing.count.i64())
        state

    # The judgements as their actions share them: each read through its action's turn and
    # numbered by its group, groups numbered by first judgement; each numbered action's kind.
    struct Shared:
        codes: darray[i64]
        kinds: darray[i64]
        action_kinds: darray[i64]
        count: usize
        values: usize

    def shared(settings: Inquirer&, state: Inquiring&) -> Shared can[Memory.Allocate, Abort.Panic]:
        group_kinds, count =
            for row in 0..<state.good.count |group_kinds: mutable darray[i64] = [-1 for _ in 0..<state.frames.count / 2], count: mutable usize = 0| -> (group_kinds, count):
                continue if group_kinds[state.frames[2 * state.actions[row].usize()].usize()] >= 0
                group_kinds[state.frames[2 * state.actions[row].usize()].usize()] <- count.i64()
                count <- count + 1
        codes: darray[i64] = [state.codes[row * settings.probes + settings.turns[state.frames[2 * state.actions[row].usize() + 1].usize() * settings.probes + probe].usize()] for row in 0..<state.good.count for probe in 0..<settings.probes]
        kinds: darray[i64] = [group_kinds[state.frames[2 * action.usize()].usize()] for action in state.actions]
        values: i64 = (code if code > high else high for code in state.codes with high: i64 = 0) + 1
        Shared{codes: codes, kinds: kinds, action_kinds: [group_kinds[state.frames[2 * action].usize()] for action in 0..<state.frames.count / 2], count: count, values: values.usize()}

    # The kind a world's action is counted under: its group's, or a new one past the rest.
    def kind_of(sharing: Shared&, state: Inquiring&, action: i64) -> i64 can[Abort.Panic]:
        number: i64 = number_of(state.numbers, action)
        sharing.action_kinds[number.usize()] if number.usize() < sharing.action_kinds.count else sharing.count.i64()

    # The turn a world's action is read through: its frame's, or the identity if unjudged.
    def turn_of(state: Inquiring&, action: i64) -> usize can[Abort.Panic]:
        number: i64 = number_of(state.numbers, action)
        state.frames[2 * number.usize() + 1].usize() if 2 * number.usize() < state.frames.count else 0

    # The judgements as view growth reads them.
    def judgements(settings: Inquirer&, sharing: Shared&, state: Inquiring&) -> ProbeCosts::Judgements:
        ProbeCosts::Judgements{codes: sharing.codes[:], actions: sharing.kinds[:], good: state.good[:], probes: settings.probes, values: sharing.values, kinds: sharing.count}

    def records_of(counted: mutable RelevanceCounts&) -> RelevanceState::Records:
        RelevanceState::Records{alive: counted.alive[:], predicted: counted.predicted[:], contradicted: counted.contradicted[:], right: counted.right[:], weight: counted.weight[:]}

    def classes_of(counted: mutable RelevanceCounts&) -> RelevanceState::Classes:
        RelevanceState::Classes{keys: counted.keys[:], counts: counted.counts[:], used: counted.used[:]}

extend Native:
    public:
        # Opens the world library at `path` and runs the learner against it (InquiryLoop::run).
        def inquire_world(path: view[u8], settings: InquiryLoop::Inquirer&, seed: u64, view: mutable view[i64], length: usize, steps: mutable InquiryLoop::ChosenSteps&) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            world: Loaded =
                found: Loaded? = load(try library_path(path), "nca_world_v1") can Global{Read,Write}
                get found else raise EpisodeError.Unavailable
            try InquiryLoop::run(world.step, settings, seed, view, length, steps)
