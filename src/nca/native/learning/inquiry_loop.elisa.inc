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

# The learner sees offers and verdicts. The library handler supplies the ABI's choice flag.
effect InquiryWorld:
    def offers(step: i64, rows: mutable view[i64]) -> i64
    def verdict(step: i64, chosen: i64) -> i64

module InquiryLoop:
    public:
        # A majority selects one index without a draw (return zero). Otherwise
        # return the number of eligible indices for the caller's random draw.
        def relevance_options(tallies: view[f64], options: mutable view[i64]) -> usize error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if options.len == 0 or tallies.len % 2 != 0 or tallies.len / 2 != options.len
            ranked = widest(tallies)
            if ranked < options.len:
                options[0] <- ranked.i64()
                0.usize()
            else:
                kept: usize =
                    for offer in 0..<options.len |options, count: mutable usize = 0| -> count:
                        if eligible(tallies, offer):
                            options[count] <- offer.i64()
                            count <- count + 1
                if kept > 0:
                    kept
                else:
                    for offer in 0..<options.len |options|:
                        options[offer] <- offer.i64()
                    options.len

        # One independent inquiry decision with the same draw as the world loop.
        def seeded_choice(tallies: view[f64], seed: u64) -> usize error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if tallies.len == 0 or tallies.len % 2 != 0
            decision(tallies, seed)[0]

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
            # Whether turns that leave an action's judgements no harder to explain are taken
            # for likenesses, the images told apart by a pivot (§54.10).
            alike: bool
            # How many probes outside the view growth counts exactly, or negative for all.
            shortlist: i64
            # Turns of the probes, `probes` places each, the first the identity (§54.8).
            turns: view[i64]

        # What each step chose: the offer's action number and the verdict on it.
        struct ChosenSteps:
            actions: mutable view[i64]
            verdicts: mutable view[u8]

        # A schedule of packed judgements and full-width vote queries.
        struct JudgedBatches:
            codes: view[i64]
            actions: view[i64]
            good: view[u8]
            ends: view[i64]
            queries: view[i64]
            asked: view[i64]
            query_ends: view[i64]
            kinds: usize

        struct BatchVotes:
            probes: mutable view[i64]
            lengths: mutable view[i64]
            tallies: mutable view[f64]

        def replay_judged(settings: Inquirer&, batches: JudgedBatches&, output: mutable BatchVotes&) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if settings.largest < 0 or not (settings.keep >= 0.0 and settings.keep < 1.0) or not (settings.price >= 0.0)
            try check_judged_batches(settings.probes, settings.limit, batches, output)
            config: IndexedInquiryConfig = IndexedInquiryConfig{probes: settings.probes, actions: batches.kinds, largest: settings.largest.usize(), keep: settings.keep, odds: settings.odds, price: settings.price, limit: settings.limit}
            for index, end in batches.ends.enumerate() |output, offers: mutable darray[f64] = [0.0 for _ in 0..<settings.probes], held: mutable usize = 0, counted: mutable RelevanceCounts = try empty_counts(relevance(settings, 0), 0, batches.actions[:0]), values: mutable usize = 1, kinds: mutable usize = 1| -> held:
                held <- |output, counted, values, kinds|
                    start = 0.usize() if index == 0 else batches.ends[index - 1].usize()
                    history: ProbeCosts::Judgements = |values, kinds|
                        stop = end.usize()
                        values <- highest_code(batches.codes[start * settings.probes:stop * settings.probes], values)
                        kinds <- highest_code(batches.actions[start:stop], kinds)
                        ProbeCosts::Judgements{codes: batches.codes[:stop * settings.probes], actions: batches.actions[:stop], good: batches.good[:stop], probes: settings.probes, values: values, kinds: kinds}
                    try advance_indexed(config, history, &counted, start, output.probes, held, offers[:])
                output.lengths[index] <- held.i64()
                _ =
                    first = 0.usize() if index == 0 else batches.query_ends[index - 1].usize()
                    last = batches.query_ends[index].usize()
                    rules: RelevanceState::Settings = relevance(settings, held)
                    RelevanceState::votes_family(rules, records_of(counted), classes_of(counted), counted.members[:], counted.ends[:], batches.queries[first * settings.probes:last * settings.probes], batches.asked[first:last], output.tallies[2 * first:2 * last], settings.probes.i64())

        handler static LibraryWorld(entry: void&) for InquiryWorld:
            def offers(step: i64, rows: mutable view[i64]) -> i64:
                entry.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step, -1, &rows[0], rows.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def verdict(step: i64, chosen: i64) -> i64:
                # The ABI requires a valid address even when there are no output rows.
                unused: mutable i64 = 0
                entry.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step, chosen, &unused, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        const WorldEnded: i64 = -1

        # Runs the learner for one step per entry of `steps`, from the first `length` probes
        # of `view` held, and returns how many the view holds at the end; the steps run
        # before the world ended are filled in and their count returned beside it.
        def run(settings: Inquirer&, seed: u64, view: mutable view[i64], length: usize, steps: mutable ChosenSteps&) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, InquiryWorld]:
            for step in 0..<steps.verdicts.len |view, steps, held: mutable usize = length, taken: mutable usize = 0, state: mutable Inquiring = try fresh(settings, length, seed)| -> (held, taken):
                offers: Offered = try offered(step.i64(), settings.probes)
                break if offers.count == 0
                state <- try stepped(settings, state, view[0..<held], offers, step, steps)
                held, state <- try grow(settings, state, view, held)
                taken <- step + 1

    # Indexed growth takes one probe per iteration. Only the selected
    # prefix is bounded. Candidate scores still cover every input column.
    def probe_capacity(width: usize, limit: i64) -> usize:
        limit.usize() if limit >= 0 and limit.usize() < width else width

    def check_probe_capacity(width: usize, limit: i64, capacity: usize) -> void error[EpisodeError]:
        raise EpisodeError.InvalidContract if capacity > width or capacity < probe_capacity(width, limit)

    def check_judged_batches(width: usize, limit: i64, batches: JudgedBatches&, output: BatchVotes&) -> void error[EpisodeError] can[Abort.Panic]:
        try check_probe_capacity(width, limit, output.probes.len)
        raise EpisodeError.InvalidContract if:
            output.lengths.len != batches.ends.len
            batches.actions.len != batches.good.len or batches.ends.len != batches.query_ends.len
            output.tallies.len % 2 != 0 or output.tallies.len / 2 != batches.asked.len
            not valid_batch_ends(batches.ends, batches.actions.len) or not valid_batch_ends(batches.query_ends, batches.asked.len)
            not valid_replay_readings(batches.codes, width, batches.actions.len)
            not valid_replay_readings(batches.queries, width, batches.asked.len)
            any verdict in batches.good where verdict > 1
            any action in batches.actions where action < 0 or action.usize() >= batches.kinds
            any action in batches.asked where action < 0 or action.usize() >= batches.kinds

    def valid_batch_ends(ends: view[i64], count: usize) -> bool can[Abort.Panic]:
        last =
            for end in ends |previous: mutable usize = 0| -> previous:
                return false if end < 0 or end.usize() < previous or end.usize() > count
                previous <- end.usize()
        last == count

    def highest_code(codes: view[i64], initial: usize) -> usize:
        (code.usize() + 1 if code.usize() >= high else high for code in codes with high: usize = initial)

    def advance_indexed(settings: IndexedInquiryConfig&, history: ProbeCosts::Judgements&, counted: mutable RelevanceCounts&, start: usize, probes: mutable view[i64], held: usize, offers: mutable view[f64]) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        grown: usize = try grow_indexed(history, start, probes, held, settings.largest.i64(), settings.price, settings.limit, offers)
        _ = |counted|
            rules: RelevanceState::Settings = indexed_rules(grown, settings.largest, settings.keep, settings.odds)
            if grown == held:
                try count_into(rules, counted, history.codes[start * settings.probes:], history.actions[start:], history.good[start:], history.kinds, settings.probes.i64())
            else:
                try recount_indexed(rules, counted, history, probes[:grown])
        grown

    # Check all capacities before resetting the retained storage to a new view.
    def recount_indexed(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, history: ProbeCosts::Judgements&, selected: view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        _ = |counted|
            members, ends = RelevanceState::family(rules.width, rules.largest)
            _ = |counted|
                sets = ends.count - 1
                raise EpisodeError.ResourceLimit if history.kinds > (0x7FFFFFFFFFFFFFFF.usize() / 8) / sets
                _ = |counted|
                    slots = try RelevanceState::table_slots(FirstSlots, 0, sets, history.actions.len, rules.largest)
                    counted.keys.resize(slots * (2 + rules.largest))
                    counted.counts.resize(2 * slots)
                resize_records(counted, history.kinds * sets)
            counted.members.resize(0)
            counted.ends.resize(0)
            counted.members.extend([selected[member.usize()] for member in members])
            counted.ends.extend(ends[:])
        _ = |counted|
            applied = RelevanceState::judge_family(rules, records_of(counted), classes_of(counted), counted.members[:], counted.ends[:], history.codes, history.actions, history.good, true, history.probes.i64())
            assert(applied == RelevanceState::Judged)

    def grow_indexed(history: ProbeCosts::Judgements&, start: usize, probes: mutable view[i64], held: usize, largest: i64, price: f64, limit: i64, offers: mutable view[f64]) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        return held if largest == 0 or held == history.probes or (limit >= 0 and held.i64() >= limit)
        _ =
            # At most one refined class per admitted row. Each cell stores two i64 counts.
            classes = history.actions.len if largest > 1 and history.actions.len > 0 else 1.usize()
            raise EpisodeError.ResourceLimit if history.kinds > (0x7FFFFFFFFFFFFFFF.usize() / 16) / classes / history.values
        ViewGrowth::replayed(history, start, probes, held, largest, price, limit, offers)

    # The offers of one step: an action number and a row of codes for each.
    struct Offered:
        count: usize
        actions: darray[i64]
        codes: darray[i64]

    # The learner's judgements, and its counts over the view.
    struct Inquiring:
        codes: mutable darray[i64]
        actions: mutable darray[i64]
        good: mutable darray[u8]
        numbers: mutable darray[i64]
        counted: mutable RelevanceCounts
        offers: mutable darray[f64]
        random: mutable u64
        # Each numbered action's group (the action it joined, or itself) and turn.
        frames: mutable darray[i64]
        # For each numbered action leading a group, which turns are likenesses, a row of turns
        # each; and the pivot telling its images apart, or -1.
        same: mutable darray[u8]
        pivots: mutable darray[i64]
        # Whether the last judgement changed the frames or likenesses, or the pivots.
        realigned: mutable bool
        told: mutable bool

    # The arrays of RelevanceState's records and class table.
    struct RelevanceCounts:
        # Fixed for this view, shared by every vote and judgement.
        members: mutable darray[i64]
        ends: mutable darray[i64]
        alive: mutable darray[u8]
        predicted: mutable darray[u8]
        contradicted: mutable darray[i64]
        right: mutable darray[i64]
        weight: mutable darray[f64]
        keys: mutable darray[i64]
        counts: mutable darray[i64]
        used: mutable darray[i64]

    const FirstSlots: usize = 64

    def fresh(settings: Inquirer&, width: usize, seed: u64) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        Inquiring{codes: [], actions: [], good: [], numbers: [], counted: try empty_counts(relevance(settings, width), 0, settings.turns[:0]), offers: [0.0 for _ in 0..<settings.probes], random: seed, frames: [], same: [], pivots: [], realigned: false, told: false}

    # One step: the offer chosen, the world's verdict on it written into `steps`, and the
    # learner with the judgement kept.
    def stepped(settings: Inquirer&, given: Inquiring, view: view[i64], offers: Offered&, step: usize, steps: mutable ChosenSteps&) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic, InquiryWorld]:
        state: mutable Inquiring = given
        chosen: usize = choice(settings, state, view, offers)
        verdict: i64 = InquiryWorld.verdict(step.i64(), chosen.i64())
        raise EpisodeError.InvalidResponse if verdict != 0 and verdict != 1
        steps.actions[step] <- offers.actions[chosen]
        steps.verdicts[step] <- verdict.u8()
        aligned(settings, view, try recorded(settings, state, view, offers.codes[chosen * settings.probes..<(chosen + 1) * settings.probes], offers.actions[chosen], verdict == 1))

    # The learner with each action's frame, likenesses and pivot chosen afresh where the
    # probes have turns.
    def aligned(settings: Inquirer&, view: view[i64], given: Inquiring) -> Inquiring can[Memory.Allocate, Abort.Panic]:
        return given if settings.turns.len == settings.probes
        liked: Inquiring =
            framed: Inquiring =
                fresh: darray[i64] = frames_of(settings, given)
                with_frames(given, fresh)
            same: darray[u8] = (likenesses_of(settings, framed) if settings.alike else framed.same)
            with_same(framed, same)
        pivots: darray[i64] = pivots_of(settings, view, liked)
        with_pivots(liked, pivots)

    # For each group, the turns its judgements and their turned copies explain together no
    # worse than apart by more than chance (TurnAlignment::likenesses).
    def likenesses_of(settings: Inquirer&, state: Inquiring&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
        # Without one whole turn there is nothing to liken.
        places: view[i64] = settings.turns
        probes: usize = settings.probes
        return [] if probes == 0 or places.len < probes
        turns: usize = places.len / probes
        sharing: Shared = shared(settings, state, settings.turns[0..<0], false)
        alike: mutable darray[u8] = [0.u8() for _ in 0..<sharing.count * turns]
        _ =
            judged: TurnAlignment::AlignedJudgements = TurnAlignment::AlignedJudgements{raw: sharing.codes[:], probes: probes, actions: sharing.kinds[:], good: state.good[:], turns: places, values: sharing.values}
            TurnAlignment::likenesses(judged, settings.price, alike[:])
        [(alike[sharing.action_kinds[group].usize() * turns + place] if state.frames[2 * group] == group.i64() else 0.u8()) for group in 0..<state.frames.count / 2 for place in 0..<turns]

    def with_same(given: Inquiring, same: darray[u8]) -> Inquiring can[Memory.Allocate, Abort.Panic]:
        state: mutable Inquiring = given
        state.realigned <- state.realigned or (any place in 0..<same.count where same[place] != state.same[place])
        state.same <- same
        state

    # For each group with a likeness, the pivot that tells its images apart most cheaply
    # (TurnAlignment::pivot), keeping the one held while no other is cheaper; -1 for the rest.
    def pivots_of(settings: Inquirer&, view: view[i64], state: Inquiring&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        sharing: Shared = shared(settings, state, view, false)
        [(pivot_of(settings, view, state, sharing, group) if likened(settings, state, group) else -1) for group in 0..<state.pivots.count]

    # The group's pivot among every probe, or among the shortlist cheapest by one probe alone.
    def pivot_of(settings: Inquirer&, view: view[i64], state: Inquiring&, sharing: Shared&, group: usize) -> i64 can[Memory.Allocate, Abort.Panic]:
        codes, verdicts =
            rows: darray[usize] = [row for row in 0..<state.good.count if sharing.kinds[row] == sharing.action_kinds[group]]
            ([sharing.codes[row * settings.probes + probe] for row in rows for probe in 0..<settings.probes], [state.good[row] for row in rows])
        images: darray[i64] = images_of(settings, state, group)
        imaging: TurnAlignment::Imaging = TurnAlignment::Imaging{codes: codes[:], probes: settings.probes, good: verdicts[:], images: images[:], view_probes: view, values: sharing.values}
        candidates: darray[i64] = ([probe.i64() for probe in 0..<settings.probes] if settings.shortlist < 0 else TurnAlignment::ranked(imaging, settings.price, settings.shortlist.usize()))
        TurnAlignment::pivot(imaging, candidates[:], state.pivots[group], settings.price)

    def with_pivots(given: Inquiring, pivots: darray[i64]) -> Inquiring can[Memory.Allocate, Abort.Panic]:
        state: mutable Inquiring = given
        state.told <- any place in 0..<pivots.count where pivots[place] != state.pivots[place]
        state.pivots <- pivots
        state

    # Whether `group` has a likeness: a turn past the identity its images are alike under.
    def likened(settings: Inquirer&, state: Inquiring&, group: usize) -> bool can[Abort.Panic]:
        turns: usize = settings.turns.len / settings.probes
        any place in 1..<turns where state.same[group * turns + place] != 0

    # The turns `group`'s judgements are read in, `probes` places each: the identity, then its
    # likenesses.
    def images_of(settings: Inquirer&, state: Inquiring&, group: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        turns: usize = settings.turns.len / settings.probes
        [settings.turns[place * settings.probes + probe] for place in 0..<turns if place == 0 or state.same[group * turns + place] != 0 for probe in 0..<settings.probes]

    # Each numbered action's frame as TurnAlignment chooses it from the judgements.
    def frames_of(settings: Inquirer&, state: Inquiring&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        held: view[i64] = state.frames[:]
        frames: mutable darray[i64] = [0 for _ in held]
        # Frames come in pairs; a table without whole pairs keeps none.
        return frames if held.len % 2 != 0
        _ =
            judged: TurnAlignment::AlignedJudgements = TurnAlignment::AlignedJudgements{raw: state.codes[:], probes: settings.probes, actions: state.actions[:], good: state.good[:], turns: settings.turns, values: ((code if code > high else high for code in state.codes with high: i64 = 0) + 1).usize()}
            TurnAlignment::aligned(judged, settings.alike, settings.price, held, frames[:])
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
            kept: usize =
                if settings.sheds and state.realigned:
                    sharing: Shared = shared(settings, state, view[0..<held], true)
                    ProbeCosts::shed(judgements(settings, sharing, state), view, held, settings.largest.usize(), settings.price)
                else:
                    held
            sharing: Shared = shared(settings, state, view[0..<kept], true)
            ViewGrowth::grown_by(judgements(settings, sharing, state), view, kept, ViewGrowth::Growth{largest: settings.largest, price: settings.price, limit: settings.limit, pairs: settings.pairs, coarsest: settings.coarsest, shortlist: settings.shortlist}, state.offers[:])
        (grown, try relearned(settings, state, view[0..<grown]) if grown != held or state.realigned or state.told else state)

    def relevance(settings: Inquirer&, width: usize) -> RelevanceState::Settings:
        indexed_rules(width, settings.largest.usize(), settings.keep, settings.odds)

    def indexed_rules(width: usize, largest: usize, keep: f64, odds: bool) -> RelevanceState::Settings:
        # A set cannot read more members than this view exposes.
        RelevanceState::Settings{width: width, largest: min(width, largest), keep: keep, negligible: 1e-9, odds: odds}

    # Open addressing requires a power of two and at most half occupancy.
    def empty_counts(rules: RelevanceState::Settings&, rows: usize, selected: view[i64]) -> RelevanceCounts error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        members, ends = RelevanceState::family(rules.width, rules.largest)
        slots = try RelevanceState::table_slots(FirstSlots, 0, ends.count - 1, rows, rules.largest)
        RelevanceCounts{members: members if selected.len == 0 else [selected[member.usize()] for member in members], ends: ends, alive: [], predicted: [], contradicted: [], right: [], weight: [], keys: [-1 for _ in 0..<slots * (2 + rules.largest)], counts: [0 for _ in 0..<2 * slots], used: [0]}

    # The world's offers for `step`, asking again with more room when it needs it.
    def offered(step: i64, probes: usize) -> Offered error[EpisodeError] can[Memory.Allocate, Abort.Panic, InquiryWorld]:
        count, rows =
            while true |room: mutable usize = 8 * (1 + probes), rows: mutable darray[i64] = [], status: mutable i64 = 0| -> (status, rows):
                rows <- [0 for _ in 0..<room]
                status <- InquiryWorld.offers(step, rows[:])
                break if status >= -1
                room <- ((-2 - status).usize() if (-2 - status).usize() > room else 2 * room)
        return Offered{count: 0, actions: [], codes: []} if count == WorldEnded
        raise EpisodeError.InvalidResponse if:
            count < 1 or count.usize() * (1 + probes) > rows.count
            any entry in rows[0..<count.usize() * (1 + probes)] where entry < 0
        actions: darray[i64] = [rows[offer * (1 + probes)] for offer in 0..<count.usize()]
        codes: darray[i64] = [rows[offer * (1 + probes) + 1 + probe] for offer in 0..<count.usize() for probe in 0..<probes]
        Offered{count: count.usize(), actions: actions, codes: codes}

    # The offer chosen: the one believed good by the widest majority, the earliest among
    # equals; failing any, a guess among those no bad majority judges, or among all.
    def choice(settings: Inquirer&, state: mutable Inquiring&, view: view[i64], offers: Offered&) -> usize can[Memory.Allocate, Abort.Panic]:
        selected, following = |state|
            tallies: darray[f64] = votes(settings, state, view, offers)
            decision(tallies[:], state.random)
        state.random <- following
        selected

    def decision(tallies: view[f64], seed: u64) -> (selected: usize, following: u64) can[Abort.Panic]:
        ranked = widest(tallies)
        if ranked < tallies.len / 2:
            (ranked, seed)
        else:
            draw = mixed(seed)
            (guessed(draw, tallies), draw)

    # The offer believed good by the widest majority, or the offer count if none is.
    def widest(tallies: view[f64]) -> usize can[Abort.Panic]:
        (offer if tallies[2 * offer] > tallies[2 * offer + 1] and (best >= tallies.len / 2 or tallies[2 * offer] - tallies[2 * offer + 1] > tallies[2 * best] - tallies[2 * best + 1]) else best for offer in 0..<tallies.len / 2 with best: usize = tallies.len / 2)

    def eligible(tallies: view[f64], offer: usize) -> bool can[Abort.Panic]:
        tallies[2 * offer + 1] <= tallies[2 * offer]

    # Draw one rank and locate it in offer order without materializing the candidates.
    def guessed(draw: u64, tallies: view[f64]) -> usize can[Abort.Panic]:
        offers = tallies.len / 2
        count: usize =
            (total + 1 if eligible(tallies, offer) else total for offer in 0..<offers with total: usize = 0)
        if count == 0 or count == offers:
            (draw % offers.u64()).usize()
        else:
            while rank > 0 or not eligible(tallies, offer) |offer: mutable usize = 0, rank: mutable usize = (draw % count.u64()).usize()| -> offer:
                rank <- rank - 1 if eligible(tallies, offer) else rank
                offer <- offer + 1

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
        _ = |state|
            asked: darray[i64] =
                grouped: ActionGroups = grouping(state)
                [kind_of(grouped, state, offers.actions[offer]) for offer in 0..<offers.count]
            queries: darray[i64] = [code for offer in 0..<offers.count for code in seen(settings, state, offers.codes[offer * settings.probes..<(offer + 1) * settings.probes], offers.actions[offer], view)]
            RelevanceState::votes_family(relevance(settings, view.len), records_of(state.counted), classes_of(state.counted), state.counted.members[:], state.counted.ends[:], queries[:], asked[:], tallies[:])
        tallies

    # The learner's number for a world's action: by first judgement, or one past the highest if unjudged.
    def number_of(numbers: darray[i64]&, action: i64) -> i64 can[Abort.Panic]:
        return numbers[action.usize()] if action.usize() < numbers.count and numbers[action.usize()] >= 0
        (number + 1 if number + 1 > highest else highest for number in numbers with highest: i64 = 0)

    # The learner with one more judgement kept and counted over the view.
    def recorded(settings: Inquirer&, state: mutable Inquiring, view: view[i64], row: view[i64], action: i64, good: bool) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        judging: Judging =
            grouped: ActionGroups = grouping(state)
            kind: i64 = kind_of(grouped, state, action)
            Judging{kind: kind, seen: seen(settings, state, row, action, view), kinds: (grouped.count.i64() + 1 if kind == grouped.count.i64() else grouped.count.i64()), verdict: 1.u8() if good else 0.u8()}
        try kept(settings, state, view, row, action, number_of(state.numbers, action), judging)

    # How one judgement is counted: under its group's kind, read through its action's turn,
    # with `kinds` kinds in all.
    struct Judging:
        kind: i64
        seen: darray[i64]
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
            state.pivots.push(-1)
            for _ in 0..<settings.turns.len / settings.probes |state|:
                state.same.push(0)
        state.counted <-
            judged: darray[i64] = [judging.kind]
            verdicts: darray[u8] = [judging.verdict]
            try counted_into(settings, state.counted, view.len, judging.seen[:], judged[:], verdicts[:], judging.kinds.usize())
        state.realigned <- false
        state.told <- false
        state

    # The counts with judgements added, the class table and records grown as they need.
    def counted_into(settings: Inquirer&, counted: mutable RelevanceCounts, width: usize, codes: view[i64], actions: view[i64], good: view[u8], kinds: usize, source_width: i64 = -1) -> RelevanceCounts error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        rules: RelevanceState::Settings = relevance(settings, width)
        sets: usize = counted.ends.count - 1
        raise EpisodeError.ResourceLimit if kinds > (0x7FFFFFFFFFFFFFFF.usize() / 8) / sets
        while true |counted| -> counted:
            status: i64 = RelevanceState::judge_family(rules, records_of(counted), classes_of(counted), counted.members[:], counted.ends[:], codes, actions, good, false, source_width)
            break if status == RelevanceState::Judged
            raise EpisodeError.ResourceLimit if status != RelevanceState::TableFull and status != RelevanceState::RecordsFull
            counted <- (try regrown(rules, counted, actions.len) if status == RelevanceState::TableFull else widened(settings, counted, kinds * sets))

    def regrown(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts, rows: usize) -> RelevanceCounts error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        fresh: mutable RelevanceCounts =
            slots = try RelevanceState::table_slots(counted.counts.count / 2, counted.used[0].usize(), counted.ends.count - 1, rows, rules.largest)
            RelevanceCounts{members: counted.members, ends: counted.ends, alive: counted.alive, predicted: counted.predicted, contradicted: counted.contradicted, right: counted.right, weight: counted.weight, keys: [-1 for _ in 0..<slots * (2 + rules.largest)], counts: [0 for _ in 0..<2 * slots], used: [0]}
        RelevanceState::regrow(rules, classes_of(counted), classes_of(fresh))
        fresh

    # The counts with records for `size` action-and-set pairs, the new ones fresh.
    def widened(settings: Inquirer&, counted: mutable RelevanceCounts, size: usize) -> RelevanceCounts can[Memory.Allocate, Abort.Panic]:
        held: usize = counted.alive.count
        RelevanceCounts{members: counted.members, ends: counted.ends, alive: [counted.alive[place] if place < held else 1.u8() for place in 0..<size], predicted: [counted.predicted[place] if place < held else 0.u8() for place in 0..<size], contradicted: [counted.contradicted[place] if place < held else 0 for place in 0..<size], right: [counted.right[place] if place < held else 0 for place in 0..<size], weight: [counted.weight[place] if place < held else (0.0 if settings.odds else 1.0) for place in 0..<size], keys: counted.keys, counts: counted.counts, used: counted.used}

    # Capacity errors occur before any evidence is written, so a rejected
    # batch never leaves a partially updated learner.
    def count_into(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, codes: view[i64], actions: view[i64], good: view[u8], kinds: usize, source_width: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        _ = |counted|
            status: i64 = RelevanceState::judge_family(rules, records_of(counted), classes_of(counted), counted.members[:], counted.ends[:], codes, actions, good, false, source_width)
            return if status == RelevanceState::Judged
        _ = |counted|
            sets: usize = counted.ends.count - 1
            raise EpisodeError.ResourceLimit if kinds > (0x7FFFFFFFFFFFFFFF.usize() / 8) / sets
            _ = |counted|
                slots = try RelevanceState::table_slots(counted.counts.count / 2, counted.used[0].usize(), sets, actions.len, rules.largest)
                if slots > counted.counts.count / 2:
                    grow_classes(rules, counted, slots)
            _ =
                size = kinds * sets
                if size > counted.alive.count:
                    grow_records(rules, counted, size)
        _ = |counted|
            applied = RelevanceState::judge_family(rules, records_of(counted), classes_of(counted), counted.members[:], counted.ends[:], codes, actions, good, false, source_width)
            assert(applied == RelevanceState::Judged)

    def grow_classes[@owner](rules: RelevanceState::Settings&, counted: mutable RelevanceCounts& @owner, slots: usize) -> void can[Memory.Allocate, Abort.Panic]:
        counted.keys, counted.counts, counted.used <- |counted|
            keys: mutable darray[i64] @owner = [-1 for _ in 0..<slots * (2 + rules.largest)]
            counts: mutable darray[i64] @owner = [0 for _ in 0..<2 * slots]
            used: mutable darray[i64] @owner = [0]
            _ = |counted, keys, counts, used|
                fresh: mutable RelevanceState::Classes = RelevanceState::Classes{keys: keys[:], counts: counts[:], used: used[:]}
                RelevanceState::regrow(rules, classes_of(counted), fresh)
            (keys, counts, used)

    def grow_records(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, size: usize) -> void can[Memory.Allocate, Abort.Panic]:
        held: usize = counted.alive.count
        resize_records(counted, size)
        for place in held..<size |counted|:
            counted.alive[place] <- 1.u8()
            counted.weight[place] <- 0.0 if rules.odds else 1.0

    def resize_records(counted: mutable RelevanceCounts&, size: usize) -> void can[Memory.Allocate, Abort.Panic]:
        counted.alive.resize(size)
        counted.predicted.resize(size)
        counted.contradicted.resize(size)
        counted.right.resize(size)
        counted.weight.resize(size)

    # The learner with its counts made afresh over a grown view.
    def relearned(settings: Inquirer&, state: mutable Inquiring, view: view[i64]) -> Inquiring error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
        state.counted <-
            sharing: Shared = shared(settings, state, view, true)
            codes: darray[i64] = [sharing.codes[judgement * settings.probes + probe.usize()] for judgement in 0..<state.good.count for probe in view]
            try counted_into(settings, try empty_counts(relevance(settings, view.len), state.good.count, view[:0]), view.len, codes[:], sharing.kinds[:], state.good[:], sharing.count)
        state

    # The judgements as their actions share them: each read through its action's turn and
    # numbered by its group, groups numbered by first judgement; each numbered action's kind.
    struct Shared:
        codes: darray[i64]
        kinds: darray[i64]
        action_kinds: darray[i64]
        count: usize
        values: usize

    # With `imaged`, each judgement of a group with likenesses is read in the image that reads
    # first by its pivot and `view`, as the learner sees it.
    def shared(settings: Inquirer&, state: Inquiring&, view: view[i64], imaged: bool) -> Shared can[Memory.Allocate, Abort.Panic]:
        grouped: ActionGroups = grouping(state)
        codes: darray[i64] = ([code for code in state.codes] if settings.turns.len == settings.probes else [code for row in 0..<state.good.count for code in seen_row(settings, state, state.codes[row * settings.probes..<(row + 1) * settings.probes], state.actions[row].usize(), view, imaged)])
        kinds: darray[i64] = [grouped.action_kinds[action.usize()] for action in state.actions]
        Shared{codes: codes, kinds: kinds, action_kinds: grouped.action_kinds, count: grouped.count, values: ((code if code > high else high for code in state.codes with high: i64 = 0) + 1).usize()}

    # Each numbered action's kind, its group's number by first judgement, and how many groups.
    struct ActionGroups:
        action_kinds: darray[i64]
        count: usize

    def grouping(state: Inquiring&) -> ActionGroups can[Memory.Allocate, Abort.Panic]:
        group_kinds, count =
            for row in 0..<state.good.count |group_kinds: mutable darray[i64] = [-1 for _ in 0..<state.frames.count / 2], count: mutable usize = 0| -> (group_kinds, count):
                continue if group_kinds[state.frames[2 * state.actions[row].usize()].usize()] >= 0
                group_kinds[state.frames[2 * state.actions[row].usize()].usize()] <- count.i64()
                count <- count + 1
        ActionGroups{action_kinds: [group_kinds[state.frames[2 * action].usize()] for action in 0..<state.frames.count / 2], count: count}

    # The kind a world's action is counted under: its group's, or a new one past the rest.
    def kind_of(grouped: ActionGroups&, state: Inquiring&, action: i64) -> i64 can[Abort.Panic]:
        number: i64 = number_of(state.numbers, action)
        grouped.action_kinds[number.usize()] if number.usize() < grouped.action_kinds.count else grouped.count.i64()

    # A row of codes as numbered action `number` reads it: through its frame's turn, and with
    # `imaged` in its group's first image by the pivot and `view`. An unjudged action reads it
    # as it stands.
    def seen_row(settings: Inquirer&, state: Inquiring&, row: view[i64], number: usize, view: view[i64], imaged: bool) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        return [code for code in row] if 2 * number >= state.frames.count
        turned: darray[i64] = [row[settings.turns[state.frames[2 * number + 1].usize() * settings.probes + probe].usize()] for probe in 0..<settings.probes]
        group: usize = state.frames[2 * number].usize()
        return turned if not imaged or not likened(settings, state, group)
        images: darray[i64] = images_of(settings, state, group)
        TurnAlignment::first_image(turned[:], settings.probes, images[:], view, state.pivots[group])

    # What a world's action reads of a row through the view, as `seen_row` reads it.
    def seen(settings: Inquirer&, state: Inquiring&, row: view[i64], action: i64, view: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        read: darray[i64] = seen_row(settings, state, row, number_of(state.numbers, action).usize(), view, true)
        [read[probe.usize()] for probe in view]

    # The judgements as view growth reads them.
    def judgements(settings: Inquirer&, sharing: Shared&, state: Inquiring&) -> ProbeCosts::Judgements:
        ProbeCosts::Judgements{codes: sharing.codes[:], actions: sharing.kinds[:], good: state.good[:], probes: settings.probes, values: sharing.values, kinds: sharing.count}

    def records_of(counted: mutable RelevanceCounts&) -> RelevanceState::Records:
        RelevanceState::Records{alive: counted.alive[:], predicted: counted.predicted[:], contradicted: counted.contradicted[:], right: counted.right[:], weight: counted.weight[:]}

    def classes_of(counted: mutable RelevanceCounts&) -> RelevanceState::Classes:
        RelevanceState::Classes{keys: counted.keys[:], counts: counted.counts[:], used: counted.used[:]}
