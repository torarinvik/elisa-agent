"""
A learner that chooses what to look at (THEORY §54). A situation is a row of codes, one for each
probe, none negative. The learner is told whether actions were good in situations. It reads later
situations only through its view, the probes that those judgements call for, and says how much
speaks for an action and how much against.

A learner lives in one region, which grows with its judgements. What it answers depends on the order
of the judgements, and not on how its caller names the actions.
"""
include "./inquiry_turns.elisa.inc"
include "./inquiry_growth.elisa.inc"

module Inquiries:
    private:
        def well_set(settings: InquirySettings&, turns: view[i64]) -> bool can[Abort.Panic]:
            return false if not (settings.keep >= 0.0 and settings.keep < 1.0) or not (settings.price >= 0.0) or settings.price == -log(0.0)
            return false if settings.limit < -1 or settings.shortlist < -1 or settings.shortlist == 0 or settings.actions < -1
            return turns.len == 0 if settings.probes == 0
            turns.len > 0 and turns.len % settings.probes == 0 and (all turn in 0..<turns.len / settings.probes where placed(settings, turns[turn * settings.probes:(turn + 1) * settings.probes])) and (all place in 0..<settings.probes where turns[place] == place.i64())

        # Keep one judgement whole; whether its action was never judged before.
        def kept(state: mutable InquiryState&, row: view[i64], action: i64, good: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            fresh: bool = InquiryParts::number_of(state, action) < 0
            numbered(state, action) if fresh
            state.rows.actions.push(InquiryParts::number_of(state, action))
            state.rows.codes.extend(row)
            state.rows.good.push(1 if good else 0)
            state.rows.highest <- (max(high, code) for code in row with high: i64 = state.rows.highest)
            fresh

        def numbered(state: mutable InquiryState&, action: i64) -> void can[Memory.Allocate, Abort.Panic]:
            NumberMaps::put(&state.actions.numbers, action, state.actions.names.count.i64())
            state.actions.frames.extend([state.actions.names.count.i64(), 0])
            state.actions.names.push(action)
            state.actions.pivots.push(-1)
            for _ in 0..<InquiryParts::turn_count(state) |state|:
                state.actions.same.push(0)

        def rows_from(state: InquiryState&, first: usize) -> RelevanceRows can[Abort.Panic]:
            codes: view[i64] = InquiryParts::codes(state)
            RelevanceRows{codes: codes[first * state.settings.probes:], actions: InquiryParts::kinds(state)[first:], good: state.rows.good[first:], kinds: state.actions.names.count, width: state.settings.probes, contexts: codes[:0]}

        # Start over with what was read where actions were judged good, for sets of at most `together` probes.
        def forgotten(state: mutable InquiryState&, together: usize) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            state.meetings.together <- together
            state.meetings.judged <- 0
            selected: darray[i64] = [probe.i64() for probe in 0..<state.settings.probes]
            state.meetings.counted <- RelevanceStore::empty(InquiryParts::counting(state.settings, together), selected[:])

        # Add the judgements made since.
        def met(state: mutable InquiryState&) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for row in state.meetings.judged..<InquiryParts::judgements(state) |state|:
                continue if state.rows.good[row] == 0
                reading: view[i64] = state.rows.codes[row * state.settings.probes:(row + 1) * state.settings.probes]
                judged: RelevanceRows = RelevanceRows{codes: reading, actions: state.rows.actions[row:row + 1], good: state.rows.good[row:row + 1], kinds: state.actions.names.count, width: state.settings.probes, contexts: reading[:0]}
                try RelevanceStore::add(InquiryParts::counting(state.settings, state.meetings.together), &state.meetings.counted, judged)
            state.meetings.judged <- InquiryParts::judgements(state)

        # The view changed, and with it which image of a situation reads first.
        def looked(state: mutable InquiryState&) -> void can[Memory.Allocate, Abort.Panic]:
            if InquiryTurns::looked_elsewhere(state):
                InquiryTurns::sighted(state)
                InquiryGrowth::reopened(state)

        # Learn from the judgement kept last. Whether what is looked at for any action may have changed.
        def followed(state: mutable InquiryState&, fresh: bool) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            turned, told = (InquiryTurns::followed(state, fresh) if InquiryParts::turned(state) else (false, false))
            if turned or told:
                InquiryTurns::sighted(state)
                InquiryGrowth::reopened(state)
            else:
                InquiryTurns::sight_from(state, InquiryParts::judgements(state) - 1)
                try RelevanceStore::add(InquiryParts::rules(state.settings, state.view.count), &state.counted, rows_from(state, InquiryParts::judgements(state) - 1))
            if turned and state.settings.ways.sheds:
                looked(state) if InquiryGrowth::shed(state)
            changed: bool = |state|
                grown: bool = InquiryGrowth::grown(state)
                looked(state) if grown
                grown or turned or told
            if changed:
                try recounted(state)
            changed

        # The codes at the view of a situation of which `codes` has what `images` reads, each probe once.
        def viewed(state: InquiryState&, images: InquiryImages&, codes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return codes.clone() if images.count < 2
            image: usize = first_of(images, codes)
            probes: darray[i64] = distinct(images.order[:])
            [codes[place_of(probes[:], probe).usize()] for probe in images.order[(image + 1) * images.width - state.view.count:(image + 1) * images.width]]

        def first_of(images: InquiryImages&, codes: view[i64]) -> usize can[Memory.Allocate, Abort.Panic]:
            order: darray[i64] =
                probes: darray[i64] = distinct(images.order[:])
                [place_of(probes[:], probe) for probe in images.order]
            FirstImages::earliest(codes, order[:], images.width, images.count)

        def distinct(probes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for probe in probes |found: darray[i64] = []| -> found:
                found.push(probe) if not (any known in found where known == probe)

        def place_of(probes: view[i64], probe: i64) -> i64 can[Abort.Panic]:
            (place + 1 for known in probes while probe != known with place: i64 = 0)

    public:
        def opened(settings: InquirySettings, turns: view[i64], view: view[i64], seed: u64) -> InquiryLearner error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if not well_set(settings, turns) or not placed(settings, view)
            region memory(65536)
            InquiryLearner{
                memory: move memory,
                state: InquiryState{
                    settings: settings,
                    turns: turns.clone(),
                    rows: InquiryRows{codes: [], actions: [], good: [], highest: 0},
                    actions: InquiryActions{numbers: NumberMaps::empty(), names: [], frames: [], same: [], pivots: [], stale: true},
                    sight: InquirySight{codes: [], kinds: []},
                    view: view.clone(),
                    counted: RelevanceStore::empty(InquiryParts::rules(settings, view.len), view),
                    gate: InquiryGate{holds: false, bounds: [], witnesses: [], misses: [], classes: [], verdicts: [], counted: RelevanceStore::empty(InquiryParts::rules(settings, 0), view[:0])},
                    meetings: InquiryMeetings{together: 0, judged: 0, counted: RelevanceStore::empty(InquiryParts::rules(settings, 0), view[:0])},
                    random: seed
                }
            }

        # Count all judgements over the view as it is now.
        def recounted(state: mutable InquiryState&) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            selected: darray[i64] = state.view.clone()
            try RelevanceStore::afresh(InquiryParts::rules(state.settings, selected.count), &state.counted, selected[:], rows_from(state, 0))

        # Whether a view has distinct probes.
        def placed(settings: InquirySettings&, view: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            for probe in view |seen: darray[bool] = [false for _ in 0..<settings.probes]| -> true:
                return false if probe < 0 or probe.usize() >= settings.probes or seen[probe]
                seen[probe] <- true

        # Whether these are whole judgements: codes and actions from 0, and verdicts of 0 or 1.
        def valid(state: InquiryState&, codes: view[i64], actions: view[i64], good: view[u8]) -> bool can[Abort.Panic]:
            good.len == actions.len and rows_valid(state, codes, actions) and (all verdict in good where verdict <= 1)

        # Whether `codes` holds a row for each of `actions`, and there are such actions.
        def rows_valid(state: InquiryState&, codes: view[i64], actions: view[i64]) -> bool can[Abort.Panic]:
            return false if any action in actions where action < 0 or (state.settings.actions >= 0 and action >= state.settings.actions)
            return codes.len == 0 if state.settings.probes == 0
            codes.len % state.settings.probes == 0 and codes.len / state.settings.probes == actions.len and (all code in codes where code >= 0)

        # Judge each action in its situation, in order. Whether what is looked at for any action may have
        # changed. Nothing is learned of judgements that are not whole.
        def judge(state: mutable InquiryState&, codes: view[i64], actions: view[i64], good: view[u8]) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if not valid(state, codes, actions, good)
            for row, action in actions.enumerate() |state, changed: bool = false| -> changed:
                fresh: bool = kept(state, codes[row * state.settings.probes:(row + 1) * state.settings.probes], action, good[row] != 0)
                changed <- (try followed(state, fresh)) or changed

        # The probes that are read to judge an action, each once, in the order they are compared.
        def looks(state: InquiryState&, action: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            images: InquiryImages = InquiryTurns::images(state, InquiryParts::number_of(state, action))
            distinct(images.order[:])

        # The probes of the image that reads first where `codes` has what `looks` names, one for each of the view.
        def first_look(state: InquiryState&, action: i64, codes: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            images: InquiryImages = InquiryTurns::images(state, InquiryParts::number_of(state, action))
            raise EpisodeError.InvalidContract if codes.len != distinct(images.order[:]).count
            image: usize = first_of(images, codes)
            images.order[(image + 1) * images.width - state.view.count:(image + 1) * images.width].clone()

        # The weight that judges the action good and the weight that judges it bad, where the view reads `codes`.
        def weighed(state: mutable InquiryState&, action: i64, codes: view[i64], tallies: mutable view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            requires codes.len == state.view.count and tallies.len == 2
            row: darray[i64] =
                for place, probe in state.view.enumerate() |row: darray[i64] = [0 for _ in 0..<state.settings.probes]| -> row:
                    row[probe.usize()] <- codes[place]
            asked: i64[1] = [InquiryParts::kind_of(state, InquiryParts::number_of(state, action))]
            RelevanceStore::votes(InquiryParts::rules(state.settings, state.view.count), &state.counted, row[:0], state.settings.probes, row[:], asked[:], tallies)

        # The same where `codes` has what `looks` names for the action.
        def votes_looked(state: mutable InquiryState&, action: i64, codes: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            seen: darray[i64] =
                images: InquiryImages = InquiryTurns::images(state, InquiryParts::number_of(state, action))
                raise EpisodeError.InvalidContract if codes.len != distinct(images.order[:]).count
                viewed(state, images, codes)
            weighed(state, action, seen[:], tallies)

        # The same for whole situations, a row for each action.
        def votes(state: mutable InquiryState&, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if tallies.len % 2 != 0 or tallies.len / 2 != actions.len or not rows_valid(state, codes, actions)
            for row, action in actions.enumerate() |state, tallies|:
                looked: darray[i64] = [codes[row * state.settings.probes + probe.usize()] for probe in looks(state, action)]
                try votes_looked(state, action, looked[:], tallies[2 * row:2 * row + 2])

        # What sets of probes, laid end to end in `members`, leave unexplained of an action's judgements and those it
        # shares: the ones outside their class's majority, and the price of each class. Nothing for an action
        # that joined another.
        def costs(state: InquiryState&, members: view[i64], ends: view[i64], action: i64, output: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                ends.len != output.len + 1 or ends[0] != 0 or ends[output.len] != members.len.i64()
                any set in 0..<output.len where ends[set] > ends[set + 1]
                any member in members where member < 0 or member.usize() >= state.settings.probes
            number: i64 = InquiryParts::number_of(state, action)
            for set in 0..<output.len |output|:
                output[set] <- (RelevanceState::subset_cost(InquiryParts::codes(state), InquiryParts::kinds(state), state.rows.good[:], state.settings.probes, members[ends[set].usize()..<ends[set + 1].usize()], number, state.settings.price) if number >= 0 else 0.0)

        # How many sets of at most `together` probes read in this situation what they read in none where the action
        # was judged good. A reading of -1 was never met.
        def unmet(state: mutable InquiryState&, codes: view[i64], action: i64, together: usize) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if codes.len != state.settings.probes
            return 0 if together == 0
            if state.meetings.together != together:
                try forgotten(state, together)
            try met(state)
            RelevanceStore::unmet(InquiryParts::counting(state.settings, together), &state.meetings.counted, codes, InquiryParts::number_of(state, action))
