"""
An inquiring learner run against a world with no host in the loop (THEORY §54).

Each step the world offers actions, each with the readings of its situation, one code per
probe. The learner takes the one its judgements believe good by the widest majority, or else
a guess that avoids bad majorities, and the world gives its verdict, which the learner judges.

A world library exports `nca_world_v1(step, chosen, rows, room) -> i64`. With `chosen`
negative it writes the step's offers into `rows`, each an action number followed by one
code per probe, and returns how many: -1 when the world has ended, or -2 minus the entries
it needs when `room` is short. With `chosen` the index of an offer it returns 1 when that
offer is good, 0 when it is bad and -1 on failure. Action numbers and codes are non-negative.
"""
include "./inquiry_learner.elisa.inc"
include "./relevance/choice.elisa.inc"

# The learner sees offers and verdicts. The library handler supplies the ABI's choice flag.
effect InquiryWorld:
    def offers(step: i64, rows: mutable view[i64]) -> i64
    def verdict(step: i64, chosen: i64) -> i64

module InquiryLoop:
    public:
        # What each step chose: the offer's action number and the verdict on it.
        struct ChosenSteps:
            actions: mutable view[i64]
            verdicts: mutable view[u8]

        # The place among whole situations, a row for each action, that is believed good by the widest majority, the
        # first of equals. Failing any, a guess among those no bad majority judges, or among all.
        def decide(state: mutable InquiryState&, codes: view[i64], actions: view[i64]) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if actions.len == 0
            selected, following = |state|
                tallies: mutable darray[f64] = [0.0 for _ in 0..<2 * actions.len]
                try Inquiries::votes(state, codes, actions, tallies[:])
                RelevanceChoice::decision(tallies[:], state.random)
            state.random <- following
            selected

        handler static LibraryWorld(entry: void&) for InquiryWorld:
            def offers(step: i64, rows: mutable view[i64]) -> i64:
                entry.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step, -1, &rows[0], rows.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def verdict(step: i64, chosen: i64) -> i64:
                # The ABI requires a valid address even when there are no output rows.
                unused: mutable i64 = 0
                entry.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step, chosen, &unused, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        const WorldEnded: i64 = -1

        # Runs the learner for one step per entry of `steps`, the world's steps from `first` on, and returns how
        # many ran before the world ended. Those are filled in.
        def run(state: mutable InquiryState&, first: i64, steps: mutable ChosenSteps&) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic, InquiryWorld]:
            for step in 0..<steps.verdicts.len |state, steps, taken: usize = 0| -> taken:
                offers: Offered = try offered(first + step.i64(), state.settings.probes)
                break if offers.count == 0
                try stepped(state, offers, first + step.i64(), step, steps)
                taken <- step + 1

    # The offers of one step: an action number and a row of codes for each.
    struct Offered:
        count: usize
        actions: darray[i64]
        codes: darray[i64]

    # One step: the offer chosen, the world's verdict on it written into `steps`, and the judgement learned from.
    def stepped(state: mutable InquiryState&, offers: Offered&, number: i64, step: usize, steps: mutable ChosenSteps&) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, InquiryWorld]:
        chosen: usize = try decide(state, offers.codes[:], offers.actions[:])
        steps.actions[step] <- offers.actions[chosen]
        steps.verdicts[step] <-
            verdict: i64 = InquiryWorld.verdict(number, chosen.i64())
            raise EpisodeError.InvalidResponse if verdict != 0 and verdict != 1
            verdict.u8()
        _ = try Inquiries::judge(state, offers.codes[chosen * state.settings.probes..<(chosen + 1) * state.settings.probes], offers.actions[chosen:chosen + 1], steps.verdicts[step:step + 1])

    # The world's offers for `step`, asking again with more room when it needs it.
    def offered(step: i64, probes: usize) -> Offered error[EpisodeError] can[Memory.Allocate, Abort.Panic, InquiryWorld]:
        count, rows =
            while true |room: usize = 8 * (1 + probes), rows: mutable darray[i64] = [], status: i64 = 0| -> (status, rows):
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
