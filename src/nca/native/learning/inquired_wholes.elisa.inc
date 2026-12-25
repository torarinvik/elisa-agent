"""
Wholes judged by their parts (THEORY §57) where inquiring learners serve the parts and each part is a row of codes. The
learners are given by their addresses, one for each sort, and stay the caller's.
"""
include "../interface/handles.elisa.inc"
include "./inquiry_image.elisa.inc"
include "../public/inquiring/judged_wholes.elisa"

struct InquiredParts:
    learners: view[uintptr]
    sorts: view[i64]
    codes: view[i64]
    # Where the codes of each part start, and where the last end.
    starts: view[i64]
    # The action that each part is judged for.
    actions: view[i64]
    together: usize

module InquiredWholes:
    public:
        # Two numbers for each whole: the parts held bad for its action, and how far the votes against all parts outweigh
        # those for them.
        def weigh(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], actions: view[i64], against: mutable view[f64]) -> void error[PartError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            raise PartError.Malformed if actions.len != ends.len or against.len != 2 * ends.len
            starts: darray[i64] = get laid(learners, sorts, names, ends, codes) else raise PartError.Malformed
            each: darray[i64] = spread(ends, actions, sorts.len)
            can JudgedParts with AskedInquiries(InquiredParts{learners: learners, sorts: sorts, codes: codes, starts: starts[:], actions: each[:], together: 1}):
                found: darray[AgainstWhole] = try Wholes::against(LaidWholes{names: names, ends: ends})
                for place, whole in found.enumerate() |against|:
                    against[2 * place] <- whole.parts.f64()
                    against[2 * place + 1] <- whole.weight

        # The second of two wholes was right in place of the first.
        def correct(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], action: i64, together: i64) -> void error[PartError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            raise PartError.Malformed if action < 0 or together < 0
            starts: darray[i64] = get laid(learners, sorts, names, ends, codes) else raise PartError.Malformed
            each: darray[i64] = [action for _ in sorts]
            can JudgedParts with AskedInquiries(InquiredParts{learners: learners, sorts: sorts, codes: codes, starts: starts[:], actions: each[:], together: together.usize()}):
                try Wholes::correct(LaidWholes{names: names, ends: ends})

        # One of several wholes is right.
        def study(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], right: i64, action: i64) -> void error[PartError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            raise PartError.Malformed if action < 0 or right < 0
            starts: darray[i64] = get laid(learners, sorts, names, ends, codes) else raise PartError.Malformed
            each: darray[i64] = [action for _ in sorts]
            can JudgedParts with AskedInquiries(InquiredParts{learners: learners, sorts: sorts, codes: codes, starts: starts[:], actions: each[:], together: 1}):
                try Wholes::study(LaidWholes{names: names, ends: ends}, right.usize())

        # What a learner answers about a part. Each learner is given whole to what makes it grow, as `Handles::at` asks.
        def votes(asked: InquiredParts, part: usize) -> JudgementVotes error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try voted(Handles::at[InquiryLearner](asked.learners[asked.sorts[part].usize()]), row_of(asked, part), asked.actions[part])

        def unmet(asked: InquiredParts, part: usize) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try unmet_sets(Handles::at[InquiryLearner](asked.learners[asked.sorts[part].usize()]), row_of(asked, part), asked.actions[part], asked.together)

        def judge(asked: InquiredParts, part: usize, good: bool) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try judged(Handles::at[InquiryLearner](asked.learners[asked.sorts[part].usize()]), row_of(asked, part), asked.actions[part], good)

        def same(asked: InquiredParts, part: usize, other: usize) -> bool can[Abort.Panic]:
            return false if asked.sorts[part] != asked.sorts[other]
            all probe in 0..<row_of(asked, part).len where row_of(asked, part)[probe] == row_of(asked, other)[probe]

    private:
        def probes_of(learner: InquiryLearner&) -> usize:
            learner.state.settings.probes

        # Where the codes of each part start, or null where the parts and their learners do not fit.
        def laid(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64]) -> darray[i64]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return null if sorts.len != names.len or not Wholes::well_laid(LaidWholes{names: names, ends: ends})
            return null if any learner in learners where learner == 0
            return null if any sort in sorts where sort < 0 or sort.usize() >= learners.len
            return null if any code in codes where code < 0
            starts: darray[i64] =
                for sort in sorts |starts: darray[i64] = [0], reached: i64 = 0| -> starts:
                    reached <- reached + probes_of(Handles::at[InquiryLearner](learners[sort.usize()])).i64()
                    starts.push(reached)
            starts if starts[starts.count - 1] == codes.len.i64() else null

        # For each part the action of its whole.
        def spread(ends: view[i64], actions: view[i64], parts: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for part in 0..<parts |found: darray[i64] = [], whole: usize = 0| -> found:
                while whole + 1 < ends.len and ends[whole] <= part.i64() |whole|:
                    whole <- whole + 1
                found.push(actions[whole])

        def voted(learner: mutable InquiryLearner&, row: view[i64], action: i64) -> JudgementVotes error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            tallies: mutable f64[2] = []
            _ = |tallies, learner|
                asked: i64[1] = [action]
                try Inquiries::votes(&learner.state, row, asked[:], tallies[:])
            JudgementVotes{good: tallies[0], bad: tallies[1]}

        def judged(learner: mutable InquiryLearner&, row: view[i64], action: i64, good: bool) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            actions: i64[1] = [action]
            verdicts: u8[1] = [1 if good else 0]
            _ = try Inquiries::judge(&learner.state, row, actions[:], verdicts[:])

        def unmet_sets(learner: mutable InquiryLearner&, row: view[i64], action: i64, together: usize) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            (try Inquiries::unmet(&learner.state, row, action, together)).i64()

        def row_of(asked: InquiredParts, part: usize) -> view[i64] can[Abort.Panic]:
            asked.codes[asked.starts[part].usize():asked.starts[part + 1].usize()]

handler static AskedInquiries(asked: InquiredParts) for JudgedParts:
    def votes(part: usize) -> JudgementVotes error[PartError]:
        catch InquiredWholes::votes(asked, part):
            found: found
            error _: raise PartError.Refused

    def unmet(part: usize) -> i64 error[PartError]:
        catch InquiredWholes::unmet(asked, part):
            count: count
            error _: raise PartError.Refused

    def judge(part: usize, good: bool) -> void error[PartError]:
        catch InquiredWholes::judge(asked, part, good):
            _: pass
            error _: raise PartError.Refused

    def same(part: usize, other: usize) -> bool error[PartError]:
        InquiredWholes::same(asked, part, other)
