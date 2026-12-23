"""
The C interface of wholes judged by their parts (THEORY §57). A whole is good when every part is, and one inquiring
learner serves all parts of a sort: `learners` holds a handle of `inquiry_open` for each sort.

Wholes are laid end to end. Each part has a number in `sorts`, the place of its learner, one in `names`, which no other
part of its whole has, and in `codes` a code for each probe of its learner, as `inquiry_judge` takes them. `ends` tells
after which part each whole ends. Two parts are the same when their sorts and all their codes are.

`wholes_weigh` gives two numbers for each whole: how many parts the votes hold bad for the action given for it, and how
far the votes against all its parts outweigh those for them. The whole to choose has the least first number, and of
those the least second. `wholes_correct` is told of two wholes that the second was right in place of the first: it
judges all parts of the right one good, and of the parts the other has otherwise those bad that are least held good,
and among these those with the most sets of at most `together` probes that no good part has shown. `wholes_study` is
told which of several wholes is right, and judges what the votes do not say already.

An error of a learner ends a call, and what was judged before it stays learned.
"""
include "../handles.elisa.inc"
include "../../learning/inquiry_image.elisa.inc"
include "../../learning/wholes.elisa.inc"

struct InquiredParts:
    learners: view[uintptr]
    sorts: view[i64]
    codes: view[i64]
    # Where the codes of each part start, and where the last end.
    starts: view[i64]
    # The action that each part is judged for.
    actions: view[i64]
    together: usize

module WholesInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Refused: i32 = 85

        def status(reason: PartError) -> i32:
            Shape if reason == PartError.Malformed else Refused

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

        # For each part the action of its whole. `actions` has one for each whole, or one for all.
        def spread(ends: view[i64], actions: view[i64], parts: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for part in 0..<parts |found: darray[i64] = [], whole: usize = 0| -> found:
                while whole + 1 < ends.len and ends[whole] <= part.i64() |whole|:
                    whole <- whole + 1
                found.push(actions[0] if actions.len == 1 else actions[whole])

    public:
        def weigh(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], actions: view[i64], against: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if actions.len != ends.len or against.len != 2 * ends.len
            starts: darray[i64] = get laid(learners, sorts, names, ends, codes) else return Shape
            each: darray[i64] = spread(ends, actions, sorts.len)
            can PartLearners with AskedInquiries(InquiredParts{learners: learners, sorts: sorts, codes: codes, starts: starts[:], actions: each[:], together: 1}):
                return catch Wholes::against(LaidWholes{names: names, ends: ends}):
                    found:
                        for place, whole in found.enumerate() |against| -> Success:
                            against[2 * place] <- whole.parts.f64()
                            against[2 * place + 1] <- whole.weight
                    error reason: status(reason)

        def correct(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], action: i64, together: i64) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if action < 0 or together < 0
            starts: darray[i64] = get laid(learners, sorts, names, ends, codes) else return Shape
            each: darray[i64] = [action for _ in sorts]
            can PartLearners with AskedInquiries(InquiredParts{learners: learners, sorts: sorts, codes: codes, starts: starts[:], actions: each[:], together: together.usize()}):
                return catch Wholes::correct(LaidWholes{names: names, ends: ends}):
                    _: Success
                    error reason: status(reason)

        def study(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], right: i64, action: i64) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if action < 0 or right < 0
            starts: darray[i64] = get laid(learners, sorts, names, ends, codes) else return Shape
            each: darray[i64] = [action for _ in sorts]
            can PartLearners with AskedInquiries(InquiredParts{learners: learners, sorts: sorts, codes: codes, starts: starts[:], actions: each[:], together: 1}):
                return catch Wholes::study(LaidWholes{names: names, ends: ends}, right.usize()):
                    _: Success
                    error reason: status(reason)

# The learners behind the handles. Each is given whole to what makes it grow, as `Handles::at` asks.
module InquiredWholes:
    public:
        def votes(asked: InquiredParts, part: usize) -> PartVotes error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try voted(Handles::at[InquiryLearner](asked.learners[asked.sorts[part].usize()]), row_of(asked, part), asked.actions[part])

        def unmet(asked: InquiredParts, part: usize) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try unmet_sets(Handles::at[InquiryLearner](asked.learners[asked.sorts[part].usize()]), row_of(asked, part), asked.actions[part], asked.together)

        def judge(asked: InquiredParts, part: usize, good: bool) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try judged(Handles::at[InquiryLearner](asked.learners[asked.sorts[part].usize()]), row_of(asked, part), asked.actions[part], good)

        def same(asked: InquiredParts, part: usize, other: usize) -> bool can[Abort.Panic]:
            return false if asked.sorts[part] != asked.sorts[other]
            all probe in 0..<row_of(asked, part).len where row_of(asked, part)[probe] == row_of(asked, other)[probe]

    private:
        def voted(learner: mutable InquiryLearner&, row: view[i64], action: i64) -> PartVotes error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            tallies: mutable f64[2] = []
            _ = |tallies|
                asked: i64[1] = [action]
                try Inquiries::votes(&learner.state, row, asked[:], tallies[:])
            PartVotes{good: tallies[0], bad: tallies[1]}

        def judged(learner: mutable InquiryLearner&, row: view[i64], action: i64, good: bool) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            actions: i64[1] = [action]
            verdicts: u8[1] = [1 if good else 0]
            _ = try Inquiries::judge(&learner.state, row, actions[:], verdicts[:])

        def unmet_sets(learner: mutable InquiryLearner&, row: view[i64], action: i64, together: usize) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            (try Inquiries::unmet(&learner.state, row, action, together)).i64()

        def row_of(asked: InquiredParts, part: usize) -> view[i64] can[Abort.Panic]:
            asked.codes[asked.starts[part].usize():asked.starts[part + 1].usize()]

handler static AskedInquiries(asked: InquiredParts) for PartLearners:
    def votes(part: usize) -> PartVotes error[PartError]:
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

export fn elisa_agent_wholes_weigh(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], actions: view[i64], against: mutable view[f64]) -> i32 = WholesInterface::weigh
export fn elisa_agent_wholes_correct(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], action: i64, together: i64) -> i32 = WholesInterface::correct
export fn elisa_agent_wholes_study(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], right: i64, action: i64) -> i32 = WholesInterface::study
