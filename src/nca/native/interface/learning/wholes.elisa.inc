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
include "../../learning/inquired_wholes.elisa.inc"

module WholesInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Refused: i32 = 85

        def status(reason: PartError) -> i32:
            Shape if reason == PartError.Malformed else Refused

    public:
        def weigh(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], actions: view[i64], against: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            catch InquiredWholes::weigh(learners, sorts, names, ends, codes, actions, against):
                _: Success
                error reason: status(reason)

        def correct(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], action: i64, together: i64) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            catch InquiredWholes::correct(learners, sorts, names, ends, codes, action, together):
                _: Success
                error reason: status(reason)

        def study(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], right: i64, action: i64) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            catch InquiredWholes::study(learners, sorts, names, ends, codes, right, action):
                _: Success
                error reason: status(reason)

export fn elisa_agent_wholes_weigh(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], actions: view[i64], against: mutable view[f64]) -> i32 = WholesInterface::weigh
export fn elisa_agent_wholes_correct(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], action: i64, together: i64) -> i32 = WholesInterface::correct
export fn elisa_agent_wholes_study(learners: view[uintptr], sorts: view[i64], names: view[i64], ends: view[i64], codes: view[i64], right: i64, action: i64) -> i32 = WholesInterface::study
