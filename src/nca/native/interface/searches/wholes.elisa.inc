"""
The C interface of judging wholes by their parts (THEORY §57) and of choosers heard in turn (§60.5).

Wholes stand one after another: `names` has the names of their parts, the caller's numbers from 0 on and each once in a whole,
up to each whole's entry of `ends`. The caller numbers the parts of all wholes in this order and asks its learners about them.
The function is `int64_t ask(void *context, int64_t question, int64_t part, int64_t other, double *votes)`:

    question   answer
    0          0 or more; `votes` receives how much speaks for the part and against it
    1          0 or more; the part is good if `other` is 1, and bad if it is 0
    2          how much the part shows that no good part has shown, from 0 on
    3          1 where the part and part `other` are the same, else 0

`wholes_against` asks about the first `count` parts, and gives how many of them are judged bad and how far the votes against all
outweigh those for them. `wholes_correct` takes two wholes, the one proposed and the right one, and blames the parts that they
differ in and that the learners have least ground to hold good. `wholes_study` takes every whole offered once the right one is
known, and tells the learners what their votes do not already say.

`choosers_level` writes to `level` which of `count` candidates the choosers hold least against, a later chooser being asked only
about those that the earlier ones leave level, and to `found` how many these are. The function is `int64_t against(void *context,
int64_t chooser, int64_t candidate, double *held)`; it writes at most `width` numbers, what counts most first, and answers how
many.

An answer less than 0, or of more than `width` numbers, ends the call, which then answers 202. A function must not unwind.
Status 20 says that lengths or numbers do not belong together.
"""
include "../../wholes/judging.elisa.inc"
include "../../wholes/turns.elisa.inc"

module WholeInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Stopped: i32 = 202

        const enum PartQuestion of i64:
            Votes = 0
            Judge = 1
            Unmet = 2
            Alike = 3

        def asked(entry: void&, context: uintptr, question: PartQuestion, part: i64, other: i64, votes: mutable f64[2]&) -> i64 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            entry.call_as[fn(uintptr, i64, i64, i64, mutable f64&) -> i64](context, question.i64(), part, other, &votes[0])

        handler static CalledParts(entry: void&, context: uintptr) for PartCaller:
            def votes(part: i64, votes: mutable PartVotes&) -> i64:
                _ = |votes|
                    row: mutable f64[2] = [0.0, 0.0]
                    return -1 if asked(entry, context, PartQuestion.Votes, part, 0, &row) < 0 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                    votes.good <- row[0]
                    votes.bad <- row[1]
                0

            def judge(part: i64, good: bool) -> i64:
                row: mutable f64[2] = [0.0, 0.0]
                asked(entry, context, PartQuestion.Judge, part, (1 if good else 0), &row) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def unmet(part: i64) -> i64:
                row: mutable f64[2] = [0.0, 0.0]
                asked(entry, context, PartQuestion.Unmet, part, 0, &row) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def alike(part: i64, other: i64) -> i64:
                row: mutable f64[2] = [0.0, 0.0]
                asked(entry, context, PartQuestion.Alike, part, other, &row) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # Leaves the numbers that a chooser wrote, or answers less than 0 where there cannot be so many.
        def cut(held: mutable darray[f64]&, count: i64) -> i64 can[Memory.Allocate]:
            return -1 if count < 0 or count.usize() > held.count
            held.resize(count.usize())
            0

        handler static CalledChoosers(entry: void&, context: uintptr, width: usize) for ChooserCaller:
            def against(chooser: i64, candidate: i64, held: mutable darray[f64]&) -> i64:
                held.resize(width)
                cut(held, (entry.call_as[fn(uintptr, i64, i64, mutable f64&) -> i64](context, chooser, candidate, &held[0]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]))

        def status(reason: WholeError) -> i32:
            Shape if reason == WholeError.Malformed else Stopped

    public:
        def against(count: i64, ask: uintptr, context: uintptr, bad: mutable view[i64], weight: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or count < 0 or bad.len != 1 or weight.len != 1
            can PartCaller with CalledParts((ask.cast[void&] can Unsafe.PointerCast), context):
                catch Wholes::against(count):
                    found:
                        bad[0] <- found.bad
                        weight[0] <- found.weight
                        Success
                    error reason: status(reason)

        def correct(names: view[i64], ends: view[i64], ask: uintptr, context: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or any name in names where name < 0
            can PartCaller with CalledParts((ask.cast[void&] can Unsafe.PointerCast), context):
                catch Wholes::correct(NamedParts{names: names, ends: ends}):
                    _: Success
                    error reason: status(reason)

        def study(names: view[i64], ends: view[i64], right: i64, ask: uintptr, context: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or any name in names where name < 0
            can PartCaller with CalledParts((ask.cast[void&] can Unsafe.PointerCast), context):
                catch Wholes::study(NamedParts{names: names, ends: ends}, right):
                    _: Success
                    error reason: status(reason)

        def level(choosers: i64, count: i64, width: i64, against: uintptr, context: uintptr, level: mutable view[i64], found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if against == 0 or choosers < 0 or count < 0 or count.usize() > level.len or width < 1 or found.len != 1
            can ChooserCaller with CalledChoosers((against.cast[void&] can Unsafe.PointerCast), context, width.usize()):
                catch ChooserTurns::level(choosers, count):
                    left:
                        found[0] <- left.count.i64()
                        for place, candidate in left.enumerate() |level| -> Success:
                            level[place] <- candidate
                    error _: Stopped

export fn elisa_agent_wholes_against(count: i64, ask: uintptr, context: uintptr, bad: mutable view[i64], weight: mutable view[f64]) -> i32 = WholeInterface::against
export fn elisa_agent_wholes_correct(names: view[i64], ends: view[i64], ask: uintptr, context: uintptr) -> i32 = WholeInterface::correct
export fn elisa_agent_wholes_study(names: view[i64], ends: view[i64], right: i64, ask: uintptr, context: uintptr) -> i32 = WholeInterface::study
export fn elisa_agent_choosers_level(choosers: i64, count: i64, width: i64, against: uintptr, context: uintptr, level: mutable view[i64], found: mutable view[i64]) -> i32 = WholeInterface::level
