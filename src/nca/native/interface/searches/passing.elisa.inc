"""
The C interface of looking ahead through what follows an action (THEORY §56) and of teaching to a count of paid runs (§81).

An action lasts a step unless it is ruled out, and one more than the longest lasting of those open in what follows it.
`ahead_furthest` writes to `actions` which of the first `count` actions last longest, up to `depth` steps, and to `found` how
many these are. The function is `int64_t ask(void *context, int64_t question, int64_t level, int64_t action)`. The caller
holds one situation for each level, that of level 0 being where the look begins:

    question   answer
    0          1 if the action, open at the level, is ruled out, else 0
    1          1 once what follows the action is the situation of the next level, or 0 where it cannot be said
    2          how many actions are open at the level; `action` says nothing

`lessons_teach` plays runs until `count` of them were paid or `limit` were played, and has only the lessons of paid runs kept.
`counts` receives the runs played and paid and the lessons kept and dropped. The function is `int64_t ask(void *context,
int64_t question, int64_t lesson)`:

    question   answer
    0          a run is played: the number of its lessons if it was paid, or -1 less that number if not
    1          0 or more; the lesson of the last run is kept
    2          0 or more; the last run is over

A function must not unwind. An answer less than 0 where the tables allow none, or of -2^63, ends the call, which then answers
202. Status 20 says that lengths do not belong together, and 200 that a count is not positive or greater than its limit.
"""
include "../../passing/ahead.elisa.inc"
include "../../passing/lessons.elisa.inc"

module PassingInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        handler static CalledAhead(entry: void&, context: uintptr) for AheadCaller:
            def ruled_out(level: i64, action: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64) -> i64](context, 0, level, action) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def follow(level: i64, action: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64) -> i64](context, 1, level, action) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def options(level: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64) -> i64](context, 2, level, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # Reads what a caller says of a run.
        def read_run(run: mutable PlayedRun&, answer: i64) -> i64:
            return -1 if answer < -9223372036854775807
            run.paid <- answer >= 0
            run.lessons <- answer if answer >= 0 else -1 - answer
            0

        handler static CalledLessons(entry: void&, context: uintptr) for LessonCaller:
            def play(run: mutable PlayedRun&) -> i64:
                read_run(run, (entry.call_as[fn(uintptr, i64, i64) -> i64](context, 0, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]))

            def keep(lesson: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64) -> i64](context, 1, lesson) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def ended() -> i64:
                entry.call_as[fn(uintptr, i64, i64) -> i64](context, 2, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def written(values: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            for place, value in values.enumerate() |output| -> Success:
                output[place] <- value

    public:
        def furthest(count: i64, depth: i64, ask: uintptr, context: uintptr, actions: mutable view[i64], found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or found.len != 1 or count < 0 or count.usize() > actions.len
            can AheadCaller with CalledAhead((ask.cast[void&] can Unsafe.PointerCast), context):
                catch LookingAhead::furthest(count, depth):
                    kept:
                        found[0] <- kept.count.i64()
                        written(kept[:], actions)
                    error _: Stopped

        def teach(count: i64, limit: i64, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or counts.len != 4
            can LessonCaller with CalledLessons((ask.cast[void&] can Unsafe.PointerCast), context):
                catch Passing::taught(count, limit):
                    told:
                        row: i64[4] = [told.played, told.paid, told.kept, told.dropped]
                        written(row[:], counts)
                    error reason: Malformed if reason == PassingError.Malformed else Stopped

export fn elisa_agent_ahead_furthest(count: i64, depth: i64, ask: uintptr, context: uintptr, actions: mutable view[i64], found: mutable view[i64]) -> i32 = PassingInterface::furthest
export fn elisa_agent_lessons_teach(count: i64, limit: i64, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 = PassingInterface::teach
