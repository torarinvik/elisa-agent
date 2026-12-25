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

        def counted(answer: i64) -> usize error[AheadError]:
            raise AheadError.Stopped if answer < 0
            answer.usize()

        def went_on(answer: i64) -> void error[PassingError]:
            raise PassingError.Stopped if answer < 0

        handler static CalledAhead(entry: void&, context: uintptr) for SituationsAhead:
            def ruled_out(level: usize, action: usize) -> bool error[AheadError]:
                (try counted(entry.call_as[fn(uintptr, i64, i64, i64) -> i64](context, 0, level.i64(), action.i64()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])) != 0

            def follow(level: usize, action: usize) -> bool error[AheadError]:
                (try counted(entry.call_as[fn(uintptr, i64, i64, i64) -> i64](context, 1, level.i64(), action.i64()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])) != 0

            def options(level: usize) -> usize error[AheadError]:
                try counted(entry.call_as[fn(uintptr, i64, i64, i64) -> i64](context, 2, level.i64(), 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

        # What a caller says of a run.
        def read_run(answer: i64) -> PlayedRun error[PassingError]:
            raise PassingError.Stopped if answer < -9223372036854775807
            PlayedRun{lessons: (answer if answer >= 0 else -1 - answer).usize(), paid: answer >= 0}

        handler static CalledLessons(entry: void&, context: uintptr) for LessonRuns:
            def play() -> PlayedRun error[PassingError]:
                try read_run(entry.call_as[fn(uintptr, i64, i64) -> i64](context, 0, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def keep(lesson: usize) -> void error[PassingError]:
                try went_on(entry.call_as[fn(uintptr, i64, i64) -> i64](context, 1, lesson.i64()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def ended() -> void error[PassingError]:
                try went_on(entry.call_as[fn(uintptr, i64, i64) -> i64](context, 2, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

    public:
        def furthest(count: i64, depth: i64, ask: uintptr, context: uintptr, actions: mutable view[i64], found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or found.len != 1 or count < 0 or count.usize() > actions.len
            can SituationsAhead with CalledAhead((ask.cast[void&] can Unsafe.PointerCast), context):
                catch LookingAhead::furthest(count.usize(), max(depth, 0).usize()):
                    kept:
                        found[0] <- kept.count.i64()
                        actions[0:kept.count] <- [action.i64() for action in kept]
                        Success
                    error _: Stopped

        def teach(count: i64, limit: i64, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or counts.len != 4
            return Malformed if count < 1 or limit < 1
            can LessonRuns with CalledLessons((ask.cast[void&] can Unsafe.PointerCast), context):
                catch Passing::taught(count.usize(), limit.usize()):
                    told:
                        row: i64[4] = [told.played.i64(), told.paid.i64(), told.kept.i64(), told.dropped.i64()]
                        counts[:] <- row[:]
                        Success
                    error reason: Malformed if reason == PassingError.Malformed else Stopped

export fn elisa_agent_ahead_furthest(count: i64, depth: i64, ask: uintptr, context: uintptr, actions: mutable view[i64], found: mutable view[i64]) -> i32 = PassingInterface::furthest
export fn elisa_agent_lessons_teach(count: i64, limit: i64, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 = PassingInterface::teach
