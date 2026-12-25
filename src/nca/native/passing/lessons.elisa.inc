"""
Passing a skill along a chain of learners, lessons counted by what was paid (THEORY §81).

A run yields lessons and ends paid or not. Only the lessons of paid runs are kept, and teaching goes on until a count of paid
runs is met. What a run and a lesson are and how a learner learns are the caller's.
"""
include "./ratios.elisa.inc"

module Passing:
    private:
        # Plays a run, has its lessons kept if it was paid, and says what came of it.
        def played() -> PlayedRun error[PassingError] can[LessonRuns]:
            run: PlayedRun = try LessonRuns.play()
            if run.paid:
                for lesson in 0..<run.lessons:
                    try LessonRuns.keep(lesson)
            try LessonRuns.ended()
            run

    public:
        # Plays runs until `count` of them were paid or `limit` were played.
        def taught(count: usize, limit: usize) -> CountedLessons error[PassingError] can[LessonRuns]:
            raise PassingError.Malformed if count == 0 or count > limit
            while told.paid < count and told.played < limit |told: CountedLessons = CountedLessons{played: 0, paid: 0, kept: 0, dropped: 0}| -> told:
                run: PlayedRun = try played()
                told <- CountedLessons{played: told.played + 1, paid: told.paid + (1 if run.paid else 0), kept: told.kept + (run.lessons if run.paid else 0), dropped: told.dropped + (0 if run.paid else run.lessons)}

        # Has each of so many learners taught by the one before.
        def chained(links: usize) -> void error[PassingError] can[ChainedPupils]:
            for link in 0..<links:
                try ChainedPupils.teach(link)

        # The least error that no learner of a chain passes once under it (Theorem 81.1).
        def level(recovered: Ratio, shortfall: Ratio) -> Ratio error[RatioError]:
            raise RatioError.Outside if recovered.over <= 0 or recovered.over > recovered.under or shortfall.over < 0
            try Ratios::divided(shortfall, recovered)

        # What learning alone cost over what being taught did.
        def gain(alone: i64, taught: i64) -> Ratio error[RatioError]:
            raise RatioError.Outside if taught <= 0
            try Ratios::divided(Ratio{over: alone, under: 1}, Ratio{over: taught, under: 1})

        # The score of each learner but the first over that of its teacher, the one before.
        def carried(scores: view[Ratio]) -> darray[Ratio] error[RatioError] can[Memory.Allocate, Abort.Panic]:
            return [] if scores.len == 0
            raise RatioError.Outside if any score in scores[0:scores.len - 1] where score.over <= 0
            [try Ratios::divided(score, scores[place]) for place, score in scores[1:].enumerate()]
