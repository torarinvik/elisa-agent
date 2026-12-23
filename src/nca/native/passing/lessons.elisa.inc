"""
Passing a skill along a chain of learners, lessons counted by what was paid (THEORY §81).

A run yields lessons and ends paid or not. Only the lessons of paid runs are kept, and teaching goes on until a count of paid
runs is met. What a run and a lesson are and how a learner learns are the caller's.
"""
include "./ratios.elisa.inc"

error PassingError:
    # A count is not positive or greater than its limit.
    Malformed
    # The caller ended the teaching.
    Stopped

struct PlayedRun:
    lessons: mutable i64
    paid: mutable bool

effect LessonCaller:
    # Plays a run with the pupil as it now is and says what came of it. Here and below an answer less than 0 ends the teaching.
    def play(run: mutable PlayedRun&) -> i64
    # Has the pupil keep a lesson of the last run.
    def keep(lesson: i64) -> i64
    # The last run is over, and its lessons are kept or dropped.
    def ended() -> i64

effect PupilCaller:
    # Has the learner of a link teach the next, the first teacher being that of link 0.
    def teach(link: i64) -> i64

# The runs played, those of them that were paid, and the lessons kept and dropped.
struct CountedLessons:
    played: i64
    paid: i64
    kept: i64
    dropped: i64

module Passing:
    private:
        def went_on(answer: i64) -> void error[PassingError]:
            raise PassingError.Stopped if answer < 0

        # Plays a run, has its lessons kept if it was paid, and says what came of it.
        def played() -> PlayedRun error[PassingError] can[LessonCaller]:
            run: mutable PlayedRun = PlayedRun{lessons: 0, paid: false}
            try went_on(LessonCaller.play(&run))
            raise PassingError.Stopped if run.lessons < 0
            if run.paid:
                for lesson in 0..<run.lessons:
                    try went_on(LessonCaller.keep(lesson))
            try went_on(LessonCaller.ended())
            run

    public:
        # Plays runs until `count` of them were paid or `limit` were played.
        def taught(count: i64, limit: i64) -> CountedLessons error[PassingError] can[LessonCaller]:
            raise PassingError.Malformed if count < 1 or count > limit
            while told.paid < count and told.played < limit |told: CountedLessons = CountedLessons{played: 0, paid: 0, kept: 0, dropped: 0}| -> told:
                run: PlayedRun = try played()
                told <- CountedLessons{played: told.played + 1, paid: told.paid + (1 if run.paid else 0), kept: told.kept + (run.lessons if run.paid else 0), dropped: told.dropped + (0 if run.paid else run.lessons)}

        # Has each of so many learners taught by the one before.
        def chained(links: i64) -> void error[PassingError] can[PupilCaller]:
            raise PassingError.Malformed if links < 0
            for link in 0..<links:
                try went_on(PupilCaller.teach(link))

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
