"""
Choosing among a caller's hypotheses or learners by what they answer on cases.

A table of behaviours keeps one hypothesis of each class that answers alike on a pool of inputs. A goal narrows such a
table on its own cases, and one whose label matches no class lies outside of it. Learners are ranked by how many cases
kept from them they answer rightly. The caller has the hypotheses, the learners and the cases, and answers with numbers.
"""
include "../planning_parts/word_table.elisa.inc"

extern sqrt(x: f64) -> f64

error SubjectError:
    # Counts do not fit together, or are not positive.
    Malformed
    # The caller could not go on.
    Stopped

effect SubjectCaller:
    # What a subject answers on a case, 0 or more, or less than 0 to stop.
    def ask(subject: i64, case: i64) -> i64

# The classes of behaviour met on a pool of this size.
struct BehaviourClasses:
    memory: owned region
    width: usize
    behaviours: mutable WordTable @memory

struct Narrowed:
    # The first hypothesis that agrees with the cases read, or -1.
    hypothesis: i64
    labels: i64
    evaluations: i64

module Subjects:
    private:
        def asked(subject: i64, case: i64) -> i64 error[SubjectError] can[SubjectCaller]:
            answer: i64 = SubjectCaller.ask(subject, case)
            raise SubjectError.Stopped if answer < 0
            answer

        # The sum with what rounding lost added back at the end, as Python adds floating-point numbers.
        def compensated(values: view[f64]) -> f64:
            for value in values |total: f64 = 0.0, lost: f64 = 0.0| -> total + lost:
                next: f64 = total + value
                lost <- lost + ((total - next) + value if (total if total >= 0.0 else -total) >= (value if value >= 0.0 else -value) else (value - next) + total)
                total <- next

        # Keeps the hypotheses that answer as the label does.
        def keep_agreeing(remaining: mutable darray[i64]&, case: i64, label: i64) -> void error[SubjectError] can[SubjectCaller, Memory.Allocate, Abort.Panic]:
            kept: usize =
                for place in 0..<remaining.count |remaining, kept: usize = 0| -> kept:
                    if (try asked(remaining[place], case)) == label:
                        remaining[kept] <- remaining[place]
                        kept <- kept + 1
            remaining.resize(kept)

        # How many of the cases kept from it a learner answers rightly, or -1 for one that learns nothing.
        def scored(learner: i64, cases: i64, every: i64) -> i64 error[SubjectError] can[SubjectCaller, Abort.Panic]:
            return -1 if (try asked(learner, -1)) == 0
            for number in 0..<(cases + every - 1) / every |score: i64 = 0| -> score:
                score <- score + (1 if (try asked(learner, number * every)) != 0 else 0)

    public:
        # A budget divided among contracts in proportion to the root of their goal counts, each at least 1 (THEORY §50.10).
        def budget_shares(goals: view[i64], budget: i64) -> darray[i64] error[SubjectError] can[Memory.Allocate, Abort.Panic]:
            raise SubjectError.Malformed if budget < 1 or goals.len == 0 or any count in goals where count < 1
            shares: darray[i64] =
                roots: darray[f64] = [sqrt(count.f64()) for count in goals]
                total: f64 = compensated(roots[:])
                [(budget.f64() * root / total).i64() for root in roots]
            [share if share > 1 else 1 for share in shares]

        def classes(width: i64) -> BehaviourClasses error[SubjectError] can[Memory.Allocate, Abort.Panic]:
            raise SubjectError.Malformed if width < 1
            region memory(4096)
            BehaviourClasses{memory: move memory, width: width.usize(), behaviours: WordTables::empty()}

        # Whether a behaviour, a number for the answer on each input of the pool, is a new class, which is then kept.
        def add(classes: mutable BehaviourClasses&, behaviour: view[i64]) -> bool error[SubjectError] can[Memory.Allocate, Abort.Panic]:
            raise SubjectError.Malformed if behaviour.len != classes.width
            WordTables::count(&classes.behaviours) == WordTables::intern(&classes.behaviours, behaviour)

        # The answers of a class, by its number in the order in which the classes were met.
        def behaviour(classes: BehaviourClasses&, number: i64) -> darray[i64] error[SubjectError] can[Memory.Allocate, Abort.Panic]:
            raise SubjectError.Malformed if number < 0 or number >= WordTables::count(&classes.behaviours)
            WordTables::entry(&classes.behaviours, number).clone()

        # Reads cases in turn until at most one hypothesis agrees with all of them. Subject -1 is a case's label.
        def narrowed(hypotheses: i64, cases: i64) -> Narrowed error[SubjectError] can[SubjectCaller, Memory.Allocate, Abort.Panic]:
            raise SubjectError.Malformed if hypotheses < 0 or cases < 0
            started: darray[i64] = [hypothesis for hypothesis in 0..<hypotheses]
            for case in 0..<cases |remaining: darray[i64] = started, labels: i64 = 0, evaluations: i64 = 0| -> Narrowed{hypothesis: remaining[0] if remaining.count > 0 else -1, labels: labels, evaluations: evaluations}:
                break if remaining.count <= 1 and labels > 0
                label: i64 = try asked(-1, case)
                labels <- labels + 1
                evaluations <- evaluations + remaining.count.i64()
                try keep_agreeing(&remaining, case, label)

        # Lets each learner learn, which case -1 asks for and which it answers with 0 if there is nothing to score, and
        # scores it on every so many cases, from the first on. Gives those that score above 0, the best first and equal
        # ones in their order. `scores` receives each score, or -1 for a learner that learned nothing.
        def ranked(learners: i64, cases: i64, every: i64, scores: mutable view[i64]) -> darray[i64] error[SubjectError] can[SubjectCaller, Memory.Allocate, Abort.Panic]:
            raise SubjectError.Malformed if learners < 0 or cases < 0 or every < 1 or scores.len.i64() != learners
            for learner in 0..<learners |scores, order: darray[i64] = []| -> order:
                scores[learner] <- try scored(learner, cases, every)
                continue if scores[learner] <= 0
                order.push(learner)
                while place > 0 and scores[order[place - 1]] < scores[learner] |order, place: usize = order.count - 1|:
                    order[place] <- order[place - 1]
                    order[place - 1] <- learner
                    place <- place - 1
