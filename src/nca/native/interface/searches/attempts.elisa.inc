"""
The C interface of one budget shared among attempts that can each go on where they stopped (THEORY §49.2–49.3,
`searches/attempts.elisa.inc`), of tables of behaviours (`searches/subjects.elisa.inc`) and of the ranking
of learners (`public/learned/portfolio.elisa`).

`attempts_open` shares `budget` among attempts, numbered from 0. With `doubling`, rounds double what each may have spent
in all; otherwise what is left is divided equally, and `attempts_allow` starts each call with a new budget, which counts
what was spent before. `attempts_next` gives the attempt to let go on, or -1 where nothing more may be done, and what it
may have spent in all. `attempts_report` keeps what it has spent in all and whether it reached its goal, or answers 207.
`attempts_spent` copies what each has spent.

`behaviours_open` starts a table of the classes of behaviour on a pool of `width` inputs, and `behaviours_add` tells
whether a behaviour, a number for the answer on each input, is a new class.

`subjects_narrow` reads cases in turn until at most one of the hypotheses agrees with all of them. `found` receives that
hypothesis or -1, how many cases it read and how many answers. `subjects_rank` lets each learner learn and scores it on
every `every`-th case, from the first on; `scores` receives each score, or -1 for one that learned nothing, `order` those
above 0, the best first, and `count` how many these are. `subjects_shares` divides a budget in proportion to the roots
of goal counts. The function is `int64_t ask(void *context, int64_t subject, int64_t item)`. For narrowing it answers
with a number of what the hypothesis gives on case `item`, and subject -1 asks for that case's label. For ranking it
answers whether the learner is right on case `item`, and item -1 asks whether it learned anything. An answer below 0
stops the call, which then answers 202.
"""
include "../../searches/attempts.elisa.inc"
include "../../searches/subjects.elisa.inc"
include "../../public/learned/portfolio.elisa"

module AttemptInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Unlikely: i32 = 207

        handler static CalledSubjects(entry: void&, context: uintptr) for SubjectCaller:
            def ask(subject: i64, case: i64) -> i64:
                entry.call_as[fn(uintptr, i64, i64) -> i64](context, subject, case) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # Whether a caller says yes. An answer below nought stops the call.
        def affirmed(answer: i64) -> bool error[PortfolioError]:
            raise PortfolioError.Stopped if answer < 0
            answer != 0

        # The caller knows itself which cases are kept from its learners, and case -1 asks for learning from the others.
        handler static CalledLearners(entry: void&, context: uintptr) for OfferedLearners:
            def learn(learner: usize, cases: view[usize]) -> bool error[PortfolioError]:
                try affirmed(entry.call_as[fn(uintptr, i64, i64) -> i64](context, learner.i64(), -1) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def right(learner: usize, case: usize) -> bool error[PortfolioError]:
                try affirmed(entry.call_as[fn(uintptr, i64, i64) -> i64](context, learner.i64(), case.i64()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

        def shared_at(handle: uintptr) -> mutable SharedBudget& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable SharedBudget&] can Unsafe.PointerCast

        def classes_at(handle: uintptr) -> mutable BehaviourClasses& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable BehaviourClasses&] can Unsafe.PointerCast

        def keep_shared(shared: SharedBudget, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(SharedBudget))
                assert address != 0
                _ =
                    place: mutable SharedBudget& = shared_at(address)
                    place[0] <- move shared
                address
            Success

        def keep_classes(classes: BehaviourClasses, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(BehaviourClasses))
                assert address != 0
                _ =
                    place: mutable BehaviourClasses& = classes_at(address)
                    place[0] <- move classes
                address
            Success

        def dropped[T](value: T) -> void can[Memory.Release]:
            destroy value

        def status(reason: AttemptError) -> i32:
            match reason:
                AttemptError.Malformed: Malformed
                AttemptError.Unlikely: Unlikely

        def refusal(reason: SubjectError) -> i32:
            match reason:
                SubjectError.Malformed: Malformed
                SubjectError.Stopped: Stopped

        def narrowed(hypotheses: i64, cases: i64, ask: void&, context: uintptr) -> Narrowed error[SubjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can SubjectCaller with CalledSubjects(ask, context):
                return try Subjects::narrowed(hypotheses, cases)

        def ranked(standings: mutable LearnerStandings&, offer: LearnerOffer, ask: void&, context: uintptr) -> void error[PortfolioError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can OfferedLearners with CalledLearners(ask, context):
                try LearnerPortfolios::rank(standings, offer)

        def copied(words: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            for place, word in words.enumerate() |output| -> Success:
                output[place] <- word

    public:
        def open(attempts: i64, budget: i64, doubling: u32, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch SharedBudgets::opened(attempts, budget, doubling != 0):
                shared: keep_shared(move shared, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable SharedBudget& = shared_at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def allow(handle: uintptr, budget: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or shared_at(handle).doubling
            catch SharedBudgets::allow(shared_at(handle), budget):
                _: Success
                error reason: status(reason)

        def next(handle: uintptr, attempt: mutable view[i64], limit: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or attempt.len != 1 or limit.len != 1
            attempt[0] <- SharedBudgets::next(shared_at(handle))
            limit[0] <- shared_at(handle).limit if attempt[0] >= 0 else 0
            Success

        def report(handle: uintptr, used: i64, finished: u32) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch SharedBudgets::report(shared_at(handle), used, finished != 0):
                _: Success
                error reason: status(reason)

        def spent(handle: uintptr, spent: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or spent.len != shared_at(handle).spent.count
            copied(shared_at(handle).spent[:], spent)

        def open_classes(width: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch Subjects::classes(width):
                classes: keep_classes(move classes, handle)
                error reason: refusal(reason)

        def close_classes(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable BehaviourClasses& = classes_at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def add(handle: uintptr, behaviour: view[i64], first: mutable view[u32]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or first.len != 1
            catch Subjects::add(classes_at(handle), behaviour):
                fresh:
                    first[0] <- 1 if fresh else 0
                    Success
                error reason: refusal(reason)

        def narrow(hypotheses: i64, cases: i64, ask: uintptr, context: uintptr, found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or found.len != 3
            catch narrowed(hypotheses, cases, (ask.cast[void&] can Unsafe.PointerCast), context):
                left:
                    row: i64[3] = [left.hypothesis, left.labels, left.evaluations]
                    copied(row[:], found)
                error reason: refusal(reason)

        def rank(learners: i64, cases: i64, every: i64, ask: uintptr, context: uintptr, scores: mutable view[i64], order: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or scores.len.i64() != learners or order.len.i64() != learners or count.len != 1
            return Malformed if learners < 0 or cases < 0 or every < 1
            standings: mutable LearnerStandings = LearnerPortfolios::unranked()
            defer block:
                for learner, score in standings.scores.enumerate() |scores|:
                    scores[learner] <- (known.i64() if score is known else -1)
            offer: LearnerOffer = LearnerOffer{learners: learners.usize(), cases: cases.usize(), every: every.usize()}
            catch ranked(&standings, offer, (ask.cast[void&] can Unsafe.PointerCast), context):
                _:
                    count[0] <- standings.order.count
                    for place, learner in standings.order.enumerate() |order| -> Success:
                        order[place] <- learner.i64()
                error _: Stopped

        def shares(goals: view[i64], budget: i64, shares: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if shares.len != goals.len
            catch Subjects::budget_shares(goals, budget):
                divided: copied(divided[:], shares)
                error reason: refusal(reason)

export fn elisa_agent_attempts_open(count: i64, budget: i64, doubling: u32, attempts: mutable view[uintptr]) -> i32 = AttemptInterface::open
export fn elisa_agent_attempts_close(attempts: uintptr) -> void = AttemptInterface::close
export fn elisa_agent_attempts_allow(attempts: uintptr, budget: i64) -> i32 = AttemptInterface::allow
export fn elisa_agent_attempts_next(attempts: uintptr, attempt: mutable view[i64], limit: mutable view[i64]) -> i32 = AttemptInterface::next
export fn elisa_agent_attempts_report(attempts: uintptr, used: i64, finished: u32) -> i32 = AttemptInterface::report
export fn elisa_agent_attempts_spent(attempts: uintptr, spent: mutable view[i64]) -> i32 = AttemptInterface::spent
export fn elisa_agent_behaviours_open(width: i64, behaviours: mutable view[uintptr]) -> i32 = AttemptInterface::open_classes
export fn elisa_agent_behaviours_close(behaviours: uintptr) -> void = AttemptInterface::close_classes
export fn elisa_agent_behaviours_add(behaviours: uintptr, behaviour: view[i64], fresh: mutable view[u32]) -> i32 = AttemptInterface::add
export fn elisa_agent_subjects_narrow(hypotheses: i64, cases: i64, ask: uintptr, context: uintptr, found: mutable view[i64]) -> i32 = AttemptInterface::narrow
export fn elisa_agent_subjects_rank(learners: i64, cases: i64, every: i64, ask: uintptr, context: uintptr, scores: mutable view[i64], order: mutable view[i64], count: mutable view[usize]) -> i32 = AttemptInterface::rank
export fn elisa_agent_subjects_shares(goals: view[i64], budget: i64, shares: mutable view[i64]) -> i32 = AttemptInterface::shares
