"""
The C interface of one budget shared among attempts that can each go on where they stopped (THEORY §49.2–49.3,
`public/searching/attempt_budgets.elisa`), of tables of behaviours (`public/searching/narrowing.elisa`) and of the ranking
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
include "../../public/searching/attempt_budgets.elisa"
include "../../public/searching/narrowing.elisa"
include "../../public/learned/portfolio.elisa"

module AttemptInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Unlikely: i32 = 207

        # An answer below nought stops the call.
        def key_of(answer: i64) -> ValueKey error[NarrowingError]:
            raise NarrowingError.Stopped if answer < 0
            ValueKey{number: answer.usize()}

        handler static CalledSubjects(entry: void&, context: uintptr) for NarrowingHost:
            def label(case: usize) -> ValueKey error[NarrowingError]:
                try key_of(entry.call_as[fn(uintptr, i64, i64) -> i64](context, -1, case.i64()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def answer(hypothesis: usize, case: usize) -> ValueKey error[NarrowingError]:
                try key_of(entry.call_as[fn(uintptr, i64, i64) -> i64](context, hypothesis.i64(), case.i64()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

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

        def refusal(reason: NarrowingError) -> i32:
            match reason:
                NarrowingError.Malformed: Malformed
                NarrowingError.Stopped: Stopped

        def narrowed(hypotheses: usize, cases: usize, ask: void&, context: uintptr) -> Narrowed error[NarrowingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can NarrowingHost with CalledSubjects(ask, context):
                return try Narrowings::narrowed(hypotheses, cases)

        def ranked(standings: mutable LearnerStandings&, offer: LearnerOffer, ask: void&, context: uintptr) -> void error[PortfolioError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can OfferedLearners with CalledLearners(ask, context):
                try LearnerPortfolios::rank(standings, offer)

        def copied(words: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            output[0:words.len] <- words
            Success

    public:
        def open(attempts: i64, budget: i64, doubling: u32, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            return Malformed if attempts < 0 or budget < 0
            catch SharedBudgets::opened(attempts.usize(), budget.usize(), doubling != 0):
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
            catch SharedBudgets::allow(shared_at(handle), max(budget, 0).usize()):
                _: Success
                error reason: status(reason)

        def next(handle: uintptr, attempt: mutable view[i64], limit: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or attempt.len != 1 or limit.len != 1
            if SharedBudgets::next(shared_at(handle)) is turn:
                attempt[0] <- turn.attempt.i64()
                limit[0] <- turn.limit.i64()
            else:
                attempt[0] <- -1
                limit[0] <- 0
            Success

        def report(handle: uintptr, used: i64, finished: u32) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            return Unlikely if used < 0
            catch SharedBudgets::report(shared_at(handle), used.usize(), finished != 0):
                _: Success
                error reason: status(reason)

        def spent(handle: uintptr, spent: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or spent.len != shared_at(handle).spent.count
            spent[:] <- [used.i64() for used in shared_at(handle).spent]
            Success

        def open_classes(width: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            return Malformed if width < 1
            catch Narrowings::classes(width.usize()):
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
            return Malformed if any number in behaviour where number < 0
            keys: darray[ValueKey] = [ValueKey{number: number.usize()} for number in behaviour]
            catch Narrowings::add(classes_at(handle), keys[:]):
                fresh:
                    first[0] <- 1 if fresh else 0
                    Success
                error reason: refusal(reason)

        def narrow(hypotheses: i64, cases: i64, ask: uintptr, context: uintptr, found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or found.len != 3
            return Malformed if hypotheses < 0 or cases < 0
            catch narrowed(hypotheses.usize(), cases.usize(), (ask.cast[void&] can Unsafe.PointerCast), context):
                left:
                    row: i64[3] = [left.hypothesis.i64() if left.hypothesis is not null else -1, left.labels.i64(), left.evaluations.i64()]
                    copied(row[:], found)
                error reason: refusal(reason)

        def rank(learners: i64, cases: i64, every: i64, ask: uintptr, context: uintptr, scores: mutable view[i64], order: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or scores.len.i64() != learners or order.len.i64() != learners or count.len != 1
            return Malformed if learners < 0 or cases < 0 or every < 1
            standings: mutable LearnerStandings = LearnerPortfolios::unranked()
            defer block:
                scores[0:standings.scores.len] <-
                    [(known.i64() if score is known else -1) for score in standings.scores]
            offer: LearnerOffer = LearnerOffer{learners: learners.usize(), cases: cases.usize(), every: every.usize()}
            catch ranked(&standings, offer, (ask.cast[void&] can Unsafe.PointerCast), context):
                _:
                    count[0] <- standings.order.count
                    order[0:standings.order.len] <- [learner.i64() for learner in standings.order]
                    Success
                error _: Stopped

        def shares(goals: view[i64], budget: i64, shares: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if shares.len != goals.len
            return Malformed if budget < 1 or any count in goals where count < 1
            counts: darray[usize] = [count.usize() for count in goals]
            catch SharedBudgets::by_roots(counts[:], budget.usize()):
                divided:
                    shares[:] <- [share.i64() for share in divided]
                    Success
                error reason: status(reason)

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
