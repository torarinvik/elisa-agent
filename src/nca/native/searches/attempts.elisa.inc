"""
One budget shared among attempts that can each go on where they stopped (THEORY §49.2–49.3).

By doubling, each round doubles what every attempt still running may have spent in all, so that cheap attempts finish
before costly ones get more (NCA.capped_work_monotone, NCA.doubling_rounds). By equal shares, what a call allows is
divided among the attempts still running, and what one leaves passes to those after it. An attempt that stops below its
limit has failed for a reason that more budget cannot mend, and is asked no more.
"""

error AttemptError:
    # A count is negative.
    Malformed
    # An attempt reports less than it had spent, more than it was allowed, or without being asked.
    Unlikely

struct SharedBudget:
    memory: owned region
    # Whether rounds double what an attempt may have spent, and what that is in this round.
    doubling: bool
    cap: mutable i64
    budget: mutable i64
    total: mutable i64
    spent: mutable darray[i64] @memory
    # The attempts that may go on, those of this round and the next of them to be asked.
    running: mutable darray[i64] @memory
    round: mutable darray[i64] @memory
    place: mutable i64
    # The attempt being asked or -1, and what it may have spent in all.
    asked: mutable i64
    limit: mutable i64

module SharedBudgets:
    private:
        const Most: i64 = 4611686018427387904

        # What the attempt at the round's next place may have spent in all.
        def allowed(shared: SharedBudget&, attempt: i64) -> i64 can[Abort.Panic]:
            limit: i64 =
                left: i64 = shared.budget - shared.total
                waiting: i64 = shared.round.count.i64() - shared.place
                shared.spent[attempt] + (left if shared.doubling else (left + waiting - 1) / waiting)
            shared.cap if shared.doubling and shared.cap < limit else limit

        # Starts a round with all that may go on. False where the budget is spent or nothing may.
        def begun(shared: mutable SharedBudget&) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if shared.running.count == 0 or shared.total >= shared.budget
            shared.cap <- (1 if shared.cap == 0 else shared.cap if shared.cap >= Most else 2 * shared.cap)
            shared.round.resize(0)
            shared.round.extend(shared.running[:])
            shared.place <- 0
            true

        def stop(shared: mutable SharedBudget&, attempt: i64) -> void can[Memory.Allocate, Abort.Panic]:
            kept: usize =
                for place in 0..<shared.running.count |shared, kept: usize = 0| -> kept:
                    if shared.running[place] != attempt:
                        shared.running[kept] <- shared.running[place]
                        kept <- kept + 1
            shared.running.resize(kept)

    public:
        def opened(attempts: i64, budget: i64, doubling: bool) -> SharedBudget error[AttemptError] can[Memory.Allocate, Abort.Panic]:
            raise AttemptError.Malformed if attempts < 0 or budget < 0 or budget > Most
            region memory(1024)
            SharedBudget{memory: move memory, doubling: doubling, cap: 0, budget: budget, total: 0, spent: [0 for _ in 0..<attempts], running: [attempt for attempt in 0..<attempts], round: [], place: 0, asked: -1, limit: 0}

        # Lets the attempts spend up to a new budget in all, counting what they have spent.
        def allow(shared: mutable SharedBudget&, budget: i64) -> void error[AttemptError] can[Abort.Panic, Memory.Allocate]:
            raise AttemptError.Malformed if budget > Most
            shared.budget <- budget
            shared.round.resize(0)
            shared.place <- 0
            shared.asked <- -1

        # The next attempt to ask, up to `shared.limit`, or -1 where the budget is spent or no attempt may go on.
        def next(shared: mutable SharedBudget&) -> i64 can[Memory.Allocate, Abort.Panic]:
            shared.asked <- -1
            while shared.place < shared.round.count.i64() or begun(shared) |shared| -> -1:
                attempt: i64 = shared.round[shared.place]
                limit: i64 = allowed(shared, attempt)
                shared.place <- shared.place + 1
                if limit > shared.spent[attempt]:
                    shared.asked <- attempt
                    shared.limit <- limit
                    return attempt

        # Keeps what the attempt asked has spent in all, and whether it has reached its goal. By equal shares the first that
        # has ends a call, and may be asked again in the next.
        def report(shared: mutable SharedBudget&, used: i64, finished: bool) -> void error[AttemptError] can[Memory.Allocate, Abort.Panic]:
            raise AttemptError.Unlikely if shared.asked < 0 or used < shared.spent[shared.asked] or used > shared.limit
            shared.total <- shared.total + used - shared.spent[shared.asked]
            shared.spent[shared.asked] <- used
            stop(shared, shared.asked) if finished and shared.doubling or not finished and used < shared.limit
            if finished and not shared.doubling:
                shared.budget <- shared.total
                shared.round.resize(0)
                shared.place <- 0
            shared.asked <- -1
