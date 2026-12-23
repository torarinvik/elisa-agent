"""
Looking ahead through what follows an action (THEORY §56).

An action lasts one step unless it is ruled out, and one step longer than the longest lasting of the actions that are open in
what follows it. Where what follows cannot be said, nothing is held against the action. The caller holds the situations, one
at each level: level 0 is where the look begins, and what follows an action at a level takes the place of whatever was at the
next. The actions open at a level are numbered from 0.
"""
error AheadError:
    # The caller ended the look.
    Stopped

effect AheadCaller:
    # 1 where an action open at a level is ruled out, else 0. Here and below an answer less than 0 ends the look.
    def ruled_out(level: i64, action: i64) -> i64
    # Makes what follows an action the situation of the next level and answers 1, or 0 where it cannot be said.
    def follow(level: i64, action: i64) -> i64
    # How many actions are open at a level.
    def options(level: i64) -> i64

module LookingAhead:
    private:
        # The next action to look at of those open at a level, and the most steps that one of them lasts.
        struct OpenLevel:
            next: mutable i64
            count: i64
            best: mutable i64

        def answered(answer: i64) -> i64 error[AheadError]:
            raise AheadError.Stopped if answer < 0
            answer

        # How many steps an action lasts if that needs no look at others, or -1 once the next level has what follows it.
        def alone(level: i64, action: i64, left: i64) -> i64 error[AheadError] can[AheadCaller]:
            return 0 if (try answered(AheadCaller.ruled_out(level, action))) != 0
            return 1 if left == 1
            left if (try answered(AheadCaller.follow(level, action))) == 0 else -1

        # The same for an action at the last level, after which the next is open if the answer is -1.
        def begun(levels: mutable darray[OpenLevel]&, action: i64, left: i64) -> i64 error[AheadError] can[AheadCaller, Memory.Allocate]:
            _ =
                steps: i64 = try alone(levels.count.i64(), action, left)
                return steps if steps >= 0
            levels.push(OpenLevel{next: 0, count: try answered(AheadCaller.options(levels.count.i64() + 1)), best: 0})
            -1

    public:
        # How many steps an action at level 0 can be carried forward by actions not ruled out, up to `depth`. A level is left
        # as soon as one of its actions lasts as long as any could.
        def lasts(action: i64, depth: i64) -> i64 error[AheadError] can[AheadCaller, Memory.Allocate, Abort.Panic]:
            return 0 if depth <= 0
            levels: mutable darray[OpenLevel] = []
            first: i64 = try begun(&levels, action, depth)
            while levels.count > 0 |levels, steps: i64 = first| -> steps:
                last: usize = levels.count - 1
                levels[last].best <- steps if steps > levels[last].best else levels[last].best
                if levels[last].next == levels[last].count or levels[last].best == depth - levels.count.i64():
                    steps <- levels[last].best + 1
                    levels.resize(last)
                else:
                    levels[last].next <- levels[last].next + 1
                    steps <- try begun(&levels, levels[last].next - 1, depth - levels.count.i64())

        # The actions that last longest of the first `count` at level 0, in their order.
        def furthest(count: i64, depth: i64) -> darray[i64] error[AheadError] can[AheadCaller, Memory.Allocate, Abort.Panic]:
            for action in 0..<count |kept: darray[i64] = [], reach: i64 = -1| -> kept:
                steps: i64 = try lasts(action, depth)
                kept.resize(0) if steps > reach
                reach <- steps if steps > reach else reach
                kept.push(action) if steps == reach
