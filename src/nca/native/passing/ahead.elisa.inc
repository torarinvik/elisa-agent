"""
Looking ahead through what follows an action (THEORY §56).

An action lasts one step unless it is ruled out, and one step longer than the longest lasting of the actions that are open in
what follows it. Where what follows cannot be said, nothing is held against the action. The caller holds the situations, one
at each level: level 0 is where the look begins, and what follows an action at a level takes the place of whatever was at the
next. The actions open at a level are numbered from 0.
"""
include "../public/acting/ahead_types.elisa"

module LookingAhead:
    private:
        # The next action to look at of those open at a level, and the most steps that one of them lasts.
        struct OpenLevel:
            next: mutable usize
            count: usize
            best: mutable usize

        # How many steps an action lasts if that needs no look at others, or null once the next level has what follows it.
        def alone(level: usize, action: usize, left: usize) -> usize? error[AheadError] can[SituationsAhead]:
            return 0 if try SituationsAhead.ruled_out(level, action)
            return 1 if left == 1
            return left if not (try SituationsAhead.follow(level, action))
            null

        # The same for an action at the last level, after which the next is open if the answer is null.
        def begun(levels: mutable darray[OpenLevel]&, action: usize, left: usize) -> usize? error[AheadError] can[SituationsAhead, Memory.Allocate]:
            if (try alone(levels.count, action, left)) is steps:
                return steps
            levels.push(OpenLevel{next: 0, count: try SituationsAhead.options(levels.count + 1), best: 0})
            null

    public:
        def lasts(action: usize, depth: usize) -> usize error[AheadError] can[SituationsAhead, Memory.Allocate, Abort.Panic]:
            return 0 if depth == 0
            levels: mutable darray[OpenLevel] = []
            first: usize? = try begun(&levels, action, depth)
            # `steps` is what the action looked at last came to, or 0 while it is open, which changes no level's best.
            while levels.count > 0 |levels, steps: usize = get first else 0| -> steps:
                last: usize = levels.count - 1
                levels[last].best <- steps if steps > levels[last].best else levels[last].best
                if levels[last].next == levels[last].count or levels[last].best == depth - levels.count:
                    steps <- levels[last].best + 1
                    levels.resize(last)
                else:
                    levels[last].next <- levels[last].next + 1
                    steps <- get (try begun(&levels, levels[last].next - 1, depth - levels.count)) else 0

        def furthest(count: usize, depth: usize) -> darray[usize] error[AheadError] can[SituationsAhead, Memory.Allocate, Abort.Panic]:
            for action in 0..<count |kept: darray[usize] = [], reach: usize = 0| -> kept:
                steps: usize = try lasts(action, depth)
                kept.resize(0) if steps > reach
                reach <- steps if steps > reach else reach
                kept.push(action) if steps == reach
