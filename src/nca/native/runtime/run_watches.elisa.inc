"""
What one expert of a plan is given and answers in a run, also where the expert is a plan itself and so nobody is asked for it.
"""

struct RunWatch:
    # The expert by its place among those of the run, or -1.
    expert: mutable i64
    # The messages that it was given, call after call, and the one that it answered each time.
    given: mutable darray[i64]
    answers: mutable darray[i64]
    # Whether it answered in a run of its own, in a slot that a library called.
    missed: mutable bool

module RunWatches:
    public:
        def of(expert: i64) -> RunWatch can[Memory.Allocate]:
            RunWatch{expert: expert, given: [], answers: [], missed: false}

        def answered(watch: mutable RunWatch&, given: view[i64], answer: i64) -> void can[Memory.Allocate, Abort.Panic]:
            watch.given.extend(given)
            watch.answers.push(answer)

        # Notes whether a run within one of the slots saw the expert.
        def rejoined(watch: mutable RunWatch&, within: RunWatch&) -> void:
            watch.missed <- watch.missed or within.missed or within.answers.count > 0

        # What the expert was given each time, where that is so many messages.
        def calls(watch: RunWatch&, inputs: usize) -> darray[view[i64]] can[Memory.Allocate, Abort.Panic]:
            requires watch.given.count == inputs * watch.answers.count
            [watch.given[inputs * place:inputs * (place + 1)] for place in 0..<watch.answers.count]
