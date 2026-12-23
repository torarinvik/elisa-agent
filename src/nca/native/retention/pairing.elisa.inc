# Pairs of cases whose inputs are alike and whose answers cannot both be right (§43.8), found greedily: each case is
# compared with the unpaired ones of its key, in their order, until the caller says that one contradicts it.

struct Pairing:
    # Each case's key, and the next unpaired case of the same key or -1.
    keys: darray[i64]
    following: mutable darray[i64]
    # Each key's first and last unpaired case, or -1.
    first: mutable darray[i64]
    last: mutable darray[i64]
    # The case being compared, the one it is compared with, and the one before that in the key's row.
    case: mutable i64
    other: mutable i64
    before: mutable i64
    pairs: mutable darray[i64]

module Pairings:
    public:
        # The keys are smaller than their count. The first call of `told` says nothing and finds the first comparison.
        def begun(keys: view[i64]) -> Pairing can[Memory.Allocate, Abort.Panic]:
            Pairing{keys: keys.clone(), following: [-1 for _ in keys], first: [-1 for _ in keys], last: [-1 for _ in keys], case: 0, other: -1, before: -1, pairs: []}

        def finished(state: Pairing&) -> bool:
            state.case >= state.keys.count.i64()

        # Take whether the two cases contradict each other, and go on to the next comparison.
        def told(state: mutable Pairing&, contradicts: bool) -> void can[Memory.Allocate, Abort.Panic]:
            if state.other >= 0 and contradicts:
                state.pairs.extend([state.other, state.case][:])
                unlink(state)
                state.case <- state.case + 1
                state.other <- -1
            elif state.other >= 0:
                state.before <- state.other
                state.other <- state.following[state.other]
                wait(state) if state.other < 0
            advance(state) if state.other < 0

    private:
        # Go to the next case that has something to be compared with. Those before it wait in their keys' rows.
        def advance(state: mutable Pairing&) -> void can[Abort.Panic]:
            while not finished(state) and state.other < 0 |state|:
                state.before <- -1
                state.other <- state.first[state.keys[state.case]]
                wait(state) if state.other < 0

        # The case found nothing against it: it is the last of its key's row.
        def wait(state: mutable Pairing&) -> void can[Abort.Panic]:
            _ = |state|
                key: i64 = state.keys[state.case]
                if state.first[key] < 0:
                    state.first[key] <- state.case
                else:
                    state.following[state.last[key]] <- state.case
                state.last[key] <- state.case
            state.case <- state.case + 1

        def unlink(state: mutable Pairing&) -> void can[Abort.Panic]:
            key: i64 = state.keys[state.case]
            later: i64 = state.following[state.other]
            if state.before < 0:
                state.first[key] <- later
            else:
                state.following[state.before] <- later
            state.last[key] <- state.before if later < 0
