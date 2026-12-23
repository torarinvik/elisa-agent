error DecodingError:
    # Arrays do not belong together.
    Shape
    # The weights, the alphabet or the automaton are no such thing.
    Malformed
    # Finite log weights have no finite sum.
    Overflow
    # The shares of a position do not sum to one: precision was lost.
    Marginals
    # The weights of the chosen sequence and the others cannot be told apart with the needed precision.
    Partition
    # Some sequence has weight, but its decoding lost precision.
    Unavailable
    # The chosen sequence weighs more than all together.
    Excess
    # No sequence has any weight.
    NoMass
    # The chosen sequence is not one of those decoded among.
    Rejected
    # The chosen sequence's own weight is not finite or lost precision.
    Weight
    # Nothing certified the sum of all weights since the rows last changed.
    Uncertified
