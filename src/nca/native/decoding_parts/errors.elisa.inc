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
