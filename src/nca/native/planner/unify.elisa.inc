"""
Unification of type patterns (THEORY §2.2, Theorems 2.7 and 2.8). A rule used in a search gets
slots of its own for its variables, so a pattern is a term and where the slots of its variables
start, and no pattern is ever copied. What a search binds it takes back by returning to a mark.
"""
include "./types.elisa.inc"

# Variable k of `term` is slot `base + k`.
struct Pattern:
    term: i64
    base: i64

struct BindingTable:
    # The pattern each slot is bound to. Its term is -1 where the slot is free.
    slots: mutable darray[Pattern]
    # The slots bound, in the order they were.
    trail: mutable darray[i64]

struct BindingMark:
    slots: usize
    trail: usize

module Unification:
    private:
        def free(bindings: BindingTable&, slot: i64) -> bool can[Abort.Panic]:
            bindings.slots[slot].term < 0

        def bind(bindings: mutable BindingTable&, slot: i64, value: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            bindings.slots[slot] <- value
            bindings.trail.push(slot)
            true

        # Whether the free slot occurs in the pattern.
        def occurs(types: TypeTable&, bindings: BindingTable&, slot: i64, pattern: Pattern) -> bool can[Abort.Panic]:
            return false if TypeTerms::ground(types, pattern.term)
            if TypeTerms::is_variable(types, pattern.term):
                own: i64 = pattern.base + TypeTerms::variable_of(types, pattern.term)
                return own == slot if free(bindings, own)
                return occurs(types, bindings, slot, bindings.slots[own])
            any part in 0..<TypeTerms::arity(types, pattern.term) where occurs(types, bindings, slot, argument(types, pattern, part))

        # Binds a free slot to a pattern that is not that slot itself.
        def bound(types: TypeTable&, bindings: mutable BindingTable&, slot: i64, value: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            not occurs(types, bindings, slot, value) and bind(bindings, slot, value)

    public:
        def empty() -> BindingTable can[Memory.Allocate]:
            BindingTable{slots: [], trail: []}

        def marked(bindings: BindingTable&) -> BindingMark:
            BindingMark{slots: bindings.slots.count, trail: bindings.trail.count}

        # Undoes every binding and gives up every slot since the mark.
        def restored(bindings: mutable BindingTable&, mark: BindingMark) -> void can[Memory.Allocate, Abort.Panic]:
            for place in mark.trail..<bindings.trail.count |bindings|:
                bindings.slots[bindings.trail[place]] <- Pattern{term: -1, base: 0}
            bindings.trail.resize(mark.trail)
            bindings.slots.resize(mark.slots)

        # An answer found since the mark, and nothing else of what happened since.
        def undone(bindings: mutable BindingTable&, mark: BindingMark, answer: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            restored(bindings, mark)
            answer

        # The first of `count` new free slots.
        def fresh(bindings: mutable BindingTable&, count: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<count |bindings|:
                bindings.slots.push(Pattern{term: -1, base: 0})
            bindings.slots.count.i64() - count

        def argument(types: TypeTable&, pattern: Pattern, place: i64) -> Pattern can[Abort.Panic]:
            Pattern{term: TypeTerms::argument(types, pattern.term, place), base: pattern.base}

        # The pattern a variable stands for, followed to a free slot or a constructor.
        def followed(types: TypeTable&, bindings: BindingTable&, pattern: Pattern) -> Pattern can[Abort.Panic]:
            while TypeTerms::is_variable(types, current.term) and not free(bindings, current.base + TypeTerms::variable_of(types, current.term)) |current: Pattern = pattern| -> current:
                current <- bindings.slots[current.base + TypeTerms::variable_of(types, current.term)]

        # Binds slots so that both patterns become one type, most generally. Where that is impossible some may
        # have been bound all the same.
        def unified(types: TypeTable&, bindings: mutable BindingTable&, first: Pattern, second: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            left: Pattern = followed(types, bindings, first)
            right: Pattern = followed(types, bindings, second)
            if TypeTerms::ground(types, left.term) and TypeTerms::ground(types, right.term):
                left.term == right.term
            elif TypeTerms::is_variable(types, left.term):
                same: bool = TypeTerms::is_variable(types, right.term) and left.base + TypeTerms::variable_of(types, left.term) == right.base + TypeTerms::variable_of(types, right.term)
                same or bound(types, bindings, left.base + TypeTerms::variable_of(types, left.term), right)
            elif TypeTerms::is_variable(types, right.term):
                bound(types, bindings, right.base + TypeTerms::variable_of(types, right.term), left)
            elif types.root_of[left.term] != types.root_of[right.term]:
                false
            else:
                for part in 0..<TypeTerms::arity(types, left.term) |bindings| -> true:
                    return false if not unified(types, bindings, argument(types, left, part), argument(types, right, part))

        # Whether the patterns have a common instance. Binds nothing.
        def unifiable(types: TypeTable&, bindings: mutable BindingTable&, left: Pattern, right: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            mark: BindingMark = marked(bindings)
            undone(bindings, mark, unified(types, bindings, left, right))

        # The type a pattern has become, or -1 while one of its variables is free.
        def closed(types: mutable TypeTable&, bindings: BindingTable&, pattern: Pattern) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] = |types|
                found: Pattern = followed(types, bindings, pattern)
                return found.term if TypeTerms::ground(types, found.term)
                return -1 if TypeTerms::is_variable(types, found.term)
                for part in 0..<TypeTerms::arity(types, found.term) |types, words: darray[i64] = [TypeTerms::constructor(types, found.term)]| -> words:
                    inside: i64 = closed(types, bindings, argument(types, found, part))
                    return -1 if inside < 0
                    words.push(inside)
            TypeTerms::intern(types, words[:])
