"""
Unification of type patterns (THEORY §2.2, Theorems 2.7 and 2.8). A rule used in a search gets
slots of its own for its variables, so a pattern is a term and where the slots of its variables
start, and no pattern is ever copied. What a search binds it takes back by returning to a mark.

Each binding can put one type inside another, and twice, so a pattern may come to stand for a type of any size. None is
followed into more than `TypeBytes::Deepest` brackets, nor into more than `TypeTerms::MostNames` constructors in all: past
that the answer is `PlannerError.Exceeded`.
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
    # How many constructors the question now being answered has gone into.
    entered: mutable i64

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

        # Goes into the arguments of a constructor where `brackets` more may be open.
        def enter(bindings: mutable BindingTable&, brackets: i64) -> void error[PlannerError]:
            raise PlannerError.Exceeded if brackets == 0 or bindings.entered == TypeTerms::MostNames
            bindings.entered <- bindings.entered + 1

        # Whether the free slot occurs in the pattern, of which `brackets` more may be entered.
        def occurs(types: TypeTable&, bindings: mutable BindingTable&, slot: i64, pattern: Pattern, brackets: i64) -> bool error[PlannerError] can[Abort.Panic]:
            return false if TypeTerms::ground(types, pattern.term)
            found: Pattern = followed(types, bindings, pattern)
            return found.base + TypeTerms::variable_of(types, found.term) == slot if TypeTerms::is_variable(types, found.term)
            try enter(bindings, brackets)
            for part in 0..<TypeTerms::arity(types, found.term) |bindings, inside: bool = false| -> inside:
                inside <- inside or (try occurs(types, bindings, slot, argument(types, found, part), brackets - 1))

        # Binds a free slot to a pattern that is not that slot itself.
        def bound(types: TypeTable&, bindings: mutable BindingTable&, slot: i64, value: Pattern, brackets: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            not (try occurs(types, bindings, slot, value, brackets)) and bind(bindings, slot, value)

        # `unified` where `brackets` more of either pattern may be entered.
        def unified_inside(types: TypeTable&, bindings: mutable BindingTable&, first: Pattern, second: Pattern, brackets: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            left: Pattern = followed(types, bindings, first)
            right: Pattern = followed(types, bindings, second)
            if TypeTerms::ground(types, left.term) and TypeTerms::ground(types, right.term):
                left.term == right.term
            elif TypeTerms::is_variable(types, left.term):
                same: bool = TypeTerms::is_variable(types, right.term) and left.base + TypeTerms::variable_of(types, left.term) == right.base + TypeTerms::variable_of(types, right.term)
                same or (try bound(types, bindings, left.base + TypeTerms::variable_of(types, left.term), right, brackets))
            elif TypeTerms::is_variable(types, right.term):
                try bound(types, bindings, right.base + TypeTerms::variable_of(types, right.term), left, brackets)
            elif types.root_of[left.term] != types.root_of[right.term]:
                false
            else:
                try enter(bindings, brackets)
                for part in 0..<TypeTerms::arity(types, left.term) |bindings| -> true:
                    return false if not (try unified_inside(types, bindings, argument(types, left, part), argument(types, right, part), brackets - 1))

        # The type a pattern has become, where `brackets` more of it may be entered. A free variable stays as the slot it is
        # if `opened`, and otherwise makes the answer -1.
        def closed_inside(types: mutable TypeTable&, bindings: mutable BindingTable&, pattern: Pattern, opened: bool, brackets: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] = |types, bindings|
                found: Pattern = followed(types, bindings, pattern)
                return found.term if TypeTerms::ground(types, found.term)
                return (TypeTerms::variable(types, found.base + TypeTerms::variable_of(types, found.term)) if opened else -1) if TypeTerms::is_variable(types, found.term)
                try enter(bindings, brackets)
                for part in 0..<TypeTerms::arity(types, found.term) |types, bindings, words: darray[i64] = [TypeTerms::constructor(types, found.term)]| -> words:
                    inside: i64 = try closed_inside(types, bindings, argument(types, found, part), opened, brackets - 1)
                    return -1 if inside < 0
                    words.push(inside)
            TypeTerms::intern(types, words[:])

    public:
        def empty() -> BindingTable can[Memory.Allocate]:
            BindingTable{slots: [], trail: [], entered: 0}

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
        def unified(types: TypeTable&, bindings: mutable BindingTable&, first: Pattern, second: Pattern) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            bindings.entered <- 0
            try unified_inside(types, bindings, first, second, TypeBytes::Deepest)

        # Whether the patterns have a common instance, which is also said of those too large to tell. Binds nothing.
        def unifiable(types: TypeTable&, bindings: mutable BindingTable&, left: Pattern, right: Pattern) -> bool can[Memory.Allocate, Abort.Panic]:
            mark: BindingMark = marked(bindings)
            meets: bool = |bindings|
                catch unified(types, bindings, left, right):
                    meets: meets
                    error _: true
            undone(bindings, mark, meets)

        # The type a pattern has become, or -1 while one of its variables is free.
        def closed(types: mutable TypeTable&, bindings: mutable BindingTable&, pattern: Pattern) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            bindings.entered <- 0
            try closed_inside(types, bindings, pattern, false, TypeBytes::Deepest)

        # The same with every free variable as the slot it is.
        def settled(types: mutable TypeTable&, bindings: mutable BindingTable&, pattern: Pattern) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            bindings.entered <- 0
            try closed_inside(types, bindings, pattern, true, TypeBytes::Deepest)
