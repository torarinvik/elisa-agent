"""
Selective answering (THEORY §16, §22): what an answer reads of the elements of a value is read by ladders of experts, until
the chance that the answer errs meets its target.

An element is read by one reader or by several, each with a ladder of its own. The host says what the answer reads of each
element and which decision each reading serves, so only readings that can change the answer are made and charged. Where a value
can be taken apart in several ways, the first is used of which anything is read.

First `Selective::chosen` finds what is read. The host then handles `RefinementHost` for the items of that selection, and
`Selective::solve` refines them. What the readings mean for the answer is the host's: it computes that from the chances that an
answer rests on, for example with `Dispatch`.
"""
include "./refining.elisa.inc"

struct SelectiveItem:
    element: i64
    reader: i64

# What is read of one candidate.
struct Selection:
    candidate: i64
    readers: i64
    items: mutable darray[SelectiveItem]
    # The item of each reader for each element, or -1 for what is not read.
    places: mutable darray[i64]
    # The decisions of the items one after another, and where each ends.
    classes: mutable darray[i64]
    class_ends: mutable darray[i64]
    sizes: mutable darray[i64]
    size_ends: mutable darray[i64]

error SelectionError:
    # An answer has at least one reader.
    Shape
    # The host could not answer.
    Host

effect SelectionHost:
    # How many elements a candidate has, or null where there is no further one.
    def elements(candidate: i64) -> i64? error[SelectionError]
    # What the answer reads of an element, by a number of the host's, or null where it reads nothing.
    def demand(candidate: i64, element: i64) -> i64? error[SelectionError]
    # Adds the entries of the decision that a reader serves for this demand: their classes, and how many each has; none for one
    # that every class is an entry of. False where the answer does not depend on this reader.
    def decision(reader: i64, demand: i64, classes: mutable darray[i64]&, sizes: mutable darray[i64]&) -> bool error[SelectionError]

module Selective:
    private:
        def part(numbers: view[i64], ends: view[i64], place: usize) -> view[i64] can[Abort.Panic]:
            numbers[(ends[place - 1] if place > 0 else 0):ends[place]]

        def selected(candidate: i64, elements: i64, readers: i64) -> Selection error[SelectionError] can[SelectionHost, Memory.Allocate, Abort.Panic]:
            for element in 0..<elements |selection: Selection = Selection{candidate: candidate, readers: readers, items: [], places: [], classes: [], class_ends: [], sizes: [], size_ends: []}| -> selection:
                demand: i64? = try SelectionHost.demand(candidate, element)
                for reader in 0..<readers |selection|:
                    number: i64 = try read_by(&selection, SelectiveItem{element: element, reader: reader}, demand)
                    selection.places.push(number)

        def is_read(candidate: i64, elements: i64) -> bool error[SelectionError] can[SelectionHost, Abort.Panic]:
            for element in 0..<elements:
                return true if (try SelectionHost.demand(candidate, element)) != null
            false

        # Adds an item for a reader that the answer depends on, and gives its number or -1.
        def read_by(selection: mutable Selection&, item: SelectiveItem, demand: i64?) -> i64 error[SelectionError] can[SelectionHost, Memory.Allocate, Abort.Panic]:
            return -1 if not (try SelectionHost.decision(item.reader, (get demand else return -1), &selection.classes, &selection.sizes))
            selection.class_ends.push(selection.classes.count.i64())
            selection.size_ends.push(selection.sizes.count.i64())
            selection.items.push(item)
            selection.items.count.i64() - 1

        def decisions_of(selection: Selection&) -> darray[AskedDecision] can[Memory.Allocate, Abort.Panic]:
            [AskedDecision{classes: part(selection.classes[:], selection.class_ends[:], item), sizes: part(selection.sizes[:], selection.size_ends[:], item)} for item in 0..<selection.items.count]

    public:
        # What is read of the first candidate of which the answer reads anything, or null where there is none.
        def chosen(readers: i64) -> Selection? error[SelectionError] can[SelectionHost, Memory.Allocate, Abort.Panic]:
            requires readers > 0
            while true |candidate: i64 = 0|:
                _ =
                    count: i64 = get (try SelectionHost.elements(candidate)) else return null
                    return try selected(candidate, count, readers) if (try is_read(candidate, count))
                candidate <- candidate + 1

        # The ladder of each item, where reader r climbs `ladders[r]`.
        def ladders_of(selection: Selection&, ladders: view[LadderPlace]) -> darray[LadderPlace] can[Memory.Allocate, Abort.Panic]:
            requires ladders.len.i64() == selection.readers
            [ladders[item.reader] for item in selection.items]

        # Answers for each target from one path of refinement, as `Refining::refined` says. `ladders` are those of the items.
        def solve(selection: Selection&, ladders: view[LadderPlace], rungs: mutable view[RungState], costs: view[f64], targets: view[f64], rule: RefinementRule) -> Refinement error[RefinementError, ClimbError, RungError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            decisions: darray[AskedDecision] = decisions_of(selection)
            try Refining::refined(ladders, rungs, costs, decisions[:], targets, rule)

        # Answers for each stopping policy of the host, as `Refining::refined_until` says.
        def solve_until(selection: Selection&, ladders: view[LadderPlace], rungs: mutable view[RungState], costs: view[f64], target: f64, policies: usize, rule: RefinementRule) -> Refinement error[RefinementError, ClimbError, RungError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            decisions: darray[AskedDecision] = decisions_of(selection)
            try Refining::refined_until(ladders, rungs, costs, decisions[:], target, policies, rule)

        # The chances that an answer has of the classes of an element, or null where the answer does not read it.
        def chances[@storage](selection: Selection&, refinement: Refinement& @storage, answer: usize, element: i64, reader: i64) -> view[f64]? @storage can[Abort.Panic]:
            requires reader >= 0 and reader < selection.readers
            item: i64 = selection.places[element * selection.readers + reader]
            return null if item < 0
            Refining::chances_at(&refinement.seen, item, refinement.answers[answer].levels[item])
