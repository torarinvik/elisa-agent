"""
Every way to cut some slots into lines of one length, with one slot the last of its line (THEORY §60.9).

The slots that stand before the last are chosen first, then the others of the line of the first slot left, and so on: each
choice in the order of the slots, the last changing fastest. Then the slots of every line are put in each order.
"""
include "./joining.elisa.inc"

struct Cutting:
    memory: owned region
    slots: i64
    long: i64
    lines: i64
    # What each choice takes of the slots left to it: the places of `long` - 1 of them.
    chosen: mutable darray[i64] @memory
    # The order of the slots of each line, and where lines have few orders all these, one after another.
    order: mutable darray[i64] @memory
    orders: mutable darray[i64] @memory
    # How many are listed, or 1 where they are not.
    listed: mutable i64
    # Which of the listed orders each line is in, and the first line that the last
    # step changed.
    turns: mutable darray[i64] @memory
    changed: mutable i64
    # The cut in hand: the lines one after another as they were chosen, and then the slots before the last.
    cut: mutable darray[i64] @memory
    # Whether the first cut was given, and whether none is left.
    begun: mutable bool
    ended: mutable bool

module Cuts:
    private:
        # The longest lines whose orders are listed.
        const MostListed: i64 = 6

        # How many slots a choice may take of. The first slot left to a line is in it anyway.
        def offered(cutting: Cutting&, choice: i64) -> i64:
            cutting.slots if choice == 0 else cutting.slots - (cutting.long - 1) - (choice - 1) * cutting.long - 1

        # Puts a choice at the first there is.
        def begin(cutting: mutable Cutting&, choice: i64) -> void can[Abort.Panic]:
            for place in 0..<cutting.long - 1 |cutting|:
                cutting.chosen[choice * (cutting.long - 1) + place] <- place

        # Lets a choice take slots that follow on each other from a place on.
        def counted_on(cutting: mutable Cutting&, at: i64, count: i64, first: i64) -> bool can[Abort.Panic]:
            for after in 0..<count |cutting| -> true:
                cutting.chosen[at + after] <- first + after

        # Steps a choice to the next, or says that there is none.
        def stepped(cutting: mutable Cutting&, choice: i64) -> bool can[Abort.Panic]:
            size: i64 = cutting.long - 1
            for back in 0..<size |cutting| -> false:
                at: i64 = choice * size + size - 1 - back
                continue if cutting.chosen[at] + 1 + back >= offered(cutting, choice)
                return counted_on(cutting, at, back + 1, cutting.chosen[at] + 1)

        # Goes on to the next order of a line, or to the first and says that it was the last.
        def ordered(cutting: mutable Cutting&, line: i64) -> bool can[Abort.Panic]:
            return turned(cutting, line) if cutting.orders.count == 0
            cutting.turns[line] <- cutting.turns[line] + 1 if cutting.turns[line] + 1 < cutting.listed else 0
            cutting.turns[line] > 0

        # Lists the orders of a line where there are few.
        def list_orders(cutting: mutable Cutting&) -> void can[Memory.Allocate, Abort.Panic]:
            return if cutting.lines == 0 or cutting.long > MostListed
            cutting.listed <-
                while left |cutting, left: bool = true, listed: i64 = 0| -> listed:
                    for place in 0..<cutting.long |cutting|:
                        cutting.orders.push(cutting.order[place])
                    listed <- listed + 1
                    left <- turned(cutting, 0)

        # Steps to the next order of the slots of a line, or puts them back in their first order and says that it was the last.
        def turned(cutting: mutable Cutting&, line: i64) -> bool can[Abort.Panic]:
            start: i64 = line * cutting.long
            falling: i64 =
                while at > 0 and cutting.order[start + at - 1] > cutting.order[start + at] |at: i64 = cutting.long - 1| -> at:
                    at <- at - 1
            if falling > 0:
                other: i64 =
                    while cutting.order[start + at] < cutting.order[start + falling - 1] |at: i64 = cutting.long - 1| -> at:
                        at <- at - 1
                exchange(cutting, start + falling - 1, start + other)
            for step in 0..<(cutting.long - falling) / 2 |cutting| -> falling > 0:
                exchange(cutting, start + falling + step, start + cutting.long - 1 - step)

        def exchange(cutting: mutable Cutting&, left: i64, right: i64) -> void can[Abort.Panic]:
            held: i64 = cutting.order[left]
            cutting.order[left] <- cutting.order[right]
            cutting.order[right] <- held

        # Puts the slots that a choice takes of those offered into the cut.
        def put(cutting: mutable Cutting&, offered: view[i64], choice: i64, target: i64) -> void can[Abort.Panic]:
            cutting.cut[target:target + cutting.long - 1] <-
                [offered[cutting.chosen[choice * (cutting.long - 1) + place]] for place in 0..<cutting.long - 1]

        # Takes them out of the slots left, with those before the ones offered.
        def take_out(cutting: Cutting&, left: mutable darray[i64]&, choice: i64, before: i64) -> void can[Memory.Allocate, Abort.Panic]:
            kept: usize =
                for at in before..<left.count.i64() |left, kept: usize = 0, next: i64 = 0| -> kept:
                    if next < cutting.long - 1 and cutting.chosen[choice * (cutting.long - 1) + next] == at - before:
                        next <- next + 1
                    else:
                        left[kept] <- left[at]
                        kept <- kept + 1
            left.resize(kept)

        # Lays out the cut of the choices.
        def lay_out(cutting: mutable Cutting&) -> void can[Memory.Allocate, Abort.Panic]:
            cutting.changed <- 0
            left: mutable darray[i64] = [slot for slot in 0..<cutting.slots]
            _ = |cutting, left|
                for choice in 0..<cutting.lines + 1 |cutting, left|:
                    if choice > 0:
                        cutting.cut[(choice - 1) * cutting.long] <- left[0]
                    put(cutting, left[(0 if choice == 0 else 1):], choice, (cutting.lines * cutting.long if choice == 0 else (choice - 1) * cutting.long + 1))
                    take_out(cutting, &left, choice, (0 if choice == 0 else 1))

        # Goes on to the next lines: the last choice that can step does, and those after it begin anew.
        def chosen_next(cutting: mutable Cutting&) -> bool can[Memory.Allocate, Abort.Panic]:
            for back in 0..<cutting.lines + 1 |cutting| -> false:
                if stepped(cutting, cutting.lines - back):
                    for choice in cutting.lines - back + 1..<cutting.lines + 1 |cutting|:
                        begin(cutting, choice)
                    lay_out(cutting)
                    return true

        # Lines in their first order, of which none are chosen. `left` slots are to be on them.
        def unchosen(slots: i64, long: i64, left: i64) -> Cutting can[Memory.Allocate]:
            lines: i64 = left / long if left > 0 else 0
            region memory(4096)
            Cutting{
                memory: move memory, slots: slots, long: long, lines: lines,
                chosen: [place for _ in 0..<lines + 1 for place in 0..<long - 1], order: [place for _ in 0..<lines for place in 0..<long], orders: [], listed: 1,
                turns: [0 for _ in 0..<lines], changed: 0,
                cut: [0 for _ in 0..<lines * long + long - 1], begun: false, ended: left < 0 or left % long != 0
            }

    public:
        # The cuts of so many slots, without the last, into lines of `long`.
        def opened(slots: i64, long: i64) -> Cutting error[RelationError] can[Memory.Allocate, Abort.Panic]:
            raise RelationError.Malformed if slots < 0 or long < 1
            cutting: mutable Cutting = unchosen(slots, long, slots - (long - 1))
            _ = |cutting|
                list_orders(&cutting)
            move cutting

        # Steps to the next order of the lines in hand, or says that there is none.
        def reorder(cutting: mutable Cutting&) -> bool can[Abort.Panic]:
            return false if cutting.ended or not cutting.begun
            for back in 0..<cutting.lines |cutting| -> false:
                cutting.changed <- cutting.lines - 1 - back
                return true if ordered(cutting, cutting.changed)

        # Goes on to other lines, in their first order, or says that there are none.
        def choose(cutting: mutable Cutting&) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if cutting.ended
            if not cutting.begun:
                cutting.begun <- true
                lay_out(cutting)
                return true
            cutting.ended <- not chosen_next(cutting)
            not cutting.ended

        # Steps to the next cut, which is then in hand, or says that there is none.
        def next(cutting: mutable Cutting&) -> bool can[Memory.Allocate, Abort.Panic]:
            reorder(cutting) or choose(cutting)

        # Writes the next cuts one after another, no more than `most`, and says how many there were. After the last cut it is 0.
        def take(cutting: mutable Cutting&, most: i64, cuts: mutable view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires most >= 0 and cuts.len.i64() >= most * cutting.slots
            for taken in 0..<most |cutting, cuts| -> most:
                return taken if not next(cutting)
                cuts[taken * cutting.slots:(taken + 1) * cutting.slots] <-
                    [slot(cutting, place) for place in 0..<cutting.slots]

        # The slot at a place of the cut in hand: the slots of each line in their order, and then those before the last.
        def slot(cutting: Cutting&, place: i64) -> i64 can[Abort.Panic]:
            return cutting.cut[place] if place >= cutting.lines * cutting.long
            line: i64 = place / cutting.long
            cutting.cut[line * cutting.long + (cutting.order[place] if cutting.orders.count == 0 else cutting.orders[(cutting.turns[line] - line) * cutting.long + place])]
