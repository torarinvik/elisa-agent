"""
What is known about the action after a history, or after all the histories of one state (THEORY §52.5, §52.7).

A choice is a number: an action's, from 0 on, where 0 stands for no action, or -1 - h for the answer of helper h. A row
of evidence tells which choices can still be right where the teacher shows the one right action, how often each choice
was seen to be good, and which were seen to be bad. Its words are 1 where the first is limited at all and else 0, how
many choices it is limited to, how many are good, and then these: the first, the good with their counts in the order in
which they were met, and the bad.
"""
include "../planner/rows.elisa.inc"

module Evidence:
    private:
        const Head: i64 = 3

        def limited(rows: NumberRows&, row: i64) -> bool can[Abort.Panic]:
            Rows::at(rows, row, 0) != 0

        def only[@storage](rows: NumberRows& @storage, row: i64) -> view[i64] @storage can[Abort.Panic]:
            Rows::row(rows, row)[Head:Head + Rows::at(rows, row, 1)]

        # The good choices, each with its count.
        def good[@storage](rows: NumberRows& @storage, row: i64) -> view[i64] @storage can[Abort.Panic]:
            start: i64 = Head + Rows::at(rows, row, 1)
            Rows::row(rows, row)[start:start + 2 * Rows::at(rows, row, 2)]

        def bad[@storage](rows: NumberRows& @storage, row: i64) -> view[i64] @storage can[Abort.Panic]:
            Rows::row(rows, row)[Head + Rows::at(rows, row, 1) + 2 * Rows::at(rows, row, 2):]

        def listed(choices: view[i64], choice: i64) -> bool:
            any other in choices where other == choice

        # Whether a choice is good in one row and bad in the other.
        def opposed(rows: NumberRows&, left: i64, right: i64) -> bool can[Abort.Panic]:
            judged: view[i64] = good(rows, left)
            any place in 0..<judged.len / 2 where listed(bad(rows, right), judged[2 * place])

        # The choices that both rows leave.
        def shared(rows: NumberRows&, left: i64, right: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return only(rows, left).clone() if not limited(rows, right)
            return only(rows, right).clone() if not limited(rows, left)
            [choice for choice in only(rows, left) if listed(only(rows, right), choice)]

        # The good choices of both, the counts of each added.
        def added(rows: NumberRows&, left: i64, right: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            more: view[i64] = good(rows, right)
            for place in 0..<more.len / 2 |counted: darray[i64] = good(rows, left).clone()| -> counted:
                choice, count = (more[2 * place], more[2 * place + 1])
                at: i64 = (found if found >= 0 or counted[2 * known] != choice else known.i64() for known in 0..<counted.count / 2 with found: i64 = -1)
                if at >= 0:
                    counted[2 * at + 1] <- counted[2 * at + 1] + count
                else:
                    counted.extend([choice, count])

        # The bad choices of both.
        def refused(rows: NumberRows&, left: i64, right: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            all: mutable darray[i64] = bad(rows, left).clone()
            all.extend([choice for choice in bad(rows, right) if not listed(bad(rows, left), choice)])
            all

        # Whether the choice is to be preferred to the one before: seen good more often, or as often and an action where that
        # is a helper, or a helper with a lower number.
        def preferred(choice: i64, count: i64, before: i64, most: i64) -> bool:
            count > most or count == most and before < 0 and choice > before

    public:
        # Adds a row and gives its number: the choices that the action is limited to where it is, others seen to be good,
        # each with its count, and others seen to be bad.
        def add(rows: mutable NumberRows&, some: bool, choices: view[i64], counted: view[i64], refused: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires counted.len % 2 == 0
            rows.values.extend([1 if some else 0, choices.len.i64(), (counted.len / 2).i64()])
            rows.values.extend(choices)
            rows.values.extend(counted)
            Rows::add(rows, refused)
            rows.ends.count.i64() - 1

        # The row that nothing agrees with.
        def add_conflict(rows: mutable NumberRows&) -> i64 can[Memory.Allocate, Abort.Panic]:
            none: darray[i64] = []
            add(rows, true, none[:], none[:], none[:])

        # What limits the action to some choices.
        def add_shown(rows: mutable NumberRows&, choices: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            none: darray[i64] = []
            add(rows, true, choices, none[:], none[:])

        # Choices seen to be good, each with its count, and others seen to be bad.
        def add_judged(rows: mutable NumberRows&, counted: view[i64], refused: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            none: darray[i64] = []
            add(rows, false, none[:], counted, refused)

        # Each choice, seen once.
        def once(choices: view[i64]) -> darray[i64] can[Memory.Allocate]:
            for choice in choices |counted: darray[i64] = []| -> counted:
                counted.extend([choice, 1])

        # Adds what both rows tell and gives its number, or -1 where they cannot be of one state.
        def join(rows: mutable NumberRows&, left: i64, right: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if opposed(rows, left, right) or opposed(rows, right, left)
            some: bool = limited(rows, left) or limited(rows, right)
            choices: darray[i64] = shared(rows, left, right)
            return -1 if some and choices.count == 0
            add(rows, some, choices[:], added(rows, left, right)[:], refused(rows, left, right)[:])

        # Whether the numbers are a row as this module writes it.
        def valid(row: view[i64]) -> bool can[Abort.Panic]:
            return false if row.len < 3 or row[0] < 0 or row[0] > 1 or row[1] < 0 or row[2] < 0
            return false if row[1] > row.len.i64() or row[2] > row.len.i64() or Head + row[1] + 2 * row[2] > row.len.i64() or row[0] == 0 and row[1] > 0
            start: i64 = Head + row[1]
            not any place in 0..<row[2] where row[start + 2 * place + 1] < 1

        # Whether the row leaves no choice at all.
        def conflicting(rows: NumberRows&, row: i64) -> bool can[Abort.Panic]:
            limited(rows, row) and Rows::at(rows, row, 1) == 0

        # One answer: an action before a helper, and among those seen good the one seen most. 0 where there is none.
        def chosen(rows: NumberRows&, row: i64) -> i64 can[Abort.Panic]:
            if limited(rows, row):
                for choice in only(rows, row) |best: i64 = 0, any_yet: bool = false| -> best:
                    best <- choice if not any_yet or best < 0 and choice > best else best
                    any_yet <- true
            else:
                judged: view[i64] = good(rows, row)
                for place in 0..<judged.len / 2 |best: i64 = 0, most: i64 = 0| -> best:
                    best, most <- (judged[2 * place], judged[2 * place + 1]) if most == 0 or preferred(judged[2 * place], judged[2 * place + 1], best, most) else (best, most)
