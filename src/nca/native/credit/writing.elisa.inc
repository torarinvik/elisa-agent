"""
Cases with the ways proposed for them, and the value that has the most belief behind it (THEORY §82.9, §82.11).

A case has a place, the number of its right value and its proposals, three numbers each: a way, the value that it writes
and how many times fewer the case bore it out than the most borne out of them. Numbers of values belong to one case and
are 0 or more, `Nothing` being what is written where no way is proposed. Of values believed alike the largest is written.
"""
include "./beliefs.elisa.inc"

error CreditError:
    # Numbers do not fit together, were never given, or are not what a rule may have.
    Malformed

struct WrittenCases:
    places: mutable darray[i64]
    values: mutable darray[i64]
    proposals: mutable NumberRows

# The values written in one case, what is believed of each and the first proposal of each.
struct Written:
    numbers: mutable NumberMap
    values: mutable darray[i64]
    beliefs: mutable darray[f64]
    proposals: mutable darray[i64]

module Cases:
    public:
        const Nothing: i64 = -1

        def empty() -> WrittenCases can[Memory.Allocate]:
            WrittenCases{places: [], values: [], proposals: Rows::empty()}

        def count(cases: WrittenCases&) -> i64:
            cases.places.count.i64()

        # Adds a case. `proposals` give for each way how many times the case bore it out.
        def add(cases: mutable WrittenCases&, place: i64, value: i64, proposals: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            requires proposals.len % 3 == 0
            _ = |cases|
                row: darray[i64] =
                    most: i64 =
                        for at in 0..<proposals.len / 3 |most: i64 = 0| -> most:
                            most <- proposals[3 * at + 2] if at == 0 or proposals[3 * at + 2] > most else most
                    [most - number if at % 3 == 2 else number for at, number in proposals.enumerate()]
                Rows::add(&cases.proposals, row[:])
            cases.places.push(place)
            cases.values.push(value)

        def proposal(cases: WrittenCases&, case: i64, number: i64) -> (way: i64, value: i64, fewer: i64) can[Abort.Panic]:
            start: i64 = Rows::start(&cases.proposals, case) + 3 * number
            (cases.proposals.values[start], cases.proposals.values[start + 1], cases.proposals.values[start + 2])

        # Whether every place and way was named and every value is a number of one.
        def named(cases: WrittenCases&, names: CreditNames&) -> bool can[Abort.Panic]:
            places, ways = (TablePlaces::count(names), names.parts.ends.count.i64())
            return false if any place in cases.places where place < 1 or place >= places
            return false if any at in 0..<cases.proposals.values.count / 3 where cases.proposals.values[3 * at] < 0 or cases.proposals.values[3 * at] >= ways or cases.proposals.values[3 * at + 1] < 0
            true

module Writing:
    public:
        def empty() -> Written can[Memory.Allocate]:
            Written{numbers: NumberMaps::empty(), values: [], beliefs: [], proposals: []}

        # Adds up the belief behind each value that the proposals write.
        def gather(written: mutable Written&, beliefs: Beliefs&, names: CreditNames&, rule: CreditRule&, place: i64, proposals: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            NumberMaps::clear(&written.numbers)
            written.values.resize(0)
            written.beliefs.resize(0)
            written.proposals.resize(0)
            for proposal in 0..<proposals.len / 3 |written|:
                belief: f64 = Believing::believed(beliefs, names, rule, place, proposals[3 * proposal], proposals[3 * proposal + 2])
                known: i64 = NumberMaps::found(&written.numbers, proposals[3 * proposal + 1], -1)
                if known >= 0:
                    written.beliefs[known] <- written.beliefs[known] + belief
                else:
                    NumberMaps::put(&written.numbers, proposals[3 * proposal + 1], written.values.count.i64())
                    written.values.push(proposals[3 * proposal + 1])
                    written.beliefs.push(belief)
                    written.proposals.push(proposal.i64())

        # The most believed of the values gathered and the first proposal that writes it, or -1 and -1.
        def best(written: Written&) -> (value: i64, proposal: i64) can[Abort.Panic]:
            for at, value in written.values.enumerate() |best: i64 = Cases::Nothing, most: f64 = 0.0, proposal: i64 = -1| -> (best, proposal):
                if proposal < 0 or written.beliefs[at] > most or written.beliefs[at] == most and value > best:
                    best <- value
                    most <- written.beliefs[at]
                    proposal <- written.proposals[at]

        # Whether what is written for a case is right.
        def right(written: mutable Written&, beliefs: Beliefs&, names: CreditNames&, rule: CreditRule&, cases: WrittenCases&, case: i64, place: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            gather(written, beliefs, names, rule, place, Rows::row(&cases.proposals, case))
            value, _ = best(written)
            value == cases.values[case]
