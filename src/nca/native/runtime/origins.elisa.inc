"""
What messages came from, where each comes only from messages before it (`NCA.Workspace`).
"""
include "../planner/rows.elisa.inc"

module Origins:
    public:
        # Everything a message came from, however far back, and the message itself, in the order in which they came. `parents`
        # has a row for each message.
        def of(parents: NumberRows&, number: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires number >= 0
            needed: darray[bool] =
                for back in 0..<number + 1 |needed: darray[bool] = [place == number for place in 0..<number + 1]| -> needed:
                    continue if not needed[number - back]
                    for parent in Rows::row(parents, number - back) |needed|:
                        needed[parent] <- true
            [place.i64() for place, wanted in needed.enumerate() if wanted]
