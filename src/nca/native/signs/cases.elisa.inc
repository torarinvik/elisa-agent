"""
Cases that show signs, with the ways of answering proposed for them, and the experts that these form (THEORY §82.22).

Parts, their slots, contexts and pieces, and signs are the caller's, numbered from 0. A way is a row of parts and gives a
value, or `Silent` for none. The ways of a case that share their leading parts are one expert; each of them has the
other parts, each with how many different values the expert's ways holding it give.
"""
include "../planner/rows.elisa.inc"
include "../planning_parts/word_table.elisa.inc"

error SignError:
    # Numbers do not fit together, were never given, or are not what a rule may have.
    Malformed

struct SignNames:
    slots: mutable darray[i64]
    # The context that a part is counted under, or -1.
    contexts: mutable darray[i64]
    # Whether a part names the expert of its way.
    leads: mutable darray[bool]
    pieces: mutable NumberRows
    # What each piece is believed at first.
    firsts: mutable darray[f64]
    slot_count: mutable i64
    context_count: mutable i64

# The ways of all cases one after another, up to each case's entry of `ends`, and the experts likewise.
struct SignCases:
    signs: mutable NumberRows
    reached: mutable darray[bool]
    ways: mutable NumberRows
    values: mutable darray[i64]
    right: mutable darray[bool]
    ends: mutable darray[i64]
    # The expert of each way, or -1, and its other parts, each followed by the number of values.
    experts: mutable darray[i64]
    rests: mutable NumberRows
    # The leading parts and the ways of each expert, and whether one of these is right.
    leading: mutable NumberRows
    members: mutable NumberRows
    kept: mutable darray[bool]
    expert_ends: mutable darray[i64]
    # The parts of each case, each once, and those that matter for its right ways.
    parts: mutable NumberRows
    needed: mutable NumberRows

# What a caller proposes for cases: the signs of each and its ways up to its entry of `ends`, each with the value that it
# gives, the right value, and the number by which giving none is compared with values believed as much.
struct SignBoards:
    signs: mutable NumberRows
    ways: mutable NumberRows
    values: mutable darray[i64]
    ends: mutable darray[i64]
    right: mutable darray[i64]
    nothing: mutable darray[i64]

module SignCase:
    public:
        const Silent: i64 = -1

        def no_names() -> SignNames can[Memory.Allocate]:
            SignNames{slots: [], contexts: [], leads: [], pieces: Rows::empty(), firsts: [], slot_count: 0, context_count: 0}

        def empty() -> SignCases can[Memory.Allocate]:
            SignCases{signs: Rows::empty(), reached: [], ways: Rows::empty(), values: [], right: [], ends: [], experts: [], rests: Rows::empty(), leading: Rows::empty(), members: Rows::empty(), kept: [], expert_ends: [], parts: Rows::empty(), needed: Rows::empty()}

        def count(cases: SignCases&) -> i64:
            cases.ends.count.i64()

        def start(cases: SignCases&, case: i64) -> i64 can[Abort.Panic]:
            cases.ends[case - 1] if case > 0 else 0

        def first_expert(cases: SignCases&, case: i64) -> i64 can[Abort.Panic]:
            cases.expert_ends[case - 1] if case > 0 else 0

        # Whether some way of a case is right.
        def reached(cases: SignCases&, case: i64) -> bool can[Abort.Panic]:
            cases.reached[case]

        def no_boards() -> SignBoards can[Memory.Allocate]:
            SignBoards{signs: Rows::empty(), ways: Rows::empty(), values: [], ends: [], right: [], nothing: []}

        # Whether the numbers of all boards fit together and name parts that were given.
        def fits(boards: SignBoards&, names: SignNames&) -> bool can[Abort.Panic]:
            return false if boards.signs.ends.count != boards.ends.count or boards.right.count != boards.ends.count or boards.nothing.count != boards.ends.count or boards.ways.ends.count != boards.values.count
            return false if (boards.ends[boards.ends.count - 1] if boards.ends.count > 0 else 0) != boards.values.count.i64()
            return false if any board in 0..<boards.ends.count where boards.ends[board] < (boards.ends[board - 1] if board > 0 else 0) or boards.nothing[board] < Silent
            return false if any part in boards.ways.values where part < 0 or part >= names.slots.count.i64()
            not any value in boards.values where value < Silent

        def first_way(boards: SignBoards&, board: i64) -> i64 can[Abort.Panic]:
            boards.ends[board - 1] if board > 0 else 0

        # Adds a case from a board and tells whether some way gives the right value. Of a case that none reaches only the
        # signs are kept, unless it is `asked` about.
        def add(cases: mutable SignCases&, names: SignNames&, boards: SignBoards&, board: i64, asked: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            reached: bool = boards.right[board] >= 0 and any way in first_way(boards, board)..<boards.ends[board] where boards.values[way] == boards.right[board]
            Rows::add(&cases.signs, Rows::row(&boards.signs, board))
            cases.reached.push(reached)
            if reached or asked:
                for way in first_way(boards, board)..<boards.ends[board] |cases|:
                    Rows::add(&cases.ways, Rows::row(&boards.ways, way))
                    cases.values.push(boards.values[way])
                    cases.right.push(reached and boards.values[way] == boards.right[board])
                    cases.experts.push(-1)
                gather(cases, names, boards.ends[board] - first_way(boards, board))
            cases.ends.push(cases.values.count.i64())
            cases.expert_ends.push(cases.kept.count.i64())
            add_parts(cases)
            reached

    private:
        # Forms the experts of the last ways added.
        def gather(cases: mutable SignCases&, names: SignNames&, count: i64) -> void can[Memory.Allocate, Abort.Panic]:
            first: i64 = cases.values.count.i64() - count
            before: i64 = cases.kept.count.i64()
            # An expert's leading parts, how many ways it has, and how many values its ways holding a part give.
            # These tables go with the case and not with all cases.
            region expert_scope:
                leads: mutable WordTable = WordTables::empty()
                _ = |cases, leads|
                    among: mutable NumberMap = NumberMaps::empty()
                    _ = |cases, leads, among|
                        given: mutable WordTable = WordTables::empty()
                        for way in first..<first + count |cases, leads, given, among|:
                            if cases.values[way] != Silent:
                                cases.experts[way] <- before + expert_of(cases, names, &leads, way)
                                count_values(cases, names, &given, &among, way)
                    for way in first..<first + count |cases|:
                        row: darray[i64] = rest(cases, names, &among, way)
                        Rows::add(&cases.rests, row[:])
                add_experts(cases, &leads, first, before)
                add_members(cases, first, before, WordTables::count(&leads))

        # Adds the experts of the ways from `first` on, whose leading parts were numbered from 0.
        def add_experts(cases: mutable SignCases&, leads: WordTable&, first: i64, before: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for expert in 0..<WordTables::count(leads) |cases|:
                Rows::add(&cases.leading, WordTables::entry(leads, expert))
                cases.kept.push(any way in first..<cases.values.count.i64() where cases.experts[way] == before + expert and cases.right[way])

        def expert_of(cases: SignCases&, names: SignNames&, leads: mutable WordTable&, way: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: darray[i64] = [part for part in Rows::row(&cases.ways, way) if names.leads[part]]
            WordTables::intern(leads, row[:])

        # A key for an expert and a part, far below the greatest number.
        def pair(expert: i64, part: i64) -> i64:
            expert * 2147483648 + part

        # Counts a way's value for each of its parts that does not lead, once for each expert.
        def count_values(cases: SignCases&, names: SignNames&, given: mutable WordTable&, among: mutable NumberMap&, way: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for part in Rows::row(&cases.ways, way) |given, among|:
                continue if names.leads[part]
                row: i64[2] = [pair(cases.experts[way], part), cases.values[way]]
                if WordTables::find(given, row[:]) < 0:
                    WordTables::append(given, row[:])
                    NumberMaps::put(among, row[0], NumberMaps::found(among, row[0], 0) + 1)

        def rest(cases: SignCases&, names: SignNames&, among: NumberMap&, way: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for part in Rows::row(&cases.ways, way) |row: darray[i64] = []| -> row:
                if cases.experts[way] >= 0 and not names.leads[part]:
                    row.push(part)
                    row.push(NumberMaps::found(among, pair(cases.experts[way], part), 0))

        # Lists the ways of each of the last experts in their order.
        def add_members(cases: mutable SignCases&, first: i64, before: i64, experts: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<experts |cases|:
                cases.members.ends.push(0)
            for way in first..<cases.values.count.i64() |cases|:
                continue if cases.experts[way] < 0
                cases.members.ends[cases.experts[way]] <- cases.members.ends[cases.experts[way]] + 1
            Rows::open(&cases.members, before)
            for way in first..<cases.values.count.i64() |cases|:
                Rows::put(&cases.members, cases.experts[way], way) if cases.experts[way] >= 0

        # Lists the parts of the last case, and those of its right ways and of the other ways of their experts.
        def add_parts(cases: mutable SignCases&) -> void can[Memory.Allocate, Abort.Panic]:
            region part_scope:
                Rows::add(&cases.parts, distinct_parts(cases, count(cases) - 1, false)[:])
                Rows::add(&cases.needed, distinct_parts(cases, count(cases) - 1, true)[:])

        # The parts of a case's ways, or only of those whose expert has a right one, each once.
        def distinct_parts(cases: SignCases&, case: i64, kept: bool) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            met: mutable NumberMap = NumberMaps::empty()
            for way in start(cases, case)..<cases.ends[case] |met, parts: darray[i64] = []| -> parts:
                continue if kept and (cases.experts[way] < 0 or not cases.kept[cases.experts[way]])
                for part in Rows::row(&cases.ways, way) |met, parts|:
                    continue if NumberMaps::holds(&met, part)
                    NumberMaps::put(&met, part, 0)
                    parts.push(part)
