"""
Taking a peer's table of credit place by place (THEORY §82.13).

A place's rows are left out if, standing alone, they write right fewer of the cases held at that place than the first
guess does, or if a case held that was written right would then be written wrong. If more of the places with cases held
failed standing alone than stood, on at least two different cases, nothing of the table is taken.
"""
include "./learning.elisa.inc"

# A peer's table: the cases seen at each place, each named once, and the credit of ways, which counts only at these places.
struct OfferedCredit:
    places: view[i64]
    counts: view[f64]
    row_places: view[i64]
    row_ways: view[i64]
    shares: view[f64]

# What a table replaced since it was opened, which undoes it from the last on.
struct CreditJournal:
    entries: mutable darray[i64]
    shares: mutable darray[f64]
    counted: mutable darray[i64]
    counts: mutable darray[f64]

# How long a table and its journal were at some time.
struct CreditMark:
    entries: usize
    counts: usize
    shares_changed: usize
    counts_changed: usize

struct TakingState:
    # The rows of each place, and the numbers of the places left out.
    rows: mutable ChainTable
    refused: mutable darray[i64]
    # Which cases the first guess writes right, which are written right now, and which rows that stood alone broke.
    guessed: mutable darray[bool]
    right: mutable darray[bool]
    broken: mutable darray[bool]
    # The rows of one place standing alone.
    alone: mutable Beliefs
    written: mutable Written
    journal: mutable CreditJournal
    judged: mutable i64
    failed: mutable i64

module Taking:
    private:
        def marked(learner: CreditLearner&, journal: CreditJournal&) -> CreditMark:
            CreditMark{entries: learner.beliefs.given.shares.count, counts: learner.beliefs.given.counts.count, shares_changed: journal.entries.count, counts_changed: journal.counted.count}

        def keep_share(journal: mutable CreditJournal&, given: CreditTable&, entry: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if entry < 0
            journal.entries.push(entry)
            journal.shares.push(given.shares[entry])

        # Adds a place's rows to those given, and keeps what they replace.
        def give(learner: mutable CreditLearner&, taking: mutable TakingState&, offered: OfferedCredit&, at: usize) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |taking|
                counted: i64 = Credits::seen_entry(&learner.beliefs.given, offered.places[at])
                if counted >= 0:
                    taking.journal.counted.push(counted)
                    taking.journal.counts.push(learner.beliefs.given.counts[counted])
            Credits::add_count(&learner.beliefs.given, offered.places[at], offered.counts[at])
            while row >= 0 |learner, taking, row: i64 = Chains::start(&taking.rows, offered.places[at])|:
                _ = |learner, taking|
                    number: i64 = taking.rows.items[row]
                    keep_share(&taking.journal, &learner.beliefs.given, Credits::entry(&learner.beliefs.given, offered.places[at], offered.row_ways[number]))
                    Credits::add_share(&learner.beliefs.given, offered.places[at], offered.row_ways[number], offered.shares[number])
                row <- taking.rows.next[row]
            Votes::tally(&learner.beliefs, &learner.names, learner.rule.parted)

        # Puts back what was given at a mark.
        def undo(learner: mutable CreditLearner&, journal: mutable CreditJournal&, mark: CreditMark) -> void can[Memory.Allocate, Abort.Panic]:
            for back in 1..<journal.entries.count - mark.shares_changed + 1 |learner|:
                learner.beliefs.given.shares[journal.entries[journal.entries.count - back]] <- journal.shares[journal.entries.count - back]
            for back in 1..<journal.counted.count - mark.counts_changed + 1 |learner|:
                learner.beliefs.given.counts[journal.counted[journal.counted.count - back]] <- journal.counts[journal.counted.count - back]
            journal.entries.resize(mark.shares_changed)
            journal.shares.resize(mark.shares_changed)
            journal.counted.resize(mark.counts_changed)
            journal.counts.resize(mark.counts_changed)
            Credits::cut(&learner.beliefs.given, mark.entries, mark.counts)
            Votes::tally(&learner.beliefs, &learner.names, learner.rule.parted)

        # Whether a place's rows alone write right as many of the cases held there as the first guess does.
        def stands(learner: CreditLearner&, taking: mutable TakingState&, offered: OfferedCredit&, cases: CaseTable&, at: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            Credits::clear(&taking.alone.given)
            Credits::add_count(&taking.alone.given, offered.places[at], offered.counts[at])
            while row >= 0 |taking, row: i64 = Chains::start(&taking.rows, offered.places[at])|:
                Credits::add_share(&taking.alone.given, offered.places[at], offered.row_ways[taking.rows.items[row]], offered.shares[taking.rows.items[row]])
                row <- taking.rows.next[row]
            Votes::tally(&taking.alone, &learner.names, learner.rule.parted)
            held, more =
                for case, home in learner.cases.places.enumerate() |taking, held: i64 = 0, more: i64 = 0| -> (held, more):
                    continue if not Places::within(&learner.names, home, offered.places[at])
                    held <- held + 1
                    alone: bool = Writing::right(&taking.written, &taking.alone, &learner.names, &learner.rule, cases, case.i64(), home)
                    more <- more + (1 if alone else 0) - (1 if taking.guessed[case] else 0)
            taking.judged <- taking.judged + (1 if held > 0 else 0)
            return true if more >= 0
            taking.failed <- taking.failed + 1
            for case, home in learner.cases.places.enumerate() |taking|:
                continue if not taking.guessed[case] or taking.broken[case] or not Places::within(&learner.names, home, offered.places[at])
                taking.broken[case] <- not Writing::right(&taking.written, &taking.alone, &learner.names, &learner.rule, cases, case.i64(), home)
            false

        # Which cases are written right once a place's rows were given.
        def right_now(learner: CreditLearner&, taking: mutable TakingState&, cases: CaseTable&, place: i64) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            # Where neither votes nor parts carry credit elsewhere, only the cases at the place change.
            everywhere: bool = learner.beliefs.voting or learner.rule.parted
            for case, home in learner.cases.places.enumerate() |taking, right: darray[bool] = []| -> right:
                right.push(Writing::right(&taking.written, &learner.beliefs, &learner.names, &learner.rule, cases, case.i64(), home) if everywhere or Places::within(&learner.names, home, place) else taking.right[case])

        # Whether every case that was written right still is, and then keeps which are now.
        def try_right(learner: CreditLearner&, taking: mutable TakingState&, cases: CaseTable&, place: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = |taking|
                right: darray[bool] = right_now(learner, taking, cases, place)
                return false if any case in 0..<right.count where taking.right[case] and not right[case]
                for case, now in right.enumerate() |taking|:
                    taking.right[case] <- now
            true

        # Takes the rows of a place unless a case written right is then written wrong.
        def try_place(learner: mutable CreditLearner&, taking: mutable TakingState&, offered: OfferedCredit&, cases: CaseTable&, at: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if not stands(learner, taking, offered, cases, at)
            _ = |learner, taking|
                mark: CreditMark = marked(learner, &taking.journal)
                give(learner, taking, offered, at)
                if not (try_right(learner, taking, cases, offered.places[at])):
                    undo(learner, &taking.journal, mark)
                    return false
            true

        def begun(learner: CreditLearner&, taking: mutable TakingState&, offered: OfferedCredit&, cases: CaseTable&) -> void can[Memory.Allocate, Abort.Panic]:
            for row, place in offered.row_places.enumerate() |taking|:
                Chains::add(&taking.rows, place, row.i64())
            for case, home in learner.cases.places.enumerate() |taking|:
                taking.guessed.push(Writing::right(&taking.written, &taking.alone, &learner.names, &learner.rule, cases, case.i64(), home))
                taking.right.push(Writing::right(&taking.written, &learner.beliefs, &learner.names, &learner.rule, cases, case.i64(), home))
                taking.broken.push(false)

        # Whether the table's numbers fit together and name each place once.
        def fits(learner: CreditLearner&, offered: OfferedCredit&) -> bool can[Memory.Allocate, Abort.Panic]:
            places, ways = (Places::count(&learner.names), learner.names.parts.ends.count.i64())
            return false if offered.places.len != offered.counts.len or offered.row_places.len != offered.row_ways.len or offered.row_places.len != offered.shares.len
            return false if any place in offered.places where place < 0 or place >= places
            return false if any place in offered.row_places where place < 0 or place >= places
            return false if any way in offered.row_ways where way < 0 or way >= ways
            for place in offered.places |met: NumberMap = NumberMaps::empty()| -> true:
                return false if NumberMaps::holds(&met, place)
                NumberMaps::put(&met, place, 0)

        # Whether more of the places with cases held failed standing alone than stood, on at least two different cases.
        def fails(taking: TakingState&) -> bool:
            2 * taking.failed > taking.judged and (count broke in taking.broken where broke) >= 2

        def take_places(learner: mutable CreditLearner&, taking: mutable TakingState&, offered: OfferedCredit&, cases: CaseTable&) -> void can[Memory.Allocate, Abort.Panic]:
            begun(learner, taking, offered, cases)
            for at, place in offered.places.enumerate() |learner, taking|:
                taking.refused.push(place) if not try_place(learner, taking, offered, cases, at)

    public:
        # Takes a peer's table in the order of its places, writes those left out to `refused` and gives how many they are.
        # `cases` are the cases held, each with the ways proposed for it now.
        def take(learner: mutable CreditLearner&, offered: OfferedCredit, cases: CaseTable&, refused: mutable view[i64]) -> i64 error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if refused.len != offered.places.len or Cases::count(cases) != Cases::count(&learner.cases) or not Cases::named(cases, &learner.names) or not fits(learner, &offered)
            # What is only needed for this table goes when it was taken, and not with the learner.
            region taking_scope:
                taking: mutable TakingState = TakingState{rows: Chains::empty(), refused: [], guessed: [], right: [], broken: [], alone: Believing::unmet(learner.beliefs.trust), written: Writing::empty(), journal: CreditJournal{entries: [], shares: [], counted: [], counts: []}, judged: 0, failed: 0}
                _ = |learner, taking|
                    start: CreditMark = marked(learner, &taking.journal)
                    take_places(learner, &taking, &offered, cases)
                    undo(learner, &taking.journal, start) if fails(&taking)
                left: view[i64] = offered.places if fails(&taking) else taking.refused[:]
                for at, place in left.enumerate() |refused|:
                    refused[at] <- place
                return left.len.i64()

        # What the learner believes, its own and what it was given, for a peer to take.
        def add_table(table: mutable CreditTable&, learner: CreditLearner&, own: bool, given: bool) -> void can[Memory.Allocate, Abort.Panic]:
            Credits::add_all(table, &learner.beliefs.given) if given
            Credits::add_all(table, &learner.beliefs.own) if own
