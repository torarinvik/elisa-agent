include "std:collections.elisa"

# Judgements carried across observations that agree on the components that matter (§53),
# replayed natively for one context per action (§53.8).
#
# Observations are rows of `width` nonnegative codes, each with an action and a verdict.
# Every set of at most `largest` components keeps, per action and class (the codes the
# set reads), its good and bad counts; it predicts the side they lean to, and a judgement
# the other way contradicts it. A set votes with `keep` raised to its contradictions, or
# with `odds` by the logarithm of one more than its right predictions to one more than its
# contradictions. Without `odds` a contradicted set is dropped once its weight is below
# `negligible` times the best among the sets of its action that have predicted, or at
# once when `keep` is zero. The judgements are replayed in order, then the queries are
# answered: the weight judging each query good and the weight judging it bad.

extern pow(x: f64, y: f64) -> f64

module RelevanceReplay:
    public:
        struct Settings:
            width: usize
            largest: usize
            keep: f64
            negligible: f64
            odds: bool

        # A set's record for one action: alive, contradictions, right predictions, has predicted, weight.
        struct Record:
            alive: bool
            contradicted: i64
            right: i64
            predicted: bool
            weight: f64

        # Every set of at most `largest` of `width` components, by size and then in lexicographic order,
        # packed as ends into the members.
        def family(width: usize, largest: usize) -> (members: darray[i64], ends: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for size in 0..<((largest if largest < width else width) + 1) |members: darray[i64] = [], ends: darray[i64] = [0]| -> (members, ends):
                members, ends <- grown(members, ends, width, size)

        # The packed key of a class and the counts' slot: whether the codes fit in an i64 key.
        def fits(width: usize, largest: usize, values: i64, sets: i64, kinds: i64) -> bool:
            for _ in 0..<(largest if largest < width else width) |room: i64 = 4611686018427387903 / (sets * kinds)| -> room >= 1:
                room <- room / values

        # Whether the classes' keys fit in an i64; the votes are written only when they do.
        def replay(settings: Settings&, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], votes: mutable view[f64]) -> bool can[Memory.Allocate, Abort.Panic]:
            members, ends = family(settings.width, settings.largest)
            values: i64 = ((code if code > high else high for code in codes with high: i64 = 0) + 1)
            kinds: i64 = ((action if action > high else high for action in actions with high: i64 = 0) + 1)
            return false if not fits(settings.width, settings.largest, values, ends.count.i64() - 1, kinds)
            records, classes = judged(settings, members[0..<members.count], ends[0..<ends.count], values, kinds, codes, actions, good)
            for query in 0..<asked.len |votes, written: bool = true| -> written:
                tally: (good: f64, bad: f64) = voted(members[0..<members.count], ends[0..<ends.count], values, kinds, records[0..<records.count], classes, queries[query * settings.width..<(query + 1) * settings.width], asked[query])
                votes[2 * query] <- tally.good
                votes[2 * query + 1] <- tally.bad

    def grown(members: mutable darray[i64], ends: mutable darray[i64], width: usize, size: usize) -> (members: darray[i64], ends: darray[i64]) can[Memory.Allocate, Abort.Panic]:
        return (members, ends) if size > width
        while true |members, ends, chosen: mutable darray[i64] = [place.i64() for place in 0..<size]| -> (members, ends):
            for member in chosen |members|:
                members.push(member)
            ends.push(members.count.i64())
            pivot: i64 = (place.i64() if chosen[place] < (width - size + place).i64() else last for place in 0..<size with last: i64 = -1)
            break if pivot < 0
            chosen <- [chosen[place] if place.i64() < pivot else chosen[pivot.usize()] + 1 + place.i64() - pivot for place in 0..<size]

    def class_key(members: view[i64], first: usize, last: usize, values: i64, row: view[i64], set: i64, sets: i64, kinds: i64, action: i64) -> i64 can[Abort.Panic]:
        position: i64 = (place * values + row[members[member].usize()] for member in first..<last with place: i64 = 0)
        (position * sets + set) * kinds + action

    # Every judgement in order: the sets' records per action, and each class's counts, the good
    # ones above bit 32 and the bad ones below.
    def judged(settings: Settings&, members: view[i64], ends: view[i64], values: i64, kinds: i64, codes: view[i64], actions: view[i64], good: view[u8]) -> (records: darray[Record], classes: dict[i64, i64]) can[Memory.Allocate, Abort.Panic]:
        sets: i64 = ends.len.i64() - 1
        initial: darray[Record] =
            untried: Record = Record{alive: true, contradicted: 0, right: 0, predicted: false, weight: 0.0 if settings.odds else 1.0}
            cells: usize = (sets * kinds).usize()
            [untried for _ in 0..<cells]
        for row in 0..<actions.len |records: mutable darray[Record] = initial, classes: mutable dict[i64, i64] = {}| -> (records, classes):
            for set in 0..<sets |records, classes|:
                continue if not records[(actions[row] * sets + set).usize()].alive
                classes, records <- counted(settings, classes, records, (actions[row] * sets + set).usize(), class_key(members, ends[set.usize()].usize(), ends[set.usize() + 1].usize(), values, codes[row * settings.width..<(row + 1) * settings.width], set, sets, kinds, actions[row]), good[row] == 1)
            records <- records if settings.odds else dropped(settings, records, (actions[row] * sets).usize(), sets.usize())

    # The class of `key` and the record at `place` after a judgement of it.
    def counted(settings: Settings&, classes: mutable dict[i64, i64], records: mutable darray[Record], place: usize, key: i64, good: bool) -> (classes: dict[i64, i64], records: darray[Record]) can[Memory.Allocate, Abort.Panic]:
        counts: i64 = get classes[key] else 0
        records[place] <- judged_record(settings, records[place], counts / 4294967296, counts % 4294967296, good)
        (classes.put(key, counts + (4294967296 if good else 1)), records)

    # A record after a judgement of a class whose good and bad counts were `held` and `against`.
    def judged_record(settings: Settings&, record: Record, held: i64, against: i64, good: bool) -> Record:
        return record if held == against
        contradicted: i64 = record.contradicted + (1 if (held > against) != good else 0)
        right: i64 = record.right + (0 if (held > against) != good else 1)
        Record{alive: true, contradicted: contradicted, right: right, predicted: true, weight: log((right + 1).f64() / (contradicted + 1).f64()) if settings.odds else pow(settings.keep, contradicted.f64())}

    # The records of one action with the negligible contradicted sets dropped.
    def dropped(settings: Settings&, records: mutable darray[Record], first: usize, sets: usize) -> darray[Record] can[Abort.Panic]:
        # The fewest contradictions among the sets that have predicted, or none when no set has.
        least: i64 =
            fewest: i64 = (record.contradicted if record.alive and record.predicted and record.contradicted < low else low for record in records[first..<first + sets] with low: i64 = 9223372036854775807)
            0 if fewest == 9223372036854775807 else fewest
        for set in first..<first + sets |records| -> records:
            records[set] <- Record{alive: records[set].alive and not negligible(settings, records[set].contradicted, least), contradicted: records[set].contradicted, right: records[set].right, predicted: records[set].predicted, weight: records[set].weight}

    # Whether a set contradicted `misses` times weighs a negligible share of one contradicted `least` times.
    def negligible(settings: Settings&, misses: i64, least: i64) -> bool:
        misses > 0 and (settings.keep == 0.0 or pow(settings.keep, (misses - least).f64()) < settings.negligible)

    # The weight judging the query good and the weight judging it bad.
    def voted(members: view[i64], ends: view[i64], values: i64, kinds: i64, records: view[Record], classes: dict[i64, i64], query: view[i64], action: i64) -> (good: f64, bad: f64) can[Abort.Panic]:
        sets: i64 = ends.len.i64() - 1
        return (0.0, 0.0) if action < 0 or action >= kinds
        for set in 0..<sets |good: f64 = 0.0, bad: f64 = 0.0| -> (good, bad):
            continue if not records[(action * sets + set).usize()].alive or not readable(members[ends[set.usize()].usize()..<ends[set.usize() + 1].usize()], query, values)
            share: (good: f64, bad: f64) =
                counts: i64 = get classes[class_key(members, ends[set.usize()].usize(), ends[set.usize() + 1].usize(), values, query, set, sets, kinds, action)] else 0
                vote(records[(action * sets + set).usize()].weight, counts / 4294967296, counts % 4294967296)
            good <- good + share.good
            bad <- bad + share.bad

    # Whether every component of the set reads in the query a code some judgement has read.
    def readable(set: view[i64], query: view[i64], values: i64) -> bool can[Abort.Panic]:
        not (any member in set where query[member.usize()] >= values)

    # A set's vote on a class with `held` good and `against` bad judgements: none if they are even.
    def vote(weight: f64, held: i64, against: i64) -> (good: f64, bad: f64):
        size: f64 = weight if weight >= 0.0 else -weight
        return (0.0, 0.0) if held == against
        (size, 0.0) if (held > against) == (weight > 0.0) else (0.0, size)
