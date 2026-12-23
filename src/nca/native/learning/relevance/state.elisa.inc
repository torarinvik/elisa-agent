# Judgements carried across observations that agree on the components that matter (§53),
# counted incrementally for one context per action (§53.8).
#
# Observations are rows of `width` nonnegative codes, each with an action and a verdict.
# Every set of at most `largest` components keeps, per action and class (the codes the set
# reads), its good and bad counts; it predicts the side they lean to, and a judgement the
# other way contradicts it. A set votes with `keep` raised to its contradictions, or with
# `odds` by the logarithm of one more than its right predictions to one more than its
# contradictions. Without `odds` a contradicted set is dropped once its weight is below
# `negligible` times the best among the sets of its action that have predicted, or at once
# when `keep` is zero.
#
# The state lives in the caller's arrays and grows only between calls: the records hold
# one entry per action and set, and the classes an open-addressed table whose slots hold
# a key in full (set, action, then the set's codes, padded with -1) and two counts.

module RelevanceState:
    public:
        struct Settings:
            width: usize
            largest: usize
            keep: f64
            negligible: f64
            odds: bool

        # One record per context and set: alive and predicted (u8), contradictions, right
        # predictions, weight. `contexts` names each action's context. Where it is empty each
        # action is a context of its own.
        struct Records:
            alive: mutable view[u8]
            predicted: mutable view[u8]
            contradicted: mutable view[i64]
            right: mutable view[i64]
            weight: mutable view[f64]
            contexts: view[i64]

        # The open-addressed class table; `used` holds the number of filled slots.
        struct Classes:
            keys: mutable view[i64]
            counts: mutable view[i64]
            used: mutable view[i64]

        # One set and action (§54). Size the table by observations, even for sparse codes.
        def subset_cost(codes: view[i64], actions: view[i64], good: view[u8], width: usize, members: view[i64], action: i64, price: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            capacity: usize =
                matches: usize = (total + 1 for kind in actions if kind == action with total: usize = 0)
                while size < 2 * matches |size: mutable usize = 1| -> size:
                    size <- size * 2
            classes: mutable Classes =
                keys: mutable darray[i64] = [-1 for _ in 0..<(capacity * (2 + members.len))]
                counts: mutable darray[i64] = [0 for _ in 0..<(2 * capacity)]
                used: mutable darray[i64] = [0]
                Classes{keys: keys[:], counts: counts[:], used: used[:]}
            settings: Settings = Settings{width: width, largest: members.len, keep: 0.0, negligible: 0.5, odds: false}
            for row, kind in actions.enumerate() |classes|:
                continue if kind != action
                _ = tallied(settings, classes, members, codes[row * width..<(row + 1) * width], action, good[row] != 0)
            (total + min(classes.counts[2 * slot], classes.counts[2 * slot + 1]) for slot in 0..<capacity with total: i64 = 0).f64() + price * classes.used[0].f64()

        # The good and bad judgements of a class.
        struct Tally:
            good: i64
            bad: i64

        # Count one judgement in the class that one set reads in `row`, and give what the class held before.
        # The table must have an empty slot.
        def tallied(settings: Settings&, classes: Classes&, members: view[i64], row: view[i64], action: i64, good: bool) -> Tally can[Abort.Panic]:
            slot: usize =
                key: Key = Key{members: members, row: row, set: 0, action: action}
                filled(settings, classes, place_of(settings, classes, key), key)
            classes.counts[2 * slot + (0 if good else 1)] <- classes.counts[2 * slot + (0 if good else 1)] + 1
            Tally{good: classes.counts[2 * slot] - (1 if good else 0), bad: classes.counts[2 * slot + 1] - (0 if good else 1)}

        # How many sets past the empty one hold no class of what they read in `row`.
        def unmet(settings: Settings&, classes: Classes&, members: view[i64], ends: view[i64], row: view[i64], action: i64) -> usize can[Abort.Panic]:
            for set in 1..<ends.len - 1 |count: usize = 0| -> count:
                slot: usize =
                    key: Key = Key{members: members[ends[set].usize()..<ends[set + 1].usize()], row: row, set: set.i64(), action: action}
                    place_of(settings, classes, key)
                count <- count + 1 if classes.keys[slot * (2 + settings.largest)] < 0 else count

        def table_slots(current: usize, used: usize, sets: usize, rows: usize, largest: usize) -> usize error[EpisodeError]:
            # A slot needs two counters and a key of at least two i64 values.
            # Bound the larger allocation in bytes before doubling the table.
            maximum_slots: usize =
                maximum_bytes: usize = 18446744073709551615
                raise EpisodeError.ResourceLimit if largest > maximum_bytes / 8 - 2
                maximum_bytes / 8 / (2 + largest)
            raise EpisodeError.ResourceLimit if current == 0 or current > maximum_slots or sets == 0 or (current & (current - 1)) != 0
            while true |slots: mutable usize = current| -> slots:
                break if used <= slots / 2 and rows <= (slots / 2 - used) / sets
                raise EpisodeError.ResourceLimit if slots > maximum_slots / 2
                slots <- 2 * slots


        const Judged: i64 = 0
        const TableFull: i64 = 1
        const RecordsFull: i64 = 2

        # Every set of at most `largest` of `width` components, by size and then in
        # lexicographic order, packed as ends into the members.
        def family(width: usize, largest: usize) -> (members: darray[i64], ends: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            # The empty set contributes a second zero offset even at width zero.
            for size in 1..<((largest if largest < width else width) + 1) |members: darray[i64] = [], ends: darray[i64] = [0, 0]| -> (members, ends):
                while true |members, ends, chosen: mutable darray[i64] = [place.i64() for place in 0..<size]|:
                    members <- members.extend(chosen[:])
                    ends.push(members.count.i64())
                    # Find the rightmost member that can advance, leaving room for its suffix.
                    remaining: usize =
                        while count > 0 and chosen[count - 1] == (width - size + count - 1).i64() |count: mutable usize = size| -> count:
                            count <- count - 1
                    break if remaining == 0
                    _ = |chosen|
                        pivot = remaining - 1
                        first = chosen[pivot] + 1
                        for place in pivot..<size |chosen|:
                            chosen[place] <- first + (place - pivot).i64()

        # Counts the judgements in order: TableFull or RecordsFull, changing nothing, when
        # the table could fill past half or an action has no records.
        def judge(settings: Settings&, records: Records&, classes: Classes&, codes: view[i64], actions: view[i64], good: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            members, ends = family(settings.width, settings.largest)
            judge_family(settings, records, classes, members[:], ends[:], codes, actions, good)

        def judge_family(settings: Settings&, records: Records&, classes: Classes&, members: view[i64], ends: view[i64], codes: view[i64], actions: view[i64], good: view[u8], fresh: bool = false, source_width: i64 = -1) -> i64 can[Abort.Panic]:
            # A family without sets has nothing to judge.
            return Judged if ends.len < 2
            _ =
                row_width = settings.width if source_width < 0 else source_width.usize()
                sets = ends.len - 1
                _ =
                    capacity = slots(settings, classes) / 2
                    used: usize = 0 if fresh else classes.used[0].usize()
                    return TableFull if used > capacity or actions.len > (capacity - used) / sets
                return RecordsFull if any action in actions where not recorded(records, action, sets)
                if fresh:
                    initialize(settings, records, classes)
                # Writes go through the caller's arrays, so this loop yields nothing.
                for row, action in actions.enumerate():
                    first = context_of(records, action) * sets
                    _ =
                        readings = codes[row * row_width..<(row + 1) * row_width]
                        # Borrowed boolean storage can use any nonzero byte for true.
                        verdict = good[row] != 0
                        for set in 0..<sets:
                            continue if records.alive[first + set] == 0
                            key: Key = Key{members: members[ends[set].usize()..<ends[set + 1].usize()], row: readings, set: set.i64(), action: action}
                            judged_class(settings, records, classes, key, first + set, verdict)
                    dropped(settings, records, first, sets)
            Judged

        # The weight judging each query good and the weight judging it bad, two to a query.
        def votes(settings: Settings&, records: Records&, classes: Classes&, queries: view[i64], asked: view[i64], tallies: mutable view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            members, ends = family(settings.width, settings.largest)
            votes_family(settings, records, classes, members[:], ends[:], queries, asked, tallies)

        def votes_family(settings: Settings&, records: Records&, classes: Classes&, members: view[i64], ends: view[i64], queries: view[i64], asked: view[i64], tallies: mutable view[f64], source_width: i64 = -1) -> void can[Memory.Allocate, Abort.Panic]:
            # A family without sets casts no votes.
            return if ends.len < 2
            sets: usize = ends.len - 1
            # All actions can borrow the same observation row.
            row_width = settings.width if source_width < 0 else source_width.usize()
            stride = 0 if queries.len == row_width else row_width
            for query, action in asked.enumerate() |tallies|:
                share: (good: f64, bad: f64) = voted(settings, records, classes, members, ends, sets, queries[query * stride:query * stride + row_width], action)
                tallies[2 * query] <- share.good
                tallies[2 * query + 1] <- share.bad

        def expand(settings: Settings&, old: Classes&, fresh: Classes&) -> void can[Abort.Panic]:
            clear_classes(fresh)
            regrow(settings, old, fresh)

        # Moves every filled slot of `old` into the empty table `fresh`.
        def regrow(settings: Settings&, old: Classes&, fresh: Classes&) -> void can[Abort.Panic]:
            for slot in 0..<slots(settings, old):
                continue if old.keys[slot * (2 + settings.largest)] < 0
                moved(settings, fresh, slot_home(settings, fresh, old, slot), old, slot)
            fresh.used[0] <- old.used[0]

        def initialize_records(records: Records&, start: usize, odds: bool) -> void can[Abort.Panic]:
            fill_column(records.alive, start, 1.u8())
            fill_column(records.predicted, start, 0.u8())
            fill_column(records.contradicted, start, 0.i64())
            fill_column(records.right, start, 0.i64())
            fill_column(records.weight, start, 0.0 if odds else 1.0)

        def clear_classes(classes: Classes&) -> void can[Abort.Panic]:
            fill_column(classes.keys, 0, -1.i64())
            fill_column(classes.counts, 0, 0.i64())
            classes.used[0] <- 0

        def well_formed(settings: Settings&, records: Records&, classes: Classes&) -> bool:
            aligned(records) and valid_table(settings, classes)

        # Verify borrowed occupancy once on growth, outside recurring lookups.
        def can_expand(settings: Settings&, old: Classes&, fresh: Classes&) -> bool can[Abort.Panic]:
            return false if:
                fresh.keys.len <= old.keys.len
                not valid_table(settings, old) or not valid_table(settings, fresh)
            occupied = (total + (1 if old.keys[slot * (2 + settings.largest)] >= 0 else 0) for slot in 0..<slots(settings, old) with total: i64 = 0)
            occupied == old.used[0] and occupied.usize() <= slots(settings, old) / 2

        def valid_table(settings: Settings&, classes: Classes&) -> bool:
            width: usize = 2 + settings.largest
            slots_held: usize = classes.keys.len / width
            classes.keys.len % width == 0 and slots_held > 0 and (slots_held & (slots_held - 1)) == 0 and classes.counts.len == 2 * slots_held and classes.used.len == 1

        # Keep the published prefix intact. Only new action slots start with neutral evidence.
        def expand_records(records: Records&, odds: bool, alive: view[u8], predicted: view[u8], contradicted: view[i64], right: view[i64], weight: view[f64]) -> bool can[Abort.Panic]:
            return false if:
                not aligned(records) or alive.len > records.alive.len
                predicted.len != alive.len or contradicted.len != alive.len
                right.len != alive.len or weight.len != alive.len
            copy_column(records.alive, alive)
            copy_column(records.predicted, predicted)
            copy_column(records.contradicted, contradicted)
            copy_column(records.right, right)
            copy_column(records.weight, weight)
            initialize_records(records, alive.len, odds)
            true

    def aligned(records: Records&) -> bool:
        records.predicted.len == records.alive.len and records.contradicted.len == records.alive.len and records.right.len == records.alive.len and records.weight.len == records.alive.len

    def copy_column[T](column: mutable view[T], previous: view[T]) -> void can[Abort.Panic]:
        for index, value in previous.enumerate() |column|:
            column[index] <- value

    def fill_column[T](column: mutable view[T], start: usize, initial: T) -> void can[Abort.Panic]:
        for index in start..<column.len |column|:
            column[index] <- initial

    def recorded(records: Records&, action: i64, sets: usize) -> bool can[Abort.Panic]:
        return action.usize() < records.alive.len / sets if records.contexts.len == 0
        action.usize() < records.contexts.len and records.contexts[action.usize()].usize() < records.alive.len / sets

    def context_of(records: Records&, action: i64) -> usize can[Abort.Panic]:
        action.usize() if records.contexts.len == 0 else records.contexts[action.usize()].usize()

    # Fresh caller storage becomes readable only after the whole batch fits.
    def initialize(settings: Settings&, records: Records&, classes: Classes&) -> void can[Abort.Panic]:
        initialize_records(records, 0, settings.odds)
        clear_classes(classes)

    def slots(settings: Settings&, classes: Classes&) -> usize:
        classes.keys.len / (2 + settings.largest)

    # Where a class key comes from: the set's members read in a row, then the set and action.
    struct Key:
        members: view[i64]
        row: view[i64]
        set: i64
        action: i64

    # Part `place` of the key in full: set, action, then the set's codes padded with -1.
    def part(key: Key&, place: usize) -> i64 can[Abort.Panic]:
        return key.set if place == 0
        return key.action if place == 1
        key.row[key.members[place - 2].usize()] if place - 2 < key.members.len else -1

    # A key's home slot: its parts mixed modulo a prime below 2^31, so no step overflows.
    def mixed(value: i64, part_value: i64) -> i64:
        modulus: i64 = 2147483647
        # Reduce full-width readings before adding them. Most dense codes
        # and the first few parts of a key need no reduction at all.
        combined: i64 =
            code = part_value if part_value >= -1 and part_value < modulus else part_value % modulus
            value * 31 + code
        combined if combined >= 0 and combined < modulus else (combined + modulus) % modulus

    def home(settings: Settings&, classes: Classes&, key: Key&) -> usize can[Abort.Panic]:
        (mixed(value, part(key, place)) for place in 0..<(2 + settings.largest) with value: i64 = 17).usize() & (slots(settings, classes) - 1)

    # The slot holding `key`, or the empty slot it would take.
    def place_of(settings: Settings&, classes: Classes&, key: Key&) -> usize can[Abort.Panic]:
        while true |slot: mutable usize = home(settings, classes, key)| -> slot:
            break if classes.keys[slot * (2 + settings.largest)] < 0 or all place in 0..<(2 + settings.largest) where classes.keys[slot * (2 + settings.largest) + place] == part(key, place)
            slot <- (slot + 1) & (slots(settings, classes) - 1)

    # The empty slot of `fresh` that slot `slot` of `old` moves to.
    def slot_home(settings: Settings&, fresh: Classes&, old: Classes&, slot: usize) -> usize can[Abort.Panic]:
        width: usize = 2 + settings.largest
        while true |target: mutable usize = (mixed(value, old.keys[slot * width + place]) for place in 0..<width with value: i64 = 17).usize() & (slots(settings, fresh) - 1)| -> target:
            break if fresh.keys[target * width] < 0
            target <- (target + 1) & (slots(settings, fresh) - 1)

    def moved(settings: Settings&, fresh: Classes&, target: usize, old: Classes&, slot: usize) -> void can[Abort.Panic]:
        for place in 0..<(2 + settings.largest):
            fresh.keys[target * (2 + settings.largest) + place] <- old.keys[slot * (2 + settings.largest) + place]
        fresh.counts[2 * target] <- old.counts[2 * slot]
        fresh.counts[2 * target + 1] <- old.counts[2 * slot + 1]

    # Counts a judgement of the class `key` against the record at `place`, filling its slot if new.
    def judged_class(settings: Settings&, records: Records&, classes: Classes&, key: Key, place: usize, good: bool) -> void can[Abort.Panic]:
        slot: usize = filled(settings, classes, place_of(settings, classes, key), key)
        counted(settings, records, place, classes.counts[2 * slot], classes.counts[2 * slot + 1], good)
        classes.counts[2 * slot + (0 if good else 1)] <- classes.counts[2 * slot + (0 if good else 1)] + 1

    # The slot, with `key` written into it when it was empty.
    def filled(settings: Settings&, classes: Classes&, slot: usize, key: Key&) -> usize can[Abort.Panic]:
        return slot if classes.keys[slot * (2 + settings.largest)] >= 0
        for place in 0..<(2 + settings.largest):
            classes.keys[slot * (2 + settings.largest) + place] <- part(key, place)
        classes.used[0] <- classes.used[0] + 1
        slot

    # Updates the record at `place` for a judgement of a class with `held` good and `against`
    # bad judgements before it.
    def counted(settings: Settings&, records: Records&, place: usize, held: i64, against: i64, good: bool) -> void can[Abort.Panic]:
        return if held == against
        records.predicted[place] <- 1
        records.contradicted[place] <- records.contradicted[place] + (1 if (held > against) != good else 0)
        records.right[place] <- records.right[place] + (0 if (held > against) != good else 1)
        records.weight[place] <- log((records.right[place] + 1).f64() / (records.contradicted[place] + 1).f64()) if settings.odds else pow(settings.keep, records.contradicted[place].f64())

    # Drops the negligible contradicted sets of one action; sets voting by their odds stay.
    def dropped(settings: Settings&, records: Records&, first: usize, sets: usize) -> void can[Abort.Panic]:
        return if settings.odds
        # With zero retention any contradiction suffices, independent of the other sets.
        least: i64 =
            if settings.keep == 0.0:
                0
            else:
                fewest: i64 = (records.contradicted[place] if records.alive[place] == 1 and records.predicted[place] == 1 and records.contradicted[place] < low else low for place in first..<first + sets with low: i64 = 9223372036854775807)
                0 if fewest == 9223372036854775807 else fewest
        for place in first..<first + sets:
            records.alive[place] <- 0 if negligible(settings, records.contradicted[place], least)

    def negligible(settings: Settings&, misses: i64, least: i64) -> bool:
        misses > 0 and (settings.keep == 0.0 or pow(settings.keep, (misses - least).f64()) < settings.negligible)

    def voted(settings: Settings&, records: Records&, classes: Classes&, members: view[i64], ends: view[i64], sets: usize, query: view[i64], action: i64) -> (good: f64, bad: f64) can[Memory.Allocate, Abort.Panic]:
        return (0.0, 0.0) if action < 0 or not recorded(records, action, sets)
        for set in 0..<sets |first: usize = context_of(records, action) * sets, good: f64 = 0.0, bad: f64 = 0.0| -> (good, bad):
            continue if records.alive[first + set] == 0
            share: (good: f64, bad: f64) =
                slot: usize =
                    query_key: Key = Key{members: members[ends[set].usize()..<ends[set + 1].usize()], row: query, set: set.i64(), action: action}
                    place_of(settings, classes, query_key)
                vote(records.weight[first + set], classes.counts[2 * slot], classes.counts[2 * slot + 1])
            good <- good + share.good
            bad <- bad + share.bad

    # A set's vote on a class with `held` good and `against` bad judgements: none if even.
    def vote(weight: f64, held: i64, against: i64) -> (good: f64, bad: f64):
        size: f64 = weight if weight >= 0.0 else -weight
        return (0.0, 0.0) if held == against
        (size, 0.0) if (held > against) == (weight > 0.0) else (0.0, size)
