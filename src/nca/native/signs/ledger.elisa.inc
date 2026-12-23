"""
What a learner of signs counts of its cases before any credit: how many show each sign, which parts were right in each
slot, and in how many cases showing a sign each part was proposed and gave the answer.
"""
include "./cases.elisa.inc"

# The parts that were right in some case, in the order in which they first were.
struct SignKinds:
    # The place of each part among those of its slot, or -1, and the parts of each slot in order.
    places: mutable darray[i64]
    order: mutable darray[i64]
    counts: mutable darray[i64]
    rows: mutable NumberRows

# A part with a sign: in how many cases showing the sign the part was proposed and in how many it was right.
struct SignPairs:
    numbers: mutable NumberMap
    parts: mutable darray[i64]
    keys: mutable darray[i64]
    offered: mutable darray[i64]
    gave: mutable darray[i64]
    # The last pair of each part, and for each pair the one before it of the same part, or -1.
    first: mutable darray[i64]
    next: mutable darray[i64]

# A slot with a sign, and its pairs in the order of the slot's parts.
struct SignKeys:
    numbers: mutable NumberMap
    slots: mutable darray[i64]
    signs: mutable darray[i64]
    rows: mutable NumberRows

struct SignLedger:
    # The numbers of the cases counted, and whether parts under a context are counted there.
    cases: mutable darray[i64]
    contexts: bool
    signs: mutable darray[i64]
    kinds: mutable SignKinds
    pairs: mutable SignPairs
    keys: mutable SignKeys

module Ledgers:
    private:
        # The most parts or signs.
        const Most: i64 = 2147483648

        def key_of(ledger: mutable SignLedger&, slot: i64, sign: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = |ledger|
                known: i64 = NumberMaps::found(&ledger.keys.numbers, slot * Most + sign, -1)
                return known if known >= 0
            NumberMaps::put(&ledger.keys.numbers, slot * Most + sign, ledger.keys.slots.count.i64())
            ledger.keys.slots.push(slot)
            ledger.keys.signs.push(sign)
            ledger.keys.slots.count.i64() - 1

        def pair_of(ledger: mutable SignLedger&, names: SignNames&, part: i64, sign: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = |ledger|
                known: i64 = NumberMaps::found(&ledger.pairs.numbers, part * Most + sign, -1)
                return known if known >= 0
            ledger.pairs.keys.push(key_of(ledger, names.slots[part], sign))
            NumberMaps::put(&ledger.pairs.numbers, part * Most + sign, ledger.pairs.parts.count.i64())
            ledger.pairs.parts.push(part)
            ledger.pairs.offered.push(0)
            ledger.pairs.gave.push(0)
            ledger.pairs.next.push(ledger.pairs.first[part])
            ledger.pairs.first[part] <- ledger.pairs.next.count.i64() - 1
            ledger.pairs.parts.count.i64() - 1

        def add_kind(ledger: mutable SignLedger&, names: SignNames&, part: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if ledger.kinds.places[part] >= 0
            ledger.kinds.places[part] <- ledger.kinds.counts[names.slots[part]]
            ledger.kinds.counts[names.slots[part]] <- ledger.kinds.counts[names.slots[part]] + 1
            ledger.kinds.order.push(part)

        def grow(values: mutable darray[i64]&, count: i64, value: i64) -> void can[Memory.Allocate]:
            while values.count.i64() < count |values|:
                values.push(value)

        # Counts the parts of a case, each once: those of its right ways, or all proposed.
        def count_parts(ledger: mutable SignLedger&, names: SignNames&, cases: SignCases&, case: i64, right: bool) -> void can[Memory.Allocate, Abort.Panic]:
            region part_scope:
                met: mutable NumberMap = NumberMaps::empty()
                for way in SignCase::start(cases, case)..<cases.ends[case] |ledger, met|:
                    continue if right and not cases.right[way]
                    for part in Rows::row(&cases.ways, way) |ledger, met|:
                        continue if NumberMaps::holds(&met, part)
                        NumberMaps::put(&met, part, 0)
                        count_part(ledger, names, cases, case, part, right)

        def count_part(ledger: mutable SignLedger&, names: SignNames&, cases: SignCases&, case: i64, part: i64, right: bool) -> void can[Memory.Allocate, Abort.Panic]:
            add_kind(ledger, names, part) if right
            counted: i64 = 0 if ledger.contexts and names.contexts[part] >= 0 else 1
            for sign in Rows::row(&cases.signs, case) |ledger|:
                continue if not right and counted == 0
                pair: i64 = pair_of(ledger, names, part, sign)
                if right:
                    ledger.pairs.gave[pair] <- ledger.pairs.gave[pair] + counted
                else:
                    ledger.pairs.offered[pair] <- ledger.pairs.offered[pair] + counted

    public:
        def empty(contexts: bool) -> SignLedger can[Memory.Allocate]:
            SignLedger{cases: [], contexts: contexts, signs: [], kinds: SignKinds{places: [], order: [], counts: [], rows: Rows::empty()}, pairs: SignPairs{numbers: NumberMaps::empty(), parts: [], keys: [], offered: [], gave: [], first: [], next: []}, keys: SignKeys{numbers: NumberMaps::empty(), slots: [], signs: [], rows: Rows::empty()}}

        # The number of a part with a sign, or of a slot with a sign, or -1 where no case has them.
        def pair(ledger: SignLedger&, part: i64, sign: i64) -> i64 can[Abort.Panic]:
            return -1 if sign < 0
            NumberMaps::found(&ledger.pairs.numbers, part * Most + sign, -1)

        def key(ledger: SignLedger&, slot: i64, sign: i64) -> i64 can[Abort.Panic]:
            return -1 if sign < 0
            NumberMaps::found(&ledger.keys.numbers, slot * Most + sign, -1)

        # In how many cases a sign was shown.
        def shown(ledger: SignLedger&, sign: i64) -> i64 can[Abort.Panic]:
            ledger.signs[sign] if sign >= 0 and sign < ledger.signs.count.i64() else 0

        def kinds(ledger: SignLedger&, slot: i64) -> i64 can[Abort.Panic]:
            ledger.kinds.counts[slot] if slot < ledger.kinds.counts.count.i64() else 0

        def add(ledger: mutable SignLedger&, names: SignNames&, cases: SignCases&, case: i64) -> void can[Memory.Allocate, Abort.Panic]:
            ledger.cases.push(case)
            grow(&ledger.kinds.places, names.slots.count.i64(), -1)
            grow(&ledger.pairs.first, names.slots.count.i64(), -1)
            grow(&ledger.kinds.counts, names.slot_count, 0)
            for sign in Rows::row(&cases.signs, case) |ledger|:
                grow(&ledger.signs, sign + 1, 0)
                ledger.signs[sign] <- ledger.signs[sign] + 1
            if SignCase::reached(cases, case):
                count_parts(ledger, names, cases, case, true)
                count_parts(ledger, names, cases, case, false)

        # Lists the parts of each slot, and the pairs of each slot with a sign, in the order of the slot's parts.
        def list(ledger: mutable SignLedger&, names: SignNames&) -> void can[Memory.Allocate, Abort.Panic]:
            Rows::clear(&ledger.kinds.rows)
            for count in ledger.kinds.counts |ledger|:
                ledger.kinds.rows.ends.push(count)
            Rows::open(&ledger.kinds.rows, 0)
            for part in ledger.kinds.order |ledger|:
                Rows::put(&ledger.kinds.rows, names.slots[part], part)
            Rows::clear(&ledger.keys.rows)
            for _ in ledger.keys.slots |ledger|:
                ledger.keys.rows.ends.push(0)
            for pair, key in ledger.pairs.keys.enumerate() |ledger|:
                ledger.keys.rows.ends[key] <- ledger.keys.rows.ends[key] + (1 if ledger.kinds.places[ledger.pairs.parts[pair]] >= 0 else 0)
            Rows::open(&ledger.keys.rows, 0)
            for part in ledger.kinds.order |ledger|:
                while pair >= 0 |ledger, pair: i64 = ledger.pairs.first[part]|:
                    Rows::put(&ledger.keys.rows, ledger.pairs.keys[pair], pair)
                    pair <- ledger.pairs.next[pair]
