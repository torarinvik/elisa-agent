"""
The containers the planner builds its tables from: rows of numbers laid end to end, a map from
numbers to numbers, and chains, which list the numbers added under each key in the order they came.
The map is open addressed like `WordTables`: a power-of-two count of slots, each a key or -1,
probed linearly and doubled once more than half of it is in use.
"""

# Row r is `values[ends[r - 1]:ends[r]]`, the first from 0.
struct NumberRows:
    values: mutable darray[i64]
    ends: mutable darray[i64]

# Keys are never negative.
struct NumberMap:
    keys: mutable darray[i64]
    values: mutable darray[i64]
    used: mutable usize

# Cell c holds `items[c]`, and `next[c]` is the next cell under the same key or -1.
struct ChainTable:
    first: mutable NumberMap
    last: mutable NumberMap
    items: mutable darray[i64]
    next: mutable darray[i64]

module Rows:
    public:
        def empty() -> NumberRows can[Memory.Allocate]:
            NumberRows{values: [], ends: []}

        def start(rows: NumberRows&, row: i64) -> i64 can[Abort.Panic]:
            requires row >= 0
            rows.ends[row - 1] if row > 0 else 0

        def size(rows: NumberRows&, row: i64) -> i64 can[Abort.Panic]:
            requires row >= 0
            rows.ends[row] - start(rows, row)

        def at(rows: NumberRows&, row: i64, place: i64) -> i64 can[Abort.Panic]:
            requires row >= 0 and place >= 0
            rows.values[start(rows, row) + place]

        def row[@storage](rows: NumberRows& @storage, number: i64) -> view[i64] @storage can[Abort.Panic]:
            requires number >= 0
            rows.values[start(rows, number):rows.ends[number]]

        def add(rows: mutable NumberRows&, values: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            rows.values.extend(values)
            rows.ends.push(rows.values.count.i64())

        # Takes every row away, and keeps the room.
        def clear(rows: mutable NumberRows&) -> void can[Memory.Allocate, Abort.Panic]:
            rows.values.resize(0)
            rows.ends.resize(0)

        # Takes every row but the first `kept` away.
        def cut(rows: mutable NumberRows&, kept: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires kept >= 0 and kept <= rows.ends.count.i64()
            rows.values.resize(start(rows, kept).usize())
            rows.ends.resize(kept.usize())

        # Makes room for the rows from `first` on, the last there are, of which `ends` holds the lengths until now. `put`
        # then fills each in turn.
        def open(rows: mutable NumberRows&, first: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires first >= 0
            every: i64 =
                for row in first..<rows.ends.count.i64() |rows, every: i64 = rows.values.count.i64()| -> every:
                    length: i64 = rows.ends[row]
                    rows.ends[row] <- every
                    every <- every + length
            while rows.values.count.i64() < every |rows|:
                rows.values.push(0)

        # Puts a number into the next free place of a row that was opened.
        def put(rows: mutable NumberRows&, row: i64, value: i64) -> void can[Abort.Panic]:
            requires row >= 0
            rows.values[rows.ends[row]] <- value
            rows.ends[row] <- rows.ends[row] + 1

module NumberMaps:
    private:
        const InitialSlots: usize = 16
        const Mixer: u64 = 0x9e3779b97f4a7c15

        def slot_of(keys: view[i64], key: i64) -> usize can[Abort.Panic]:
            requires keys.len > 0
            mask: usize = keys.len - 1
            while keys[slot] >= 0 and keys[slot] != key |slot: usize = ((key.u64() * Mixer) >> 32).usize() & mask| -> slot:
                slot <- (slot + 1) & mask

        def widened(map: mutable NumberMap&) -> void can[Memory.Allocate, Abort.Panic]:
            keys: darray[i64] = map.keys[:].clone()
            values: darray[i64] = map.values[:].clone()
            map.keys.resize(2 * keys.count)
            map.values.resize(2 * keys.count)
            for place in 0..<map.keys.count |map|:
                map.keys[place] <- -1
            for place, key in keys.enumerate() |map|:
                continue if key < 0
                slot: usize = slot_of(map.keys[:], key)
                map.keys[slot] <- key
                map.values[slot] <- values[place]

    public:
        def empty() -> NumberMap can[Memory.Allocate]:
            NumberMap{keys: [-1 for _ in 0..<InitialSlots], values: [0 for _ in 0..<InitialSlots], used: 0}

        def found(map: NumberMap&, key: i64, otherwise: i64) -> i64 can[Abort.Panic]:
            requires key >= 0
            slot: usize = slot_of(map.keys[:], key)
            map.values[slot] if map.keys[slot] == key else otherwise

        def holds(map: NumberMap&, key: i64) -> bool can[Abort.Panic]:
            requires key >= 0
            map.keys[slot_of(map.keys[:], key)] == key

        # Forgets every key, and keeps the room.
        def clear(map: mutable NumberMap&) -> void can[Abort.Panic]:
            for place in 0..<map.keys.count |map|:
                map.keys[place] <- -1
            map.used <- 0

        def put(map: mutable NumberMap&, key: i64, value: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires key >= 0
            widened(map) if 2 * (map.used + 1) > map.keys.count
            slot: usize = slot_of(map.keys[:], key)
            map.used <- map.used + 1 if map.keys[slot] != key else map.used
            map.keys[slot] <- key
            map.values[slot] <- value

module Chains:
    public:
        def empty() -> ChainTable can[Memory.Allocate]:
            ChainTable{first: NumberMaps::empty(), last: NumberMaps::empty(), items: [], next: []}

        def add(chains: mutable ChainTable&, key: i64, item: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires key >= 0
            _ = |chains|
                last: i64 = NumberMaps::found(&chains.last, key, -1)
                if last >= 0:
                    chains.next[last] <- chains.items.count.i64()
                else:
                    NumberMaps::put(&chains.first, key, chains.items.count.i64())
            NumberMaps::put(&chains.last, key, chains.items.count.i64())
            chains.items.push(item)
            chains.next.push(-1)

        # The first cell under `key`, or -1 where nothing was added.
        def start(chains: ChainTable&, key: i64) -> i64 can[Abort.Panic]:
            requires key >= 0
            NumberMaps::found(&chains.first, key, -1)
