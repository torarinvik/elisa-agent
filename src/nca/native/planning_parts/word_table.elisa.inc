"""
A table of interned word sequences. Each distinct sequence gets the next number, in the
order first seen, so a sequence's number says when it was first met. The index is open
addressed: a power-of-two count of slots, each an entry number or -1, probed linearly from
the entry's hash, and doubled once more than half of it is in use.
"""

# Entry n spans `words[starts[n]:starts[n + 1]]` and hashes to `hashes[n]`.
struct WordTable:
    words: mutable darray[i64]
    starts: mutable darray[i64]
    hashes: mutable darray[u64]
    slots: mutable darray[i64]

module WordTables:
    public:
        const FnvOffset: u64 = 0xcbf29ce484222325
        const FnvPrime: u64 = 0x100000001b3
        const InitialSlots: usize = 16

        def empty() -> WordTable can[Memory.Allocate]:
            WordTable{words: [], starts: [0], hashes: [], slots: [-1 for _ in 0..<InitialSlots]}

        def count(table: WordTable&) -> i64:
            table.hashes.count.i64()

        def entry[@storage](table: WordTable& @storage, number: i64) -> view[i64] @storage can[Abort.Panic]:
            requires number >= 0 and number < count(table)
            table.words[table.starts[number]:table.starts[number + 1]]

        # The number of `words`, or -1 when the table lacks them.
        def find(table: WordTable&, words: view[i64]) -> i64 can[Abort.Panic]:
            key: u64 = hash(words)
            while table.slots[slot] >= 0 and not holds_at(table, table.slots[slot], key, words) |slot: mutable usize = first_slot(key, table.slots.count)| -> table.slots[slot]:
                slot <- (slot + 1) & (table.slots.count - 1)

        # The number of `words`, added to the table when it lacks them.
        def intern(table: mutable WordTable&, words: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            known: i64 = find(table, words)
            if known >= 0:
                known
            else:
                append(table, words)
                count(table) - 1

        # Adds `words` to the table as the new entry numbered `count(table)`; the table must
        # lack them.
        def append(table: mutable WordTable&, words: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            table.words.extend(words)
            table.starts.push(table.words.count.i64())
            table.hashes.push(hash(words))
            if 2 * table.hashes.count > table.slots.count:
                table.slots <- rehashed(table.hashes[0:table.hashes.count], 2 * table.slots.count)
            else:
                table.slots[free_slot(table.slots[0:table.slots.count], table.hashes[table.hashes.count - 1])] <- count(table) - 1

        def hash(words: view[i64]) -> u64:
            ((value ^ word.u64()) * FnvPrime for word in words with value: u64 = FnvOffset)

        def equal(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and (all index in 0..<left.len where left[index] == right[index])

    private:
        def first_slot(key: u64, slots: usize) -> usize:
            (key & (slots.u64() - 1)).usize()

        def holds_at[@storage](table: WordTable& @storage, number: i64, key: u64, words: view[i64]) -> bool can[Abort.Panic]:
            assert(number >= 0 and number < count(table))
            table.hashes[number] == key and equal(entry(table, number), words)

        # The slots with entry `number`, hashed to `key`, in the first free slot from its own.
        def place(slots: mutable darray[i64], key: u64, number: i64) -> darray[i64] can[Abort.Panic]:
            slots[free_slot(slots[0:slots.count], key)] <- number
            slots

        def free_slot(slots: view[i64], key: u64) -> usize can[Abort.Panic]:
            while slots[slot] >= 0 |slot: mutable usize = first_slot(key, slots.len)| -> slot:
                slot <- (slot + 1) & (slots.len - 1)

        # `capacity` slots holding every entry of `hashes`.
        def rehashed(hashes: view[u64], capacity: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for number, key in hashes.enumerate() |slots: mutable darray[i64] = [-1 for _ in 0..<capacity]| -> slots:
                slots <- place(slots, key, number.i64())
