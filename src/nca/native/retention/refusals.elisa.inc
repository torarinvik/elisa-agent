"""
Which contracts a screen refused, by their keys, with the record that says so (THEORY §43.8). At most a stated number are
known, the one used longest ago going first: a refusal that is forgotten costs another screen and no more.
"""
include "../memory/keys.elisa.inc"
include "../memory/entries.elisa.inc"

struct RefusalIndex:
    most: i64
    keys: mutable KeyTable
    # The reference of each key's record, under the key's number.
    references: mutable EntryTable
    used: mutable PageLedger

module RefusalIndexes:
    public:
        def empty(most: i64) -> RefusalIndex can[Memory.Allocate]:
            requires most > 0
            RefusalIndex{most: most, keys: KeyTables::empty(), references: Entries::empty(), used: PageLedgers::empty()}

        # Know a refusal, or a newer record of one, as the one used last.
        def noted(index: mutable RefusalIndex&, key: view[u8], reference: view[u8]) -> void can[Abort.Panic, Memory.Allocate]:
            _ = |index|
                number: i64 = |index|
                    known: i64 = KeyTables::number(&index.keys, 0, key)
                    known if known >= 0 else entered(index, key)
                unreferred(index, number)
                _ = Entries::written(&index.references, number, 0, reference, false, reference[0:0])
                PageLedgers::read(&index.used, PageLedgers::held_row(&index.used, 0, number), 0)
            if PageLedgers::exceeds(&index.used, -1, index.most):
                left(index, index.used.rows[index.used.held.first].address)

        def knows(index: RefusalIndex&, key: view[u8]) -> bool can[Abort.Panic]:
            KeyTables::number(&index.keys, 0, key) >= 0

        # The reference of a known refusal, or nothing.
        def reference(index: RefusalIndex&, key: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            number: i64 = KeyTables::number(&index.keys, 0, key)
            return [] if number < 0
            Entries::item(&index.references, Entries::number(&index.references, number, 0)).clone()

        # Count a refusal as used last. False where it is not known.
        def used(index: mutable RefusalIndex&, key: view[u8]) -> bool can[Abort.Panic]:
            number: i64 = KeyTables::number(&index.keys, 0, key)
            if number >= 0:
                PageLedgers::read(&index.used, PageLedgers::held_row(&index.used, 0, number), 0)
            number >= 0

        # Forget a refusal, whose record was removed.
        def dropped(index: mutable RefusalIndex&, key: view[u8]) -> bool can[Abort.Panic, Memory.Allocate]:
            number: i64 = KeyTables::number(&index.keys, 0, key)
            if number >= 0:
                left(index, number)
            number >= 0

        # The keys, the one used longest ago first.
        def in_order(index: RefusalIndex&) -> darray[darray[u8]] can[Abort.Panic, Memory.Allocate]:
            [darray[u8](KeyTables::key(&index.keys, index.used.rows[row].address)) for row in PageLedgers::in_order(&index.used)]

    private:
        def entered(index: mutable RefusalIndex&, key: view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
            number: i64 = KeyTables::added(&index.keys, 0, key)
            _ = PageLedgers::hold(&index.used, 0, number, 0)
            number

        def left(index: mutable RefusalIndex&, number: i64) -> void can[Abort.Panic, Memory.Allocate]:
            PageLedgers::leave(&index.used, PageLedgers::held_row(&index.used, 0, number), 0)
            unreferred(index, number)
            KeyTables::removed(&index.keys, number)

        def unreferred(index: mutable RefusalIndex&, number: i64) -> void can[Abort.Panic, Memory.Allocate]:
            row: i64 = Entries::number(&index.references, number, 0)
            if row >= 0:
                _ = Entries::expired(&index.references, row)
