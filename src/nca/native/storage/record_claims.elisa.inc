include "./transactions.elisa.inc"
include "./records.elisa.inc"

extend IndexedPages:
    public:
        # Makes a channel take records from now on, if it does not yet. Another writer may change the file in between: look at
        # it again then. A channel that holds steps is refused.
        def claim_records(path: cstr, name: view[u8], budget: usize, payload_bytes: usize) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            for _ in 0..<64:
                return if try claimed(path, name, budget, payload_bytes)
            raise RootError.Conflict

    private:
        def claimed(path: cstr, name: view[u8], budget: usize, payload_bytes: usize) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            receipt: PageReceipt = try inspect(path, budget)
            transaction: u64 = try Transactions::drawn(receipt.transaction)
            catch change_record(path, receipt, transaction, RecordChange{name: name, reference: name[0:0], encoded: name[0:0], remove: 0}, budget, payload_bytes):
                _: true
                error reason:
                    raise reason if reason != RootError.Conflict
                    raise RootError.Refused if same_state(try inspect(path, budget), receipt)
                    false

        def same_state(left: PageReceipt, right: PageReceipt) -> bool:
            left.store == right.store and left.generation == right.generation
