include "./roots.elisa.inc"

# Random bytes from the system, at most 256 of them. Answers nought unless it fails.
extern getentropy(buffer: mutable void&, length: usize) -> i32

module Transactions:
    public:
        # A new transaction's number: not nought, and not the last one's.
        def drawn(last: u64) -> u64 error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for _ in 0..<16:
                word: mutable u64[1] = []
                raise RootError.Storage if getentropy((&word[0]).cast[mutable void&], 8) != 0
                return word[0] if word[0] != 0 and word[0] != last
            raise RootError.Storage
