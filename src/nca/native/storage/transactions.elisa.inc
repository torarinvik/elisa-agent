include "./roots.elisa.inc"
include "std:cryptography/system_random.elisa"

module Transactions:
    public:
        # A new transaction's number: not nought, and not the last one's.
        def drawn(last: u64) -> u64 error[RootError] can[Blocking.IO, Abort.Panic]:
            for _ in 0..<16:
                number: u64 =
                    bytes: u8[8] = get SystemRandom::array[8]() can Randomness.Draw else raise RootError.Storage
                    (number << 8 | byte.u64() for byte in bytes[:] with number: u64 = 0)
                return number if number != 0 and number != last
            raise RootError.Storage
