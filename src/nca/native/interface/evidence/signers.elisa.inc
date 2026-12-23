"""
The C interface of signing. A signer is an Ed25519 key that signs for its holder (RFC 8032).

`signer_open` makes one from 32 secret SEED bytes, which it copies: clear your own. `signer_draw` makes a new one from
the system's random bytes, or answers 340 where there are none. `signer_key` writes the 32 bytes others check with,
the KEY of `trust_accepts`, and `signer_sign` the 64 bytes that sign MESSAGE, the same ones each time.
`signer_seed` writes the 32 bytes that open the same signer again: whoever reads them can sign. `signer_close` wipes
the key. A signer may sign on several threads at once, but none may use it while or after it closes.
"""
include "../../evidence/signing.elisa.inc"

module SignerInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Randomless: i32 = 340

    public:
        def open(seed: view[u8], handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if seed.len != 32 or handle.len != 1
            handle[0] <- KeptSigners::from_seed(seed)
            Success

        def draw(handle: mutable view[uintptr]) -> i32 can[Randomness.Draw, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            handle[0] <- get KeptSigners::fresh() else return Randomless
            Success

        def key(handle: uintptr, output: mutable view[u8]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or output.len != 32
            KeptSigners::write_key(handle, output)
            Success

        def sign(handle: uintptr, message: view[u8], signature: mutable view[u8]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or signature.len != 64
            KeptSigners::write_signature(handle, message, signature)
            Success

        def seed(handle: uintptr, output: mutable view[u8]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or output.len != 32
            KeptSigners::write_seed(handle, output)
            Success

export fn elisa_agent_signer_open(seed: view[u8], signer: mutable view[uintptr]) -> i32 = SignerInterface::open
export fn elisa_agent_signer_draw(signer: mutable view[uintptr]) -> i32 = SignerInterface::draw
export fn elisa_agent_signer_key(signer: uintptr, key: mutable view[u8]) -> i32 = SignerInterface::key
export fn elisa_agent_signer_sign(signer: uintptr, message: view[u8], signature: mutable view[u8]) -> i32 = SignerInterface::sign
export fn elisa_agent_signer_seed(signer: uintptr, seed: mutable view[u8]) -> i32 = SignerInterface::seed
export fn elisa_agent_signer_close(signer: uintptr) -> void = KeptSigners::closed
