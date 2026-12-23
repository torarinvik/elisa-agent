"""
Signing keys that are kept for a host. It knows each by a number, its handle, and never holds the secret one itself.
Closing a handle wipes its key. A handle that was closed stands for nothing: the host must not give it again.
"""
include "std:cryptography/ed25519.elisa"

extern calloc(count: usize, size: usize) -> uintptr
extern free(pointer: heap void&) -> void

module KeptSigners:
    private:
        def at(handle: uintptr) -> mutable Ed25519::SigningKey& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable Ed25519::SigningKey&] can Unsafe.PointerCast

        def kept(key: Ed25519::SigningKey) -> uintptr can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            address: uintptr = calloc(1, size_of(Ed25519::SigningKey))
            assert address != 0
            _ =
                place: mutable Ed25519::SigningKey& = at(address)
                place[0] <- move key
            address

    public:
        # The handle of the key that 32 secret bytes stand for, which remain the caller's to clear.
        def from_seed(seed: view[u8]) -> uintptr can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires seed.len == Ed25519::SEED_BYTES
            kept(Ed25519::key_from_seed(seed))

        # The handle of a new key.
        def fresh() -> uintptr error[RandomnessError] can[Randomness.Draw, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            kept(try Ed25519::fresh_key())

        # Writes the 32 bytes that others check signatures with.
        def write_key(handle: uintptr, key: mutable view[u8]) -> void can[Abort.Panic, Unsafe.PointerCast]:
            requires handle != 0 and key.len == 32
            for index, byte in Ed25519::public_key(at(handle))[:].enumerate():
                key[index] <- byte

        def write_signature(handle: uintptr, message: view[u8], signature: mutable view[u8]) -> void can[Abort.Panic, Unsafe.PointerCast]:
            requires handle != 0 and signature.len == 64
            for index, byte in Ed25519::signed(at(handle), message)[:].enumerate():
                signature[index] <- byte

        # Writes the 32 bytes the key stands for, with which anyone can sign.
        def write_seed(handle: uintptr, seed: mutable view[u8]) -> void can[Abort.Panic, Unsafe.PointerCast]:
            requires handle != 0 and seed.len == Ed25519::SEED_BYTES
            for index, byte in Ed25519::exposed_seed(at(handle)).enumerate():
                seed[index] <- byte

        # Wipes the key and lets the handle go. Nought is no handle and is let be.
        def closed(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable Ed25519::SigningKey& = at(handle)
                Ed25519::wipe(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)
