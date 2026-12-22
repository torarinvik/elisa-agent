"""Whose signed claims a deployment believes."""
include "std:ed25519.elisa"

module Issuers:
    private:
        def same(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            requires left.len == right.len
            not (any index in 0..<left.len where left[index] != right[index])

    public:
        # Whether KEY is one of the TRUSTED keys, which follow one another, and signed MESSAGE.
        def accepts(trusted: view[u8], key: view[u8], message: view[u8], signature: view[u8]) -> bool can[Abort.Panic, Memory.Allocate]:
            return false if key.len != 32 or trusted.len % 32 != 0
            known = any place in 0..<trusted.len / 32 where same(trusted[32 * place:32 * place + 32], key)
            known and Ed25519::verified(key, message, signature)
