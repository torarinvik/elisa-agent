# The SHA-512 digest (FIPS 180-4).
module Sha512:
    private:
        # Fractional parts of the square roots of the first 8 primes.
        const Start: u64[8] = [
            0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
            0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179
        ]

        # Fractional parts of the cube roots of the first 80 primes.
        const Rounds: u64[80] = [
            0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
            0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
            0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
            0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
            0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
            0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
            0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
            0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
            0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
            0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
            0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
            0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
            0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
            0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
            0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
            0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
            0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
            0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
            0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
            0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
        ]

        @inline(always)
        def turned(word: u64, places: u64) -> u64:
            (word >> places) | (word << (64 - places))

        def word_at(bytes: view[u8], first: usize) -> u64 can[Abort.Panic]:
            ((word << 8) | byte.u64() for byte in bytes[first:first + 8] with word: u64 = 0)

        # The 16 words of a block, drawn out to one for each round.
        def schedule(block: view[u8]) -> u64[80] can[Abort.Panic]:
            for index in 0..<80 |words: mutable u64[80] = []| -> words:
                words[index] <-
                    if index < 16:
                        word_at(block, 8 * index.usize())
                    else:
                        near = words[index - 2]
                        far = words[index - 15]
                        words[index - 16] + (turned(far, 1) ^ turned(far, 8) ^ (far >> 7)) + words[index - 7] + (turned(near, 19) ^ turned(near, 61) ^ (near >> 6))

        def absorbed(state: u64[8], block: view[u8]) -> u64[8] can[Abort.Panic]:
            mixed: u64[8] =
                words = schedule(block)
                for index in 0..<80 |now: mutable u64[8] = state| -> now:
                    first =
                        chosen = (now[4] & now[5]) ^ ((~now[4]) & now[6])
                        now[7] + (turned(now[4], 14) ^ turned(now[4], 18) ^ turned(now[4], 41)) + chosen + Rounds[index] + words[index]
                    second =
                        majority = (now[0] & now[1]) ^ (now[0] & now[2]) ^ (now[1] & now[2])
                        (turned(now[0], 28) ^ turned(now[0], 34) ^ turned(now[0], 39)) + majority
                    now <- [first + second, now[0], now[1], now[2], now[3] + first, now[4], now[5], now[6]]
            [state[index] + mixed[index] for index in 0..<8]

        # What follows the message: a one bit, zeros, and the message's length in bits, up to a whole block.
        def ending(length: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            zeros = (239 - length % 128) % 128
            [128.u8() if index == 0 else (((length.u64() * 8) >> (8 * (zeros + 16 - index).u64())) & 255).u8() if index > zeros + 8 else 0.u8() for index in 0..<zeros + 17]

        # The state after every whole block of BYTES.
        def through(state: u64[8], bytes: view[u8]) -> u64[8] can[Abort.Panic]:
            for block in 0..<bytes.len / 128 |reached: mutable u64[8] = state| -> reached:
                reached <- absorbed(reached, bytes[128 * block:128 * block + 128])

        # The bytes after the last whole block, and what follows the message.
        def remainder(message: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            for byte in ending(message.len) |last: mutable darray[u8] = darray[u8](message[message.len - message.len % 128:])| -> last:
                last.push(byte)

    public:
        def digest(message: view[u8]) -> u8[64] can[Abort.Panic, Memory.Allocate]:
            done: u64[8] =
                last: darray[u8] = remainder(message)
                through(through(Start, message), last[:])
            [((done[index / 8] >> (56 - 8 * (index % 8).u64())) & 255).u8() for index in 0..<64]
