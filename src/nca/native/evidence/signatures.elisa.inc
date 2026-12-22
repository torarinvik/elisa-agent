"""
Ed25519 signatures (RFC 8032), checked but not made. Every number here is
public, so nothing depends on the time a check takes.

A field element is a number modulo 2^255 - 19 in 16 limbs of 16 bits, lowest
first. Between operations a limb may stand a little above its 16 bits, which
`product` and `difference` allow for. A signature holds if the point its first
half spells is exactly s·B - h·A, as OpenSSL checks it.
"""
include "std:elisacore_bigint.elisa"
include "./sha512.elisa.inc"

module Curve25519:
    private:
        # A point as X/Z, Y/Z with T = XY/Z.
        struct CurvePoint:
            x: u64[16]
            y: u64[16]
            z: u64[16]
            t: u64[16]

        const Curve: u64[16] = [0x78a3, 0x1359, 0x4dca, 0x75eb, 0xd8ab, 0x4141, 0xa4d, 0x70, 0xe898, 0x7779, 0x4079, 0x8cc7, 0xfe73, 0x2b6f, 0x6cee, 0x5203]
        const TwiceCurve: u64[16] = [0xf159, 0x26b2, 0x9b94, 0xebd6, 0xb156, 0x8283, 0x149a, 0xe0, 0xd130, 0xeef3, 0x80f2, 0x198e, 0xfce7, 0x56df, 0xd9dc, 0x2406]
        # A square root of -1.
        const Root: u64[16] = [0xa0b0, 0x4a0e, 0x1b27, 0xc4ee, 0xe478, 0xad2f, 0x1806, 0x2f43, 0xd7a7, 0x3dfb, 0x99, 0x2b4d, 0xdf0b, 0x4fc1, 0x2480, 0x2b83]
        const BaseX: u64[16] = [0xd51a, 0x8f25, 0x2d60, 0xc956, 0xa7b2, 0x9525, 0xc760, 0x692c, 0xdc5c, 0xfdd6, 0xe231, 0xc0a4, 0x53fe, 0xcd6e, 0x36d3, 0x2169]
        const BaseY: u64[16] = [0x6658, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666]
        const BaseT: u64[16] = [0xdda3, 0xa5b7, 0x8ab3, 0x6dde, 0x52f5, 0x7751, 0x9f80, 0x20f0, 0xe37d, 0x64ab, 0x4e8e, 0x66ea, 0x7665, 0xd78b, 0x5f0f, 0x6787]
        const Zero: u64[16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        const One: u64[16] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        # Four times the modulus, each limb above any that is taken from it.
        const Above: u64[16] = [0x3ffb4, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x3fffc, 0x1fffc]

        # Hand what stands above 16 bits to the next limb. 2^256 counts as 38.
        def carried(value: u64[16]) -> u64[16] can[Abort.Panic]:
            limbs, over =
                for index in 0..<16 |limbs: mutable u64[16] = value, over: mutable u64 = 0| -> (limbs, over):
                    sum = limbs[index] + over
                    limbs[index] <- sum & 0xffff
                    over <- sum >> 16
            [limbs[index] + (38 * over if index == 0 else 0) for index in 0..<16]

        def sum(left: u64[16], right: u64[16]) -> u64[16] can[Abort.Panic]:
            carried([left[index] + right[index] for index in 0..<16])

        def difference(left: u64[16], right: u64[16]) -> u64[16] can[Abort.Panic]:
            carried([left[index] + Above[index] - right[index] for index in 0..<16])

        def product(left: u64[16], right: u64[16]) -> u64[16] can[Abort.Panic]:
            wide: u64[32] =
                for row in 0..<16 |wide: mutable u64[32] = []| -> wide:
                    for column in 0..<16 |wide|:
                        wide[row + column] <- wide[row + column] + left[row] * right[column]
            carried(carried([wide[index] + 38 * wide[index + 16] for index in 0..<16]))

        def square(value: u64[16]) -> u64[16] can[Abort.Panic]:
            product(value, value)

        # value^e where e has the bits 0 to HIGHEST, all set but those in CLEAR.
        def power(value: u64[16], highest: u64, clear: u64) -> u64[16] can[Abort.Panic]:
            for step in 0..<highest |result: mutable u64[16] = value| -> result:
                place = highest - 1 - step
                squared = square(result)
                result <- squared if place < 64 and (clear >> place) & 1 == 1 else product(squared, value)

        def inverse(value: u64[16]) -> u64[16] can[Abort.Panic]:
            power(value, 254, 0x14)

        # The number below the modulus, in limbs of 16 bits.
        def settled(value: u64[16]) -> u64[16] can[Abort.Panic]:
            for _ in 0..<2 |low: mutable u64[16] = carried(carried(carried(value)))| -> low:
                less, borrowed =
                    for index in 0..<16 |less: mutable u64[16] = [], borrow: mutable u64 = 0| -> (less, borrow):
                        limb = low[index] + 0x10000 - borrow - (0xffed if index == 0 else 0x7fff if index == 15 else 0xffff)
                        less[index] <- limb & 0xffff
                        borrow <- 1 - (limb >> 16)
                low <- low if borrowed == 1 else less

        def spelled(value: u64[16]) -> u8[32] can[Abort.Panic]:
            limbs = settled(value)
            [((limbs[index / 2] >> (8 * (index % 2).u64())) & 255).u8() for index in 0..<32]

        def same(left: u64[16], right: u64[16]) -> bool can[Abort.Panic]:
            first = settled(left)
            second = settled(right)
            not (any index in 0..<16 where first[index] != second[index])

        def odd(value: u64[16]) -> bool can[Abort.Panic]:
            settled(value)[0] & 1 == 1

        # The point whose x is e/g and whose y is h/f.
        def joined(e: u64[16], f: u64[16], g: u64[16], h: u64[16]) -> CurvePoint can[Abort.Panic]:
            CurvePoint{x: product(e, f), y: product(g, h), z: product(f, g), t: product(e, h)}

        def added(left: CurvePoint, right: CurvePoint) -> CurvePoint can[Abort.Panic]:
            e, h =
                falling = product(difference(left.y, left.x), difference(right.y, right.x))
                rising = product(sum(left.y, left.x), sum(right.y, right.x))
                (difference(rising, falling), sum(rising, falling))
            f, g =
                bent = product(product(left.t, right.t), TwiceCurve)
                scaled = product(sum(left.z, left.z), right.z)
                (difference(scaled, bent), sum(scaled, bent))
            joined(e, f, g, h)

        def doubled(point: CurvePoint) -> CurvePoint can[Abort.Panic]:
            g, h =
                across = square(point.x)
                up = square(point.y)
                (difference(across, up), sum(across, up))
            joined(difference(h, square(sum(point.x, point.y))), sum(product(sum(point.z, point.z), point.z), g), g, h)

        # The point 32 bytes spell with its sign turned, or none if no point has that Y.
        def negated(bytes: view[u8]) -> CurvePoint? can[Abort.Panic]:
            y: u64[16] = [(bytes[2 * index.usize()].u64() | (bytes[2 * index.usize() + 1].u64() << 8)) & (0x7fff if index == 15 else 0xffff) for index in 0..<16]
            x: u64[16] =
                found: u64[16] = get abscissa(y) else return null
                difference(Zero, found) if odd(found) == (bytes[31] >= 128) else found
            CurvePoint{x: x, y: y, z: One, t: product(x, y)}

        # One of the two X that go with Y: a square root of (y² - 1) / (dy² + 1).
        def abscissa(y: u64[16]) -> u64[16]? can[Abort.Panic]:
            squared = square(y)
            root_of_ratio(difference(squared, One), sum(product(squared, Curve), One))

        # A square root of over/under, or none if that is not a square.
        def root_of_ratio(over: u64[16], under: u64[16]) -> u64[16]? can[Abort.Panic]:
            root: u64[16] =
                cubed = product(square(under), under)
                product(product(over, cubed), power(product(over, product(square(cubed), under)), 251, 0x2))
            found = product(square(root), under)
            return root if same(found, over)
            product(root, Root) if same(found, difference(Zero, over)) else null

        # The order of the base point.
        def order() -> BigInt can[Abort.Panic, Memory.Allocate]:
            limbs: u64[4] = [0x5812631a5cf5d3ed, 0x14def9dea2f79cd6, 0, 0x1000000000000000]
            for index in 0..<4 |value: mutable BigInt = bigint_zero()| -> value:
                value <- value * bigint_from_u64(1 << 32.u64()) * bigint_from_u64(1 << 32.u64()) + bigint_from_u64(limbs[3 - index])

        # Bytes read lowest first.
        def number(bytes: view[u8]) -> BigInt can[Abort.Panic, Memory.Allocate]:
            for index in 0..<bytes.len |value: mutable BigInt = bigint_zero()| -> value:
                value <- value * bigint_from_u64(256) + bigint_from_u64(bytes[bytes.len - 1 - index].u64())

        def bit(value: BigInt&, place: u64) -> bool can[Abort.Panic]:
            index = (place / 64).usize()
            index < value.limbs.count and (value.limbs[index] >> (place % 64)) & 1 == 1

        # first·B + second·POINT, doubling once for both.
        def combined(first: BigInt&, second: BigInt&, point: CurvePoint) -> CurvePoint can[Abort.Panic]:
            base = CurvePoint{x: BaseX, y: BaseY, z: One, t: BaseT}
            both = added(base, point)
            for step in 0..<253 |result: mutable CurvePoint = CurvePoint{x: Zero, y: One, z: One, t: Zero}| -> result:
                in_first, in_second =
                    place = (252 - step).u64()
                    (bit(first, place), bit(second, place))
                result <- doubled(result)
                result <- added(result, both if in_first and in_second else base if in_first else point) if in_first or in_second else result

        # The digest of what was signed, modulo the order.
        def challenge(spelling: view[u8], key: view[u8], message: view[u8]) -> BigInt can[Abort.Panic, Memory.Allocate]:
            whole: BigInt =
                digest =
                    signed: darray[u8] = [spelling[index] if index < 32 else key[index - 32] if index < 64 else message[index - 64] for index in 0..<64 + message.len]
                    Sha512::digest(signed[:])
                number(digest[:])
            whole - whole / order() * order()

        def spells(point: CurvePoint, bytes: view[u8]) -> bool can[Abort.Panic]:
            y, sign =
                reciprocal = inverse(point.z)
                (spelled(product(point.y, reciprocal)), 128.u8() if odd(product(point.x, reciprocal)) else 0.u8())
            not (any index in 0..<32 where bytes[index] != (y[index] | (sign if index == 31 else 0)))

    public:
        # Whether SIGNATURE is KEY's on MESSAGE.
        def verifies(key: view[u8], message: view[u8], signature: view[u8]) -> bool can[Abort.Panic, Memory.Allocate]:
            return false if key.len != 32 or signature.len != 64
            scale: BigInt = number(signature[32:])
            return false if not (scale < order())
            hashed: BigInt = challenge(signature[0:32], key, message)
            point: CurvePoint = get negated(key) else return false
            spells(combined(&scale, &hashed, point), signature[0:32])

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
            known and Curve25519::verifies(key, message, signature)
