"""
What learners saved as bytes have in common: numbers of eight bytes, little-endian, tables as their length and
their values, and last the SHA-256 digest of all that precedes it.
"""
include "std:sha256.elisa"

@intrinsic("elisa.f64_to_bits")
extern learner_number_bits(value: f64) -> u64
@intrinsic("elisa.f64_from_bits")
extern learner_number(bits: u64) -> f64

error SavedLearnerError:
    # These are not the bytes of a learner, or not all of them, or some have changed.
    Damaged

module LearnerBytes:
    private:
        const DigestBytes: usize = 32

        # How many values of `width` bytes a table holds, its length read at `place`.
        def length_at(image: view[u8], place: mutable usize&, width: usize) -> usize error[SavedLearnerError] can[Abort.Panic]:
            count = try number_at(image, place)
            raise SavedLearnerError.Damaged if count < 0 or count.usize() > (image.len - place) / width
            count.usize()

    public:
        def with_number(output: mutable darray[u8], value: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for place in 0.u64()..<8 |output| -> output:
                output.push((value.u64() >> (8 * place)).u8())

        def with_numbers(output: mutable darray[u8], values: view[i64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for value in values |written: darray[u8] = with_number(output, values.len.i64())| -> written:
                written <- with_number(written, value)

        def with_flags(output: mutable darray[u8], values: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written: mutable darray[u8] = with_number(output, values.len.i64())
            written.extend(values)
            written

        def flag(held: bool) -> i64:
            1 if held else 0

        def sealed(body: mutable darray[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            _ = |body|
                digest: u8[32] = Sha256::digest(body[:])
                body.extend(digest[:])
            body

        def undamaged(image: view[u8]) -> bool can[Abort.Panic]:
            return false if image.len < DigestBytes
            digest: u8[32] = Sha256::digest(image[0:image.len - DigestBytes])
            all index in 0..<DigestBytes where digest[index] == image[image.len - DigestBytes + index]

        # What an undamaged image holds before its digest.
        def body[@bytes](image: view[u8] @bytes) -> view[u8] @bytes can[Abort.Panic]:
            requires image.len >= DigestBytes
            image[0:image.len - DigestBytes]

        # The value at `place`, which moves past it.
        def number_at(image: view[u8], place: mutable usize&) -> i64 error[SavedLearnerError] can[Abort.Panic]:
            raise SavedLearnerError.Damaged if image.len < 8 or place > image.len - 8
            value = (word << 8 | image[place + 7 - index].u64() for index in 0.usize()..<8 with word: u64 = 0)
            place <- place + 8
            value.i64()

        def numbers_at(image: view[u8], place: mutable usize&) -> darray[i64] error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<try length_at(image, place, 8) |place, values: darray[i64] = []| -> values:
                values.push(try number_at(image, place))

        def flags_at(image: view[u8], place: mutable usize&) -> darray[u8] error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            count = try length_at(image, place, 1)
            place <- place + count
            image[place - count:place].clone()

# Numbers with a fraction, saved as the bits of whole ones.
module KeptNumbers:
    public:
        def written(output: mutable darray[u8], values: view[f64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            bits: darray[i64] = [learner_number_bits(value).i64() for value in values]
            LearnerBytes::with_numbers(output, bits[:])

        def at(image: view[u8], place: mutable usize&) -> darray[f64] error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            bits: darray[i64] = try LearnerBytes::numbers_at(image, place)
            [learner_number(number.u64()) for number in bits]
