"""
The records the runner keeps in its store, packed as a manifest is (THEORY §93.2): numbers
little-endian, a record starting with four bytes of magic and four of format version, a count
in four bytes before the bytes of a text or the items of a list, an integer in eight bytes and
a real number in the eight bytes of its double.
"""

@intrinsic("elisa.f64_to_bits")
extern packed_number_bits(value: f64) -> u64

@intrinsic("elisa.f64_from_bits")
extern packed_number_from_bits(bits: u64) -> f64

# Why a run stopped; the runner exits with the variant's place, counted from one.
error RunnerError:
    # The command line is not a store path, optionally followed by how many batches to run.
    Usage
    # The store cannot be read or written.
    Store
    # A record is cut short, of another kind or format version, or followed by other bytes.
    Malformed
    # The configuration asks for something no chooser can be: a width of nought, a group below
    # nought, a key of the wrong width.
    Configuration
    # The folder of expert libraries cannot be read.
    Folder
    # A configured expert is not among the libraries accepted from the folder, or its manifest
    # does not describe an expert that routing can ask.
    UnknownExpert
    # The state in the store was not saved with these experts and explorings.
    State
    # A batch failed: an expert was unavailable or answered out of its contract.
    Batch
    # Reopen and reconcile the clock before attempting another update.
    Uncertain
    # Another writer changed the store after the snapshot was opened.
    Conflict

module Unpacking:
    public:
        # A value read and where the next field starts.
        struct Read[T]:
            value: T
            next: usize

        # Where the fields of a record start, after its magic and expected format version.
        def header_from(bytes: view[u8], magic: u32, version: u32 = 1) -> usize error[RunnerError] can[Abort.Panic]:
            format: Read[u32] =
                found: Read[u32] = try word_from(bytes, 0)
                raise RunnerError.Malformed if found.value != magic
                try word_from(bytes, found.next)
            raise RunnerError.Malformed if format.value != version
            format.next

        # A record ends where its last field ends.
        def ended(bytes: view[u8], at: usize) -> void error[RunnerError]:
            raise RunnerError.Malformed if at != bytes.len

        def integer_from(bytes: view[u8], at: usize) -> Read[i64] error[RunnerError] can[Abort.Panic]:
            bits: Read[u64] = try bits_from(bytes, at)
            Read[i64]{value: bits.value.i64(), next: bits.next}

        def number_from(bytes: view[u8], at: usize) -> Read[f64] error[RunnerError] can[Abort.Panic]:
            bits: Read[u64] = try bits_from(bytes, at)
            Read[f64]{value: packed_number_from_bits(bits.value), next: bits.next}

        # How many items a list has.
        def count_from(bytes: view[u8], at: usize) -> Read[usize] error[RunnerError] can[Abort.Panic]:
            count: Read[u32] = try word_from(bytes, at)
            Read[usize]{value: count.value.usize(), next: count.next}

        # A text, as a view of `bytes`.
        def text_from(bytes: view[u8], at: usize) -> Read[view[u8]] error[RunnerError] can[Abort.Panic]:
            length: Read[u32] = try word_from(bytes, at)
            raise RunnerError.Malformed if length.value.usize() > bytes.len - length.next
            Read[view[u8]]{value: bytes[length.next:length.next + length.value.usize()], next: length.next + length.value.usize()}

        def integers_from(bytes: view[u8], at: usize) -> Read[darray[i64]] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            count: Read[u32] = try word_from(bytes, at)
            raise RunnerError.Malformed if count.value.usize() > (bytes.len - count.next) / 8
            for _ in 0..<count.value.usize() |values: mutable darray[i64] = [], position: mutable usize = count.next| -> Read[darray[i64]]{value: values, next: position}:
                value: Read[i64] = try integer_from(bytes, position)
                values.push(value.value)
                position <- value.next

        def numbers_from(bytes: view[u8], at: usize) -> Read[darray[f64]] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            count: Read[u32] = try word_from(bytes, at)
            raise RunnerError.Malformed if count.value.usize() > (bytes.len - count.next) / 8
            for _ in 0..<count.value.usize() |values: mutable darray[f64] = [], position: mutable usize = count.next| -> Read[darray[f64]]{value: values, next: position}:
                value: Read[f64] = try number_from(bytes, position)
                values.push(value.value)
                position <- value.next

    private:
        def word_from(bytes: view[u8], at: usize) -> Read[u32] error[RunnerError] can[Abort.Panic]:
            raise RunnerError.Malformed if bytes.len < 4 or at > bytes.len - 4
            Read[u32]{value: (word | (bytes[at + shift].u32() << (8 * shift).u32()) for shift in 0..<4 with word: u32 = 0), next: at + 4}

        def bits_from(bytes: view[u8], at: usize) -> Read[u64] error[RunnerError] can[Abort.Panic]:
            raise RunnerError.Malformed if bytes.len < 8 or at > bytes.len - 8
            Read[u64]{value: (word | (bytes[at + shift].u64() << (8 * shift).u64()) for shift in 0..<8 with word: u64 = 0), next: at + 8}

# Each function appends one field to a record and returns it, so a record is written as a chain:
# `Packing::header(magic).integer(done).integers(counts)`.
module Packing:
    public:
        # A record counts its items in 32 bits: one more than the most a record can hold.
        const CountLimit: usize = 4294967296

        def header(magic: u32, version: u32 = 1) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            word([], magic).word(version)

        def count(record: mutable darray[u8], value: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            requires value < CountLimit
            word(record, value.u32())

        def integer(record: mutable darray[u8], value: i64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            bits(record, value.u64())

        def number(record: mutable darray[u8], value: f64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            bits(record, packed_number_bits(value))

        def text(record: mutable darray[u8], value: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            requires value.len < CountLimit
            record <- word(record, value.len.u32())
            record.extend([byte for byte in value])
            record

        def integers(record: mutable darray[u8], values: view[i64]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            requires values.len < CountLimit
            for value in values |encoded: mutable darray[u8] = word(record, values.len.u32())| -> encoded:
                encoded <- integer(encoded, value)

        def numbers(record: mutable darray[u8], values: view[f64]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            requires values.len < CountLimit
            for value in values |encoded: mutable darray[u8] = word(record, values.len.u32())| -> encoded:
                encoded <- number(encoded, value)

    private:
        def word(record: mutable darray[u8], value: u32) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            record.extend([((value >> (8 * shift).u32()) & 255).u8() for shift in 0..<4])
            record

        def bits(record: mutable darray[u8], value: u64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            record.extend([((value >> (8 * shift).u64()) & 255).u8() for shift in 0..<8])
            record
