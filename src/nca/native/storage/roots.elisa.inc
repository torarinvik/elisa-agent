"""
Two alternating publication slots. Each occupies its own 4 KiB region. The first
64 bytes name one immutable manifest. Integers are little-endian. A writer flushes
the manifest and all reachable extents before publishing a descriptor, then flushes
the descriptor before acknowledging the commit. Appended bytes alone never publish.

The checksum detects accidental damage. It does not authenticate the store.
"""

error RootError:
    Corrupt
    Unsupported
    Conflict
    Storage
    Uncertain
    Exhausted
    Capacity
    RetainedParent
    MissingParent
    DigestMismatch
    SupersessionType

struct StoreRoot:
    store: u64
    generation: u64
    transaction: u64
    offset: u64
    length: u64
    checksum: u64

module StoreRoots:
    public:
        const SlotBytes: u64 = 4096
        const DataStart: u64 = 8192
        const DescriptorBytes: usize = 64

        # CRC-64/ECMA-182. Carry the previous result across bounded reads.
        def checksum(bytes: view[u8], initial: u64 = 0) -> u64 can[Abort.Panic]:
            if bytes.len < 256:
                for byte in bytes |result: mutable u64 = initial| -> result:
                    result <- advanced(result ^ (byte.u64() << 56))
            else:
                table: u64[256] =
                    for index in 0..<256 |values: mutable u64[256] = []| -> values:
                        values[index] <- advanced(index.u64() << 56)
                for byte in bytes |result: mutable u64 = initial| -> result:
                    result <- (result << 8) ^ table[((result >> 56) ^ byte.u64()).usize()]

    private:
        def advanced(word: u64) -> u64:
            for _ in 0..<8 |bits: mutable u64 = word| -> bits:
                bits <- (bits << 1) ^ (Polynomial if bits >> 63 != 0 else 0)

    public:
        def encode(root: StoreRoot) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Corrupt if not valid(root)
            prefix: darray[u8] =
                words: u64[7] = [Magic, root.store, root.generation, root.transaction, root.offset, root.length, root.checksum]
                for word in words |record: mutable darray[u8] = []| -> record:
                    record <- append_word(record, word)
            append_word(prefix, checksum(prefix[0:prefix.count]))

        # Only a torn or absent slot may be skipped. An intact newer descriptor
        # pointing outside the file is evidence of lost data, not an older commit.
        def selected(even: view[u8], odd: view[u8], file_size: u64) -> StoreRoot error[RootError] can[Abort.Panic]:
            selected_root: StoreRoot =
                first: StoreRoot? = try decoded(even, 0)
                second: StoreRoot? = try decoded(odd, 1)
                if first is left:
                    if second is right:
                        raise RootError.Conflict if left.store != right.store
                        (try newer(left, right)) if left.generation > right.generation else (try newer(right, left))
                    else:
                        left
                else:
                    get second else raise RootError.Corrupt
            raise RootError.Corrupt if selected_root.offset > file_size or selected_root.length > file_size - selected_root.offset
            selected_root

        def verified(root: StoreRoot, manifest: view[u8]) -> bool can[Abort.Panic]:
            root.length == manifest.len.u64() and root.checksum == checksum(manifest)

    private:
        # ASCII NCAROOT followed by format version 1.
        const Magic: u64 = 0x01544f4f5241434e
        const Polynomial: u64 = 0x42f0e1eba9ea3693
        const LargestOffset: u64 = 0x7fffffffffffffff

        def valid(root: StoreRoot) -> bool:
            root.store != 0 and root.transaction != 0 and root.offset >= DataStart and root.offset <= LargestOffset and root.length > 0 and root.length <= LargestOffset - root.offset

        def newer(candidate: StoreRoot, previous: StoreRoot) -> StoreRoot error[RootError]:
            requires candidate.generation > previous.generation
            raise RootError.Conflict if candidate.generation - previous.generation != 1 or candidate.transaction == previous.transaction
            candidate

    public:
        def append_word(record: mutable darray[u8], value: u64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            for shift in 0..<8 |record| -> record:
                record.push(((value >> (8 * shift).u64()) & 255).u8())

        def read_word(bytes: view[u8], at: usize) -> u64 can[Abort.Panic]:
            requires bytes.len >= 8 and at <= bytes.len - 8
            (result | (bytes[at + shift].u64() << (8 * shift).u64()) for shift in 0..<8 with result: u64 = 0)

    private:
        def decoded(bytes: view[u8], parity: u64) -> StoreRoot? error[RootError] can[Abort.Panic]:
            raise RootError.Corrupt if bytes.len > DescriptorBytes
            return null if bytes.len < DescriptorBytes or read_word(bytes, 56) != checksum(bytes[0:56])
            return null if not (any byte in bytes where byte != 0)
            raise RootError.Unsupported if read_word(bytes, 0) != Magic
            root: StoreRoot = StoreRoot{store: read_word(bytes, 8), generation: read_word(bytes, 16), transaction: read_word(bytes, 24), offset: read_word(bytes, 32), length: read_word(bytes, 40), checksum: read_word(bytes, 48)}
            raise RootError.Corrupt if not valid(root) or root.generation % 2 != parity
            root
