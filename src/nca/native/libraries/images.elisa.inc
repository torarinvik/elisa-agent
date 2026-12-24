include "std:elisacore_fileio.elisa"

"""
Whether the file of a library holds all that the system would load from it. The loader of Linux takes the segments of a file that was
cut short, and the process ends at the first access behind the end of the file. Other systems refuse such a file themselves.
This goes with the first compiler whose standard library has `platform/library_files.elisa`: `shared_library_open_handle` refuses such
a file there.
"""
module LibraryImages:
    public:
        # Whether the file at `path` is an ELF file of 64 bits with a segment, or a table of them, that ends behind the end of the
        # file. No for a file of another kind and for one that can't be read, which the system's loader judges.
        def is_cut_short(path: cstr) -> bool can[Blocking.IO, Memory{Allocate,Release}, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else return false
            defer block:
                _ = fclose(stream)
            is_cut(stream, bytes_at(stream, 0, HeadSize))

    private:
        # The mark of an ELF file, for words of 64 bits with their lowest byte first.
        const Magic: u8[6] = [127, 69, 76, 70, 2, 1]
        const HeadSize: usize = 64
        # Where the head tells the place of the table of segments and how many there are.
        const SegmentsPlace: usize = 32
        const SegmentsCount: usize = 56
        # An entry of the table, and where it tells the place of the segment in the file and its length there.
        const SegmentSize: usize = 56
        const PlaceInFile: usize = 8
        const LengthInFile: usize = 32

        # Whether the file whose first bytes are `head` ends before one of its segments does, or before their table.
        def is_cut(stream: void&, head: darray[u8]) -> bool can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return false if head.count < HeadSize or (any place, byte in Magic.enumerate() where head[place] != byte)
            return true if fseek(stream, 0, FILEIO_SEEK_END) != 0
            size: u64 = ftell(stream).u64()
            segments: usize = number(head[SegmentsCount:SegmentsCount + 2]).usize()
            table: darray[u8] = bytes_at(stream, number(head[SegmentsPlace:SegmentsPlace + 8]), segments * SegmentSize)
            return true if table.count < segments * SegmentSize
            any segment in 0..<segments where ends_behind(table[segment * SegmentSize:(segment + 1) * SegmentSize], size)

        def ends_behind(segment: view[u8], size: u64) -> bool can[Abort.Panic]:
            requires segment.len == SegmentSize
            place: u64 = number(segment[PlaceInFile:PlaceInFile + 8])
            place > size or number(segment[LengthInFile:LengthInFile + 8]) > size - place

        # The number that these bytes stand for, the lowest first.
        def number(bytes: view[u8]) -> u64:
            requires bytes.len <= 8
            for byte in bytes |total: u64 = 0, scale: u64 = 1| -> total:
                total <- total + byte.u64() * scale
                scale <- scale * 256

        # Up to `count` bytes of a file from `place`, fewer where it ends before.
        def bytes_at(stream: void&, place: u64, count: usize) -> darray[u8] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return [] if count == 0 or place > Farthest or fseek(stream, place.isize(), FILEIO_SEEK_SET) != 0
            bytes: mutable darray[u8] = [0 for _ in 0..<count]
            found: usize = fread((&bytes[0]).cast[mutable void&], 1, count, stream)
            bytes[0:found].clone()

        const Farthest: u64 = 4611686018427387904
