"""
A log of lines, which only grows. A line counts once its end is on the disk, so what a killed writer left of one is not
read, and the next writer cuts it off. Writers take turns by a lock on the file, and each first reads what others added.
"""
include "std:posix_file.elisa"
include "std:utf8.elisa"

@link_name("write")
extern log_write(descriptor: i32, data: void&, count: usize) -> isize can[Blocking.IO]
@link_name("ftruncate")
extern log_truncate(descriptor: i32, length: i64) -> i32 can[Blocking.IO]
@link_name("access")
extern log_access(path: cstr, mode: i32) -> i32 can[Blocking.IO]

error LogError:
    # The file could not be opened, read or written, or lost lines. Nothing was added to it.
    File

struct LineLog:
    # Ended by nought.
    path: darray[u8]
    # Up to where the file was read: the end of a line.
    size: mutable u64

module LineLogs:
    public:
        def at(path: view[u8]) -> LineLog can[Abort.Panic, Memory.Allocate]:
            requires path.len > 0 and path[path.len - 1] == 0
            LineLog{path: path.clone(), size: 0}

        # The log's file to read alone, or null where there is none yet.
        def standing(log: LineLog&) -> mutable heap void&? error[LogError] can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            return null if log.size == 0 and log_access((&log.path[0]).cast[cstr], 0) != 0
            stream: mutable heap void& = get fopen(&log.path[0], "rb") else raise LogError.File
            if not PosixFile::lock_shared(stream):
                _ = fclose(stream)
                raise LogError.File
            stream

        # The log's file to add to, made if there is none. Writes go to its end.
        def opened(log: LineLog&) -> mutable heap void& error[LogError] can[Abort.Panic, Memory.Allocate, Blocking.IO]:
            stream: mutable heap void& = get fopen(&log.path[0], "a+b") else raise LogError.File
            if not PosixFile::lock_exclusive(stream):
                _ = fclose(stream)
                raise LogError.File
            stream

        # The whole lines behind those read so far, which then count as read.
        def unread(log: mutable LineLog&, stream: mutable void&) -> darray[u8] error[LogError] can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            bytes: mutable darray[u8] = |stream|
                end: u64 = try length(stream)
                raise LogError.File if end < log.size
                [0 for _ in 0..<(end - log.size).usize()]
            raise LogError.File if fseek(stream, log.size.isize(), FILEIO_SEEK_SET) != 0
            if bytes.count > 0:
                raise LogError.File if fread((&bytes[0]).cast[mutable void&], 1, bytes.count, stream) != bytes.count
            whole: usize = (place + 1 if byte == 10 else end for place, byte in bytes.enumerate() with end: usize = 0)
            log.size <- log.size + whole.u64()
            darray[u8](bytes[0:whole])

        # Put LINE, which ends with one, behind the lines read. It is on the disk when this returns.
        def added(log: mutable LineLog&, stream: mutable void&, line: view[u8]) -> void error[LogError] can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            requires line.len > 0
            raise LogError.File if log_truncate(fileno(stream), log.size.i64()) != 0
            if not (written(fileno(stream), line) and PosixFile::synchronize(stream) and (log.size > 0 or PosixFile::synchronize_parent((&log.path[0]).cast[cstr]))):
                _ = log_truncate(fileno(stream), log.size.i64())
                raise LogError.File
            log.size <- log.size + line.len.u64()

        # A JSON string in letters of ASCII alone, as Python's `json.dumps` spells it.
        def quoted(text: view[u8]) -> darray[u8] error[Utf8Error] can[Abort.Panic, Memory.Allocate]:
            while place < text.len |place: mutable usize = 0, letters: mutable darray[u8] = [Quote]| -> closed(letters):
                letter: Utf8::Decoded = try Utf8::decoded(text[place:text.len])
                letters.extend(spelled(letter.scalar)[:])
                place <- place + letter.width

    private:
        const Quote: u8 = 34

        def closed(letters: mutable darray[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            letters <- letters.push(Quote)
            letters

        def length(stream: mutable void&) -> u64 error[LogError] can[Blocking.IO]:
            raise LogError.File if fseek(stream, 0, FILEIO_SEEK_END) != 0
            end: isize = ftell(stream)
            raise LogError.File if end < 0
            end.u64()

        def written(descriptor: i32, line: view[u8]) -> bool can[Blocking.IO, Unsafe.PointerCast, Abort.Panic]:
            while place < line.len |place: mutable usize = 0| -> true:
                count: isize = log_write(descriptor, (&line[place]).cast[void&], line.len - place)
                return false if count <= 0
                place <- place + count.usize()

        def spelled(scalar: u32) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            return paired(scalar - 65536) if scalar > 65535
            when scalar:
                8 -> [92, 98]
                9 -> [92, 116]
                10 -> [92, 110]
                12 -> [92, 102]
                13 -> [92, 114]
                34 | 92 -> [92, scalar.u8()]
                _ -> [scalar.u8()] if scalar >= 32 and scalar < 127 else escaped(scalar)

        # A scalar beyond sixteen bits takes two units.
        def paired(beyond: u32) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            units: mutable darray[u8] = escaped(55296 + (beyond >> 10))
            units.extend(escaped(56320 + (beyond & 1023))[:])
            units

        def escaped(unit: u32) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            [92, 117, digit(unit >> 12), digit((unit >> 8) & 15), digit((unit >> 4) & 15), digit(unit & 15)]

        def digit(value: u32) -> u8:
            (48 + value).u8() if value < 10 else (87 + value).u8()
