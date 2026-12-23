"""
Vectors in a file, one for each name in a log beside it, and the names nearest a query. The file is read a piece at a
time, so what is asked takes no room that grows with it. A vector counts once its name is in the log, and one that a
killed writer left without a name is written over.
"""
include "std:elisacore_json.elisa"
include "./line_log.elisa.inc"
include "./pool.elisa.inc"

@link_name("pwrite")
extern keys_write(descriptor: i32, data: void&, count: usize, offset: i64) -> isize can[Blocking.IO]

error KeyFileError:
    # A key or a query has another width.
    Width
    # A file could not be read or written, or holds fewer keys than names.
    File
    # A line of the log is not a name, or a name is not UTF-8.
    Name

struct KeyColumns:
    width: usize
    # The path of the keys, ended by nought.
    path: darray[u8]
    log: mutable LineLog
    texts: mutable darray[u8]
    ends: mutable darray[i64]

struct NearKey:
    place: usize
    apart: f64

module KeyFiles:
    public:
        def empty(keys: view[u8], names: view[u8], width: usize) -> KeyColumns can[Abort.Panic, Memory.Allocate]:
            requires width > 0
            KeyColumns{width: width, path: keys.clone(), log: LineLogs::at(names), texts: [], ends: []}

        def refreshed(columns: mutable KeyColumns&) -> void error[KeyFileError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            stream: mutable heap void& =
                found: mutable heap void&? = try LineLogs::standing(&columns.log) else raise KeyFileError.File
                get found else return
            defer block:
                _ = fclose(stream)
            try (caught_up(columns, stream) can Global{Read,Write})

        def added(columns: mutable KeyColumns&, name: view[u8], key: view[f32]) -> void error[KeyFileError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            raise KeyFileError.Width if key.len != columns.width
            stream: mutable heap void& = try LineLogs::opened(&columns.log) else raise KeyFileError.File
            defer block:
                _ = fclose(stream)
            try (caught_up(columns, stream) can Global{Read,Write})
            line: mutable darray[u8] = try LineLogs::quoted(name) else raise KeyFileError.Name
            line <- line.push(10)
            raise KeyFileError.File if not stored(columns, key)
            try LineLogs::added(&columns.log, stream, line[:]) else raise KeyFileError.File
            entered(columns, name)

        # The places of the COUNT names whose keys are nearest QUERY, the nearest first, and the first come of equals.
        def nearest(columns: KeyColumns&, query: view[f32], count: usize) -> darray[usize] error[KeyFileError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            raise KeyFileError.Width if query.len != columns.width
            return [] if columns.ends.count == 0 or count == 0
            stream: mutable heap void& = get fopen(&columns.path[0], "rb") else raise KeyFileError.File
            defer block:
                _ = fclose(stream)
            rows: usize = 1 if columns.width >= PieceNumbers else PieceNumbers / columns.width
            piece: mutable darray[f32] = [0.0 for _ in 0..<(rows * columns.width)]
            while first < columns.ends.count |first: mutable usize = 0, near: mutable darray[NearKey] = [], piece| -> [key.place for key in near]:
                wanted: usize = rows if rows < columns.ends.count - first else columns.ends.count - first
                raise KeyFileError.File if fread((&piece[0]).cast[mutable void&], 4, wanted * columns.width, stream) != wanted * columns.width
                for row in 0..<wanted |near|:
                    near <- closer(near, NearKey{place: first + row, apart: apart(piece[row * columns.width:(row + 1) * columns.width], query)}, count)
                first <- first + wanted

    private:
        const PieceNumbers: usize = 65536

        def apart(key: view[f32], query: view[f32]) -> f64 can[Abort.Panic]:
            (sum + (value.f64() - query[place].f64()) * (value.f64() - query[place].f64()) for place, value in key.enumerate() with sum: f64 = 0.0)

        # Keep the COUNT nearest in order. One that is as near as another goes behind it.
        def closer(near: mutable darray[NearKey], key: NearKey, count: usize) -> darray[NearKey] can[Abort.Panic, Memory.Allocate]:
            if near.count < count:
                near <- near.push(key)
            elif key.apart < near[count - 1].apart:
                near[count - 1] <- key
            else:
                return near
            while place > 0 |place: mutable usize = near.count - 1, near| -> near:
                break if not (near[place].apart < near[place - 1].apart)
                near[place] <- near[place - 1]
                near[place - 1] <- key
                place <- place - 1

        def stored(columns: KeyColumns&, key: view[f32]) -> bool can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            region made_scope:
                made: mutable heap void& = get fopen(&columns.path[0], "ab") else return false
                return false if fclose(made) != 0
            stream: mutable heap void& = get fopen(&columns.path[0], "r+b") else return false
            whole: bool =
                size: usize = 4 * key.len
                keys_write(fileno(stream), (&key[0]).cast[void&], size, (columns.ends.count * size).i64()) == size.isize() and PosixFile::synchronize(stream)
            fclose(stream) == 0 and whole

        def entered(columns: mutable KeyColumns&, name: view[u8]) -> void can[Abort.Panic, Memory.Allocate]:
            columns.texts.extend(name)
            columns.ends.push(columns.texts.count.i64())

        def caught_up(columns: mutable KeyColumns&, stream: mutable void&) -> void error[KeyFileError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            lines: darray[u8] = try LineLogs::unread(&columns.log, stream) else raise KeyFileError.File
            for place, byte in lines.enumerate() |columns, start: mutable usize = 0|:
                if byte == 10:
                    try named(columns, lines[start:place]) can Global{Read,Write}
                    start <- place + 1

        def named(columns: mutable KeyColumns&, line: view[u8]) -> void error[KeyFileError] can[Abort.Panic, Memory.Allocate, Memory.Release, Global{Read,Write}]:
            region scratch(4096):
                document: JsonParseResult[scratch] = json_parse_checked[scratch](line.sview()) can Global{Read,Write}
                raise KeyFileError.Name if document.code != JsonErrorCode.OK
                name: sview = try json_handle_as_string(json_handle_from_result(document)) else raise KeyFileError.Name
                entered(columns, name[:])
