"""
A shelf of files, each under a name, of which a stated number are held in memory at once (THEORY §66). A library's shelf
also keeps a log of its blocks and of which blocks each expert reads, so a block is taken away only when none does. Any
other shelf holds parts that change, and knows them by their files alone. The host reads and writes what is in the files
and holds it under the numbers given here. A number stands for a name until the name is let go or taken away.
"""
include "std:elisacore_json.elisa"
include "std:sha256.elisa"
include "std:collections.elisa"
include "./keys.elisa.inc"
include "./ledger.elisa.inc"
include "./line_log.elisa.inc"

error ShelfError:
    # The name has a block already, or the expert's reading is recorded.
    Known
    # No block or expert has the name.
    Unknown
    # An expert reads the block.
    Read
    # The log holds a line that no library writes, or lost lines.
    Damaged
    # A file could not be written or read. The library is as before.
    File
    # A name is not UTF-8.
    Name

struct ShelfRow:
    # In which order the name came.
    order: i64
    # Of a block, how many readings name it.
    readers: mutable i64
    # Of an expert, the numbers of the blocks it reads.
    reads: mutable darray[i64]

struct RankedName:
    number: i64
    order: i64
    readers: i64

struct Shelf:
    # The folder and what its files' names end with.
    folder: darray[u8]
    ending: darray[u8]
    log: mutable LineLog
    # Whether there is a log.
    logged: bool
    names: mutable KeyTable
    # What is known of each name, by its number.
    rows: mutable darray[ShelfRow]
    came: mutable i64
    held: mutable PageLedger
    # How many may be held, and how often one was asked for that was not.
    room: i64
    loads: mutable i64
    # The numbers to let go for what was asked for last. The array is filled again, since the shelf's memory gives
    # nothing back while the shelf lasts.
    gone: mutable darray[i64]

# What was asked for, and whether it is held already.
struct Asked:
    number: i64
    held: bool

struct ShelfNames:
    # Names one after another, and where each ends.
    texts: darray[u8]
    ends: darray[i64]

module Shelves:
    public:
        def empty(folder: view[u8], ending: sview, room: i64, logged: bool) -> Shelf can[Abort.Panic, Memory.Allocate]:
            requires room > 0
            path: darray[u8] = inside(folder, "index.log"[:])
            Shelf{folder: folder.clone(), ending: darray[u8](ending[:]), log: LineLogs::at(path[:]), logged: logged, names: KeyTables::empty(), rows: [], came: 0, held: PageLedgers::empty(), room: room, loads: 0, gone: []}

        # Read what others added to the log.
        def refreshed(shelf: mutable Shelf&) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            stream: mutable heap void& =
                found: mutable heap void&? = try LineLogs::standing(&shelf.log) else raise ShelfError.File
                get found else return
            defer block:
                _ = fclose(stream)
            try (caught_up(shelf, stream) can Global{Read,Write})

        # The path of a name's file, ended by nought, or of the file to write it to first.
        def path(shelf: Shelf&, name: view[u8], fresh: bool) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            file: mutable darray[u8] =
                digest: u8[32] = Sha256::digest(name)
                [digit(digest[place / 2] >> 4) if place % 2 == 0 else digit(digest[place / 2] & 15) for place in 0..<32]
            if fresh:
                file.extend(".new"[:])
            else:
                file.extend(shelf.ending[:])
            inside(shelf.folder[:], file[:])

        # The number of a block, or of a part that is held, or -1.
        def number(shelf: Shelf&, name: view[u8]) -> i64 can[Abort.Panic]:
            KeyTables::number(&shelf.names, Blocks, name)

        # Put the file written under a fresh path in its place, for good. A part's may replace an earlier one.
        def placed(shelf: Shelf&, name: view[u8]) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            fresh: darray[u8] = path(shelf, name, true)
            final: darray[u8] = path(shelf, name, false)
            raise ShelfError.File if not durable(fresh[:]) or not PosixFile::replace((&fresh[0]).cast[cstr], (&final[0]).cast[cstr]) or not PosixFile::synchronize_parent((&final[0]).cast[cstr])

        # Add the block whose file is written under its fresh path.
        def added(shelf: mutable Shelf&, name: view[u8]) -> i64 error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            stream: mutable heap void& = try stream_of(&shelf.log)
            defer block:
                _ = fclose(stream)
            try (caught_up(shelf, stream) can Global{Read,Write})
            raise ShelfError.Known if number(shelf, name) >= 0
            line: darray[u8] = try line_of("add", name)
            try placed(shelf, name)
            try recorded(shelf, stream, line[:])
            entered(shelf, Blocks, name)

        # Take a block away that no expert reads, and give the number it had.
        def removed(shelf: mutable Shelf&, name: view[u8]) -> i64 error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            stream: mutable heap void& = try stream_of(&shelf.log)
            defer block:
                _ = fclose(stream)
            try (caught_up(shelf, stream) can Global{Read,Write})
            block: i64 = number(shelf, name)
            raise ShelfError.Unknown if block < 0
            raise ShelfError.Read if shelf.rows[block].readers > 0
            _ = |shelf, stream|
                line: darray[u8] = try line_of("remove", name)
                try recorded(shelf, stream, line[:])
            left(shelf, block)
            _ =
                file: darray[u8] = path(shelf, name, false)
                _ = remove_file((&file[0]).cast[cstr])
            block

        # Record the blocks an expert reads: their names one after another, and where each ends.
        def registered(shelf: mutable Shelf&, expert: view[u8], reads: view[u8], ends: view[i64]) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            stream: mutable heap void& = try stream_of(&shelf.log)
            defer block:
                _ = fclose(stream)
            try (caught_up(shelf, stream) can Global{Read,Write})
            raise ShelfError.Known if expert_of(shelf, expert) >= 0
            blocks: darray[i64] = [number(shelf, name_at(reads, ends, place)) for place in 0..<ends.len]
            raise ShelfError.Unknown if any block in blocks where block < 0
            _ = |shelf, stream|
                line: darray[u8] = try reading_line(expert, reads, ends)
                try recorded(shelf, stream, line[:])
            reading(shelf, expert, blocks[:])

        def forgotten(shelf: mutable Shelf&, expert: view[u8]) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            stream: mutable heap void& = try stream_of(&shelf.log)
            defer block:
                _ = fclose(stream)
            try (caught_up(shelf, stream) can Global{Read,Write})
            raise ShelfError.Unknown if expert_of(shelf, expert) < 0
            _ = |shelf, stream|
                line: darray[u8] = try line_of("forget", expert)
                try recorded(shelf, stream, line[:])
            dismissed(shelf, expert_of(shelf, expert))

        # Ask for a block, or a part whose file stands, which then counts as held and as the one used last.
        def asked(shelf: mutable Shelf&, name: view[u8]) -> Asked error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            if number(shelf, name) < 0 and shelf.logged:
                try (refreshed(shelf) can Global{Read,Write})
            found: i64 = number(shelf, name)
            raise ShelfError.Unknown if found < 0 and (shelf.logged or not stands(shelf, name))
            taken(shelf, found if found >= 0 else entered(shelf, Blocks, name))

        # Hold what the host has under a name already, as the one used last.
        def kept(shelf: mutable Shelf&, name: view[u8]) -> Asked can[Abort.Panic, Memory.Allocate]:
            found: i64 = number(shelf, name)
            taken(shelf, found if found >= 0 else entered(shelf, Blocks, name))

        # Let go of something held, such as a block that could not be loaded after all.
        def released(shelf: mutable Shelf&, number: i64) -> void can[Abort.Panic, Memory.Allocate]:
            row: i64 = PageLedgers::held_row(&shelf.held, 0, number)
            if row >= 0:
                PageLedgers::leave(&shelf.held, row, 0)
                unnamed(shelf, number)

        def stands(shelf: Shelf&, name: view[u8]) -> bool can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO]:
            _ =
                file: darray[u8] = path(shelf, name, false)
                stream: mutable heap void& = get fopen(&file[0], "rb") else return false
                fclose(stream)
            true

        # The numbers of what is held, the one used longest ago first.
        def holding(shelf: Shelf&) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            [shelf.held.rows[row].address for row in PageLedgers::in_order(&shelf.held)]

        # The blocks, in the order they came.
        def blocks(shelf: Shelf&) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            in_order(shelf, Blocks)

        # The blocks an expert reads, if its reading is recorded.
        def reads_of(shelf: Shelf&, expert: view[u8]) -> darray[i64] error[ShelfError] can[Abort.Panic, Memory.Allocate]:
            found: i64 = expert_of(shelf, expert)
            raise ShelfError.Unknown if found < 0
            shelf.rows[found].reads.clone()

        # The experts that read a block, in the order they came.
        def readers_of(shelf: Shelf&, name: view[u8]) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            block: i64 = number(shelf, name)
            [expert for expert in in_order(shelf, Experts) if any read in shelf.rows[expert].reads where read == block]

        # The COUNT blocks that the most readings name, the first come of equals first, none that no reading names.
        def most_read(shelf: Shelf&, count: usize) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            ranked: mutable darray[RankedName] = [ranked_name(shelf, block) for block in blocks(shelf) if shelf.rows[block].readers > 0]
            sort[RankedName](ranked, more_read)
            [ranked[place].number for place in 0..<(count if count < ranked.count else ranked.count)]

        def named(shelf: Shelf&, numbers: darray[i64]) -> ShelfNames can[Abort.Panic, Memory.Allocate]:
            for number in numbers |texts: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> ShelfNames{texts: texts, ends: ends}:
                texts.extend(KeyTables::key(&shelf.names, number))
                ends.push(texts.count.i64())

    private:
        const Blocks: i64 = 0
        const Experts: i64 = 1

        def digit(value: u8) -> u8:
            48 + value if value < 10 else 87 + value

        # The path of a name in the folder, ended by nought.
        def inside(folder: view[u8], name: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            path: mutable darray[u8] = folder.clone()
            path <- path.push(47)
            path.extend(name)
            path <- path.push(0)
            path

        def expert_of(shelf: Shelf&, name: view[u8]) -> i64 can[Abort.Panic]:
            KeyTables::number(&shelf.names, Experts, name)

        def name_at(names: view[u8], ends: view[i64], place: usize) -> view[u8] can[Abort.Panic]:
            names[(0 if place == 0 else ends[place - 1]).usize():ends[place].usize()]

        def in_order(shelf: Shelf&, space: i64) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            ranked: mutable darray[RankedName] = [ranked_name(shelf, row.i64()) for row in 0..<shelf.names.rows.count if shelf.names.rows[row].held and shelf.names.rows[row].space == space]
            sort[RankedName](ranked, came_first)
            [name.number for name in ranked]

        def ranked_name(shelf: Shelf&, number: i64) -> RankedName can[Abort.Panic]:
            RankedName{number: number, order: shelf.rows[number].order, readers: shelf.rows[number].readers}

        def came_first(left: RankedName, right: RankedName) -> bool:
            left.order < right.order

        def more_read(left: RankedName, right: RankedName) -> bool:
            left.readers > right.readers or (left.readers == right.readers and came_first(left, right))

        def stream_of(log: LineLog&) -> mutable heap void& error[ShelfError] can[Abort.Panic, Memory.Allocate, Blocking.IO]:
            try LineLogs::opened(log) else raise ShelfError.File

        def durable(path: view[u8]) -> bool can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO]:
            stream: mutable heap void& = get fopen(&path[0], "r+b") else return false
            stored: bool = PosixFile::synchronize(stream)
            fclose(stream) == 0 and stored

        def entered(shelf: mutable Shelf&, space: i64, name: view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
            number: i64 = KeyTables::added(&shelf.names, space, name)
            if number == shelf.rows.count.i64():
                shelf.rows.push(ShelfRow{order: shelf.came, readers: 0, reads: []})
            else:
                shelf.rows[number] <- ShelfRow{order: shelf.came, readers: 0, reads: []}
            shelf.came <- shelf.came + 1
            number

        def unnamed(shelf: mutable Shelf&, number: i64) -> void can[Abort.Panic, Memory.Allocate]:
            if not shelf.logged:
                KeyTables::removed(&shelf.names, number)

        # A block left the library.
        def left(shelf: mutable Shelf&, number: i64) -> void can[Abort.Panic, Memory.Allocate]:
            released(shelf, number)
            KeyTables::removed(&shelf.names, number)

        def reading(shelf: mutable Shelf&, expert: view[u8], blocks: view[i64]) -> void can[Abort.Panic, Memory.Allocate]:
            for block in blocks |shelf|:
                shelf.rows[block].readers <- shelf.rows[block].readers + 1
            _ = |shelf|
                number: i64 = |shelf|
                    known: i64 = expert_of(shelf, expert)
                    known if known >= 0 else entered(shelf, Experts, expert)
                shelf.rows[number].reads <- darray[i64](blocks)

        def dismissed(shelf: mutable Shelf&, expert: i64) -> void can[Abort.Panic, Memory.Allocate]:
            for block in shelf.rows[expert].reads |shelf|:
                shelf.rows[block].readers <- shelf.rows[block].readers - 1
            shelf.rows[expert].reads <- []
            KeyTables::removed(&shelf.names, expert)

        def taken(shelf: mutable Shelf&, number: i64) -> Asked can[Abort.Panic, Memory.Allocate]:
            shelf.gone.clear()
            held: bool = |shelf|
                row: i64 = PageLedgers::held_row(&shelf.held, 0, number)
                if row >= 0:
                    PageLedgers::read(&shelf.held, row, 0)
                else:
                    _ = PageLedgers::hold(&shelf.held, 0, number, 0)
                    shelf.loads <- shelf.loads + 1
                row >= 0
            while PageLedgers::exceeds(&shelf.held, -1, shelf.room) |shelf| -> Asked{number: number, held: held}:
                shelf.gone.push(shelf.held.rows[shelf.held.held.first].address)
                released(shelf, shelf.gone[shelf.gone.count - 1])

        def recorded(shelf: mutable Shelf&, stream: mutable void&, line: view[u8]) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            try LineLogs::added(&shelf.log, stream, line) else raise ShelfError.File

        def line_of(event: sview, name: view[u8]) -> darray[u8] error[ShelfError] can[Abort.Panic, Memory.Allocate]:
            line: mutable darray[u8] = try begun(event, name)
            line.extend("]\n"[:])
            line

        def reading_line(expert: view[u8], reads: view[u8], ends: view[i64]) -> darray[u8] error[ShelfError] can[Abort.Panic, Memory.Allocate]:
            line: mutable darray[u8] = try begun("register", expert)
            for place in 0..<ends.len |line|:
                line.extend(", ["[:] if place == 0 else ", "[:])
                line.extend((try quoted(name_at(reads, ends, place)))[:])
            line.extend("]]\n"[:] if ends.len > 0 else ", []]\n"[:])
            line

        # A line up to its first name.
        def begun(event: sview, name: view[u8]) -> darray[u8] error[ShelfError] can[Abort.Panic, Memory.Allocate]:
            line: mutable darray[u8] = darray[u8]("[\""[:])
            line.extend(event[:])
            line.extend("\", "[:])
            line.extend((try quoted(name))[:])
            line

        def quoted(name: view[u8]) -> darray[u8] error[ShelfError] can[Abort.Panic, Memory.Allocate]:
            try LineLogs::quoted(name) else raise ShelfError.Name

        def caught_up(shelf: mutable Shelf&, stream: mutable void&) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            lines: darray[u8] = try LineLogs::unread(&shelf.log, stream) else raise ShelfError.File
            for place, byte in lines.enumerate() |shelf, start: mutable usize = 0|:
                if byte == 10:
                    try applied(shelf, lines[start:place]) can Global{Read,Write}
                    start <- place + 1

        def applied(shelf: mutable Shelf&, line: view[u8]) -> void error[ShelfError] can[Abort.Panic, Memory.Allocate, Memory.Release, Global{Read,Write}]:
            region scratch(4096):
                document: JsonParseResult[scratch] = json_parse_checked[scratch](line.sview()) can Global{Read,Write}
                raise ShelfError.Damaged if document.code != JsonErrorCode.OK
                catch followed(shelf, json_handle_from_result(document)):
                    _: 0
                    error reason: raise ShelfError.Damaged

        def followed[@r](shelf: mutable Shelf&, line: JsonValueHandle[r]) -> void error[JsonAccessError] can[Abort.Panic, Memory.Allocate]:
            event: sview = try json_handle_as_string(try json_handle_at(line, 0))
            name: view[u8] = (try json_handle_as_string(try json_handle_at(line, 1)))[:]
            block: i64 = number(shelf, name)
            if event == "add":
                _ = entered(shelf, Blocks, name) if block < 0 else block
            elif event == "remove":
                raise JsonAccessError.WrongType if block < 0
                left(shelf, block)
            elif event == "register":
                blocks: darray[i64] = try blocks_in(shelf, try json_handle_at(line, 2))
                reading(shelf, name, blocks[:])
            else:
                raise JsonAccessError.WrongType if expert_of(shelf, name) < 0
                dismissed(shelf, expert_of(shelf, name))

        def blocks_in[@r](shelf: Shelf&, names: JsonValueHandle[r]) -> darray[i64] error[JsonAccessError] can[Abort.Panic, Memory.Allocate]:
            raise JsonAccessError.WrongType if not json_handle_is_array(names)
            for place in 0..<json_handle_array_len(names) |blocks: mutable darray[i64] = []| -> blocks:
                block: i64 = number(shelf, (try json_handle_as_string(try json_handle_at(names, place)))[:])
                raise JsonAccessError.WrongType if block < 0
                blocks.push(block)
