"""
Records of published packages (`nca.catalog`). An index holds one for each version of a package, at
`packages/NAME/VERSION.json`. A record names the package's code by a location of git and an exact commit, and each large file
by its SHA-256, its size and where it can be fetched. A problem is a text that says what is wrong, and is empty if nothing is.
"""
include "./agents.elisa.inc"

module RecordTexts:
    private:
        def digit(byte: u8) -> bool:
            byte >= 48 and byte <= 57

        def hexadecimal(text: sview, digits: i64) -> bool:
            text.len == digits and not (any byte in text where not (digit(byte) or (byte >= 97 and byte <= 102)))

        def lettered(byte: u8) -> bool:
            digit(byte) or (byte >= 65 and byte <= 90) or (byte >= 97 and byte <= 122)

    public:
        def commit(text: sview) -> bool:
            hexadecimal(text, 40)

        def digest(text: sview) -> bool:
            hexadecimal(text, 64)

        # One to four whole numbers with full stops between them.
        def version(text: sview) -> bool can[Abort.Panic]:
            for place, byte in text[:].enumerate() |sound: bool = text.len > 0 and digit(text[text.len - 1]), stops: i64 = 0, started: bool = false| -> sound and stops < 4:
                sound <- sound and (digit(byte) or (byte == 46 and started))
                stops <- stops + 1 if byte == 46 else stops
                started <- digit(byte)

        # Parts with slashes between them, each of letters, digits, full stops, underscores and hyphens, of which the first is
        # a letter or a digit. Answers how many parts there are, or 0 if the text is no such path.
        def parts(text: sview) -> i64 can[Abort.Panic]:
            for byte in text[:] |sound: bool = text.len > 0 and text[text.len - 1] != 47, count: i64 = 1, started: bool = false| -> (count if sound else 0):
                sound <- sound and (lettered(byte) or (started and (byte == 46 or byte == 95 or byte == 45 or byte == 47)))
                count <- count + 1 if byte == 47 else count
                started <- byte != 47

        # Whether one version comes strictly before another, number by number. A number that a version leaves out is nought,
        # so that 1.2 and 1.2.0 are the same version.
        def before(left: sview, right: sview) -> bool can[Abort.Panic]:
            while found == 0 and (left_at <= left.len or right_at <= right.len) |left_at: i64 = 0, right_at: i64 = 0, found: i32 = 0| -> found < 0:
                found <- compared(number(left, left_at), number(right, right_at))
                left_at <- end(left, left_at) + 1
                right_at <- end(right, right_at) + 1

    private:
        # Where the number that starts at a place ends.
        def end(text: sview, start: i64) -> i64 can[Abort.Panic]:
            while place < text.len and text[place] != 46 |place: i64 = start| -> place:
                place <- place + 1

        # The number that starts at a place, without the noughts that lead it, or nought past the end.
        def number(text: sview, start: i64) -> sview can[Abort.Panic]:
            return "0" if start > text.len
            while first + 1 < end(text, start) and text[first] == 48 |first: i64 = start| -> text[first:end(text, start)]:
                first <- first + 1

        def compared(one: sview, other: sview) -> i32 can[Abort.Panic]:
            return (-1 if one.len < other.len else 1) if one.len != other.len
            0 if one == other else (-1 if CanonicalJson::before(one[:], other[:]) else 1)

module PackageRecords:
    public:
        # The text of a field, or nothing where there is none.
        def text[@r](object: JsonValueHandle[r], key: sview) -> sview @r:
            value: JsonValueHandle[r] = try json_handle_get(object, key) else return ""
            try json_handle_as_string(value) else return ""

        # How many bytes a file of a sound record has.
        def size[@r](blob: JsonValueHandle[r]) -> i64:
            number(blob, "bytes").i64()

        # Whether a file may be left out.
        def optional[@r](blob: JsonValueHandle[r]) -> bool:
            stated: JsonValueHandle[r] = try json_handle_get(blob, "optional") else return false
            try json_handle_as_bool(stated) else return false

        # The address that a source of a file names, or nothing if it names none.
        def address_of[@r](source: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            return told([text(source, "url")][:]) if text(source, "url").len > 0
            return [] if RecordTexts::parts(text(source, "huggingface")) != 2 or not RecordTexts::commit(text(source, "revision")) or RecordTexts::parts(text(source, "file")) == 0
            told(["https://huggingface.co/", text(source, "huggingface"), "/resolve/", text(source, "revision"), "/", text(source, "file")][:])

    private:
        const Version: f64 = 1.0
        const Largest: f64 = 9007199254740992.0

        def number[@r](object: JsonValueHandle[r], key: sview) -> f64:
            value: JsonValueHandle[r] = try json_handle_get(object, key) else return -1.0
            try json_handle_as_number(value) else return -1.0

        def is_row[@r](object: JsonValueHandle[r], key: sview) -> bool:
            value: JsonValueHandle[r] = try json_handle_get(object, key) else return false
            json_handle_is_array(value)

        def is_row_of_texts[@r](object: JsonValueHandle[r], key: sview) -> bool:
            value: JsonValueHandle[r] = try json_handle_get(object, key) else return false
            json_handle_is_array(value) and (all index in 0..<json_handle_array_len(value) where is_text_at(value, index))

        def is_text_at[@r](row: JsonValueHandle[r], index: i64) -> bool:
            value: JsonValueHandle[r] = try json_handle_at(row, index) else return false
            json_handle_is_string(value)

        def told(parts: view[sview]) -> darray[u8] can[Memory.Allocate]:
            for part in parts |line: darray[u8] = []| -> line:
                line.extend(part[:])

        def https(address: sview) -> bool:
            address.len >= 8 and address[0:8] == "https://"

        def source_problem[@r](source: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            address: darray[u8] = address_of(source)
            return told(["a blob source is neither a url nor a huggingface repository with an exact revision and file"][:]) if address.count == 0
            [] if https(address[:].sview()) else told(["blob source ", address[:].sview(), " is not an https address"][:])

        # Whether a file says what it is and whether it may be left out.
        def described[@r](blob: JsonValueHandle[r]) -> bool can[Abort.Panic]:
            size: f64 = number(blob, "bytes")
            optional: JsonValueHandle[r] = try json_handle_get(blob, "optional") else return false
            json_handle_is_bool(optional) and RecordTexts::digest(text(blob, "sha256")) and size > 0.0 and size <= Largest and size.i64().f64() == size and is_row(blob, "sources")

        def blob_problem[@r](blob: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            return told(["package record: a blob name is missing or malformed"][:]) if RecordTexts::parts(text(blob, "name")) == 0
            return told(["package record: blob ", text(blob, "name"), " needs sha256, bytes, sources and optional"][:]) if not described(blob)
            sources: JsonValueHandle[r] = try json_handle_get(blob, "sources") else return []
            return told(["package record: required blob ", text(blob, "name"), " has no source"][:]) if json_handle_array_len(sources) == 0 and not optional(blob)
            for index in 0..<json_handle_array_len(sources) |problem: darray[u8] = []| -> problem:
                problem <-
                    source: JsonValueHandle[r] = try json_handle_at(sources, index) else break
                    source_problem(source)
                break if problem.count > 0

        def blobs_problem[@r](blobs: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for index in 0..<json_handle_array_len(blobs) |problem: darray[u8] = [], names: darray[sview] = []| -> problem:
                blob: JsonValueHandle[r] = try json_handle_at(blobs, index) else break
                problem <- blob_problem(blob)
                break if problem.count > 0
                names.push(text(blob, "name"))
                if any earlier in names[:index.usize()] where earlier == names[index.usize()]:
                    problem <- told(["package record: two blobs share a name"][:])
                    break

        def lock_sound[@r](record: JsonValueHandle[r]) -> bool can[Abort.Panic]:
            return true if not json_handle_has(record, "lock")
            lock: JsonValueHandle[r] = try json_handle_get(record, "lock") else return false
            json_handle_is_object(lock) and json_handle_object_len(lock) == 2 and RecordTexts::parts(text(lock, "file")) > 0 and RecordTexts::digest(text(lock, "sha256"))

        def code_problem[@r](record: JsonValueHandle[r], local: bool) -> sview can[Abort.Panic]:
            code: JsonValueHandle[r] = try json_handle_get(record, "code") else return "code needs a git location and a commit of 40 hexadecimal digits"
            place: sview = text(code, "git")
            return "code needs a git location and a commit of 40 hexadecimal digits" if place.len == 0 or not RecordTexts::commit(text(code, "commit"))
            "" if https(place) or (local and place[0] == 47) else "code.git must be an https address"

        def core_sound[@r](record: JsonValueHandle[r]) -> bool can[Abort.Panic]:
            return true if not json_handle_has(record, "requires")
            requirements: JsonValueHandle[r] = try json_handle_get(record, "requires") else return false
            core: sview = text(requirements, "core")
            (json_handle_is_object(requirements) and not json_handle_has(requirements, "core")) or (core.len > 2 and core[0:2] == ">=" and RecordTexts::version(core[2:]))

        def head_problem[@r](record: JsonValueHandle[r], local: bool) -> sview can[Abort.Panic]:
            return "not an elisa-package record of version 1" if number(record, "elisa-package") != Version
            return "name is missing or malformed" if not AgentHomes::valid(text(record, "name")[:])
            return "version is not dotted numbers" if not RecordTexts::version(text(record, "version"))
            first(code_problem(record, local), needs_problem(record))

        def first(problem: sview, later: sview) -> sview:
            problem if problem.len > 0 else later

        def needs_problem[@r](record: JsonValueHandle[r]) -> sview can[Abort.Panic]:
            return "contributes must list entry-point names" if not is_row_of_texts(record, "contributes")
            return "requires.core must be >=VERSION" if not core_sound(record)
            "" if is_row(record, "blobs") else "blobs must be a list"

        def record_problem[@r](record: JsonValueHandle[r], local: bool) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            return told(["package record: ", head_problem(record, local)][:]) if head_problem(record, local).len > 0
            problem: darray[u8] =
                blobs: JsonValueHandle[r] = try json_handle_get(record, "blobs") else return []
                blobs_problem(blobs)
            problem if problem.count > 0 or lock_sound(record) else told(["package record: lock needs exactly file, a relative path, and sha256 of 64 hexadecimal digits"][:])

        def parsed_names[@r](record: sview, name: sview, version: sview) -> bool can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](record) can Global{Read,Write}
            document.code == JsonErrorCode.OK and text(json_handle_from_result(document), "name") == name and text(json_handle_from_result(document), "version") == version

        def parsed_problem[@r](record: sview, local: bool) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](record) can Global{Read,Write}
            return told(["package record: not an elisa-package record of version 1"][:]) if document.code != JsonErrorCode.OK
            record_problem(json_handle_from_result(document), local)

        def parsed_address[@r](source: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](source) can Global{Read,Write}
            address_of(json_handle_from_result(document)) if document.code == JsonErrorCode.OK else []

    public:
        # The address that a source, given as JSON, names, or nothing if it names none.
        def address(source: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            return [] if not Utf8::valid(source)
            parsed_address(source.sview()) can Global{Read,Write}

        # Whether a record is of a package at a version.
        def names(record: view[u8], name: sview, version: sview) -> bool can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            Utf8::valid(record) and (parsed_names(record.sview(), name, version) can Global{Read,Write})

        # Why a record, given as JSON, cannot be installed exactly as written. Code by a path of this machine is only for an
        # index on it.
        def problem(record: view[u8], local: bool) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            return told(["package record: not UTF-8"][:]) if not Utf8::valid(record)
            parsed_problem(record.sview(), local) can Global{Read,Write}
