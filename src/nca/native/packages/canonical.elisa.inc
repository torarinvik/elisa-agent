"""
JSON in its canonical encoding (THEORY §28.1): the one spelling of a value that a digest names. Object keys
ascend without repeats, nothing stands between tokens, strings escape only what they must, whole numbers have no
sign on nought, and other numbers are the shortest that read back as the same double, spelled as Python does.

`CanonicalJson::read` accepts exactly these bytes, so equal values have equal bytes. The standard library's JSON
reader also accepts every other spelling and keeps no trace of which it saw, so it cannot tell.
"""
include "std:utf8.elisa"
include "std:elisacore_fmt_float.elisa"
include "std:elisacore_parse_float.elisa"

error CanonicalError:
    # The bytes are not JSON, or not its canonical spelling.
    Malformed
    # Values nest deeper than a reader follows.
    TooDeep

const enum JsonShape of i8:
    Null = 0
    Boolean = 1
    Whole = 2
    Real = 3
    Text = 4
    List = 5
    Object = 6

# One value: the bytes that spell it, and the place of the value after it and all it holds. An object holds its keys
# and values by turns.
struct JsonNode:
    shape: JsonShape
    start: usize
    end: usize
    next: usize

# A text and the values in it, each before those it holds.
struct JsonDocument:
    bytes: view[u8]
    nodes: darray[JsonNode]

module CanonicalJson:
    public:
        # The value that is the whole of `bytes`.
        def read(bytes: view[u8]) -> JsonDocument error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            document: JsonDocument =
                whole: Reading = try value_from(bytes, 0, 0, [])
                raise CanonicalError.Malformed if whole.at != bytes.len
                JsonDocument{bytes: bytes, nodes: whole.nodes}
            raise CanonicalError.Malformed if any place, node in document.nodes.enumerate() where node.shape == JsonShape.Object and not ordered(&document, place)
            document

        # The places of the values that the list or object at `place` holds.
        def held(document: JsonDocument&, place: usize) -> darray[usize] can[Abort.Panic, Memory.Allocate]:
            while next < document.nodes[place].next |places: mutable darray[usize] = [], next: mutable usize = place + 1| -> places:
                places.push(next)
                next <- document.nodes[next].next

        # The place of the value under `key` in the object at `place`, or null.
        def member(document: JsonDocument&, place: usize, key: sview) -> usize? can[Abort.Panic]:
            return null if document.nodes[place].shape != JsonShape.Object
            while next < document.nodes[place].next |next: mutable usize = place + 1|:
                return next + 1 if spelled(document, next) == key
                next <- document.nodes[next + 1].next
            null

        # What stands between the quotes of the string at `place`, escapes and all: equal strings are spelled equally.
        def spelled(document: JsonDocument&, place: usize) -> sview can[Abort.Panic]:
            document.bytes[document.nodes[place].start + 1:document.nodes[place].end - 1].sview()

        # The string at `place` with its escapes undone.
        def text(document: JsonDocument&, place: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            unescaped(document.bytes[document.nodes[place].start + 1:document.nodes[place].end - 1])

        # The number at `place`.
        def number(document: JsonDocument&, place: usize) -> f64 can[Abort.Panic, Memory.Allocate]:
            valued(document.bytes[document.nodes[place].start:document.nodes[place].end])

        # Whether each string at `places` comes strictly before the next, in the order of code points.
        def ascending(document: JsonDocument&, places: darray[usize]) -> bool can[Abort.Panic, Memory.Allocate]:
            all index in 1..<places.count where before(text(document, places[index - 1])[:], text(document, places[index])[:])

        # The spelling of `value` that Python's `repr` gives; empty for a number that is not finite.
        def shortest(value: f64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            decimal: F64Decimal = f64_shortest(value)
            return [] if decimal.kind != 0
            digits: darray[u8] = digits_of(decimal.digits, 1)
            placed(digits[:], decimal.negative, 1 if decimal.digits == 0 else digits.count.i64() + decimal.exponent.i64())

        def whole_digits(number: u64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            digits_of(number, 1)

        def add_whole(number: i64, text: mutable darray[u8]&) -> void can[Abort.Panic, Memory.Allocate]:
            text.push(Minus) if number < 0
            text.extend(whole_digits(number.u64() if number >= 0 else (-(number + 1)).u64() + 1)[:])

        # The whole number that `spelling` spells, or null where 64 bits do not hold it.
        def small(spelling: sview) -> i64? can[Abort.Panic]:
            negative: bool = spelling[0] == Minus
            # Below nought there is one number more than above it.
            for byte in spelling[(1 if negative else 0):] |below: mutable i64 = 0| -> small_of(below, negative):
                next: i64 = (byte - 48).i64()
                return null if below < (next - Largest - 1) / 10 or below * 10 < next - Largest - 1
                below <- below * 10 - next

        # Adds the escape of a quote, a backslash or a control character.
        def add_escape(byte: u8, text: mutable darray[u8]&) -> void can[Memory.Allocate]:
            text.push(Backslash)
            if byte >= 32:
                text.push(byte)
            elif letter(byte) != 0:
                text.push(letter(byte))
            else:
                text.extend("u00"[:])
                text.push(hexadecimal(byte / 16))
                text.push(hexadecimal(byte % 16))

        # Adds a string in its quotes. `characters` are UTF-8.
        def add_quoted(characters: view[u8], text: mutable darray[u8]&) -> void can[Memory.Allocate]:
            text.push(Quote)
            for byte in characters |text|:
                if byte < 32 or byte == Quote or byte == Backslash:
                    add_escape(byte, text)
                else:
                    text.push(byte)
            text.push(Quote)

        # Adds the name of an object's next field, after a comma where it is not the first.
        def add_key(name: sview, text: mutable darray[u8]&) -> void can[Abort.Panic, Memory.Allocate]:
            text.push(Comma) if text[text.count - 1] != OpenObject
            add_quoted(name[:], text)
            text.push(Colon)

        def hexadecimal(digit: u8) -> u8:
            48 + digit if digit < 10 else 87 + digit

        # A lower-case hexadecimal digit's value, or -1.
        def nibble(byte: u8) -> i32:
            return byte.i32() - 48 if digit(byte)
            byte.i32() - 87 if byte >= 97 and byte <= 102 else -1

        # Whether one text comes strictly before another: the order of UTF-8 bytes is that of code points.
        def before(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            for index, byte in left.enumerate():
                return false if index >= right.len
                return byte < right[index] if byte != right[index]
            left.len < right.len

    private:
        # Reading descends once per level, so depth is host stack.
        const Deepest: usize = 256
        # Python reads no whole number with more digits.
        const LongestWhole: usize = 4300
        const Largest: i64 = 9223372036854775807

        const Quote: u8 = 34
        const Comma: u8 = 44
        const Plus: u8 = 43
        const Minus: u8 = 45
        const Dot: u8 = 46
        const Colon: u8 = 58
        const OpenList: u8 = 91
        const Backslash: u8 = 92
        const CloseList: u8 = 93
        const Exponent: u8 = 101
        const OpenObject: u8 = 123
        const CloseObject: u8 = 125

        def byte_at(bytes: view[u8], at: usize) -> u8 error[CanonicalError] can[Abort.Panic]:
            raise CanonicalError.Malformed if at >= bytes.len
            bytes[at]

        def digit(byte: u8) -> bool:
            byte >= 48 and byte <= 57

        # The values read so far, and where the next byte to read is.
        struct Reading:
            nodes: mutable darray[JsonNode]
            at: usize

        # Adds the value that starts at `at`, and what it holds, to `nodes`.
        def value_from(bytes: view[u8], at: usize, depth: usize, nodes: mutable darray[JsonNode]) -> Reading error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            raise CanonicalError.TooDeep if depth > Deepest
            first: u8 = try byte_at(bytes, at)
            if first == OpenObject or first == OpenList:
                try holder_from(bytes, at, depth, JsonShape.Object if first == OpenObject else JsonShape.List, nodes)
            else:
                try plain_from(bytes, at, nodes)

        # The same for a list or an object, whose node waits for its end while what it holds is read.
        def holder_from(bytes: view[u8], at: usize, depth: usize, shape: JsonShape, nodes: mutable darray[JsonNode]) -> Reading error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            place: usize = nodes.count
            nodes <- nodes.push(JsonNode{shape: shape, start: at, end: at, next: place + 1})
            closed(try items_from(bytes, at + 1, depth, shape == JsonShape.Object, nodes), place)

        # `read` once the node at `place` holds every node after it.
        def closed(read: mutable Reading, place: usize) -> Reading can[Abort.Panic]:
            read.nodes[place] <- JsonNode{shape: read.nodes[place].shape, start: read.nodes[place].start, end: read.at, next: read.nodes.count}
            read

        def items_from(bytes: view[u8], at: usize, depth: usize, object: bool, nodes: darray[JsonNode]) -> Reading error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            close: u8 = CloseObject if object else CloseList
            return Reading{nodes: nodes, at: at + 1} if (try byte_at(bytes, at)) == close
            while true |read: mutable Reading = Reading{nodes: nodes, at: at}| -> read:
                read <- try item_from(bytes, read, depth + 1, object)
                separator: u8 = try byte_at(bytes, read.at)
                raise CanonicalError.Malformed if separator != Comma and separator != close
                read <- Reading{nodes: read.nodes, at: read.at + 1}
                break if separator == close

        # One item of a list, or a key and its value.
        def item_from(bytes: view[u8], read: Reading, depth: usize, object: bool) -> Reading error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            return try value_from(bytes, read.at, depth, read.nodes) if not object
            raise CanonicalError.Malformed if (try byte_at(bytes, read.at)) != Quote
            key: Reading = try value_from(bytes, read.at, depth, read.nodes)
            raise CanonicalError.Malformed if (try byte_at(bytes, key.at)) != Colon
            try value_from(bytes, key.at + 1, depth, key.nodes)

        def plain_from(bytes: view[u8], at: usize, nodes: mutable darray[JsonNode]) -> Reading error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            shape, end = try plain(bytes, at, bytes[at])
            nodes <- nodes.push(JsonNode{shape: shape, start: at, end: end, next: nodes.count + 1})
            Reading{nodes: nodes, at: end}

        def plain(bytes: view[u8], at: usize, first: u8) -> (shape: JsonShape, end: usize) error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            return (JsonShape.Text, try string_from(bytes, at + 1)) if first == Quote
            return try number_from(bytes, at) if first == Minus or digit(first)
            try word_from(bytes, at)

        # Whether the keys of the object at `place` ascend.
        def ordered(document: JsonDocument&, place: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            ascending(document, [child for index, child in held(document, place).enumerate() if index % 2 == 0])

        # Where the string whose first byte is at `at` ends, past its closing quote.
        def string_from(bytes: view[u8], at: usize) -> usize error[CanonicalError] can[Abort.Panic]:
            end: usize = while (try byte_at(bytes, next)) != Quote |next: mutable usize = at| -> next:
                raise CanonicalError.Malformed if bytes[next] < 32
                next <- next + (try escape_length(bytes, next) if bytes[next] == Backslash else 1)
            raise CanonicalError.Malformed if not Utf8::valid(bytes[at:end])
            end + 1

        # The length of the escape at `at`: two bytes, or six for a control character without a letter of its own.
        def escape_length(bytes: view[u8], at: usize) -> usize error[CanonicalError] can[Abort.Panic]:
            return 2 if plainly_escaped(try byte_at(bytes, at + 1))
            raise CanonicalError.Malformed if bytes.len - at < 6 or not numbered(bytes[at + 1:at + 6])
            6

        def plainly_escaped(letter: u8) -> bool:
            letter == Quote or letter == Backslash or lettered(letter) != 0

        # Whether `escape` is `u00` and the number of a control character without a letter.
        def numbered(escape: view[u8]) -> bool can[Abort.Panic]:
            return false if escape[0:3].sview() != "u00" or nibble(escape[3]) < 0 or nibble(escape[4]) < 0
            control: i32 = nibble(escape[3]) * 16 + nibble(escape[4])
            control < 32 and not ((control >= 8 and control <= 10) or control == 12 or control == 13)

        # The control character an escape's letter stands for, or nought.
        def lettered(letter: u8) -> u8:
            match letter:
                98: 8
                102: 12
                110: 10
                114: 13
                116: 9
                _: 0

        # The letter that escapes a control character, or nought where it has none.
        def letter(byte: u8) -> u8:
            match byte:
                8: 98
                9: 116
                10: 110
                12: 102
                13: 114
                _: 0

        # A number by its opposite, or by itself where it is negative.
        def small_of(below: i64, negative: bool) -> i64?:
            return below if negative
            null if below < -Largest else -below

        def unescaped(spelling: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            while at < spelling.len |bytes: mutable darray[u8] = [], at: mutable usize = 0| -> bytes:
                if spelling[at] != Backslash:
                    bytes.push(spelling[at])
                    at <- at + 1
                elif spelling[at + 1] == 117:
                    bytes.push((nibble(spelling[at + 4]) * 16 + nibble(spelling[at + 5])).u8())
                    at <- at + 6
                else:
                    bytes.push(lettered(spelling[at + 1]) if lettered(spelling[at + 1]) != 0 else spelling[at + 1])
                    at <- at + 2

        def word_from(bytes: view[u8], at: usize) -> (shape: JsonShape, end: usize) error[CanonicalError] can[Abort.Panic]:
            return (JsonShape.Null, at + 4) if stands(bytes, at, "null")
            return (JsonShape.Boolean, at + 4) if stands(bytes, at, "true")
            return (JsonShape.Boolean, at + 5) if stands(bytes, at, "false")
            raise CanonicalError.Malformed

        def stands(bytes: view[u8], at: usize, word: sview) -> bool can[Abort.Panic]:
            bytes.len - at >= word.len.usize() and bytes[at:at + word.len.usize()].sview() == word

        def number_from(bytes: view[u8], at: usize) -> (shape: JsonShape, end: usize) error[CanonicalError] can[Abort.Panic, Memory.Allocate]:
            end: usize = while next < bytes.len and numeric(bytes[next]) |next: mutable usize = at| -> next:
                next <- next + 1
            shape: JsonShape = JsonShape.Whole if whole(bytes[at:end]) else JsonShape.Real
            raise CanonicalError.Malformed if shape == JsonShape.Real and shortest(valued(bytes[at:end]))[:].sview() != bytes[at:end].sview()
            (shape, end)

        # What a number may be spelled with.
        def numeric(byte: u8) -> bool:
            digit(byte) or byte == Minus or byte == Dot or byte == Exponent or byte == Plus

        def whole(spelling: view[u8]) -> bool can[Abort.Panic]:
            digits: view[u8] = spelling[1:] if spelling[0] == Minus else spelling
            return false if digits.len == 0 or digits.len > LongestWhole
            return spelling.len == 1 if digits[0] == 48
            all byte in digits where digit(byte)

        def valued(spelling: view[u8]) -> f64 can[Abort.Panic, Memory.Allocate]:
            f64_parse(spelling.sview()).value

        # Nought, a dot and `digits`, times ten to the `point`.
        def placed(digits: view[u8], negative: bool, point: i64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            spelling: mutable darray[u8] = []
            spelling <- spelling.push(Minus) if negative
            if point > -4 and point <= 0:
                spelling.extend("0."[:])
                spelling.extend([48 for _ in point..<0])
                spelling.extend(digits)
            elif point > 0 and point <= 16:
                whole: usize = point.usize() if point.usize() < digits.len else digits.len
                spelling.extend(digits[0:whole])
                spelling.extend([48 for _ in digits.len.i64()..<point])
                spelling.extend("."[:] if whole < digits.len else ".0"[:])
                spelling.extend(digits[whole:])
            else:
                spelling.extend(digits[0:1])
                spelling.extend("."[:]) if digits.len > 1
                spelling.extend(digits[1:])
                spelling.extend("e-"[:] if point < 1 else "e+"[:])
                spelling.extend(digits_of((1 - point if point < 1 else point - 1).u64(), 2)[:])
            spelling

        # The decimal digits of `number`, with noughts in front up to `least` of them.
        def digits_of(number: u64, least: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            count: usize = f64_fmt_digit_count(number) if f64_fmt_digit_count(number) > least else least
            [(48 + number / power_of_ten(count - 1 - place) % 10).u8() for place in 0..<count]

        def power_of_ten(exponent: usize) -> u64:
            (power * 10 for _ in 0..<exponent with power: u64 = 1)
