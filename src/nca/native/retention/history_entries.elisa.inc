"""
What the records of an acquisition history say, as JSON with its names in order: an attempt at a contract, which a nonce
tells from every other, or the refusal of one, with the evidence of the screen that refused it. Needs `storage/records`.
"""
include "std:elisacore_json.elisa"
include "std:utf8.elisa"

# What a screen found among fresh cases: pairs of them that no expert can both serve.
struct ScreenFinding:
    cases: usize
    # The places of the two cases of each pair, one pair after another.
    pairs: view[u64]
    # How many pairs refuse a contract, and the level this spends, an exact fraction such as `1/40`.
    threshold: usize
    level: sview

enum HistoryWord:
    # A record of others, or an attempt.
    Passed
    Refused(key: darray[u8])
    Unreadable

struct HistoryEvent:
    position: u64
    reference: darray[u8]
    word: HistoryWord

module HistoryEntries:
    public:
        def digits(number: u64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            count: usize = f64_fmt_digit_count(number)
            [(48 + number / (power * 10 for _ in (place + 1)..<count with power: u64 = 1) % 10).u8() for place in 0..<count]

        # Whether a text has nothing but digits and strokes, as an exact fraction has.
        def is_fraction(text: sview) -> bool can[Abort.Panic]:
            all byte in text where (byte >= '0' and byte <= '9') or byte == '/'

        def attempt(key: view[u8], nonce: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            text: mutable darray[u8] = "{\"key\":\""[:].clone()
            text.extend(RecordCodec::hexadecimal(key)[:])
            text.extend("\",\"kind\":\"attempt\",\"nonce\":\""[:])
            text.extend(RecordCodec::hexadecimal(nonce)[:])
            text.extend("\"}"[:])
            text

        # Whether there are pairs enough, each of two of the cases, and the level is written in digits.
        def refuses(finding: ScreenFinding) -> bool can[Abort.Panic]:
            finding.pairs.len % 2 == 0 and finding.pairs.len / 2 >= finding.threshold and finding.level.len != 0 and (all place in finding.pairs where place < finding.cases.u64()) and is_fraction(finding.level)

        def refusal(key: view[u8], finding: ScreenFinding) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            requires refuses(finding)
            text: mutable darray[u8] = "{\"cases\":"[:].clone()
            text.extend(digits(finding.cases.u64())[:])
            text.extend(",\"key\":\""[:])
            text.extend(RecordCodec::hexadecimal(key)[:])
            text.extend("\",\"kind\":\"refusal\",\"level\":\""[:])
            text.extend(finding.level[:])
            text.extend("\",\"pairs\":["[:])
            for index, place in finding.pairs.enumerate() |text|:
                text.extend(("[" if index == 0 else ",[" if index % 2 == 0 else ",")[:])
                text.extend(digits(place)[:])
                text.extend("]"[:]) if index % 2 == 1
            text.extend("],\"threshold\":"[:])
            text.extend(digits(finding.threshold.u64())[:])
            text.extend("}"[:])
            text

        # What a page of records says, in their order, up to the first that cannot be read.
        def events(rows: darray[ReplayPayload]&) -> darray[HistoryEvent] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Unsafe.PointerCast, Memory.Allocate, Abort.Panic]:
            for row in rows |events: mutable darray[HistoryEvent] = []| -> events:
                word: HistoryWord = (word_of(row.payload[:]) can Global{Read,Write}) if row.matched else HistoryWord.Passed
                events.push(HistoryEvent{position: row.position, reference: row.reference, word: word})
                break if word is HistoryWord.Unreadable

    private:
        # The last member of the name, which counts where a name is given twice.
        def last_member[@r](root: JsonValueHandle[r], name: sview) -> JsonValueHandle[r]:
            for offset in 0..<count |count = json_handle_object_len(root)|:
                index = count - 1 - offset
                candidate: sview = try json_handle_key_at(root, index) else ""
                return (try json_handle_value_at(root, index) else json_handle_null(root)) if candidate == name
            json_handle_null(root)

        # The document is parsed in the region of the result, which is that of the page.
        def word_of[@r](payload: view[u8]) -> HistoryWord @r can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Unsafe.PointerCast, Memory.Allocate, Abort.Panic]:
            return HistoryWord.Unreadable if (any byte in payload where byte >= 128) and not Utf8::valid(payload)
            key: darray[u8] =
                digits: sview =
                    root: JsonValueHandle[r] =
                        document: JsonParseResult[r] = json_parse_checked[r](payload.sview()) can Global{Read,Write}
                        return HistoryWord.Unreadable if document.code != JsonErrorCode.OK
                        json_handle_from_result(document)
                    return HistoryWord.Unreadable if not json_handle_is_object(root)
                    _ =
                        kind: sview = try json_handle_as_string(last_member(root, "kind")) else ""
                        return HistoryWord.Passed if kind != "refusal"
                    try json_handle_as_string(last_member(root, "key")) else return HistoryWord.Unreadable
                get RecordCodec::from_hexadecimal(digits) else return HistoryWord.Unreadable
            HistoryWord.Refused(key)
