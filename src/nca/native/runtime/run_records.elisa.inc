"""
What was said in many runs, one after another: the bytes of each message under its type, and what it came from. A message has the
number of its place among all. The names of types and the references of experts stand once each.
"""
include "../caching/named_places.elisa.inc"
include "./origins.elisa.inc"

const enum RecordedKind of i64:
    # The program gave it.
    Given = 0
    # An expert answered it, whose reference has the name `detail`.
    Expert = 1
    # The element at the place `detail`.
    Element = 2
    Collected = 3
    # What an expert with that reference gave to a question of its own, or to one of its slots.
    Question = 4

struct RecordedMessage:
    # The name of its type.
    type_name: i64
    kind: RecordedKind
    detail: i64
    # The number that this expert had in its kernel, or nought.
    expert: i64
    # How sure an expert was of its answer.
    confidence: f64?

struct RunRecord:
    names: mutable NamedPlaces
    messages: mutable darray[RecordedMessage]
    # The messages that each came from.
    parents: mutable NumberRows
    bytes: mutable darray[u8]
    # Where the bytes of each message end.
    ends: mutable darray[i64]
    calls: mutable i64
    cost: mutable f64
    # Of so many messages, the first, nobody kept what was said in the slots of the experts.
    unfilled: mutable i64

module RunRecords:
    public:
        def nothing() -> RunRecord can[Memory.Allocate]:
            RunRecord{names: Places::none(), messages: [], parents: Rows::empty(), bytes: [], ends: [], calls: 0, cost: 0.0, unfilled: 0}

        def count(record: RunRecord&) -> i64:
            record.messages.count.i64()

        def bytes[@storage](record: RunRecord& @storage, number: i64) -> view[u8] @storage can[Abort.Panic]:
            requires number >= 0 and number < count(record)
            record.bytes[start(record, number):record.ends[number]]

        # The number of a name, which it gets now if it has none.
        def named(record: mutable RunRecord&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            known: i64 = Places::of(&record.names, name)
            known if known >= 0 else (Places::entered(&record.names, name) can Global{Read,Write})

        # Adds a message that came from these, and gives its number.
        def added(record: mutable RunRecord&, message: RecordedMessage, bytes: view[u8], parents: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires all parent in parents where parent >= 0 and parent < count(record)
            record.messages.push(message)
            record.bytes.extend(bytes)
            record.ends.push(record.bytes.count.i64())
            Rows::add(&record.parents, parents)
            count(record) - 1

        def spent(record: mutable RunRecord&, calls: i64, cost: f64) -> void:
            record.calls <- record.calls + calls
            record.cost <- record.cost + cost

        # Forgets every message but the first `kept`.
        def cut(record: mutable RunRecord&, kept: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires kept >= 0 and kept <= count(record)
            record.bytes.resize(start(record, kept).usize())
            record.messages.resize(kept.usize())
            record.ends.resize(kept.usize())
            Rows::cut(&record.parents, kept)
            record.unfilled <- min(record.unfilled, kept)

        # Whether the parts belong together, for a record that was read from a file.
        def sound(record: RunRecord&) -> bool can[Abort.Panic]:
            return false if record.ends.count != record.messages.count or record.parents.ends.count != record.messages.count or record.calls < 0 or not (record.cost >= 0.0) or record.unfilled < 0 or record.unfilled > count(record)
            return false if not rising(record.ends[:], record.bytes.count.i64()) or not rising(record.parents.ends[:], record.parents.values.count.i64())
            all number in 0..<count(record) where message_sound(record, number)

    private:
        def start(record: RunRecord&, number: i64) -> i64 can[Abort.Panic]:
            0 if number == 0 else record.ends[number - 1]

        # Whether these ends never fall and the last is `total`.
        def rising(ends: view[i64], total: i64) -> bool can[Abort.Panic]:
            (all place in 0..<ends.len where ends[place] >= (0 if place == 0 else ends[place - 1])) and (0 if ends.len == 0 else ends[ends.len - 1]) == total

        def message_sound(record: RunRecord&, number: i64) -> bool can[Abort.Panic]:
            return false if not named_soundly(record.messages[number], Places::room(&record.names))
            all parent in Rows::row(&record.parents, number) where parent >= 0 and parent < number

        # Whether a message's names are among so many.
        def named_soundly(message: RecordedMessage, names: i64) -> bool:
            by_expert: bool = message.kind == RecordedKind.Expert or message.kind == RecordedKind.Question
            message.type_name >= 0 and message.type_name < names and message.detail >= 0 and message.expert >= 0 and (not by_expert or message.detail < names)
