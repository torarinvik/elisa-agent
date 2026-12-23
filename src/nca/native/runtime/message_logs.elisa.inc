"""
What was said in a run and what it came from (`NCA.Workspace`). A message's number is its place in the order in which
messages were posted, and its name keeps it. It comes from messages posted before it, so the numbers rise from what was
given to what came of it, and a log is only ever cut back at its end.
"""
include "../caching/named_places.elisa.inc"
include "../planner/rows.elisa.inc"

error LogError:
    # The name belongs to another message.
    Taken
    # A message is to come from one that is not there.
    Unknown
    # The log is not that long.
    Position

struct MessageLog:
    names: mutable NamedPlaces
    parents: mutable NumberRows
    # What the experts asked in this log cost.
    spent: mutable f64

module MessageLogs:
    public:
        def none() -> MessageLog can[Memory.Allocate]:
            MessageLog{names: Places::none(), parents: Rows::empty(), spent: 0.0}

        def count(log: MessageLog&) -> i64:
            log.parents.ends.count.i64()

        # The number of a name, or below nought if there is no message of it.
        def of(log: MessageLog&, name: view[u8]) -> i64 can[Abort.Panic]:
            Places::of(&log.names, name)

        # Admits a message that comes from others, and gives its number.
        def posted(log: mutable MessageLog&, name: view[u8], parents: view[i64]) -> i64 error[LogError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise LogError.Taken if of(log, name) >= 0
            raise LogError.Unknown if any parent in parents where parent < 0 or parent >= count(log)
            Rows::add(&log.parents, parents)
            number: i64 = Places::entered(&log.names, name) can Global{Read,Write}
            assert number + 1 == count(log)
            number

        # Everything a message came from, however far back, and the message itself, in the order it was posted.
        def provenance(log: MessageLog&, number: i64) -> darray[i64] error[LogError] can[Memory.Allocate, Abort.Panic]:
            raise LogError.Unknown if number < 0 or number >= count(log)
            needed: darray[bool] =
                for back in 0..<number + 1 |needed: darray[bool] = [place == number for place in 0..<number + 1]| -> needed:
                    continue if not needed[number - back]
                    for parent in Rows::row(&log.parents, number - back) |needed|:
                        needed[parent] <- true
            [place.i64() for place, wanted in needed.enumerate() if wanted]

        # Forgets every message but the first `kept`.
        def cut(log: mutable MessageLog&, kept: i64) -> void error[LogError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise LogError.Position if kept < 0 or kept > count(log)
            for back in 1..<count(log) - kept + 1 |log, last: i64 = count(log)|:
                Places::left(&log.names, last - back) can Global{Read,Write}
            Rows::cut(&log.parents, kept)
