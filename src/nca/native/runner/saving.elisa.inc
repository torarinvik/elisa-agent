"""
The runner's records in the store. The host writes the configuration at address 0 of the
channel `configuration` and batch b at address b of `batches`. After batch b the runner writes,
in one transaction at clock b + 1, its results (magic `NCAO`) at address b of `results` and what
it has learned (magic `NCAS`) at address b + 1 of `learned`, which keeps only its latest page; a
run resumes after the batches the latest page counts as done.
"""

# What routing updates and the runner saves, as `NativeChooser` keeps it: the records of what
# each expert was paid, each exploring's allowance, what it gave up and how far it trusts each
# signal, and how often and when each expert was asked.
struct Learned:
    confirmed: darray[i64]
    paid: darray[f64]
    allowances: darray[f64]
    given_up: darray[f64]
    trust: darray[f64]
    taken: darray[i64]
    last: darray[i64]
    tally: darray[i64]
    usual: darray[f64]

# What the store held of a run: how many batches were done and what was learned by then.
struct Resumed:
    done: i64
    learned: Learned

# The latest page of a channel in a range of addresses, if there is one.
struct Found:
    address: i64
    bytes: darray[u8]

module Saving:
    public:
        # `NCAS` and `NCAO` read as little-endian numbers.
        const StateMagic: u32 = 0x5341434E
        const ResultsMagic: u32 = 0x4F41434E
        # The largest address a page may have.
        const LastAddress: i64 = 9223372036854775807

        def state_record(done: i64, learned: Learned&) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            requires done >= 0
            (Packing::header(StateMagic).integer(done).integers(learned.confirmed[0:learned.confirmed.count]).numbers(learned.paid[0:learned.paid.count])
                .numbers(learned.allowances[0:learned.allowances.count]).numbers(learned.given_up[0:learned.given_up.count]).numbers(learned.trust[0:learned.trust.count])
                .integers(learned.taken[0:learned.taken.count]).integers(learned.last[0:learned.last.count]).integers(learned.tally[0:learned.tally.count]).numbers(learned.usual[0:learned.usual.count]))

        # What a batch gave: what it spent, how many experts it asked and how many answers it
        # accepted, then each observation's choice, the length of its answer and the answers.
        def results_record(outcome: Outcome, choices: view[i64], lengths: view[i64], output: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            Packing::header(ResultsMagic).integer(outcome.spent).integer(outcome.attempts).integer(outcome.accepted).integers(choices).integers(lengths).text(output)

        def resumed(bytes: view[u8]) -> Resumed error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            done: Unpacking::Read[i64] = try Unpacking::integer_from(bytes, try Unpacking::header_from(bytes, StateMagic))
            raise RunnerError.Malformed if done.value < 0
            confirmed: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, done.next)
            paid: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, confirmed.next)
            allowances: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, paid.next)
            given_up: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, allowances.next)
            trust: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, given_up.next)
            taken: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, trust.next)
            last: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, taken.next)
            tally: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, last.next)
            usual: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, tally.next)
            try Unpacking::ended(bytes, usual.next)
            Resumed{done: done.value, learned: Learned{confirmed: confirmed.value, paid: paid.value, allowances: allowances.value, given_up: given_up.value, trust: trust.value, taken: taken.value, last: last.value, tally: tally.value, usual: usual.value}}

        # The latest page of `channel` from address `first` to `last`.
        def latest(store: cstr, channel: sview, first: i64, last: i64) -> Found? error[RunnerError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            requires first >= 0 and first <= last
            try read(store, channel, first, last, 3, 4096)

        # Write a batch's results and what was learned after it in one transaction.
        def saved(store: cstr, batch: i64, results: view[u8], state: view[u8]) -> void error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            requires batch >= 0
            frames: darray[JournalFrame] =
                answered: JournalChannel = JournalChannel{name: "results", expires: false, cutoff: 0, pages: [JournalPage{address: batch, encoded: results, keyed: false, key: results[0:0]}]}
                kept: JournalChannel = JournalChannel{name: "learned", expires: true, cutoff: batch + 1, pages: [JournalPage{address: batch + 1, encoded: state, keyed: false, key: state[0:0]}]}
                [JournalFrame{clock: batch + 1, channels: [answered, kept]}]
            catch PageJournal::write(store, frames):
                _:
                    pass
                error failure:
                    raise RunnerError.Store

    private:
        # Read the pages with room for `rows` of them and `room` bytes, and again with twice as
        # much while the room was too small.
        def read(store: cstr, channel: sview, first: i64, last: i64, rows: usize, room: usize) -> Found? error[RunnerError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            requires rows > 0 and rows % 3 == 0 and room > 0
            names: darray[sview] = [channel]
            ranges: i64[3] = [0, first, last]
            cells: mutable darray[i64] = [0 for _ in 0..<rows]
            payload: mutable darray[u8] = [0 for _ in 0..<room]
            catch PageJournal::read_into(store, &names, ranges[0:3], cells[0:cells.count], payload[0:payload.count]):
                result:
                    return null if result.rows == 0
                    final: usize = (3 * (result.rows - 1)).usize()
                    start: usize = cells[final - 1].usize() if result.rows > 1 else 0
                    Found{address: cells[final + 1], bytes: [byte for byte in payload[start:cells[final + 2].usize()]]}
                error failure:
                    raise RunnerError.Store if failure != PageJournalError.OutputCapacity or room > 1073741824
                    try read(store, channel, first, last, 2 * rows, 2 * room)
