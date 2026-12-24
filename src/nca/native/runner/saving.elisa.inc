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
    confirmed: mutable darray[i64]
    paid: mutable darray[f64]
    allowances: mutable darray[f64]
    given_up: mutable darray[f64]
    trust: mutable darray[f64]
    taken: mutable darray[i64]
    last: mutable darray[i64]
    tally: mutable darray[i64]
    usual: mutable darray[f64]

# What the store held of a run: how many batches were done and what was learned by then.
struct Resumed:
    done: i64
    learned: Learned

# The latest page of a channel in a range of addresses, if there is one.
struct Found:
    address: i64
    bytes: darray[u8]

# The runner's channels. The indexed store keeps each under this number in its page
# directory; the SQLite reference keeps each under a name.
const enum BatchChannel of u64:
    # The runner's configuration, at address 0.
    Configuration = 1
    # Each batch of requests, at its batch number.
    Batches = 2
    # Each batch's results, at its batch number.
    Results = 3
    # The learned checkpoint after each batch, one address past it.
    LearnedState = 4

module Saving:
    # Records are built with method calls on the bytes packed so far.
    using Packing

    public:
        # `NCAS` and `NCAO` read as little-endian numbers.
        const StateMagic: u32 = 0x5341434E
        const StateVersion: u32 = 2
        const ResultsMagic: u32 = 0x4F41434E
        # The largest address a page may have.
        const LastAddress: i64 = 9223372036854775807
        # The most bytes a page of the runner's channels may hold.
        const PageBudget: usize = 1073741824

        def state_record(done: i64, learned: Learned&, identity: view[u8]) -> darray[u8] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            requires done >= 0 and identity.len == 32
            raise RunnerError.State if learned.confirmed.count >= Packing::CountLimit or learned.paid.count >= Packing::CountLimit or learned.allowances.count >= Packing::CountLimit
            raise RunnerError.State if learned.given_up.count >= Packing::CountLimit or learned.trust.count >= Packing::CountLimit or learned.taken.count >= Packing::CountLimit
            raise RunnerError.State if learned.last.count >= Packing::CountLimit or learned.tally.count >= Packing::CountLimit or learned.usual.count >= Packing::CountLimit
            (Packing::header(StateMagic, StateVersion).integer(done).text(identity).integers(learned.confirmed[0:learned.confirmed.count]).numbers(learned.paid[0:learned.paid.count])
                .numbers(learned.allowances[0:learned.allowances.count]).numbers(learned.given_up[0:learned.given_up.count]).numbers(learned.trust[0:learned.trust.count])
                .integers(learned.taken[0:learned.taken.count]).integers(learned.last[0:learned.last.count]).integers(learned.tally[0:learned.tally.count]).numbers(learned.usual[0:learned.usual.count]))

        # What a batch gave: what it spent, how many experts it asked and how many answers it
        # accepted, then each observation's choice, the length of its answer and the answers.
        def results_record(outcome: Experts::Outcome, choices: view[i64], lengths: view[i64], output: view[u8]) -> darray[u8] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            raise RunnerError.Batch if choices.len >= Packing::CountLimit or lengths.len >= Packing::CountLimit or output.len >= Packing::CountLimit
            Packing::header(ResultsMagic).integer(outcome.spent).integer(outcome.attempts).integer(outcome.accepted).integers(choices).integers(lengths).text(output)

        def checked(page: Found&, configuration: RunnerConfiguration&, identity: view[u8]) -> Resumed error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            requires identity.len == 32
            state: Resumed = try resumed(page.bytes[0:page.bytes.count], identity)
            raise RunnerError.State if state.done != page.address or not Tables::fits(&state.learned, configuration)
            state

        def resumed(bytes: view[u8], identity: view[u8]) -> Resumed error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            requires identity.len == 32
            done, start =
                progress: Unpacking::Read[i64] = try Unpacking::integer_from(bytes, try Unpacking::header_from(bytes, StateMagic, StateVersion))
                raise RunnerError.Malformed if progress.value < 0
                saved: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, progress.next)
                raise RunnerError.Malformed if saved.value.len != identity.len
                raise RunnerError.State if any index in 0..<identity.len where saved.value[index] != identity[index]
                (progress.value, saved.next)
            confirmed: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, start)
            paid: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, confirmed.next)
            allowances: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, paid.next)
            given_up: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, allowances.next)
            trust: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, given_up.next)
            taken: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, trust.next)
            last: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, taken.next)
            tally: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, last.next)
            usual: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, tally.next)
            try Unpacking::ended(bytes, usual.next)
            Resumed{done: done, learned: Learned{confirmed: confirmed.value, paid: paid.value, allowances: allowances.value, given_up: given_up.value, trust: trust.value, taken: taken.value, last: last.value, tally: tally.value, usual: usual.value}}
