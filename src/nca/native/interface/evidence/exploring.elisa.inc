"""
The C interface of exploring on an allowance (THEORY §87.2, `choosing/`).

`allowance_open` takes six terms: what the allowance grows by at each choice, the most it holds, how far a signal is trusted at
least, how fast trust follows what was paid, from above nought to one, what the allowance starts with, and how far each of the
`signals` is trusted at first. None is below nought.

`allowance_propose` ranks actions, and `offers` has a row for each: its usefulness, the knowledge it adds to each of the
`opportunities` to come, its cost, its risk and the harm. Of an action whose risk is within `limit` it asks

    int64_t doubt(uintptr_t context, int64_t action, int64_t signal, double *told)

how strongly each signal says that its estimate is in doubt, from nought to one, and an answer below 0 ends the call with
status 202. `place` gets the action to take, or -1 where none is within the limit, `worths` what it is worth and what is given
up for it, and `shares` how much of what spoke for it each signal said. Nothing is paid before `allowance_commit`, whose
status 200 says that the allowance no longer covers it. `allowance_pay` says what the action turned out to be worth.
`allowance_state` gives what is left, what was given up in all and how far each signal is trusted.
"""
include "../../choosing/asked.elisa.inc"
include "../handles.elisa.inc"

struct HostAllowance:
    memory: owned region
    state: mutable AllowanceBook @memory

module AllowanceInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Uncovered: i32 = 200
        const Stopped: i32 = 202
        const Columns: usize = 5
        const Terms: usize = 6

        handler static CalledSignals(entry: void&, context: uintptr) for SignalCaller:
            def doubt(action: i64, signal: i64, told: mutable f64&) -> i64:
                entry.call_as[fn(uintptr, i64, i64, mutable f64&) -> i64](context, action, signal, told) can[Unsafe.PointerCast]

        def finite_from_nought(values: view[f64]) -> bool:
            not (any value in values where not (value >= 0.0) or value - value != 0.0)

        def opened(terms: view[f64], signals: usize) -> HostAllowance can[Memory.Allocate, Abort.Panic]:
            requires terms.len == Terms
            region memory(4096)
            HostAllowance{memory: move memory, state: Allowances::empty(AllowanceTerms{rate: terms[0], cap: terms[1], floor: terms[2], pace: terms[3]}, terms[4], terms[5], signals)}

        def read(rows: view[f64]) -> darray[ActionOffer] can[Memory.Allocate, Abort.Panic]:
            requires rows.len % Columns == 0
            [ActionOffer{usefulness: rows[Columns * place], knowledge: rows[Columns * place + 1], cost: rows[Columns * place + 2], risk: rows[Columns * place + 3], harm: rows[Columns * place + 4]} for place in 0..<rows.len / Columns]

        def signalled(worths: view[f64?], signals: i64, doubt: void&, context: uintptr) -> darray[f64] error[AskedError] can[Memory.Allocate, Unsafe.PointerCast]:
            can SignalCaller with CalledSignals(doubt, context):
                return try AskedChoices::signalled(worths, signals)

        def told(choice: ActionChoice&, place: mutable view[i64], worths: mutable view[f64], shares: mutable view[f64]) -> i32 can[Abort.Panic]:
            place[0] <- choice.place
            worths[0] <- choice.worth
            worths[1] <- choice.gap
            for signal in 0..<shares.len |shares| -> Success:
                shares[signal] <- choice.shares[signal] if signal < choice.shares.count else 0.0

        def proposed(book: AllowanceBook&, rows: view[f64], opportunities: f64, limit: f64, doubt: void&, context: uintptr, place: mutable view[i64], worths: mutable view[f64], shares: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if shares.len != book.trust.count
            weighed: darray[f64?] =
                offers: darray[ActionOffer] = read(rows)
                ActionOffers::worths_by(offers[:], WeighingRule{opportunities: opportunities, risk_limit: limit})
            catch signalled(weighed[:], book.trust.count.i64(), doubt, context):
                said:
                    choice: ActionChoice = Allowances::proposed(book, weighed[:], said[:])
                    told(&choice, place, worths, shares)
                error _: Stopped

        def committed(book: mutable AllowanceBook&, gap: f64) -> i32:
            return Uncovered if not Allowances::covers(book, gap)
            Allowances::committed(book, gap)
            Success

        def paid(book: mutable AllowanceBook&, gap: f64, estimate: f64, shares: view[f64], payment: f64) -> i32 can[Abort.Panic]:
            return Shape if shares.len != book.trust.count
            Allowances::paid(book, gap, estimate, shares, payment)
            Success

        def described(book: AllowanceBook&, left: mutable view[f64], trust: mutable view[f64]) -> i32 can[Abort.Panic]:
            return Shape if left.len != 2 or trust.len != book.trust.count
            left[0] <- book.allowance
            left[1] <- book.given_up
            for signal, trusted in book.trust.enumerate() |trust| -> Success:
                trust[signal] <- trusted

    public:
        def open(terms: view[f64], signals: u64, allowance: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if allowance.len != 1 or terms.len != Terms or not finite_from_nought(terms)
            return Shape if terms[3] <= 0.0 or terms[3] > 1.0
            Handles::settled[HostAllowance](opened(terms, signals.usize()), allowance)

        def close(allowance: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HostAllowance](allowance)

        def propose(allowance: uintptr, offers: view[f64], opportunities: f64, limit: f64, doubt: uintptr, context: uintptr, place: mutable view[i64], worths: mutable view[f64], shares: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if allowance == 0 or doubt == 0 or offers.len % Columns != 0 or place.len != 1 or worths.len != 2
            proposed(&Handles::at[HostAllowance](allowance).state, offers, opportunities, limit, (doubt.cast[void&] can Unsafe.PointerCast), context, place, worths, shares)

        def commit(allowance: uintptr, gap: f64) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            Shape if allowance == 0 else committed(&Handles::at[HostAllowance](allowance).state, gap)

        def pay(allowance: uintptr, gap: f64, estimate: f64, shares: view[f64], payment: f64) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            Shape if allowance == 0 else paid(&Handles::at[HostAllowance](allowance).state, gap, estimate, shares, payment)

        def state(allowance: uintptr, left: mutable view[f64], trust: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            Shape if allowance == 0 else described(&Handles::at[HostAllowance](allowance).state, left, trust)

export fn elisa_agent_allowance_open(terms: view[f64], signals: u64, allowance: mutable view[uintptr]) -> i32 = AllowanceInterface::open
export fn elisa_agent_allowance_close(allowance: uintptr) -> void = AllowanceInterface::close
export fn elisa_agent_allowance_propose(allowance: uintptr, offers: view[f64], opportunities: f64, limit: f64, doubt: uintptr, context: uintptr, place: mutable view[i64], worths: mutable view[f64], shares: mutable view[f64]) -> i32 = AllowanceInterface::propose
export fn elisa_agent_allowance_commit(allowance: uintptr, gap: f64) -> i32 = AllowanceInterface::commit
export fn elisa_agent_allowance_pay(allowance: uintptr, gap: f64, estimate: f64, shares: view[f64], payment: f64) -> i32 = AllowanceInterface::pay
export fn elisa_agent_allowance_state(allowance: uintptr, left: mutable view[f64], trust: mutable view[f64]) -> i32 = AllowanceInterface::state
