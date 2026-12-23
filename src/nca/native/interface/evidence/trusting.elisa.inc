"""The C interface of learning whom to believe (THEORY §76.17), which `asking_books.elisa.inc` describes."""
include "../../asking/inquiring.elisa.inc"
include "../handles.elisa.inc"

module TrustInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def believing(reason: TrustError) -> i32:
            Shape if reason == TrustError.Shape else 46

        def heard(unsure: mutable UnsureInquiry&, trust: mutable TrustBook&, said: SourceWords, by_namer: bool, chances: mutable view[f64]) -> void error[TrustError] can[Memory.Allocate, Abort.Panic]:
            found: darray[f64] = try UnsureInquiries::heard(unsure, trust, said, by_namer)
            for at, chance in found.enumerate() |chances|:
                chances[at] <- chance

    public:
        def open(namer: i64, believed: f64, start: f64, pull: f64, every: i64, coin: f64, seed: u64, trust: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if trust.len != 1
            catch TrustBooks::opened(TrustRule{namer: namer, believed: believed, start: start, pull: pull, every: every, coin: coin, steps: 25, tolerance: 0.000001}, seed):
                opened: Handles::settled[TrustBook](opened, trust)
                error reason: believing(reason)

        def close(trust: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[TrustBook](trust)

        # 1 where the coin chose the inquiry that begins, else 0.
        def toss(trust: uintptr) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return 0 if trust == 0
            1 if TrustBooks::tossed(Handles::at[TrustBook](trust)) else 0

        def weight(trust: uintptr, source: i64) -> f64 can[Abort.Panic, Unsafe.PointerCast]:
            return 0.0 if trust == 0
            TrustBooks::weight(Handles::at[TrustBook](trust), source)

        def note(trust: uintptr, sources: view[i64], words: view[f64], answers: u64, named: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if trust == 0
            catch TrustBooks::note(Handles::at[TrustBook](trust), SourceWords{sources: sources, words: words, answers: answers.usize()}, named):
                _: Success
                error reason: believing(reason)

        def hear(unsure: uintptr, trust: uintptr, sources: view[i64], words: view[f64], by_namer: bool, chances: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if unsure == 0 or trust == 0
            catch heard(Handles::at[UnsureInquiry](unsure), Handles::at[TrustBook](trust), SourceWords{sources: sources, words: words, answers: chances.len}, by_namer, chances):
                _: Success
                error reason: believing(reason)

export fn elisa_agent_trust_open(namer: i64, believed: f64, start: f64, pull: f64, every: i64, coin: f64, seed: u64, trust: mutable view[uintptr]) -> i32 = TrustInterface::open
export fn elisa_agent_trust_close(trust: uintptr) -> void = TrustInterface::close
export fn elisa_agent_trust_toss(trust: uintptr) -> i32 = TrustInterface::toss
export fn elisa_agent_trust_weight(trust: uintptr, source: i64) -> f64 = TrustInterface::weight
export fn elisa_agent_trust_note(trust: uintptr, sources: view[i64], words: view[f64], answers: u64, named: i64) -> i32 = TrustInterface::note
export fn elisa_agent_unsure_hear(unsure: uintptr, trust: uintptr, sources: view[i64], words: view[f64], by_namer: bool, chances: mutable view[f64]) -> i32 = TrustInterface::hear
