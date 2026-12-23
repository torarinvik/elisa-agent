"""
The C interface of an acquirer's history, whose attempts and refusals are records of a channel that `records_open` made.

`history_open` makes a handle for the records of the type `kind` that `producer` writes to a channel. It reads up to
`entries` new records at once and knows as many refusals, those used last. A key is any bytes that stand for a contract
and all that its decision rests on, such as `history_key` makes. Give the handle back with `history_close`. Calls on one handle must not overlap.

`history_attempt` writes down an attempt before a case is drawn for it. `decision` receives how many records the channel
had taken before, which no two attempts share, so that each spends a level of its own even after a crash.
`history_remember` writes down that a screen refused the key, as the outcome of an `attempt`: `pairs` holds the places of
two of the `cases` for each contradiction, of which there are `threshold` or more, and `level` is what it spent, an exact
fraction such as `1/40`. Both give the reference of the record.

`history_refused` answers each key with 1 where its refusal stands and else 0, from one snapshot of the store. The keys
come one after another, with where each ends. It first reads up to one page of new records for each key. Status 248 says
that a record is not written as a history writes: the next call goes on behind it.

`history_known` gives the keys of the refusals that are known, the one used longest ago first, and where each ends, and
`history_place` how many there are, how many bytes their keys have, and the place of the last record that was read.
"""
include "../store_statuses.elisa.inc"
include "../handles.elisa.inc"
include "../../storage/records.elisa.inc"
include "../../retention/refusal_history.elisa.inc"

struct HeldHistory:
    memory: owned region
    state: mutable AcquisitionHistory @memory

module HistoryInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 162
        const Room: usize = 0x7fffffffffffffff
        const ReferenceBytes: usize = 71

        def held(path: cstr, channel: sview, kind: sview, producer: sview, entries: i64) -> HeldHistory can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            HeldHistory{memory: move memory, state: AcquisitionHistories::opened(path, channel, kind, producer, entries, Room, Room)}

        def given(reference: view[u8], output: mutable view[u8]) -> i32 can[Abort.Panic]:
            for place, byte in reference.enumerate() |output| -> Success:
                output[place] <- byte

        def attempted(held: HeldHistory&, key: view[u8], decision: mutable view[u64], reference: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch AcquisitionHistories::attempted(&held.state, key):
                made:
                    decision[0] <- made.decision
                    given(made.reference[:], reference)
                error reason: StoreStatuses::of(reason)

        def remembered(held: mutable HeldHistory&, key: view[u8], attempt: view[u8], finding: ScreenFinding, reference: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch AcquisitionHistories::remembered(&held.state, key, attempt, finding):
                made: given(made[:], reference)
                error reason: StoreStatuses::of(reason)

        def answered(held: mutable HeldHistory&, keys: view[view[u8]], answers: mutable view[u8]) -> i32 can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch (AcquisitionHistories::refused(&held.state, keys, answers) can Global{Read,Write}):
                _: Success
                error reason: StoreStatuses::of(reason)

        def counted(held: HeldHistory&, counts: mutable view[u64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            known: darray[darray[u8]] = RefusalIndexes::in_order(&held.state.refusals)
            for number, place in [known.count.u64(), (sum + key.count.u64() for key in known with sum: u64 = 0), held.state.position].enumerate() |counts| -> Success:
                counts[number] <- place

        def listed(held: HeldHistory&, keys: mutable view[u8], ends: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            known: darray[darray[u8]] = RefusalIndexes::in_order(&held.state.refusals)
            return Small if ends.len < known.count or keys.len < (sum + key.count for key in known with sum: usize = 0)
            for place, key in known.enumerate() |keys, ends, first: usize = 0| -> Success:
                for offset, byte in key.enumerate() |keys|:
                    keys[first + offset] <- byte
                first <- first + key.count
                ends[place] <- first.i64()

    public:
        def open(path: cstr, channel: view[u8], kind: view[u8], producer: view[u8], entries: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1 or entries < 1 or channel.len == 0 or producer.len == 0 or not Utf8::valid(producer) or not Manifests::canonical_type(kind.sview())
            Handles::settled[HeldHistory](held(path, channel.sview(), kind.sview(), producer.sview(), entries), handle)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HeldHistory](handle)

        def attempt(handle: uintptr, key: view[u8], decision: mutable view[u64], reference: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or decision.len != 1 or reference.len != ReferenceBytes
            attempted(Handles::at[HeldHistory](handle), key, decision, reference)

        def remember(handle: uintptr, key: view[u8], attempt: view[u8], cases: u64, pairs: view[u64], threshold: u64, level: view[u8], reference: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            finding: ScreenFinding = ScreenFinding{cases: cases.usize(), pairs: pairs, threshold: threshold.usize(), level: level.sview()}
            return Shape if handle == 0 or attempt.len != ReferenceBytes or reference.len != ReferenceBytes or not HistoryEntries::refuses(finding)
            remembered(Handles::at[HeldHistory](handle), key, attempt, finding, reference)

        def refused(handle: uintptr, keys: view[u8], ends: view[i64], answers: mutable view[u8]) -> i32 can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or answers.len != ends.len or not HistoryKeys::fit(keys, ends)
            asked: darray[view[u8]] = HistoryKeys::each(keys, ends)
            answered(Handles::at[HeldHistory](handle), asked[:], answers) can Global{Read,Write}

        def place(handle: uintptr, counts: mutable view[u64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or counts.len != 3
            counted(Handles::at[HeldHistory](handle), counts)

        def known(handle: uintptr, keys: mutable view[u8], ends: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            listed(Handles::at[HeldHistory](handle), keys, ends)

export fn elisa_agent_history_open(path: cstr, channel: view[u8], kind: view[u8], producer: view[u8], entries: i64, handle: mutable view[uintptr]) -> i32 = HistoryInterface::open
export fn elisa_agent_history_close(handle: uintptr) -> void = HistoryInterface::close
export fn elisa_agent_history_attempt(handle: uintptr, key: view[u8], decision: mutable view[u64], reference: mutable view[u8]) -> i32 = HistoryInterface::attempt
export fn elisa_agent_history_remember(handle: uintptr, key: view[u8], attempt: view[u8], cases: u64, pairs: view[u64], threshold: u64, level: view[u8], reference: mutable view[u8]) -> i32 = HistoryInterface::remember
export fn elisa_agent_history_refused(handle: uintptr, keys: view[u8], ends: view[i64], answers: mutable view[u8]) -> i32 = HistoryInterface::refused
export fn elisa_agent_history_place(handle: uintptr, counts: mutable view[u64]) -> i32 = HistoryInterface::place
export fn elisa_agent_history_known(handle: uintptr, keys: mutable view[u8], ends: mutable view[i64]) -> i32 = HistoryInterface::known
