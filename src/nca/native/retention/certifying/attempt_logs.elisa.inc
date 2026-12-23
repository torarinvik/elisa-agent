"""
Decisions whose spent levels and refusals outlast the process, kept in an acquisition history (THEORY §20.17, §43.8). A crash
spends a level and never gives it out again. Needs `storage/records`.
"""
include "./acquisition.elisa.inc"
include "../refusal_history.elisa.inc"

# Where a decision is written down, and the attempt that it made.
struct LoggedAttempt:
    # The contract and all that its decision rests on, as `AttemptKeys::written` gives it.
    key: view[u8]
    attempt: mutable darray[u8]
    # Why the history could not be read or written, where the decision was stopped for it.
    failure: mutable RootError?

handler static HistoryLog(history: mutable AcquisitionHistory&, logged: mutable LoggedAttempt&) for AttemptLog:
    def reserve(decisions: i64) -> Reservation error[CertificationError]:
        catch AcquisitionHistories::attempted(history, logged.key):
            attempt:
                logged.attempt <- attempt.reference.clone()
                Reservation{decision: attempt.decision.i64(), logged: true}
            error reason: raise AttemptLogs::stopped(logged, reason)

    def refused(screen: FeasibilityScreen&) -> void error[CertificationError]:
        level: darray[u8] = FeasibilityScreens::level_text(screen.confidence, screen.last.decision)
        pairs: darray[u64] = [place.u64() for place in screen.last.pairs]
        finding: ScreenFinding = ScreenFinding{cases: screen.last.cases.usize(), pairs: pairs[:], threshold: screen.last.threshold.usize(), level: level.sview()}
        _ = |history, logged|
            catch AcquisitionHistories::remembered(history, logged.key, logged.attempt[:], finding):
                record: record.count
                error reason: raise AttemptLogs::stopped(logged, reason)

module AttemptLogs:
    public:
        def begun(key: view[u8]) -> LoggedAttempt can[Memory.Allocate]:
            LoggedAttempt{key: key, attempt: [], failure: null}

        # `CertifiedAcquirers::acquired` with the history: no case is drawn for a contract that it knows to be refused.
        def acquired(history: mutable AcquisitionHistory&, logged: mutable LoggedAttempt&, acquirer: mutable CertifiedAcquirer&, screen: mutable FeasibilityScreen&) -> Acquired error[CertificationError] can[Acquiring, Screening, Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return CertifiedAcquirers::refused_before(acquirer) if try knows(history, logged) can Global{Read,Write}
            can AttemptLog with HistoryLog(history, logged):
                return try CertifiedAcquirers::acquired(acquirer, screen)

        def knows(history: mutable AcquisitionHistory&, logged: mutable LoggedAttempt&) -> bool error[CertificationError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch (AcquisitionHistories::refuses(history, logged.key) can Global{Read,Write}):
                refuses: refuses
                error reason: raise stopped(logged, reason)

        def stopped(logged: mutable LoggedAttempt&, reason: RootError) -> CertificationError:
            logged.failure <- reason
            CertificationError.Stopped
