include "../public/policy_versions.elisa"
include "../public/delayed_feedback.elisa"

# The serialized owner keeps one publication history per decision stream.
module PolicyFeedback:
    public:
        struct Origin:
            ticket: DelayedFeedback::Ticket
            lineage: u64
            publication: u64

        struct Action:
            route: u64
            dependencies: u64
            chosen: u64
            executed: u64
            fallback: bool

        # Resolve the reply actually used, even if a newer one is active.
        # Check the caller's decision identity before consuming a ring slot.
        def record(window: mutable DelayedFeedback::Window&, history: PolicyVersions::History&, origin: Origin, action: Action) -> DelayedFeedback::Decision error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.UnknownDecision if:
                origin.ticket.stream != window.stream
                origin.ticket.sequence != window.next
            decision =
                issued =
                    catch PolicyVersions::publication(history, origin.lineage, origin.publication) can Abort.Panic:
                        found: found
                        error _:
                            raise FeedbackError.UnknownPublication
                DelayedFeedback::Decision{publication: origin.publication, lineage: origin.lineage, revision: issued.revision, bundle: issued.bundle,
                        route: action.route, dependencies: action.dependencies, chosen: action.chosen,
                        executed: action.executed, fallback: action.fallback}
            _ = try DelayedFeedback::record(window, decision) can Abort.Panic
            decision

        # One caller-owned slot per decision. Keep the actual reply sequence
        # even when several replies carried the same policy revision.
        struct Snapshot[T]:
            origin: Origin
            revision: u64
            bundle: u64
            action: Action
            value: T

        def record_snapshot[T](window: mutable DelayedFeedback::Window&, history: PolicyVersions::History&, origin: Origin, action: Action, storage: mutable view[Snapshot[T]], value: T) -> DelayedFeedback::Decision error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if storage.len == 0 or storage.len != window.slots.count
            decision = try record(window, history, origin, action) can Abort.Panic
            storage[(origin.ticket.sequence % storage.len.u64()).usize()] <- Snapshot[T]{origin: origin,
                    revision: decision.revision, bundle: decision.bundle, action: action, value: value}
            decision

        # Read during delivery, or immediately after take before recording
        # another decision. A recycled slot cannot answer an older ticket.
        def snapshot_for[T](storage: view[Snapshot[T]], ticket: DelayedFeedback::Ticket, decision: DelayedFeedback::Decision) -> Snapshot[T] error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if storage.len == 0
            saved = storage[(ticket.sequence % storage.len.u64()).usize()]
            try check_identity(saved.origin, saved.revision, saved.bundle, saved.action, ticket, decision)
            saved

        struct Delivery[T]:
            entry: DelayedFeedback::Entry
            snapshot: Snapshot[T]

        # Validate both rings under the same serialized owner before retirement.
        def take_snapshot[T](window: mutable DelayedFeedback::Window&, storage: view[Snapshot[T]], expire: DelayedFeedback::Ticket? = null) -> Delivery[T] error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if storage.len != window.slots.count
            saved =
                head = try DelayedFeedback::peek(window, expire) can Abort.Panic
                try snapshot_for(storage, head.ticket, head.decision) can Abort.Panic
            entry = try DelayedFeedback::take(window, expire) can Abort.Panic
            Delivery[T]{entry: entry, snapshot: saved}

        # Retry the same settled ticket after every required learner advances.
        # This path never expires a pending outcome.
        def take_shared_snapshot[T](window: mutable DelayedFeedback::Window&, storage: view[Snapshot[T]], expected: DelayedFeedback::Ticket, readers: view[DelayedFeedback::Reader]) -> Delivery[T] error[FeedbackError] can[Abort.Panic]:
            _ =
                frontier = try DelayedFeedback::reader_frontier(window, readers) can Abort.Panic
                raise FeedbackError.UnknownDecision if expected.stream != window.stream or expected.sequence != window.first
                raise FeedbackError.Pending if frontier == window.first
            try take_snapshot(window, storage) can Abort.Panic

        # One serialized owner keeps the same private buffer for one lagging
        # learner. Its unread interval is [learner.next, window.first).
        def defer_snapshot[T](window: mutable DelayedFeedback::Window&, storage: view[Snapshot[T]], expected: DelayedFeedback::Ticket, readers: view[DelayedFeedback::Reader], learner: DelayedFeedback::Reader, deferred: mutable view[Delivery[T]]) -> void error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if deferred.len == 0
            raise FeedbackError.UnknownDecision if learner.stream != window.stream or learner.next > window.first
            raise FeedbackError.Full if window.first - learner.next >= deferred.len.u64()
            index = (window.first % deferred.len.u64()).usize()
            deferred[index] <- try take_shared_snapshot(window, storage, expected, readers) can Abort.Panic

        # Peek without advancing. The learner advances only after its update
        # succeeds, then switches to live reads when it reaches window.first.
        def deferred_snapshot[T](window: DelayedFeedback::Window&, learner: DelayedFeedback::Reader, deferred: view[Delivery[T]]) -> Delivery[T] error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if not DelayedFeedback::valid(window) or deferred.len == 0
            raise FeedbackError.UnknownDecision if learner.stream != window.stream or learner.next > window.first
            raise FeedbackError.Pending if learner.next == window.first
            raise FeedbackError.InvalidWindow if window.first - learner.next > deferred.len.u64()
            saved = deferred[(learner.next % deferred.len.u64()).usize()]
            raise FeedbackError.UnknownDecision if:
                saved.entry.ticket.stream != learner.stream or saved.entry.ticket.sequence != learner.next
                saved.entry.outcome == null
            try check_identity(saved.snapshot.origin, saved.snapshot.revision, saved.snapshot.bundle,
                    saved.snapshot.action, saved.entry.ticket, saved.entry.decision)
            saved

    private:
        @inline(always)
        def check_identity(origin: Origin, revision: u64, bundle: u64, action: Action, ticket: DelayedFeedback::Ticket, decision: DelayedFeedback::Decision) -> void error[FeedbackError]:
            raise FeedbackError.UnknownDecision if:
                ticket.stream == 0 or origin.ticket.stream != ticket.stream or origin.ticket.sequence != ticket.sequence
                origin.lineage != decision.lineage or origin.publication != decision.publication
                revision != decision.revision or bundle != decision.bundle
                action.route != decision.route or action.dependencies != decision.dependencies
                action.chosen != decision.chosen or action.executed != decision.executed
                action.fallback != decision.fallback
