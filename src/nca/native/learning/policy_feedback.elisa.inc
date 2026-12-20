include "./policy_versions.elisa.inc"
include "./delayed_feedback.elisa.inc"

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
                DelayedFeedback::Decision{lineage: origin.lineage, revision: issued.revision, bundle: issued.bundle,
                        route: action.route, dependencies: action.dependencies, chosen: action.chosen,
                        executed: action.executed, fallback: action.fallback}
            _ = try DelayedFeedback::record(window, decision) can Abort.Panic
            decision
