# One owner serializes arrivals. References name immutable records retained by
# that owner until the consumer has processed or explicitly expired each turn.
error FeedbackError:
    InvalidWindow
    Full
    Exhausted
    UnknownDecision
    AlreadySettled
    Pending
    UnknownPublication
    InvalidRange

module DelayedFeedback:
    public:
        struct Ticket:
            stream: u64
            sequence: u64

        struct Decision:
            publication: u64
            lineage: u64
            revision: u64
            bundle: u64
            route: u64
            dependencies: u64
            chosen: u64
            executed: u64
            fallback: bool

        struct Entry:
            ticket: Ticket
            decision: Decision
            outcome: u64?

        struct Window:
            stream: u64
            first: mutable u64
            next: mutable u64
            slots: mutable darray[Entry?]

        def opened(stream: u64, capacity: usize) -> Window error[FeedbackError] can[Memory.Allocate, Abort.Panic]:
            raise FeedbackError.InvalidWindow if stream == 0 or capacity == 0
            slots: darray[Entry?] = [null for _ in 0..<capacity]
            Window{stream: stream, first: 0, next: 0, slots: slots}

        def valid(window: Window&) -> bool:
            window.stream != 0 and window.slots.count > 0 and window.first <= window.next and window.next - window.first <= window.slots.count.u64()

        # A rejected operation leaves the caller's window available for retry.
        def record(window: mutable Window&, decision: Decision) -> Ticket error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            raise FeedbackError.Exhausted if window.next == 0xffffffffffffffff
            raise FeedbackError.Full if window.next - window.first >= window.slots.count.u64()
            ticket = Ticket{stream: window.stream, sequence: window.next}
            window.slots[(ticket.sequence % window.slots.count.u64()).usize()] <- Entry{ticket: ticket, decision: decision, outcome: null}
            window.next <- window.next + 1
            ticket

        def settle(window: mutable Window&, ticket: Ticket, outcome: u64) -> void error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            raise FeedbackError.UnknownDecision if:
                ticket.stream != window.stream or ticket.sequence < window.first
                ticket.sequence >= window.next
            index = (ticket.sequence % window.slots.count.u64()).usize()
            pending: Entry =
                slot: Entry? = window.slots[index]
                get slot else raise FeedbackError.UnknownDecision
            raise FeedbackError.InvalidWindow if pending.ticket.stream != ticket.stream or pending.ticket.sequence != ticket.sequence
            raise FeedbackError.AlreadySettled if pending.outcome != null
            window.slots[index] <- Entry{ticket: ticket, decision: pending.decision, outcome: outcome}

        # A missing head requires explicit expiry by its own ticket. Feedback
        # for later decisions stays queued until its predecessors are consumed.
        def peek(window: Window&, expire: Ticket? = null) -> Entry error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            raise FeedbackError.Pending if window.first == window.next
            head = try at_sequence(window.slots[:], window.stream, window.first) can Abort.Panic
            if expire is ticket:
                raise FeedbackError.UnknownDecision if ticket.stream != window.stream or ticket.sequence != window.first
                raise FeedbackError.AlreadySettled if head.outcome != null
            else:
                raise FeedbackError.Pending if head.outcome == null
            head

        def take(window: mutable Window&, expire: Ticket? = null) -> Entry error[FeedbackError] can[Abort.Panic]:
            head = try peek(window, expire) can Abort.Panic
            # Retire by sequence. The slot holds only IDs and is overwritten on reuse.
            window.first <- window.first + 1
            head

        # A refusal must leave the receiver ready to retry the same ticket.
        effect Delivery:
            def accept(ticket: Ticket, decision: Decision, outcome: u64) -> bool

        permission ReceiveFeedback:
            includes Delivery

        enum DeliveryStop:
            Drained
            Limit
            AwaitingOutcome
            Refused

        struct DeliveryReport:
            accepted: usize
            remaining: u64
            stop: DeliveryStop

        # Never probe a ticket beyond the budget. An empty window is known
        # from its cursors alone, even when the last acceptance hit the limit.
        def deliver_report(window: mutable Window&, limit: usize) -> DeliveryReport error[FeedbackError] can[Delivery, Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            try dispatch(window.slots[:], window.stream, window.next, &window.first, limit) can[Delivery, Abort.Panic]

        # Each learner owns its cursor. Reading does not retire entries.
        struct Reader:
            stream: u64
            next: mutable u64

        @inline(always)
        def read_ready(window: Window&, reader: mutable Reader&, limit: usize) -> DeliveryReport error[FeedbackError] can[Delivery, Abort.Panic]:
            try read_range(window, reader, window.next, limit) can[Delivery, Abort.Panic]

        # Never offer an outcome from the next interval, even if settled.
        def read_range(window: Window&, reader: mutable Reader&, stop: u64, limit: usize) -> DeliveryReport error[FeedbackError] can[Delivery, Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            try check_reader(window, reader.stream, reader.next)
            budget = try range_budget(reader.next, stop, limit)
            try dispatch(window.slots[:], window.stream, window.next, &reader.next, budget) can[Delivery, Abort.Panic]

        # Require the consumer's next ticket. A gap after expiry or a stale
        # retry must be resolved explicitly before offering another decision.
        def deliver_range(window: mutable Window&, expected: Ticket, stop: u64, limit: usize) -> DeliveryReport error[FeedbackError] can[Delivery, Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            raise FeedbackError.UnknownDecision if expected.stream != window.stream or expected.sequence != window.first
            budget = try range_budget(expected.sequence, stop, limit)
            try dispatch(window.slots[:], window.stream, window.next, &window.first, budget) can[Delivery, Abort.Panic]

        # The owner supplies every required reader. Validate the whole set
        # before offering anything, even when one reader has not advanced.
        def deliver_shared(window: mutable Window&, expected: Ticket, readers: view[Reader], stop: u64, limit: usize) -> DeliveryReport error[FeedbackError] can[Delivery, Abort.Panic]:
            frontier =
                earliest = try reader_frontier(window, readers) can Abort.Panic
                earliest if earliest < stop else stop
            try deliver_range(window, expected, frontier, limit) can[Delivery, Abort.Panic]

        # The result is valid only until the next change of owner state.
        def reader_frontier(window: Window&, readers: view[Reader]) -> u64 error[FeedbackError] can[Abort.Panic]:
            raise FeedbackError.InvalidWindow if not valid(window)
            raise FeedbackError.InvalidRange if readers.len == 0
            for reader in readers |earliest: u64 = window.next| -> earliest:
                try check_reader(window, reader.stream, reader.next)
                earliest <- reader.next if reader.next < earliest else earliest

        def deliver(window: mutable Window&, limit: usize) -> usize error[FeedbackError] can[Delivery, Abort.Panic]:
            report = try deliver_report(window, limit) can[Delivery, Abort.Panic]
            report.accepted

    private:
        @inline(always)
        def check_reader(window: Window&, stream: u64, cursor: u64) -> void error[FeedbackError]:
            raise FeedbackError.UnknownDecision if stream != window.stream or cursor < window.first or cursor > window.next

        @inline(always)
        def range_budget(first: u64, stop: u64, limit: usize) -> usize error[FeedbackError]:
            raise FeedbackError.InvalidRange if stop < first
            available = stop - first
            available.usize() if available < limit.u64() else limit

        def dispatch(slots: view[Entry?], stream: u64, stop: u64, cursor: mutable u64&, limit: usize) -> DeliveryReport error[FeedbackError] can[Delivery, Abort.Panic]:
            for count in 0..<limit:
                return DeliveryReport{accepted: count, remaining: 0, stop: DeliveryStop.Drained} if cursor == stop
                _ =
                    entry = try at_sequence(slots, stream, cursor) can Abort.Panic
                    outcome: u64 = get entry.outcome else return DeliveryReport{accepted: count, remaining: stop - cursor, stop: DeliveryStop.AwaitingOutcome}
                    return DeliveryReport{accepted: count, remaining: stop - cursor, stop: DeliveryStop.Refused} if not (Delivery.accept(entry.ticket, entry.decision, outcome) can Abort.Panic)
                cursor <- cursor + 1
            remaining = stop - cursor
            DeliveryReport{accepted: limit, remaining: remaining, stop: DeliveryStop.Drained if remaining == 0 else DeliveryStop.Limit}

        def at_sequence(slots: view[Entry?], stream: u64, sequence: u64) -> Entry error[FeedbackError] can[Abort.Panic]:
            head: Entry =
                slot: Entry? = slots[(sequence % slots.len.u64()).usize()]
                get slot else raise FeedbackError.InvalidWindow
            raise FeedbackError.InvalidWindow if head.ticket.stream != stream or head.ticket.sequence != sequence
            head
