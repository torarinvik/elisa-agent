# A single owner advances a bounded sequence of predicted states. The caller
# owns the payload and gives equal dependencies equal immutable identities.
module RollingPrefix:
    public:
        struct Snapshot:
            stream: u64
            revision: u64
            route: u64
            dependency: u64
            sequence: u64

        struct Saved:
            snapshot: Snapshot
            count: usize

        struct Work:
            retained: usize
            extend_by: usize

        # The saved snapshot describes the next observation expected by the
        # suspended computation. Consumption drops the matched first step.
        def schedule(saved: Saved?, observed: Snapshot, limit: usize, budget: usize) -> Work:
            retained: usize =
                if saved is previous:
                    remaining = reusable(previous, observed)
                    limit if remaining > limit else remaining
                else:
                    0
            available = limit - retained
            Work{retained: retained, extend_by: budget if budget < available else available}

        # Storage starts with the consumed prediction and may have spare
        # capacity. Reject truncated replies even if the requested suffix fits.
        def resume[T](saved: Saved?, observed: Snapshot, storage: view[T], limit: usize) -> view[T] can[Abort.Panic]:
            if saved is previous:
                return storage[:0] if previous.count > storage.len
            retained = schedule(saved, observed, limit, 0).retained
            storage[:0] if retained == 0 else storage[1:1 + retained]

    private:
        def reusable(previous: Saved, observed: Snapshot) -> usize:
            return 0 if:
                previous.count == 0 or observed.stream == 0 or observed.revision == 0
                previous.snapshot.stream != observed.stream or previous.snapshot.revision != observed.revision
                previous.snapshot.route != observed.route or previous.snapshot.dependency != observed.dependency
                previous.snapshot.sequence != observed.sequence
            previous.count - 1
