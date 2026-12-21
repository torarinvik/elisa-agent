# Single-writer selection among immutable resident policy bundles.
# Zero denotes no prior bundle. A revision identifies a publication, even on rollback.
error PolicyChangeError:
    InvalidState
    StaleReview
    MixedBundle
    Unapproved
    Exhausted
    UnknownPublication
    InvalidEvidence

module PolicyVersions:
    public:
        struct Component:
            lineage: u64
            bundle: u64
            slot: usize

        struct Selection:
            required: usize
            lineage: u64
            revision: u64
            active: u64
            prior: u64
            newest: u64

        struct Review:
            lineage: u64
            revision: u64
            baseline: u64
            candidate: u64
            compatible: bool
            fresh: bool
            retained: bool

        # Both losses cover the same half-open range of decision IDs.
        struct LossWindow:
            first: u64
            stop: u64
            baseline: f64
            candidate: f64

        # Capture the comparison identity at fit time, before later
        # publications can change the active bundle.
        struct LossTrial:
            lineage: u64
            revision: u64
            baseline: u64
            candidate: u64
            fit_first: u64
            fit_stop: u64
            retained: LossWindow
            fresh: LossWindow

        def review_losses(trial: LossTrial, compatible: bool, allowance: f64) -> Review error[PolicyChangeError]:
            raise PolicyChangeError.InvalidEvidence if:
                not measured(trial.retained) or not measured(trial.fresh)
                trial.retained.stop > trial.fit_first or trial.fit_first >= trial.fit_stop
                trial.fit_stop > trial.fresh.first or not finite_loss(allowance)
            Review{lineage: trial.lineage, revision: trial.revision, baseline: trial.baseline,
                    candidate: trial.candidate, compatible: compatible,
                    fresh: trial.fresh.candidate < trial.fresh.baseline,
                    retained: within_allowance(trial.retained, allowance)}

        def initial(lineage: u64, bundle: u64, required: usize, components: view[Component]) -> Selection error[PolicyChangeError] can[Abort.Panic]:
            raise PolicyChangeError.InvalidState if lineage == 0 or bundle == 0
            try validate(lineage, bundle, required, components) can Abort.Panic
            Selection{required: required, lineage: lineage, revision: 1, active: bundle, prior: 0, newest: bundle}

        # The host supplies one bundle identity per required slot, in manifest order.
        # Check the entire resident set before returning a new selection to the caller.
        def publish(current: Selection, review: Review, components: view[Component]) -> Selection error[PolicyChangeError] can[Abort.Panic]:
            try approve(current, review, components) can Abort.Panic
            raise PolicyChangeError.StaleReview if review.candidate <= current.newest
            Selection{required: current.required, lineage: current.lineage, revision: current.revision + 1, active: review.candidate, prior: current.active, newest: review.candidate}

        def rollback(current: Selection, review: Review, components: view[Component]) -> Selection error[PolicyChangeError] can[Abort.Panic]:
            try approve(current, review, components) can Abort.Panic
            raise PolicyChangeError.InvalidState if current.prior == 0
            raise PolicyChangeError.StaleReview if review.candidate != current.prior
            Selection{required: current.required, lineage: current.lineage, revision: current.revision + 1, active: current.prior, prior: 0, newest: current.newest}

        # An origin names the publication that introduced an immutable slot
        # value. The bundle manifest still stamps every slot with its owner.
        struct SlotVersion:
            owner: Selection
            origin: Component
            prior_origin: u64

        def initial_slot(owner: Selection, slot: usize) -> SlotVersion error[PolicyChangeError]:
            raise PolicyChangeError.InvalidState if:
                not valid(owner) or owner.revision != 1 or owner.prior != 0
                owner.newest != owner.active or slot >= owner.required
            origin = Component{lineage: owner.lineage, bundle: owner.active, slot: slot}
            SlotVersion{owner: owner, origin: origin, prior_origin: 0}

        # Stage with the approved selection before installing either. A
        # carried origin asserts identical contents and compatible semantics.
        def advance_slot(current: SlotVersion, selected: Selection, source: Component) -> SlotVersion error[PolicyChangeError]:
            _ =
                previous = current.owner
                raise PolicyChangeError.InvalidState if:
                    not valid(previous) or not valid(selected) or previous.required != selected.required
                    previous.lineage != selected.lineage or current.origin.lineage != previous.lineage
                    current.origin.slot >= previous.required or current.origin.bundle == 0
                    current.origin.bundle > previous.active or current.prior_origin > previous.prior
                    (previous.prior == 0) != (current.prior_origin == 0)
                    current.origin.bundle != previous.active and previous.prior != 0 and current.origin.bundle != current.prior_origin
                raise PolicyChangeError.MixedBundle if source.lineage != selected.lineage or source.slot != current.origin.slot
                raise PolicyChangeError.StaleReview if not successor(previous.revision, previous.active, previous.prior, previous.newest, selected)
            prior_origin: u64 =
                if selected.prior == 0:
                    raise PolicyChangeError.MixedBundle if source.bundle != current.prior_origin
                    0
                else:
                    raise PolicyChangeError.MixedBundle if source.bundle != selected.active and source.bundle != current.origin.bundle
                    current.origin.bundle
            SlotVersion{owner: selected, origin: source, prior_origin: prior_origin}

        # An update sequence counts all learner replies, including replies
        # that reuse a selection. A revision counts only policy changes.
        struct Publication:
            revision: u64
            bundle: u64

        struct History:
            lineage: u64
            required: usize
            prior: mutable u64
            newest: mutable u64
            latest: mutable u64
            slots: mutable darray[Publication]

        def history(initial_selection: Selection, capacity: usize) -> History error[PolicyChangeError] can[Memory.Allocate, Abort.Panic]:
            raise PolicyChangeError.InvalidState if capacity == 0 or not valid(initial_selection)
            slots: darray[Publication] =
                first = Publication{revision: initial_selection.revision, bundle: initial_selection.active}
                [first for _ in 0..<capacity]
            History{lineage: initial_selection.lineage, required: initial_selection.required,
                    prior: initial_selection.prior, newest: initial_selection.newest, latest: 0, slots: slots}

        # The owner records each admitted selection exactly once per reply.
        def remember(log: mutable History&, selected: Selection) -> u64 error[PolicyChangeError] can[Abort.Panic]:
            raise PolicyChangeError.InvalidState if:
                log.slots.count == 0 or not valid(selected)
                log.lineage != selected.lineage or log.required != selected.required
            raise PolicyChangeError.Exhausted if log.latest == 0xffffffffffffffff
            _ =
                last = log.slots[(log.latest % log.slots.count.u64()).usize()]
                if selected.revision == last.revision:
                    raise PolicyChangeError.StaleReview if:
                        selected.active != last.bundle
                        selected.prior != log.prior or selected.newest != log.newest
                else:
                    raise PolicyChangeError.StaleReview if not successor(last.revision, last.bundle, log.prior, log.newest, selected)
            sequence = log.latest + 1
            log.slots[(sequence % log.slots.count.u64()).usize()] <- Publication{revision: selected.revision, bundle: selected.active}
            log.prior <- selected.prior
            log.newest <- selected.newest
            log.latest <- sequence
            sequence

        def publication(log: History&, lineage: u64, sequence: u64) -> Publication error[PolicyChangeError] can[Abort.Panic]:
            raise PolicyChangeError.InvalidState if log.slots.count == 0 or log.lineage == 0
            raise PolicyChangeError.UnknownPublication if:
                lineage != log.lineage or sequence > log.latest
                log.latest - sequence >= log.slots.count.u64()
            log.slots[(sequence % log.slots.count.u64()).usize()]

    private:
        # Both the reply log and individual slots follow the same publication
        # sequence. Rollback consumes the predecessor without releasing its successor's ID.
        def successor(revision: u64, active: u64, prior: u64, newest: u64, selected: Selection) -> bool:
            return false if selected.revision <= revision or selected.revision - revision != 1
            if selected.prior == 0:
                selected.active == prior and selected.newest == newest
            else:
                selected.prior == active and selected.active > newest

        def finite_loss(value: f64) -> bool:
            value >= 0.0 and value - value == 0.0

        # Subtract the larger term. Between it and twice its value the
        # subtraction is exact (Sterbenz). Outside, the sign or magnitude
        # already decides the comparison without summing two large losses.
        def within_allowance(window: LossWindow, allowance: f64) -> bool:
            if window.baseline >= allowance:
                window.candidate - window.baseline <= allowance
            else:
                window.candidate - allowance <= window.baseline

        def measured(window: LossWindow) -> bool:
            window.first < window.stop and finite_loss(window.baseline) and finite_loss(window.candidate)

        def valid(current: Selection) -> bool:
            return false if:
                current.required == 0 or current.lineage == 0 or current.revision == 0 or current.active == 0
                current.newest < current.active or current.prior >= current.active
                current.prior != 0 and current.active != current.newest
            true

        def approve(current: Selection, review: Review, components: view[Component]) -> void error[PolicyChangeError] can[Abort.Panic]:
            raise PolicyChangeError.InvalidState if not valid(current)
            raise PolicyChangeError.Exhausted if current.revision == 0xffffffffffffffff
            raise PolicyChangeError.StaleReview if:
                review.lineage != current.lineage or review.revision != current.revision
                review.baseline != current.active
            raise PolicyChangeError.Unapproved if not (review.compatible and review.fresh and review.retained)
            try validate(review.lineage, review.candidate, current.required, components) can Abort.Panic

        def validate(lineage: u64, bundle: u64, required: usize, components: view[Component]) -> void error[PolicyChangeError] can[Abort.Panic]:
            raise PolicyChangeError.MixedBundle if required == 0 or components.len != required
            for index, component in components.enumerate():
                raise PolicyChangeError.MixedBundle if:
                    component.lineage != lineage or component.bundle != bundle
                    component.slot != index
