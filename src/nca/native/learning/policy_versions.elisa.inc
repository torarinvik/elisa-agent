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
                    retained: trial.retained.candidate - trial.retained.baseline <= allowance}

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
                raise PolicyChangeError.StaleReview if selected.revision < last.revision or selected.revision - last.revision > 1
                if selected.revision == last.revision:
                    raise PolicyChangeError.StaleReview if:
                        selected.active != last.bundle
                        selected.prior != log.prior or selected.newest != log.newest
                elif selected.prior == 0:
                    # Rollback consumes the predecessor without freeing its successor's ID.
                    raise PolicyChangeError.StaleReview if selected.active != log.prior or selected.newest != log.newest
                else:
                    raise PolicyChangeError.StaleReview if selected.prior != last.bundle or selected.active <= log.newest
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
        def finite_loss(value: f64) -> bool:
            value >= 0.0 and value - value == 0.0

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
