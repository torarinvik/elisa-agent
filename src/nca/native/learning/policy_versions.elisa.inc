# Single-writer selection among immutable resident policy bundles.
# Zero denotes no prior bundle. A revision identifies a publication, even on rollback.
error PolicyChangeError:
    InvalidState
    StaleReview
    MixedBundle
    Unapproved
    Exhausted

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

    private:
        def approve(current: Selection, review: Review, components: view[Component]) -> void error[PolicyChangeError] can[Abort.Panic]:
            raise PolicyChangeError.InvalidState if:
                current.lineage == 0 or current.revision == 0 or current.active == 0
                current.newest < current.active or current.prior >= current.active
                current.prior != 0 and current.active != current.newest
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
