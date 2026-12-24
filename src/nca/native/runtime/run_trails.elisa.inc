"""
Where the messages of one run came from, which a run keeps only for a host that asks for it.
"""
include "../planner/rows.elisa.inc"

# Where a message came from. An expert is named by its place in the plan.
enum TrailOrigin:
    Given
    Expert(place: i64)
    # The element of a sequence at this place.
    Element(place: i64)
    # A sequence of what a map gave.
    Collected
    # What an expert gave to a question of its own.
    Question(place: i64)
    # It is this earlier message once more.
    Same(message: i64)

struct RunTrail:
    kept: bool
    origins: mutable darray[TrailOrigin]
    # The messages that each came from.
    parents: mutable NumberRows

module Trails:
    public:
        def none(kept: bool) -> RunTrail can[Memory.Allocate]:
            RunTrail{kept: kept, origins: [], parents: Rows::empty()}

        def noted(trail: mutable RunTrail&, origin: TrailOrigin, parents: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            if trail.kept:
                trail.origins.push(origin)
                Rows::add(&trail.parents, parents)

        # The same for `count` messages.
        def all_noted(trail: mutable RunTrail&, count: usize, origin: TrailOrigin, parents: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<count |trail|:
                noted(trail, origin, parents)
