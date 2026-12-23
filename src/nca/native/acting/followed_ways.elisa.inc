"""
What is kept of ways (THEORY §89.4): a way that is followed while the states met are those it was planned through, and the
states that ways to earlier goals passed, counted with the steps that those ways still had to go.
"""
include "./ways.elisa.inc"

struct FollowedWay:
    memory: owned region
    states: mutable darray[i64] @memory
    acts: mutable darray[i64] @memory
    # The step expected next.
    next: mutable usize

struct WaypointCounts:
    memory: owned region
    ways: mutable i64
    # By state: how many ways passed it, the mean of the steps left, and the way that passed it last.
    passed: mutable darray[i64] @memory
    left: mutable darray[f64] @memory
    marks: mutable darray[i64] @memory

module FollowedWays:
    public:
        def none() -> FollowedWay can[Memory.Allocate]:
            region memory(1024)
            FollowedWay{memory: move memory, states: [], acts: [], next: 0}

        def invalidate(followed: mutable FollowedWay&) -> void can[Abort.Panic]:
            followed.states.resize(0)
            followed.acts.resize(0)
            followed.next <- 0

        def follow(followed: mutable FollowedWay&, way: FoundWay&) -> void can[Memory.Allocate, Abort.Panic]:
            invalidate(followed)
            followed.states.extend(way.states[:])
            followed.acts.extend(way.acts[:])

        # Whether the state met is the one that the way expects now or, once its action was taken, next. If it is
        # neither the way is given up.
        def matched(followed: mutable FollowedWay&, state: i64) -> bool can[Abort.Panic]:
            return true if followed.next < followed.states.count and followed.states[followed.next] == state
            followed.next <- followed.next + 1
            return true if followed.next < followed.states.count and followed.states[followed.next] == state
            invalidate(followed)
            false

module Waypoints:
    public:
        def none() -> WaypointCounts can[Memory.Allocate]:
            region memory(1024)
            WaypointCounts{memory: move memory, ways: 0, passed: [], left: [], marks: []}

        # Counts each state that a way passed, once, leaving out where it began and ended.
        def learn(counts: mutable WaypointCounts&, way: view[i64]) -> void error[WayError] can[Memory.Allocate, Abort.Panic]:
            raise WayError.Malformed if any state in way where state < 0 or state > 2147483647
            counts.ways <- counts.ways + 1
            for place in 1..<way.len |counts|:
                break if place + 1 == way.len
                widen(counts, way[place])
                continue if counts.marks[way[place]] == counts.ways
                counts.marks[way[place]] <- counts.ways
                counts.passed[way[place]] <- counts.passed[way[place]] + 1
                counts.left[way[place]] <- counts.left[way[place]] + ((way.len - 1 - place).f64() - counts.left[way[place]]) / counts.passed[way[place]].f64()

        # The states that at least a share of the ways passed.
        def most(counts: WaypointCounts&, share: f64) -> darray[i64] can[Memory.Allocate]:
            [state.i64() for state in 0..<counts.passed.count if counts.passed[state] > 0 and counts.passed[state].f64() >= share * counts.ways.f64()]

    private:
        def widen(counts: mutable WaypointCounts&, state: i64) -> void can[Memory.Allocate, Abort.Panic]:
            while counts.passed.count.i64() <= state |counts|:
                counts.passed.push(0)
                counts.left.push(0.0)
                counts.marks.push(0)
