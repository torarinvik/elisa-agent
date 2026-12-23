"""
The C interface of ways to a goal over the caller's predictions (THEORY §89.4). States and actions are numbers from 0 on,
and one number stands for all states that are the same. The function must not unwind:

    int64_t predicted(void *context, int64_t state, int64_t action, int64_t *next)

writes the state that an action leads to and answers 0, or answers 1 where the prediction says nothing, 2 where it leads
to the goal, and a number below 0 to end the search, which then answers 281.

`way_shortest` gives the shortest way from a state that is not the goal: its actions, each with the state it is taken
from. If they do not fit it answers 87, and `count` has how many there are. It answers 284 where the predictions have no
way, 91 before a call past `most_calls` and 285 before keeping more than `most_states` states.

`way_through` gives a way in legs of at most `reach` steps, each to a waypoint or the goal, from the waypoint reached that
is thought to have the fewest steps left first, as `estimates` says. After all shorter searches a leg that was cut short
is searched twice as far.

A follower keeps a way while the states met are those it was planned through. `way_follower_next` gives the action for
the state met, and searches anew where the way kept has none; do not call it at the goal, but `way_follower_drop`, which
forgets the way. `searched` is 1 if it searched.

Waypoint counts learn from ways, each the states passed from first to last, without those two. `waypoints_most` gives
the states passed by at least a share of the ways, each with the mean of the steps that these had left.
"""
include "../../acting/followed_ways.elisa.inc"

module WayInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Nowhere: i32 = 284

        handler static CalledPredictions(entry: void&, context: uintptr) for WayCaller:
            def predicted(state: i64, act: i64, leads: mutable view[i64]) -> i64:
                entry.call_as[fn(uintptr, i64, i64, mutable i64&) -> i64](context, state, act, &leads[0]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: WayError) -> i32:
            match reason:
                WayError.Malformed: 280
                WayError.Stopped: 281
                WayError.CallsSpent: 91
                WayError.StatesSpent: 285

        def shortest_way(entry: void&, context: uintptr, initial: i64, actions: i64, most_calls: i64, most_states: i64) -> FoundWay error[WayError] can[Memory.Allocate, Abort.Panic]:
            can WayCaller with CalledPredictions(entry, context):
                try Ways::shortest(initial, actions, most_calls, most_states)

        def way_through(entry: void&, context: uintptr, initial: i64, actions: i64, waypoints: view[i64], estimates: view[f64], reach: i64, most_calls: i64) -> FoundWay error[WayError] can[Memory.Allocate, Abort.Panic]:
            can WayCaller with CalledPredictions(entry, context):
                try Ways::through(initial, actions, waypoints, estimates, reach, most_calls)

        def copied(way: FoundWay&, states: mutable view[i64], acts: mutable view[i64], count: mutable view[usize]) -> i32 can[Abort.Panic]:
            return Nowhere if not way.found
            count[0] <- way.acts.count
            return Small if acts.len < way.acts.count or states.len < way.acts.count
            for place, act in way.acts.enumerate() |states, acts| -> Success:
                states[place] <- way.states[place]
                acts[place] <- act

        def next_action(followed: mutable FollowedWay&, entry: void&, context: uintptr, state: i64, actions: i64, most_calls: i64, most_states: i64, act: mutable view[i64], searched: mutable view[u32]) -> i32 error[WayError] can[Memory.Allocate, Abort.Panic]:
            searched[0] <- 0 if FollowedWays::matched(followed, state) else 1
            if searched[0] != 0:
                way: FoundWay = try shortest_way(entry, context, state, actions, most_calls, most_states)
                return Nowhere if not way.found
                FollowedWays::follow(followed, &way)
            act[0] <- followed.acts[followed.next]
            Success

    public:
        def shortest(predicted: uintptr, context: uintptr, initial: i64, actions: i64, most_calls: i64, most_states: i64, states: mutable view[i64], acts: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if predicted == 0 or count.len != 1
            catch shortest_way((predicted.cast[void&] can Unsafe.PointerCast), context, initial, actions, most_calls, most_states):
                way: copied(&way, states, acts, count)
                error reason: status(reason)

        def through(predicted: uintptr, context: uintptr, initial: i64, actions: i64, waypoints: view[i64], estimates: view[f64], reach: i64, most_calls: i64, states: mutable view[i64], acts: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if predicted == 0 or count.len != 1
            catch way_through((predicted.cast[void&] can Unsafe.PointerCast), context, initial, actions, waypoints, estimates, reach, most_calls):
                way: copied(&way, states, acts, count)
                error reason: status(reason)

        def open_follower(handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            Handles::settled[FollowedWay](FollowedWays::none(), handle)

        def close_follower(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[FollowedWay](handle)

        def drop_way(handle: uintptr) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            FollowedWays::invalidate(Handles::at[FollowedWay](handle))
            Success

        def next(handle: uintptr, predicted: uintptr, context: uintptr, state: i64, actions: i64, most_calls: i64, most_states: i64, act: mutable view[i64], searched: mutable view[u32]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or predicted == 0 or act.len != 1 or searched.len != 1
            catch next_action(Handles::at[FollowedWay](handle), (predicted.cast[void&] can Unsafe.PointerCast), context, state, actions, most_calls, most_states, act, searched):
                told: told
                error reason: status(reason)

        def open_waypoints(handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            Handles::settled[WaypointCounts](Waypoints::none(), handle)

        def close_waypoints(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[WaypointCounts](handle)

        def learn(handle: uintptr, way: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch Waypoints::learn(Handles::at[WaypointCounts](handle), way):
                _: Success
                error reason: status(reason)

        def most(handle: uintptr, share: f64, states: mutable view[i64], left: mutable view[f64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or count.len != 1
            counts: WaypointCounts& = Handles::at[WaypointCounts](handle)
            passed: darray[i64] = Waypoints::most(counts, share)
            count[0] <- passed.count
            return Small if states.len < passed.count or left.len < passed.count
            for place, state in passed.enumerate() |states, left| -> Success:
                states[place] <- state
                left[place] <- counts.left[state]

export fn elisa_agent_way_shortest(predicted: uintptr, context: uintptr, initial: i64, actions: i64, most_calls: i64, most_states: i64, states: mutable view[i64], acts: mutable view[i64], count: mutable view[usize]) -> i32 = WayInterface::shortest
export fn elisa_agent_way_through(predicted: uintptr, context: uintptr, initial: i64, actions: i64, waypoints: view[i64], estimates: view[f64], reach: i64, most_calls: i64, states: mutable view[i64], acts: mutable view[i64], count: mutable view[usize]) -> i32 = WayInterface::through
export fn elisa_agent_way_follower_open(follower: mutable view[uintptr]) -> i32 = WayInterface::open_follower
export fn elisa_agent_way_follower_close(follower: uintptr) -> void = WayInterface::close_follower
export fn elisa_agent_way_follower_drop(follower: uintptr) -> i32 = WayInterface::drop_way
export fn elisa_agent_way_follower_next(follower: uintptr, predicted: uintptr, context: uintptr, state: i64, actions: i64, most_calls: i64, most_states: i64, act: mutable view[i64], searched: mutable view[u32]) -> i32 = WayInterface::next
export fn elisa_agent_waypoints_open(waypoints: mutable view[uintptr]) -> i32 = WayInterface::open_waypoints
export fn elisa_agent_waypoints_close(waypoints: uintptr) -> void = WayInterface::close_waypoints
export fn elisa_agent_waypoints_learn(waypoints: uintptr, way: view[i64]) -> i32 = WayInterface::learn
export fn elisa_agent_waypoints_most(waypoints: uintptr, share: f64, states: mutable view[i64], left: mutable view[f64], count: mutable view[usize]) -> i32 = WayInterface::most
