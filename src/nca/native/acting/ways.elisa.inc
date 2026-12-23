"""
Ways to a goal over the caller's predictions (THEORY §89.4): the shortest one, and one in legs through waypoints. States
and actions are the caller's numbers from 0 on, and one number stands for all states that are the same.
"""
include "../planner/rows.elisa.inc"

error WayError:
    # A number is out of range, or an answer is none of those allowed.
    Malformed
    # The caller could not go on.
    Stopped
    # A further prediction would exceed the calls allowed.
    CallsSpent
    # A further state would exceed the states kept.
    StatesSpent

effect WayCaller:
    # Predicts where an action leads. Writes the state and answers Goes, or answers Arrives where that is the goal,
    # Unknown where the prediction says nothing, and a number below 0 to end the search.
    def predicted(state: i64, act: i64, leads: mutable view[i64]) -> i64

# A state reached, by an action from an earlier place of the tree, so many steps into its leg.
struct WayPlace:
    state: i64
    previous: i64
    act: i64
    steps: i64

# A place to search on from, how far, with how many steps thought to be left, and its turn.
struct WayFront:
    reach: i64
    left: f64
    turn: i64
    place: i64

struct WaySearch:
    actions: i64
    most_calls: i64
    most_states: i64
    calls: mutable i64
    turns: mutable i64
    places: mutable darray[WayPlace]
    fronts: mutable darray[WayFront]
    seen: mutable NumberMap
    # The number of each waypoint in the estimates, or -1 once it was reached.
    waypoints: mutable NumberMap
    # The places of the waypoints that the last leg reached, and whether its reach cut it short.
    met: mutable darray[i64]
    cut: mutable bool

# The actions of a way, each with the state it is taken from.
struct FoundWay:
    found: bool
    states: mutable darray[i64]
    acts: mutable darray[i64]

module Ways:
    public:
        const Goes: i64 = 0
        const Unknown: i64 = 1
        const Arrives: i64 = 2
        const Most: i64 = 4611686018427387904

    private:
        def before(one: WayFront, other: WayFront) -> bool:
            return one.reach < other.reach if one.reach != other.reach
            return one.left < other.left if one.left != other.left
            one.turn < other.turn

        def push(search: mutable WaySearch&, reach: i64, left: f64, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            search.fronts.push(WayFront{reach: reach, left: left, turn: search.turns, place: place})
            search.turns <- search.turns + 1
            while slot > 0 and before(search.fronts[slot], search.fronts[(slot - 1) / 2]) |search, slot: usize = search.fronts.count - 1|:
                swap(search, slot, (slot - 1) / 2)
                slot <- (slot - 1) / 2

        def swap(search: mutable WaySearch&, one: usize, other: usize) -> void can[Abort.Panic]:
            held: WayFront = search.fronts[one]
            search.fronts[one] <- search.fronts[other]
            search.fronts[other] <- held

        # The least of a slot and the two below it.
        def least(fronts: view[WayFront], slot: usize) -> usize can[Abort.Panic]:
            requires slot < fronts.len
            for below in (2 * slot + 1)..<(2 * slot + 3) |best: usize = slot| -> best:
                best <- below if below < fronts.len and before(fronts[below], fronts[best]) else best

        def pop(search: mutable WaySearch&) -> WayFront can[Memory.Allocate, Abort.Panic]:
            requires search.fronts.count > 0
            swap(search, 0, search.fronts.count - 1)
            first: WayFront = search.fronts[search.fronts.count - 1]
            search.fronts.resize(search.fronts.count - 1)
            while search.fronts.count > 0 |search, slot: usize = 0| -> first:
                below: usize = least(search.fronts[:], slot)
                break if below == slot
                swap(search, slot, below)
                slot <- below

        def opened(initial: i64, actions: i64, reach: i64, most_calls: i64, most_states: i64) -> WaySearch error[WayError] can[Memory.Allocate]:
            raise WayError.Malformed if initial < 0 or actions < 0 or most_calls < 0 or most_states < 1
            WaySearch{actions: actions, most_calls: most_calls, most_states: most_states, calls: 0, turns: 1, places: [WayPlace{state: initial, previous: -1, act: -1, steps: 0}], fronts: [WayFront{reach: reach, left: -1.0 / 0.0, turn: 0, place: 0}], seen: NumberMaps::empty(), waypoints: NumberMaps::empty(), met: [], cut: false}

        # What the caller predicts: a state, or Unknown and Arrives as numbers below 0.
        def told(search: mutable WaySearch&, state: i64, act: i64) -> i64 error[WayError] can[WayCaller, Abort.Panic]:
            raise WayError.CallsSpent if search.calls >= search.most_calls
            search.calls <- search.calls + 1
            leads: mutable i64[1] = [-1]
            answer: i64 = WayCaller.predicted(state, act, leads[:])
            raise WayError.Stopped if answer < 0
            raise WayError.Malformed if answer > Arrives or (answer == Goes and leads[0] < 0)
            leads[0] if answer == Goes else -answer

        # Takes an action from a place. Gives the last place of a way to the goal, or -1.
        def attempt(search: mutable WaySearch&, place: i64, steps: i64, act: i64) -> i64 error[WayError] can[WayCaller, Memory.Allocate, Abort.Panic]:
            state: i64 = try told(search, search.places[place].state, act)
            return -1 if state == -Unknown or (state >= 0 and NumberMaps::holds(&search.seen, state))
            try entered(search, WayPlace{state: state, previous: place, act: act, steps: steps + 1})

        def entered(search: mutable WaySearch&, place: WayPlace) -> i64 error[WayError] can[Memory.Allocate, Abort.Panic]:
            search.places.push(place)
            return search.places.count.i64() - 1 if place.state == -Arrives
            raise WayError.StatesSpent if search.seen.used.i64() >= search.most_states
            NumberMaps::put(&search.seen, place.state, 1)
            search.met.push(search.places.count.i64() - 1) if NumberMaps::found(&search.waypoints, place.state, -1) >= 0
            -1

        def attempts(search: mutable WaySearch&, place: i64, steps: i64) -> i64 error[WayError] can[WayCaller, Memory.Allocate, Abort.Panic]:
            for act in 0..<search.actions |search, last: i64 = -1| -> last:
                last <- try attempt(search, place, steps, act)
                break if last >= 0

        # Searches a leg of at most `reach` steps breadth first. Gives the last place of a way to the goal, or -1.
        def leg(search: mutable WaySearch&, start: i64, reach: i64) -> i64 error[WayError] can[WayCaller, Memory.Allocate, Abort.Panic]:
            search.met.resize(0)
            search.cut <- false
            NumberMaps::clear(&search.seen)
            NumberMaps::put(&search.seen, search.places[start].state, 1)
            first: i64 = search.places.count.i64()
            begun: i64 = try attempts(search, start, 0)
            while next < search.places.count.i64() |search, last: i64 = begun, next: i64 = first| -> last:
                break if last >= 0
                if search.places[next].steps >= reach:
                    search.cut <- true
                else:
                    last <- try attempts(search, next, search.places[next].steps)
                next <- next + 1

        # The way from the root of the tree to a place.
        def way_to(search: WaySearch&, last: i64) -> FoundWay can[Memory.Allocate, Abort.Panic]:
            backwards: darray[i64] =
                while place > 0 |places: darray[i64] = [], place: i64 = last| -> places:
                    places.push(place)
                    place <- search.places[place].previous
            for back in 1..=backwards.count |way: FoundWay = FoundWay{found: true, states: [], acts: []}| -> way:
                place: WayPlace = search.places[backwards[backwards.count - back]]
                way.states.push(search.places[place.previous].state)
                way.acts.push(place.act)

        # Goes on from the waypoints that a leg reached, and later from its start with twice the reach if it was cut short.
        def go_on(search: mutable WaySearch&, front: WayFront, reach: i64, estimates: view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            if search.cut:
                push(search, (2 * front.reach if front.reach < Most / 2 else Most), front.left, front.place)
            for place in 0..<search.met.count |search|:
                met: i64 = search.met[place]
                push(search, reach, estimates[NumberMaps::found(&search.waypoints, search.places[met].state, -1)], met)
                NumberMaps::put(&search.waypoints, search.places[met].state, -1)

        def searched(search: mutable WaySearch&, reach: i64, estimates: view[f64]) -> FoundWay error[WayError] can[WayCaller, Memory.Allocate, Abort.Panic]:
            while search.fronts.count > 0 |search|:
                front: WayFront = pop(search)
                _ = |search|
                    last: i64 = try leg(search, front.place, front.reach)
                    return way_to(search, last) if last >= 0
                go_on(search, front, reach, estimates)
            FoundWay{found: false, states: [], acts: []}

    public:
        # The shortest way from a state that is not the goal, if the predictions have one.
        def shortest(initial: i64, actions: i64, most_calls: i64, most_states: i64) -> FoundWay error[WayError] can[WayCaller, Memory.Allocate, Abort.Panic]:
            search: mutable WaySearch = try opened(initial, actions, Most, most_calls, most_states)
            last: i64 = try leg(&search, 0, Most)
            way_to(&search, last) if last >= 0 else FoundWay{found: false, states: [], acts: []}

        # A way in legs of at most `reach` steps, each to a waypoint or the goal, from the waypoint reached that is thought
        # to have the fewest steps left first. After all shorter searches a leg cut short is searched twice as far.
        def through(initial: i64, actions: i64, waypoints: view[i64], estimates: view[f64], reach: i64, most_calls: i64) -> FoundWay error[WayError] can[WayCaller, Memory.Allocate, Abort.Panic]:
            raise WayError.Malformed if reach < 1 or waypoints.len != estimates.len or any waypoint in waypoints where waypoint < 0
            search: mutable WaySearch = try opened(initial, actions, reach, most_calls, Most)
            for place, waypoint in waypoints.enumerate() |search|:
                NumberMaps::put(&search.waypoints, waypoint, place.i64() if waypoint != initial else -1)
            try searched(&search, reach, estimates)
