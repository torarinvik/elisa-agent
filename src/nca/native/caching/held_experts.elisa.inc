"""
Which experts a host holds in memory within a budget of bytes (THEORY §12, `nca.loader`). A host asks for an expert before
each use. One that is held becomes the most recently used. For another there is made room, by giving up those used least
recently, and the host loads it and says so. The experts of a prepared route are pinned: they are never given up, and room
is only made if the others suffice.

An expert is known by its name and by a number of its own, its owner, since two definitions may bear one name. Only one of
them is held or pinned at a time. A place is the host's number for what it loaded, and is used again after that is given up.
"""
include "./named_places.elisa.inc"
include "./use_order.elisa.inc"

error HoldingError:
    # The budget would be less than what is held.
    Held
    # The budget would be less than what the pinned route takes.
    Pinned
    # Another definition has the name.
    Conflict
    # The route takes more than the budget.
    Route
    # What is pinned leaves no room.
    Room
    # The expert takes more than the budget.
    Large
    # The host is loading an expert, and asks for another meanwhile.
    Loading
    # Names, owners and sizes do not fit together, or one is below nought.
    Shape

struct HeldExpert:
    owner: mutable i64
    size: mutable i64
    held: mutable bool
    pinned: mutable bool
    # How many pins of the route before this one still name the place.
    former: mutable i64

# A pin of the route before, which comes back if the next one fails to load.
struct FormerPin:
    place: i64
    owner: i64
    size: i64
    held: bool

struct HoldingCounts:
    loads: mutable i64
    evictions: mutable i64
    loaded_bytes: mutable i64
    peak_bytes: mutable i64

struct HeldExperts:
    names: mutable NamedPlaces
    experts: mutable darray[HeldExpert]
    # The experts held, by their last use.
    uses: mutable UseOrder
    bytes: mutable i64
    # Below nought there is no limit.
    budget: mutable i64
    loading: mutable bool
    # The places pinned, and the pins of the route before while the present one loads.
    pins: mutable darray[i64]
    former: mutable darray[FormerPin]
    # Places given up since the host last asked.
    dropped: mutable darray[i64]
    counts: mutable HoldingCounts

# Names that stand one after another, with where each ends.
module JoinedNames:
    public:
        def sound(names: view[u8], ends: view[i64]) -> bool can[Abort.Panic]:
            (all place in 0..<ends.len where ends[place] >= start(ends, place)) and start(ends, ends.len) == names.len.i64()

        def at(names: view[u8], ends: view[i64], place: usize) -> view[u8] can[Abort.Panic]:
            names[start(ends, place).usize():ends[place].usize()]

    private:
        def start(ends: view[i64], place: usize) -> i64 can[Abort.Panic]:
            0 if place == 0 else ends[place - 1]

module Holding:
    private:
        const Most: i64 = 9223372036854775807
        const Unknown: HeldExpert = HeldExpert{owner: 0, size: 0, held: false, pinned: false, former: 0}

        # A place for a name that has none.
        def entered(state: mutable HeldExperts&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = Places::entered(&state.names, name) can Global{Read,Write}
            state.experts.push(Unknown) if place == state.experts.count.i64()
            state.experts[place] <- Unknown
            place

        # Lets a place go once it is neither held nor pinned, now or by the route before.
        def released(state: mutable HeldExperts&, place: i64) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            if not (state.experts[place].held or state.experts[place].pinned or state.experts[place].former > 0):
                Places::left(&state.names, place) can Global{Read,Write}

        # Those used least recently that free so many bytes and are not pinned.
        def victims(state: HeldExperts&, needed: i64) -> darray[i64] error[HoldingError] can[Memory.Allocate, Abort.Panic]:
            while freed < needed |place: i64 = state.uses.oldest, victims: darray[i64] = [], freed: i64 = 0| -> victims:
                raise HoldingError.Room if place < 0
                if not state.experts[place].pinned:
                    victims.push(place)
                    freed <- freed + state.experts[place].size
                place <- UseOrders::later(&state.uses, place)

        # Gives up an expert that is held.
        def forsaken(state: mutable HeldExperts&, place: i64) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            state.bytes <- state.bytes - state.experts[place].size
            state.experts[place].held <- false
            state.counts.evictions <- state.counts.evictions + 1
            state.dropped.push(place)
            UseOrders::left(&state.uses, place)
            released(state, place) can Global{Read,Write}

        # Gives up as few as leave room for so many bytes, but nothing if the pinned ones leave too little.
        def roomed(state: mutable HeldExperts&, size: i64) -> void error[HoldingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            return if state.budget < 0 or size <= state.budget - state.bytes
            for place in try victims(state, size - (state.budget - state.bytes)) |state|:
                forsaken(state, place) can Global{Read,Write}

        def pinned_bytes(state: HeldExperts&) -> i64 can[Abort.Panic]:
            (sum + state.experts[place].size for place in state.pins with sum: i64 = 0)

        def settled_pin(state: mutable HeldExperts&, index: usize) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = state.former[index].place
            state.experts[place].former <- state.experts[place].former - 1
            released(state, place) can Global{Read,Write}

        # Takes every pin away, and remembers it if asked to.
        def unpinned(state: mutable HeldExperts&, remember: bool) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for index in 0..<state.pins.count |state|:
                place: i64 = state.pins[index]
                state.experts[place].pinned <- false
                if remember:
                    entry: HeldExpert = state.experts[place]
                    state.former.push(FormerPin{place: place, owner: entry.owner, size: entry.size, held: entry.held})
                    state.experts[place].former <- entry.former + 1
                else:
                    released(state, place) can Global{Read,Write}
            state.pins.clear()

        def pin(state: mutable HeldExperts&, place: i64, owner: i64, size: i64) -> void can[Memory.Allocate, Abort.Panic]:
            state.experts[place].owner <- owner
            state.experts[place].size <- size
            state.experts[place].pinned <- true
            state.pins.push(place)

        # The place of a name, a new one if it has none.
        def placed(state: mutable HeldExperts&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = Places::of(&state.names, name)
            place if place >= 0 else (entered(state, name) can Global{Read,Write})

        # Pins the experts of a route, and answers which of them are not held.
        def pinned_route(state: mutable HeldExperts&, names: view[u8], ends: view[i64], owners: view[i64], sizes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for index in 0..<ends.len |missing: darray[i64] = [], state| -> missing:
                place: i64 = placed(state, JoinedNames::at(names, ends, index)) can Global{Read,Write}
                continue if state.experts[place].pinned
                pin(state, place, owners[index], sizes[index])
                missing.push(index.i64()) if not state.experts[place].held

        # Whether another definition is held at a place.
        def conflicting(state: HeldExperts&, place: i64, owner: i64) -> bool can[Abort.Panic]:
            place >= 0 and state.experts[place].held and state.experts[place].owner != owner

        # Whether an expert is held at a place, where no other definition may be held or pinned.
        def holds(state: HeldExperts&, place: i64, owner: i64) -> bool error[HoldingError] can[Abort.Panic]:
            return false if place < 0 or not (state.experts[place].held or state.experts[place].pinned)
            raise HoldingError.Conflict if state.experts[place].owner != owner
            state.experts[place].held

        # Makes the expert at a place the one used last if it is held, and answers its place, or below nought.
        def used(state: mutable HeldExperts&, place: i64, owner: i64) -> i64 error[HoldingError] can[Memory.Allocate, Abort.Panic]:
            return -1 if not (try holds(state, place, owner))
            UseOrders::used(&state.uses, place)
            place

        # Makes room for an expert that the host then loads.
        def readied(state: mutable HeldExperts&, size: i64) -> void error[HoldingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise HoldingError.Large if (state.budget >= 0 and size > state.budget) or size > Most - state.bytes
            try roomed(state, size) can Global{Read,Write}
            state.loading <- true

        # What a route takes, once none of its experts has a definition that conflicts with another.
        def required(state: HeldExperts&, names: view[u8], ends: view[i64], owners: view[i64], sizes: view[i64]) -> i64 error[HoldingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for index in 0..<ends.len |sum: i64 = 0, seen: dict[sview, i64] = {}| -> sum:
                name: view[u8] = JoinedNames::at(names, ends, index)
                known: i64 = get seen[name.sview()] else -1
                raise HoldingError.Conflict if conflicting(state, Places::of(&state.names, name), owners[index]) or (known >= 0 and known != owners[index])
                if known < 0:
                    raise HoldingError.Route if sizes[index] > Most - sum
                    seen <- seen.put(name.sview(), owners[index]) can Global{Read,Write}
                    sum <- sum + sizes[index]

    public:
        def empty(budget: i64) -> HeldExperts can[Memory.Allocate]:
            HeldExperts{names: Places::none(), experts: [], uses: UseOrders::empty(), bytes: 0, budget: budget, loading: false, pins: [], former: [], dropped: [], counts: HoldingCounts{loads: 0, evictions: 0, loaded_bytes: 0, peak_bytes: 0}}

        def limited(state: mutable HeldExperts&, budget: i64) -> void error[HoldingError] can[Abort.Panic]:
            raise HoldingError.Loading if state.loading
            raise HoldingError.Held if budget >= 0 and state.bytes > budget
            raise HoldingError.Pinned if budget >= 0 and pinned_bytes(state) > budget
            state.budget <- budget

        # The place of an expert that is held, which becomes the most recently used, or -1 once there is room to load it.
        # The host then loads it and calls `loaded` or `failed`.
        def acquired(state: mutable HeldExperts&, name: view[u8], owner: i64, size: i64) -> i64 error[HoldingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise HoldingError.Loading if state.loading
            raise HoldingError.Shape if size < 0
            place: i64 = try used(state, Places::of(&state.names, name), owner)
            if place < 0:
                try readied(state, size) can Global{Read,Write}
            place

        # Takes in what the host loaded after `acquired`, and answers its place.
        def loaded(state: mutable HeldExperts&, name: view[u8], owner: i64, size: i64) -> i64 error[HoldingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise HoldingError.Shape if not state.loading
            state.loading <- false
            place: i64 = placed(state, name) can Global{Read,Write}
            state.experts[place].owner <- owner
            state.experts[place].size <- size
            state.experts[place].held <- true
            UseOrders::entered(&state.uses, place)
            state.bytes <- state.bytes + size
            state.counts.loads <- state.counts.loads + 1
            state.counts.loaded_bytes <- state.counts.loaded_bytes + size
            state.counts.peak_bytes <- state.bytes if state.bytes > state.counts.peak_bytes else state.counts.peak_bytes
            place

        def failed(state: mutable HeldExperts&) -> void:
            state.loading <- false

        # Pins a route in place of the one before, and answers which of its experts are to be loaded. If the host loads them
        # now, there is room for all of them, and it ends with `settled`, or with `restored` if one could not be loaded.
        def prepared(state: mutable HeldExperts&, names: view[u8], ends: view[i64], owners: view[i64], sizes: view[i64], now: bool) -> darray[i64] error[HoldingError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise HoldingError.Loading if state.loading
            raise HoldingError.Shape if owners.len != ends.len or sizes.len != ends.len or not JoinedNames::sound(names, ends) or (any size in sizes where size < 0) or (any owner in owners where owner < 0)
            raise HoldingError.Route if (try required(state, names, ends, owners, sizes) can Global{Read,Write}) > (state.budget if state.budget >= 0 else Most)
            settled(state) can Global{Read,Write}
            unpinned(state, true) can Global{Read,Write}
            missing: darray[i64] = pinned_route(state, names, ends, owners, sizes) can Global{Read,Write}
            if now:
                try roomed(state, (sum + sizes[index] for index in missing with sum: i64 = 0)) can Global{Read,Write}
            else:
                settled(state) can Global{Read,Write}
            missing

        # Forgets the route before the present one.
        def settled(state: mutable HeldExperts&) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for index in 0..<state.former.count |state|:
                settled_pin(state, index) can Global{Read,Write}
            state.former.clear()

        # Gives the route before its pins back, but for those whose expert was given up or whose name another took.
        def restored(state: mutable HeldExperts&) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            unpinned(state, false) can Global{Read,Write}
            for index in 0..<state.former.count |state|:
                former: FormerPin = state.former[index]
                entry: HeldExpert = state.experts[former.place]
                if (entry.held and entry.owner == former.owner) or not (entry.held or former.held):
                    pin(state, former.place, former.owner, former.size)
            settled(state) can Global{Read,Write}

        # Gives up all that is held, and takes every pin away.
        def emptied(state: mutable HeldExperts&) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            settled(state) can Global{Read,Write}
            unpinned(state, false) can Global{Read,Write}
            for place in UseOrders::listed(&state.uses) |state|:
                forsaken(state, place) can Global{Read,Write}

        # The places given up since the last call, whose experts the host lets go.
        def given_up(state: mutable HeldExperts&) -> darray[i64] can[Memory.Allocate]:
            places: darray[i64] = state.dropped.clone()
            state.dropped.clear()
            places

        # The place of an expert that is held, or -1. This is no use of it.
        def held(state: HeldExperts&, name: view[u8]) -> i64 can[Abort.Panic]:
            place: i64 = Places::of(&state.names, name)
            place if place >= 0 and state.experts[place].held else -1

        # The names of those held, in the order of their use, or of those pinned.
        def names(state: HeldExperts&, pinned: bool) -> (names: darray[u8], ends: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            places: darray[i64] = state.pins.clone() if pinned else UseOrders::listed(&state.uses)
            for place in places |names: darray[u8] = [], ends: darray[i64] = []| -> (names, ends):
                names.extend(Places::name(&state.names, place))
                ends.push(names.count.i64())
