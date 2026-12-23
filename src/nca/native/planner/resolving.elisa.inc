"""
Who answers a request of an expert (`NCA.resolve`): the stable route over the installed experts without those that wait for
the answer already, or the one expert that the request names, called on what the request gives.

A chain names the experts that wait, by the names of their modules. Leaving them out keeps an expert from waiting for
itself (`NCA.resolve_avoids`), so there are never more requests within one another than experts
(`NCA.RequestChain.length_le`).
"""
include "../caching/named_places.elisa.inc"
include "./routes.elisa.inc"

struct ExpertNames:
    # The modules' names, and the experts of each by its place.
    modules: mutable NamedPlaces
    members: mutable ChainTable
    # The references, which have a version too, and the only expert with each, or below nought where several have it.
    references: mutable NamedPlaces
    only: mutable darray[i64]
    count: mutable i64

struct AskedExpert:
    # Whether the request names one, and its number, or below nought if there is not exactly one.
    named: bool
    number: i64

module Resolving:
    private:
        const Several: i64 = -1

        def entered(places: mutable NamedPlaces&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            known: i64 = Places::of(places, name)
            known if known >= 0 else (Places::entered(places, name) can Global{Read,Write})

    public:
        def unnamed() -> ExpertNames can[Memory.Allocate]:
            ExpertNames{modules: Places::none(), members: Chains::empty(), references: Places::none(), only: [], count: 0}

        # Names the next expert.
        def named(names: mutable ExpertNames&, module_name: view[u8], reference: view[u8]) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            _ = |names|
                place: i64 = entered(&names.modules, module_name) can Global{Read,Write}
                Chains::add(&names.members, place, names.count)
            _ = |names|
                place: i64 = entered(&names.references, reference) can Global{Read,Write}
                if place < names.only.count.i64():
                    names.only[place] <- Several
                else:
                    names.only.push(names.count)
            names.count <- names.count + 1

        # The experts of a module.
        def members(names: ExpertNames&, module_name: view[u8]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            place: i64 = Places::of(&names.modules, module_name)
            while cell >= 0 |found: darray[i64] = [], cell: i64 = (Chains::start(&names.members, place) if place >= 0 else -1)| -> found:
                found.push(names.members.items[cell])
                cell <- names.members.next[cell]

        # The expert that a reference names.
        def of(names: ExpertNames&, reference: view[u8]) -> AskedExpert can[Abort.Panic]:
            place: i64 = Places::of(&names.references, reference)
            AskedExpert{named: true, number: names.only[place] if place >= 0 else -1}

        def nobody() -> AskedExpert:
            AskedExpert{named: false, number: -1}

        # The route for a goal without the experts `waiting`, which rise.
        def resolved(state: mutable PlannerState&, goal: Goal, asked: AskedExpert, waiting: view[i64]) -> FoundRoute error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            if goal.depth <= 0:
                FoundRoute{run: Rules::count(&state.rules), plan: -1}
            elif not asked.named:
                try RoutePlans::stable(state, waiting, goal)
            elif asked.number < 0:
                FoundRoute{run: Rules::count(&state.rules), plan: -1}
            else:
                FoundRoute{run: Rules::count(&state.rules), plan: try RoutePlans::bound(state, waiting, asked.number, goal)}
