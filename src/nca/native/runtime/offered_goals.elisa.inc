"""
What the experts of a scope of a `Kernel` can be asked with what a program has (`../planner/offers.elisa.inc`), and the plan that
asks a certain one of them.
"""
include "./kernel_library.elisa.inc"
include "../planner/offers.elisa.inc"
include "../public/planning/offer_types.elisa"

extend KernelLibrary:
    private:
        const All: i64 = -1

        # The question at a place among the offers, whose inputs start at `first`.
        def offer_at(state: KernelState&, scope: i64, offers: Offers&, place: usize, first: usize) -> OfferedGoal can[Memory.Allocate, Abort.Panic]:
            planner: PlannerState& = &state.scopes[scope].planner
            rule: i64 = offers.rules[place]
            none: i64[1] = [0]
            OfferedGoal{
                expert: state.scopes[scope].members[rule], output: TypeTerms::spelling(&planner.search.tables.types, offers.outputs[place], none[0:0]),
                inputs: offers.places[first:first + Rows::size(&planner.rules.inputs, rule).usize()].clone()}

    public:
        # Up to `most` questions, and after at most `tries` of an expert or of a value for one of its inputs.
        def offered(state: mutable KernelState&, scope: i64, given: view[sview], most: i64?, tries: i64?) -> darray[OfferedGoal] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            offers: mutable Offers = RequestOffers::nothing()
            _ = |state, offers|
                terms: darray[i64] = |state|
                    try (terms_of(state, scope, given) can Global{Read,Write})
                search: mutable OfferSearch = RequestOffers::begun(&state.scopes[scope].planner, terms[:], get tries else All)
                RequestOffers::more(&state.scopes[scope].planner, &search, get most else All, &offers)
            for place in 0..<offers.rules.count |goals: darray[OfferedGoal] = [], first: usize = 0| -> goals:
                goals <- goals.push(offer_at(state, scope, &offers, place, first))
                first <- first + goals[place].inputs.count

        # The plan that has this expert give what is wanted, with others of the scope in its slots, or null where it does not fit or
        # nobody can fill one.
        def planned_by(state: mutable KernelState&, scope: i64, expert: ExpertNumber, wanted: Kernels::Goal) -> Kernels::PlanNumber? error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            nobody: i64[1] = [0]
            found: i64 = |state|
                member: i64 = (place.i64() if known.number == expert.number else found for place, known in state.scopes[scope].members.enumerate() with found: i64 = -1)
                goal: Goal = try (goal_of(state, scope, wanted) can Global{Read,Write})
                catch Resolving::resolved(&state.scopes[scope].planner, goal, AskedExpert{named: true, number: member}, nobody[0:0]):
                    route: route.plan
                    error reason: raise refused(reason)
            return null if found < 0
            try (kept(state, scope, found, nobody[0:0]) can Global{Read,Write})

        # The experts of a scope with exactly this contract, the cheapest first and of equals the one that came in first.
        def experts_for(state: KernelState&, scope: i64, inputs: view[sview], output: sview) -> darray[ExpertNumber] can[Memory.Allocate, Abort.Panic]:
            ranks: mutable darray[RankedExpert] = [
                RankedExpert{cost: state.experts[member.number].cost, place: place.i64(), expert: member}
                for place, member in state.scopes[scope].members.enumerate() if has_contract(state, member, inputs, output)]
            sort[RankedExpert](ranks, is_cheaper)
            [rank.expert for rank in ranks]

    private:
        struct RankedExpert:
            cost: f64
            place: i64
            expert: ExpertNumber

        def is_cheaper(left: RankedExpert, right: RankedExpert) -> bool:
            left.cost < right.cost or (left.cost == right.cost and left.place < right.place)

        def has_contract(state: KernelState&, expert: ExpertNumber, inputs: view[sview], output: sview) -> bool can[Memory.Allocate, Abort.Panic]:
            contract: ManifestContract = manifest(state, expert).contract
            return false if contract.slots.count > 0 or contract.output != output or contract.inputs.count != inputs.len
            all place, input in inputs.enumerate() where contract.inputs[place] == input
