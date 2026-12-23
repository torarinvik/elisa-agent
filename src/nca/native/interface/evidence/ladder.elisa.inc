"""
The C interface of climbs: reading items by costlier and costlier experts until
their charges sum to no more than a target.

A climb is two arrays the caller owns, of the lengths `ladder_places` and
`ladder_numbers` answer. `begin` states how many rungs each item's ladder has
(`heights`) and what each costs, one ladder after another. Read every item at
each rung up to START, or to its last, then give `advance` one charge an item,
for example the risks of `calibration_risks`. `step` receives a state, an item
and a rung. While the state is 0, read that item at that rung and call
`advance` with its new charge alone. State 1 says that the charges meet the
target, and 2 that no answer does. `measures` receives the sum of the charges
and the costs so far. A charge of -1 is unknown. BY_COST lets the charge for
the next reading's cost set the order, and EARLY gives up once the items at
their last rung are charged too much by themselves.
"""
include "../../ladder/climbing.elisa.inc"

module LadderInterface:
    private:
        const Success: i32 = 0

        def climbing(reason: ClimbError) -> i32:
            match reason:
                ClimbError.Shape: 20
                ClimbError.Charge: 43
                ClimbError.Cost: 43
                ClimbError.Order: 44

    public:
        def places(items: u64) -> u64:
            Climbing::places_for(items.usize()).u64()

        def numbers(items: u64, rungs: u64) -> u64:
            Climbing::numbers_for(items.usize(), rungs.usize()).u64()

        def begin(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: u64, target: f64, by_cost: u32, early: u32) -> i32 can[Abort.Panic]:
            catch Climbing::begin(Climb{places: places, numbers: numbers}, heights, costs, start.usize(), target, by_cost != 0, early != 0):
                _: Success
                error reason: climbing(reason)

        def advance(places: mutable view[u64], numbers: mutable view[f64], charges: view[f64], step: mutable view[i64], measures: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return 20 if step.len != 3 or measures.len != 2
            catch Climbing::advance(Climb{places: places, numbers: numbers}, charges):
                next:
                    step[0] <- next.state.i64()
                    step[1] <- next.item.i64()
                    step[2] <- next.rung.i64()
                    measures[0] <- next.bound
                    measures[1] <- next.spent
                    Success
                error reason:
                    climbing(reason)

export fn elisa_agent_ladder_places(items: u64) -> u64 = LadderInterface::places
export fn elisa_agent_ladder_numbers(items: u64, rungs: u64) -> u64 = LadderInterface::numbers
export fn elisa_agent_ladder_begin(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: u64, target: f64, by_cost: u32, early: u32) -> i32 = LadderInterface::begin
export fn elisa_agent_ladder_advance(places: mutable view[u64], numbers: mutable view[f64], charges: view[f64], step: mutable view[i64], measures: mutable view[f64]) -> i32 = LadderInterface::advance
