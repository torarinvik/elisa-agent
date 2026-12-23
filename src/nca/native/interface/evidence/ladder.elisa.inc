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

`begin_asking` begins a climb that also asks. ORDER is 0 to climb by charge, 1
by charge for cost and 2 by scores. ASKS adds 1 to give up early as above, 2 to
be asked for a floor and 4 to be asked whether to stop. State 3 wants a number
below which no further reading can bring the sum of the charges: above the
target it ends the climb. State 4 wants nought to go on. State 5 wants a score
for each item that `candidates` lists, and the first greatest one climbs; a
score that is no number answers 246. Give the answers to `advance`.

`rungs` writes the rung that each item was read at last, or at first is to be
read up to, and `settled` lists the items at the last rung of their ladder,
whose charges a floor may count on. COUNT gets how many were written.

`account` stands in for `advance` where a reading is asked for: it charges the
ITEMS listed, each once, and no others, which then do not climb. With SETTLED 0
the account has no sum, and gives no answer. `measures` may have room for a
third number, the plain sum of the charges of the items that can still climb.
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
                # The caller goes through the climb itself, so no host can fail here.
                ClimbError.Order | ClimbError.Host: 44
                ClimbError.Score: 246

        def told(next: ClimbStep, step: mutable view[i64], measures: mutable view[f64]) -> i32 can[Abort.Panic]:
            step[0] <- next.state.i64()
            step[1] <- next.item.i64()
            step[2] <- next.rung.i64()
            measures[0] <- next.bound
            measures[1] <- next.spent
            if measures.len == 3:
                measures[2] <- next.open
            Success

        def fits(step: view[i64], measures: view[f64]) -> bool:
            step.len == 3 and (measures.len == 2 or measures.len == 3)

    public:
        def places(items: u64) -> u64:
            Climbing::places_for(items.usize()).u64()

        def numbers(items: u64, rungs: u64) -> u64:
            Climbing::numbers_for(items.usize(), rungs.usize()).u64()

        def begin(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: u64, target: f64, by_cost: u32, early: u32) -> i32 can[Abort.Panic]:
            catch Climbing::begin(Climb{places: places, numbers: numbers}, heights, costs, start.usize(), target, ClimbHabits{order: ClimbOrder.ByCost if by_cost != 0 else ClimbOrder.ByCharge, early: early != 0, floor: false, stop: false}):
                _: Success
                error reason: climbing(reason)

        def begin_asking(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: u64, target: f64, order: u32, asks: u32) -> i32 can[Abort.Panic]:
            return 20 if order > 2 or asks > 7
            habits: ClimbHabits = ClimbHabits{order: ClimbOrder.ByCharge if order == 0 else ClimbOrder.ByCost if order == 1 else ClimbOrder.ByScore, early: asks & 1 != 0, floor: asks & 2 != 0, stop: asks & 4 != 0}
            catch Climbing::begin(Climb{places: places, numbers: numbers}, heights, costs, start.usize(), target, habits):
                _: Success
                error reason: climbing(reason)

        def advance(places: mutable view[u64], numbers: mutable view[f64], charges: view[f64], step: mutable view[i64], measures: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return 20 if not fits(step, measures)
            catch Climbing::advance(Climb{places: places, numbers: numbers}, charges):
                next: told(next, step, measures)
                error reason: climbing(reason)

        def account(places: mutable view[u64], numbers: mutable view[f64], items: view[i64], charges: view[f64], settled: u32, step: mutable view[i64], measures: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return 20 if not fits(step, measures)
            catch Climbing::account(Climb{places: places, numbers: numbers}, ClimbAccount{items: items, charges: charges, settled: settled != 0}):
                next: told(next, step, measures)
                error reason: climbing(reason)

        def candidates(places: mutable view[u64], numbers: mutable view[f64], items: mutable view[i64], charges: mutable view[f64], costs: mutable view[f64], count: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Climbing::candidates(Climb{places: places, numbers: numbers}):
                found:
                    return 20 if count.len != 1 or items.len < found.count or charges.len < found.count or costs.len < found.count
                    count[0] <- found.count.u64()
                    for place, candidate in found.enumerate() |items, charges, costs| -> Success:
                        items[place] <- candidate.item.i64()
                        charges[place] <- candidate.charge
                        costs[place] <- candidate.cost
                error reason: climbing(reason)

        def listed(found: view[i64], items: mutable view[i64], count: mutable view[u64]) -> i32 can[Abort.Panic]:
            return 20 if count.len != 1 or items.len < found.len
            count[0] <- found.len.u64()
            for place, item in found.enumerate() |items| -> Success:
                items[place] <- item

        def rungs(places: mutable view[u64], numbers: mutable view[f64], levels: mutable view[i64], count: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Climbing::rungs(Climb{places: places, numbers: numbers}):
                found: listed(found[:], levels, count)
                error reason: climbing(reason)

        def settled(places: mutable view[u64], numbers: mutable view[f64], items: mutable view[i64], count: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Climbing::settled(Climb{places: places, numbers: numbers}):
                found: listed(found[:], items, count)
                error reason: climbing(reason)

export fn elisa_agent_ladder_places(items: u64) -> u64 = LadderInterface::places
export fn elisa_agent_ladder_numbers(items: u64, rungs: u64) -> u64 = LadderInterface::numbers
export fn elisa_agent_ladder_begin(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: u64, target: f64, by_cost: u32, early: u32) -> i32 = LadderInterface::begin
export fn elisa_agent_ladder_advance(places: mutable view[u64], numbers: mutable view[f64], charges: view[f64], step: mutable view[i64], measures: mutable view[f64]) -> i32 = LadderInterface::advance
export fn elisa_agent_ladder_begin_asking(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: u64, target: f64, order: u32, asks: u32) -> i32 = LadderInterface::begin_asking
export fn elisa_agent_ladder_account(places: mutable view[u64], numbers: mutable view[f64], items: view[i64], charges: view[f64], settled: u32, step: mutable view[i64], measures: mutable view[f64]) -> i32 = LadderInterface::account
export fn elisa_agent_ladder_candidates(places: mutable view[u64], numbers: mutable view[f64], items: mutable view[i64], charges: mutable view[f64], costs: mutable view[f64], count: mutable view[u64]) -> i32 = LadderInterface::candidates
export fn elisa_agent_ladder_rungs(places: mutable view[u64], numbers: mutable view[f64], levels: mutable view[i64], count: mutable view[u64]) -> i32 = LadderInterface::rungs
export fn elisa_agent_ladder_settled(places: mutable view[u64], numbers: mutable view[f64], items: mutable view[i64], count: mutable view[u64]) -> i32 = LadderInterface::settled
