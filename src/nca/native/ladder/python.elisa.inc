# Climbs of ladders as Python calls them.
include "./climbing.elisa.inc"

struct LadderStep:
    # A `ClimbState`, and where that is a reading the item to read and the rung to read it with.
    state: i64
    item: i64
    rung: i64
    bound: f64
    spent: f64
    open: f64

def ladder_step(step: ClimbStep) -> LadderStep:
    LadderStep{state: step.state.i64(), item: step.item.i64(), rung: step.rung.i64(), bound: step.bound, spent: step.spent, open: step.open}

# How many numbers the two arrays of a climb hold.
def ladder_sizes(items: usize, rungs: usize) -> darray[usize] can[Memory.Allocate]:
    [Climbing::places_for(items), Climbing::numbers_for(items, rungs)]

def ladder_begin(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: i64, target: f64, order: i64, early: bool, floor: bool, stop: bool) -> void error[ClimbError] can[Abort.Panic]:
    raise ClimbError.Shape if start < 0 or order < 0 or order > 2
    habits: ClimbHabits = ClimbHabits{order: ClimbOrder.ByCharge if order == 0 else ClimbOrder.ByCost if order == 1 else ClimbOrder.ByScore, early: early, floor: floor, stop: stop}
    try Climbing::begin(Climb{places: places, numbers: numbers}, heights, costs, start.usize(), target, habits)

def ladder_advance(places: mutable view[u64], numbers: mutable view[f64], answer: view[f64]) -> LadderStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
    ladder_step(try Climbing::advance(Climb{places: places, numbers: numbers}, answer))

def ladder_account(places: mutable view[u64], numbers: mutable view[f64], items: view[i64], charges: view[f64], settled: bool) -> LadderStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
    ladder_step(try Climbing::account(Climb{places: places, numbers: numbers}, ClimbAccount{items: items, charges: charges, settled: settled}))

def ladder_candidates(places: mutable view[u64], numbers: mutable view[f64]) -> darray[ClimbCandidate] error[ClimbError] can[Abort.Panic, Memory.Allocate]:
    try Climbing::candidates(Climb{places: places, numbers: numbers})

def ladder_rungs(places: mutable view[u64], numbers: mutable view[f64]) -> darray[i64] error[ClimbError] can[Abort.Panic, Memory.Allocate]:
    try Climbing::rungs(Climb{places: places, numbers: numbers})

def ladder_settled(places: mutable view[u64], numbers: mutable view[f64]) -> darray[i64] error[ClimbError] can[Abort.Panic, Memory.Allocate]:
    try Climbing::settled(Climb{places: places, numbers: numbers})
