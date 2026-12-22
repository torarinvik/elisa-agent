# Climbs of ladders as Python calls them.
include "./climbing.elisa.inc"

struct LadderStep:
    # 0 to read ITEM at RUNG, 1 where the charges meet the target and 2 where nothing more can be done.
    state: i64
    item: i64
    rung: i64
    bound: f64
    spent: f64

def ladder_begin(places: mutable view[u64], numbers: mutable view[f64], heights: view[i64], costs: view[f64], start: i64, target: f64, by_cost: bool, early: bool) -> void error[ClimbError] can[Abort.Panic]:
    raise ClimbError.Shape if start < 0
    try Climbing::begin(Climb{places: places, numbers: numbers}, heights, costs, start.usize(), target, by_cost, early)

def ladder_advance(places: mutable view[u64], numbers: mutable view[f64], charges: view[f64]) -> LadderStep error[ClimbError] can[Abort.Panic, Memory.Allocate]:
    step = try Climbing::advance(Climb{places: places, numbers: numbers}, charges)
    LadderStep{state: step.state.i64(), item: step.item.i64(), rung: step.rung.i64(), bound: step.bound, spent: step.spent}
