include "../../src/nca/native/planner/witnesses.elisa.inc"

# The plan of one request and its library in the words that the episodes kernel reads, with those of the types asked for.
struct PlannedWords:
    witness: darray[i64]
    arities: darray[i64]
    contracts: WordRows
    types: WordRows

def row_of[@rows](rows: WordRows& @rows, row: usize) -> view[i64] @rows can[Abort.Panic]:
    rows.words[(rows.ends[row - 1] if row > 0 else 0):rows.ends[row]]

def bytes_of(text: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
    [byte.u8() for byte in text]

# `contracts` and `types` have a line each. The request starts from the first `inputs` types and wants the one after them.
def planned(planner: mutable RoutePlanner&, contracts: sview, types: sview, inputs: i64, depth: i64) -> PlannedWords error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
    _ = |planner|
        text: darray[u8] = bytes_of(contracts)
        costs: darray[f64] = [1.0 for _ in 0..<(count + 1 for byte in text if byte == RoutePlans::Newline with count: usize = 1)]
        try RoutePlans::installed(&planner.state, text[:], costs[:], costs[0:0])
    numbers: darray[i64] = |planner|
        try Witnesses::numbers(&planner.state.search.tables.types, bytes_of(types)[:])
    rows: WordRows = |planner|
        request: i64[3] = [inputs, numbers[inputs], depth]
        plans: darray[i64] = try Witnesses::planned(planner, numbers[0:inputs], request[:])
        try Witnesses::written(&planner.state, plans[:])
    known: TypeTable& = &planner.state.search.tables.types
    PlannedWords{witness: rows.words, arities: TypeTerms::arities(known), contracts: Witnesses::contracts(&planner.state), types: Witnesses::rows_of(known, numbers[:])}
