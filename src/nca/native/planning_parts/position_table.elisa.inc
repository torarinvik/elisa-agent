"""
The position graph as Python holds it: Elisa finds the room it takes and owns its columns, which Python and
later calls read in place.
"""

# A vertex column has a cell for each vertex, a rule column one for each rule. `inputs` holds each rule's
# ports, ending at `ends`.
struct PositionColumns:
    vertices: darray[i64]
    given: darray[u8]
    positions: darray[i64]
    outputs: darray[i64]
    origins: darray[i64]
    ends: darray[i64]
    inputs: darray[i64]
    generations: darray[i64]

struct PositionTable:
    memory: owned region
    vertices: view[i64] @memory
    given: view[u8] @memory
    positions: view[i64] @memory
    outputs: view[i64] @memory
    origins: view[i64] @memory
    ends: view[i64] @memory
    inputs: view[i64] @memory
    generations: view[i64] @memory

module PositionTables:
    public:
        # The scoped graph that positions are added to.
        struct PositionSource:
            width: i64
            limits: view[i64]
            supplied: view[i64]
            required: view[i64]
            outputs: view[i64]
            splits: view[i64]
            ends: view[i64]
            inputs: view[i64]
            installed: view[i64]
            patterns: view[u8]

    private:
        # A graph's cell takes eight numbers of eight bytes while it is built, and a flag.
        const CellBytes: i64 = 65
        const FirstCapacity: i64 = 64

        # The graph in at most `capacity` cells of each kind, or nothing where that is too few.
        def within(source: PositionSource&, capacity: i64) -> PositionColumns? error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            vertices: mutable darray[i64] = [0 for _ in 0..<capacity]
            given: mutable darray[u8] = [0 for _ in 0..<capacity]
            positions: mutable darray[i64] = [0 for _ in 0..<capacity]
            targets: mutable darray[i64] = [0 for _ in 0..<capacity]
            origins: mutable darray[i64] = [0 for _ in 0..<capacity]
            boundaries: mutable darray[i64] = [0 for _ in 0..<capacity]
            children: mutable darray[i64] = [0 for _ in 0..<capacity]
            claims: mutable darray[i64] = [0 for _ in 0..<capacity]
            generations: mutable darray[i64] = [0 for _ in 0..<capacity]
            catch Positions::expand(source.width, source.limits, source.supplied, source.required, source.outputs, source.splits, source.ends, source.inputs, vertices[:], given[:], positions[:], targets[:], origins[:], boundaries[:], children[:], claims[:], source.installed, generations[:], source.patterns):
                used:
                    PositionColumns{vertices: vertices[0:used.vertices].clone(), given: given[0:used.vertices].clone(), positions: positions[0:used.vertices].clone(), outputs: targets[0:used.rules].clone(), origins: origins[0:used.rules].clone(), ends: boundaries[0:used.rules].clone(), inputs: children[0:used.ports].clone(), generations: generations[0:used.rules].clone()}
                error reason:
                    raise reason if reason != PlanningError.ResourceLimit
                    null

        # The graph in the first capacity that holds it, doubling up to what `budget` bytes allow.
        def fitted(source: PositionSource&, budget: i64) -> PositionColumns error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            most: i64 = budget / CellBytes
            least: i64 =
                wanted: i64 = source.width if source.width > source.inputs.len.i64() else source.inputs.len.i64()
                wanted if wanted > FirstCapacity else FirstCapacity
            while true |capacity: mutable i64 = least if least < most else most|:
                if (try within(source, capacity)) is columns:
                    return columns
                raise PlanningError.ResourceLimit if capacity == most
                capacity <- 2 * capacity if capacity < most - capacity else most

        # A copy of the columns in memory of their own.
        def retained(found: PositionColumns&) -> PositionTable can[Abort.Panic, Memory.Allocate]:
            region memory(4096)
            vertices: darray[i64] @memory = found.vertices.clone()
            given: darray[u8] @memory = found.given.clone()
            positions: darray[i64] @memory = found.positions.clone()
            outputs: darray[i64] @memory = found.outputs.clone()
            origins: darray[i64] @memory = found.origins.clone()
            ends: darray[i64] @memory = found.ends.clone()
            inputs: darray[i64] @memory = found.inputs.clone()
            generations: darray[i64] @memory = found.generations.clone()
            PositionTable{memory: move memory, vertices: vertices[:], given: given[:], positions: positions[:], outputs: outputs[:], origins: origins[:], ends: ends[:], inputs: inputs[:], generations: generations[:]}

    public:
        def table(source: PositionSource&, budget: i64) -> PositionTable error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            raise PlanningError.InvalidWorkspace if budget < 0
            found: PositionColumns = try fitted(source, budget)
            retained(&found)
