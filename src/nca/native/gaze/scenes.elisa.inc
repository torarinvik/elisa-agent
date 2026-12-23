"""
The scene that a gaze moves over: the order in which looks are scattered, and the positions at which a block that is
missing is looked for (THEORY §54.7, §54.11–54.12).

A grid marks positions: for each axis it has a step and the coordinate, below the step, that the marked ones share. A
ring lists the offsets, nearest first, at which a block on a grid is met that moved no further than the reach. A lattice
lists the marked positions of the scene in the order of the scatter. Both are kept once made.
"""
include "std:collections.elisa"
include "../planner/rows.elisa.inc"
include "../planning_parts/word_table.elisa.inc"

error GazeError:
    # Numbers that do not fit together, or a setting without a meaning.
    Malformed
    # The caller could not go on, or named a value out of turn.
    Stopped

# Row g belongs to the grid interned as g.
struct GridRows:
    grids: mutable WordTable
    rows: mutable NumberRows

# Positions are numbered row by row, and `weights` has how many a step along each axis passes.
struct GazeScene:
    memory: owned region
    shape: mutable darray[i64] @memory
    weights: mutable darray[i64] @memory
    order: mutable darray[i64] @memory
    reach: i64
    rings: mutable GridRows @memory
    lattices: mutable GridRows @memory
    # Room to write a grid.
    grid: mutable darray[i64] @memory

module GazeScenes:
    private:
        const LongestReach: i64 = 1 << 16
        const LargestRing: i64 = 1 << 24

        def less(left: i64, right: i64) -> bool:
            left < right

        def marked(scene: GazeScene&, grid: view[i64], number: i64) -> bool can[Abort.Panic]:
            not any axis in 0..<scene.shape.count where coordinate(scene, number, axis) % grid[2 * axis] != grid[2 * axis + 1]

        # How many offsets a ring has along an axis: from the last step within the reach to the first at it or beyond.
        def across(step: i64, reach: i64) -> i64 can[Abort.Panic]:
            requires step > 0 and reach > 0
            (reach + reach / step * step + 2 * step - 1) / step

        # How many offsets of a ring share all coordinates before `axis` and that along it.
        def behind(grid: view[i64], reach: i64, axis: usize) -> i64 can[Abort.Panic]:
            (count * across(grid[2 * later], reach) for later in axis + 1..<grid.len / 2 with count: i64 = 1)

        def offset(grid: view[i64], reach: i64, number: i64, axis: usize) -> i64 can[Abort.Panic]:
            step: i64 = grid[2 * axis]
            (number / behind(grid, reach, axis) % across(step, reach) - reach / step) * step

        # Offsets go by the longest of their steps, then by the sum of all, then by their coordinates.
        def distance(grid: view[i64], reach: i64, number: i64) -> i64 can[Abort.Panic]:
            longest: i64 = (max(most, offset(grid, reach, number, axis).abs()) for axis in 0..<grid.len / 2 with most: i64 = 0)
            total: i64 = (sum + offset(grid, reach, number, axis).abs() for axis in 0..<grid.len / 2 with sum: i64 = 0)
            longest * (2 * reach * (grid.len / 2).i64() + 1) + total

        # How many offsets a ring has, or one more than the most that are allowed.
        def ring_size(grid: view[i64], reach: i64) -> i64 can[Abort.Panic]:
            (min(LargestRing + 1, every * min(LargestRing + 1, across(grid[2 * axis], reach))) for axis in 0..<grid.len / 2 with every: i64 = 1)

        # A ring's offsets as numbers, the less the nearer, whose rest by the size of the ring says which offset it is.
        def ring(grid: view[i64], reach: i64, every: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [distance(grid, reach, number) * every + number for number in 0..<every if distance(grid, reach, number) > 0]

        def keep_ring(scene: mutable GazeScene&, keys: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for key in keys |scene|:
                for axis in 0..<scene.shape.count |scene|:
                    scene.rings.rows.values.push(offset(scene.grid[:], scene.reach, key % ring_size(scene.grid[:], scene.reach), axis))
            scene.rings.rows.ends.push(scene.rings.rows.values.count.i64())
            WordTables::append(&scene.rings.grids, scene.grid[:])

        # How many positions a scene of this shape has, or -1 if more than `most` or none.
        def positions(shape: view[i64], most: i64) -> i64 can[Abort.Panic]:
            for side in shape |places: i64 = 1| -> places:
                return -1 if side < 1 or side > most
                places <- places * side
                return -1 if places > most

    public:
        def no_grids() -> GridRows can[Memory.Allocate]:
            GridRows{grids: WordTables::empty(), rows: Rows::empty()}

        # A scene of this shape, whose looks are scattered over the positions in this order.
        def opened(shape: view[i64], order: view[i64], reach: i64) -> GazeScene error[GazeError] can[Memory.Allocate, Abort.Panic]:
            raise GazeError.Malformed if shape.len == 0 or reach < 1 or reach > LongestReach or positions(shape, order.len.i64()) != order.len.i64()
            raise GazeError.Malformed if any number in order where number < 0 or number >= order.len.i64()
            region memory(4096)
            GazeScene{memory: move memory, shape: shape.clone(), weights: [(weight * side for side in shape[axis + 1:] with weight: i64 = 1) for axis in 0..<shape.len], order: order.clone(), reach: reach, rings: no_grids(), lattices: no_grids(), grid: [0 for _ in 0..<2 * shape.len]}

        # Where a numbered position lies along an axis.
        def coordinate(scene: GazeScene&, number: i64, axis: usize) -> i64 can[Abort.Panic]:
            number / scene.weights[axis] % scene.shape[axis]

        def found(kept: GridRows&, grid: view[i64]) -> i64 can[Abort.Panic]:
            WordTables::find(&kept.grids, grid)

        # Whether the ring of the scene's grid at hand has no more offsets than are allowed.
        def fits(scene: GazeScene&) -> bool can[Abort.Panic]:
            ring_size(scene.grid[:], scene.reach) <= LargestRing

        # Keeps the ring of the scene's grid at hand.
        def add_ring(scene: mutable GazeScene&) -> void can[Memory.Allocate, Abort.Panic]:
            return if found(&scene.rings, scene.grid[:]) >= 0
            keys: mutable darray[i64] = ring(scene.grid[:], scene.reach, ring_size(scene.grid[:], scene.reach))
            _ = |keys|
                sort(&keys, less)
            keep_ring(scene, keys[:])

        def add_lattice(scene: mutable GazeScene&) -> void can[Memory.Allocate, Abort.Panic]:
            return if found(&scene.lattices, scene.grid[:]) >= 0
            region lattice_scope:
                marks: darray[i64] = lattice(scene, scene.grid[:])
                keep(&scene.lattices, scene.grid[:], marks[:])

        def lattice(scene: GazeScene&, grid: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [number for number in scene.order if marked(scene, grid, number)]

        def keep(kept: mutable GridRows&, grid: view[i64], row: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            WordTables::append(&kept.grids, grid)
            Rows::add(&kept.rows, row)
