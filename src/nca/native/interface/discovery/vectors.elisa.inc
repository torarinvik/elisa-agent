"""
The C interface of learning from cases that are measured as vectors (THEORY §36.19 to §36.43, `vectors/`).

`vectors_measure` asks the caller for the vector of each case, which must be equally long and finite:

    int64_t measure(uintptr_t context, int64_t row, double *values, size_t room)

says how many numbers the vector of the case `row` has, and writes them if there is room for so many. If there is not it is
asked once more, with room for them. An answer below 0 ends the call with status 202. `vectors_read` gives the vectors back,
one after another, and `sizes` how many cases there are and how many numbers each has.

`directions_cut` goes from the mean of one label to that of another, for at most `pairs` pairs of labels, and keeps the
directions that a cut goes with: what a direction says of a case, the sum of the products with its vector, is below the
boundary or not, with another commonest label on either side. `labels` has numbers below `categories`, each of which occurs.
With `degrees` this is done among the products of the numbers of a vector up to each of these degrees, of which there may be
`products`. The boundary is the upper number of its gap, or with `middle` the middle. `chosen` gets for each direction the place of its degree
or -1, `ends` where its numbers end, `boundaries` its boundary, and `sides` two cases that have the commonest labels below and
above it. `sizes` gets how many directions and how many numbers there are; status 87 says that they do not fit. There are at
most `pairs` directions for each degree.

`slopes_fit` finds the direction that with an offset comes nearest to a number for each case, of those that serve alike the
shortest. `polynomials_fit` does so among the products up to each degree, and ends when no case is farther than `tolerance`
from what is said of it, or when there would be more than `products`. A degree with nothing to say is left out.
`degrees`, `ends` and `numbers` get the degrees, where the numbers of each direction end, and the numbers, and `sizes` as
above. The products come in the order of `products_list`: those of fewer numbers first. It gives the places of what each
multiplies, and where these end.

`affine_fit` finds the map from vectors of `width` numbers to others that comes nearest to `outputs`. `weights` gets a row for
each number of an input and a last row of offsets. `affine_apply` writes where such a map takes `count` vectors.
"""
include "../handles.elisa.inc"
include "../../vectors/directions.elisa.inc"
include "../../vectors/regressions.elisa.inc"
include "../../vectors/affine.elisa.inc"

struct ElisaAgentDirectionRule layout(c):
    categories: i64
    pairs: i64
    products: usize
    middle: u32

struct ElisaAgentPolynomialRule layout(c):
    degree: usize
    products: usize
    tolerance: f64

module VectorInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87

        handler static CalledVectors(entry: void&, context: uintptr) for VectorCaller:
            def measure(row: i64, values: mutable darray[f64]&) -> i64:
                asked(entry, context, row, values) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # Whoever measured the cases before is not asked again, nor where a boundary goes.
        handler static KeptVectors() for VectorCaller:
            def measure(row: i64, values: mutable darray[f64]&) -> i64:
                -1

        handler static PlacedCuts() for IntervalCaller:
            def measure(row: i64, measured: mutable f64&) -> i64:
                -1

            def rank(below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64:
                -1

            def place(lower: f64, upper: f64, placed: mutable f64&) -> i64:
                -1

        # Has a case measured with the room of the case before, and again if that was too little.
        def asked(entry: void&, context: uintptr, row: i64, values: mutable darray[f64]&) -> i64 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            _ = |values|
                before: usize = values.count
                for _ in 0..<2 |values, room: usize = before / row.usize() + 1 if row > 0 else 16|:
                    values.resize(before + room)
                    length: i64 = entry.call_as[fn(uintptr, i64, mutable f64&, usize) -> i64](context, row, &values[before], room)
                    return -1 if length < 0
                    if length.usize() <= room:
                        values.resize(before + length.usize())
                        return 0
                    room <- length.usize()
            -1

        def status(reason: VectorError) -> i32:
            match reason:
                VectorError.Malformed: 200
                VectorError.Stopped: 202
                VectorError.Misplaced: 214
                VectorError.Distant: 219
                VectorError.Uneven: 223
                VectorError.Infinite: 224
                VectorError.Unprojected: 224
                VectorError.Crowded: 225
                VectorError.Unfitted: 226

        def write[T](numbers: view[T], output: mutable view[T]) -> void can[Abort.Panic]:
            for place, number in numbers.enumerate() |output|:
                output[place] <- number

        def measured(cases: i64, measure: void&, context: uintptr) -> MeasuredVectors error[VectorError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can VectorCaller with CalledVectors(measure, context):
                return try Vectors::measured(cases, 9223372036854775807)

        def cut_of(vectors: MeasuredVectors&, labels: view[i64], degrees: view[i64], rule: ElisaAgentDirectionRule&) -> CutDirections error[VectorError] can[Memory.Allocate, Abort.Panic]:
            raise VectorError.Malformed if labels.len.i64() != vectors.rows
            cases: LabelledVectors = LabelledVectors{labels: [label for label in labels], classes: rule.categories}
            wanted: DirectionRule = DirectionRule{pairs: rule.pairs, once: true, placing: BoundaryPlacing.Middle if rule.middle != 0 else BoundaryPlacing.Upper, products: rule.products}
            can VectorCaller with KeptVectors():
                can IntervalCaller with PlacedCuts():
                    return try Directions::cut(vectors, &cases, &wanted) if degrees.len == 0 else try Directions::cut_products(vectors, &cases, degrees, &wanted)

        def grown(vectors: MeasuredVectors&, targets: view[f64], rule: ElisaAgentPolynomialRule&) -> PolynomialGrowth error[VectorError] can[Memory.Allocate, Abort.Panic]:
            wanted: PolynomialRule = PolynomialRule{degree: rule.degree, products: rule.products, precision: Regressions::Precision, tolerance: rule.tolerance, once: true}
            can VectorCaller with KeptVectors():
                return try Regressions::grown(vectors.values[:], vectors.width, targets, &wanted)

        def told(cuts: CutDirections&, degrees: mutable view[i64], ends: mutable view[i64], numbers: mutable view[f64], boundaries: mutable view[f64], sides: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic]:
            sizes[0] <- cuts.ends.count.i64()
            sizes[1] <- cuts.numbers.count.i64()
            return Small if:
                degrees.len < cuts.ends.count or ends.len < cuts.ends.count or numbers.len < cuts.numbers.count
                boundaries.len < cuts.ends.count or sides.len < 2 * cuts.ends.count
            write[i64](cuts.degrees[:], degrees)
            write[i64](cuts.ends[:], ends)
            write[f64](cuts.numbers[:], numbers)
            write[f64](cuts.boundaries[:], boundaries)
            write[i64](cuts.sides[:], sides)
            Success

        def grown_told(growth: PolynomialGrowth&, degrees: mutable view[i64], ends: mutable view[i64], numbers: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Abort.Panic]:
            sizes[0] <- growth.ends.count.i64()
            sizes[1] <- growth.directions.count.i64()
            return Small if degrees.len < growth.ends.count or ends.len < growth.ends.count or numbers.len < growth.directions.count
            write[i64](growth.degrees[:], degrees)
            write[i64](growth.ends[:], ends)
            write[f64](growth.directions[:], numbers)
            Success

        def read_vectors(vectors: MeasuredVectors&, values: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Abort.Panic]:
            sizes[0] <- vectors.rows
            sizes[1] <- vectors.width.i64()
            return Small if values.len < vectors.values.count
            write[f64](vectors.values[:], values)
            Success

    public:
        def measure(cases: i64, measure: uintptr, context: uintptr, vectors: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if measure == 0 or cases < 1 or vectors.len != 1
            catch measured(cases, (measure.cast[void&] can Unsafe.PointerCast), context):
                made: Handles::settled[MeasuredVectors](move made, vectors)
                error reason: status(reason)

        def read(vectors: uintptr, values: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if vectors == 0 or sizes.len != 2
            read_vectors(Handles::at[MeasuredVectors](vectors), values, sizes)

        def close(vectors: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[MeasuredVectors](vectors)

        def cut(vectors: uintptr, labels: view[i64], degrees: view[i64], rule: ElisaAgentDirectionRule&, chosen: mutable view[i64], ends: mutable view[i64], numbers: mutable view[f64], boundaries: mutable view[f64], sides: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if vectors == 0 or sizes.len != 2
            catch cut_of(Handles::at[MeasuredVectors](vectors), labels, degrees, rule):
                cuts: told(&cuts, chosen, ends, numbers, boundaries, sides, sizes)
                error reason: status(reason)

        def slopes(vectors: uintptr, targets: view[f64], direction: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if vectors == 0
            return Small if direction.len < Handles::at[MeasuredVectors](vectors).width
            catch Regressions::slopes(Handles::at[MeasuredVectors](vectors).values[:], Handles::at[MeasuredVectors](vectors).width, targets):
                found:
                    write[f64](found[:], direction)
                    Success
                error reason: status(reason)

        def polynomials(vectors: uintptr, targets: view[f64], rule: ElisaAgentPolynomialRule&, degrees: mutable view[i64], ends: mutable view[i64], numbers: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if vectors == 0 or sizes.len != 2
            catch grown(Handles::at[MeasuredVectors](vectors), targets, rule):
                growth: grown_told(&growth, degrees, ends, numbers, sizes)
                error reason: status(reason)

        def products(width: usize, degree: usize, most: usize, ends: mutable view[i64], places: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if sizes.len != 2
            catch MonomialBases::upto(width, degree, most):
                basis:
                    sizes[0] <- MonomialBases::count(&basis).i64()
                    sizes[1] <- basis.indices.count.i64()
                    return Small if ends.len < MonomialBases::count(&basis) or places.len < basis.indices.count
                    write[i64](basis.offsets[1:], ends)
                    write[i64](basis.indices[:], places)
                    Success
                error reason: status(reason)

        def fit(inputs: view[f64], outputs: view[f64], count: usize, width: usize, weights: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if count == 0 or weights.len != (width + 1) * (outputs.len / count)
            catch AffineMaps::fitted(inputs, outputs, count, width):
                found:
                    write[f64](found[:], weights)
                    Success
                error reason: status(reason)

        def apply(weights: view[f64], count: usize, width: usize, inputs: view[f64], outputs: mutable view[f64]) -> i32 can[Abort.Panic]:
            catch AffineMaps::apply(weights, count, width, inputs, outputs):
                _: Success
                error reason: status(reason)

export fn elisa_agent_vectors_measure(cases: i64, measure: uintptr, context: uintptr, vectors: mutable view[uintptr]) -> i32 = VectorInterface::measure
export fn elisa_agent_vectors_read(vectors: uintptr, values: mutable view[f64], sizes: mutable view[i64]) -> i32 = VectorInterface::read
export fn elisa_agent_vectors_close(vectors: uintptr) -> void = VectorInterface::close
export fn elisa_agent_directions_cut(vectors: uintptr, labels: view[i64], degrees: view[i64], rule: ElisaAgentDirectionRule&, chosen: mutable view[i64], ends: mutable view[i64], numbers: mutable view[f64], boundaries: mutable view[f64], sides: mutable view[i64], sizes: mutable view[i64]) -> i32 = VectorInterface::cut
export fn elisa_agent_slopes_fit(vectors: uintptr, targets: view[f64], direction: mutable view[f64]) -> i32 = VectorInterface::slopes
export fn elisa_agent_polynomials_fit(vectors: uintptr, targets: view[f64], rule: ElisaAgentPolynomialRule&, degrees: mutable view[i64], ends: mutable view[i64], numbers: mutable view[f64], sizes: mutable view[i64]) -> i32 = VectorInterface::polynomials
export fn elisa_agent_products_list(width: usize, degree: usize, most: usize, ends: mutable view[i64], places: mutable view[i64], sizes: mutable view[i64]) -> i32 = VectorInterface::products
export fn elisa_agent_affine_fit(inputs: view[f64], outputs: view[f64], count: usize, width: usize, weights: mutable view[f64]) -> i32 = VectorInterface::fit
export fn elisa_agent_affine_apply(weights: view[f64], count: usize, width: usize, inputs: view[f64], outputs: mutable view[f64]) -> i32 = VectorInterface::apply
