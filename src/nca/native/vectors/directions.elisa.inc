"""
Directions from the mean of one category to that of another, and what they say of cases (THEORY §36.20 to §36.22, §36.38). Of
what a direction says one cut may be made that tells the cases apart by their labels.
"""
include "./monomials.elisa.inc"
include "../intervals/fitting.elisa.inc"
include "./prototypes.elisa.inc"
include "estimation/centered_fit.elisa"

struct DirectionRule:
    # How many pairs of categories are compared, also of those whose means are alike.
    pairs: i64
    # Whether the cases are measured once, or anew each time that they are used.
    once: bool
    placing: BoundaryPlacing
    # How many products a vector may have.
    products: usize

# Directions that a cut goes with: the place of the degree that a direction was fitted for, where its numbers end, the
# boundary, and a case with the commonest label below and above it.
struct CutDirections:
    degrees: mutable darray[i64]
    ends: mutable darray[i64]
    numbers: mutable darray[f64]
    boundaries: mutable darray[f64]
    sides: mutable darray[i64]

module Directions:
    private:
        # The mean of each category.
        def means(values: view[f64], width: usize, cases: LabelledVectors&) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            try VectorPrototypes::of_each(values, width, cases, 1, 0)

        # What a vector gives in a direction: the exact sum of the rounded products, rounded once.
        def said(vector: view[f64], direction: view[f64], partials: mutable view[f64]) -> f64 error[VectorError] can[Abort.Panic]:
            get Centering::dot(vector, direction, partials) else raise VectorError.Unprojected

        def told(reason: IntervalError) -> VectorError:
            match reason:
                IntervalError.Malformed: VectorError.Malformed
                IntervalError.Stopped: VectorError.Stopped
                IntervalError.Unmeasured: VectorError.Infinite
                IntervalError.Unranked: VectorError.Malformed
                IntervalError.Misplaced: VectorError.Misplaced

        # Whether a cut of what a direction says of the cases tells some apart. Writes its boundary and a case for either side.
        def cuts(scores: view[f64], cases: LabelledVectors&, placing: BoundaryPlacing, boundary: mutable view[f64], sides: mutable view[i64]) -> bool error[VectorError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            catch Intervals::cut(scores, cases.labels[:], cases.classes, FittingWay{ranking: CutRanking.Lowest, placing: placing}, boundary, sides):
                parts: parts > 1
                error reason: raise told(reason)

        # Adds a direction if there is such a cut.
        def add_cut(found: mutable CutDirections&, degree: i64, direction: view[f64], scores: view[f64], cases: LabelledVectors&, placing: BoundaryPlacing) -> void error[VectorError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            _ = |found|
                boundary: mutable f64[1] = [0.0]
                sides: mutable i64[2] = [0, 0]
                if try cuts(scores, cases, placing, boundary[:], sides[:]):
                    found.degrees.push(degree)
                    found.numbers.extend(direction)
                    found.ends.push(found.numbers.count.i64())
                    found.boundaries.push(boundary[0])
                    found.sides.extend(sides[:])

        # Adds the directions between categories that a cut goes with. `seen` has the vectors of the cases, products already if
        # there is a basis; without `once` the cases are measured anew for what each direction says.
        def add_cuts(found: mutable CutDirections&, degree: i64, seen: view[f64], width: usize, basis: Monomials&, cases: LabelledVectors&, rule: DirectionRule&) -> void error[VectorError] can[VectorCaller, IntervalCaller, Memory.Allocate, Abort.Panic]:
            size: usize = width if degree < 0 else MonomialBases::count(basis)
            return if size == 0
            directions: darray[f64] = try between((try means(seen, size, cases))[:], size, rule.pairs)
            for place in 0..<directions.count / size |found|:
                direction: view[f64] = directions[place * size:(place + 1) * size]
                scores: darray[f64] = try scored(seen, size, direction) if rule.once else try scored((try vectors_now(width, basis, degree >= 0, cases.labels.count.i64()))[:], size, direction)
                try add_cut(found, degree, direction, scores[:], cases, rule.placing)

        def vectors_now(width: usize, basis: Monomials&, multiplied: bool, cases: i64) -> darray[f64] error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            values: darray[f64] = try Vectors::anew(cases, width)
            return values if not multiplied
            try MonomialBases::lifted(values[:], width, basis)

        def nothing() -> CutDirections can[Memory.Allocate]:
            CutDirections{degrees: [], ends: [], numbers: [], boundaries: [], sides: []}

    public:
        # The differences of the first pairs of vectors, a later one less an earlier one, without those that are nought.
        def between(vectors: view[f64], width: usize, pairs: i64) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            requires width > 0
            for first in 0..<vectors.len / width |found: darray[f64] = [], left: i64 = pairs| -> found:
                for second in first + 1..<vectors.len / width |found, left|:
                    break if left == 0
                    left <- left - 1
                    difference: darray[f64] = [vectors[second * width + column] - vectors[first * width + column] for column in 0..<width]
                    raise VectorError.Infinite if not Vectors::finite(difference[:])
                    found.extend(difference[:]) if any number in difference where number != 0.0

        # What a direction says of each vector.
        def scored(vectors: view[f64], width: usize, direction: view[f64]) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            requires width > 0 and direction.len == width
            for row in 0..<vectors.len / width |scores: darray[f64] = [], partials: mutable darray[f64] = [0.0 for _ in direction]| -> scores:
                scores.push(try said(vectors[row * width:(row + 1) * width], direction, partials[:]))

        # What a direction says of one vector.
        def score(vector: view[f64], direction: view[f64]) -> f64 error[VectorError] can[Memory.Allocate, Abort.Panic]:
            raise VectorError.Uneven if vector.len != direction.len
            partials: mutable darray[f64] = [0.0 for _ in direction]
            try said(vector, direction, partials[:])

        # The directions between the means of categories.
        def fitted(measured: MeasuredVectors&, cases: LabelledVectors&, pairs: i64) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            return [] if measured.width == 0
            try between((try means(measured.values[:], measured.width, cases))[:], measured.width, pairs)

        # The directions between the means of categories that a cut goes with.
        def cut(measured: MeasuredVectors&, cases: LabelledVectors&, rule: DirectionRule&) -> CutDirections error[VectorError] can[VectorCaller, IntervalCaller, Memory.Allocate, Abort.Panic]:
            found: mutable CutDirections = nothing()
            _ = |found|
                basis: Monomials = MonomialBases::none()
                try add_cuts(&found, -1, measured.values[:], measured.width, &basis, cases, rule)
            found

        # The same among the products of the vectors up to each of some degrees. Without `once` only the width that was measured
        # counts.
        def cut_products(measured: MeasuredVectors&, cases: LabelledVectors&, degrees: view[i64], rule: DirectionRule&) -> CutDirections error[VectorError] can[VectorCaller, IntervalCaller, Memory.Allocate, Abort.Panic]:
            for place, degree in degrees.enumerate() |found: CutDirections = nothing()| -> found:
                raise VectorError.Malformed if degree < 1
                basis: Monomials = try MonomialBases::upto(measured.width, degree.usize(), rule.products)
                seen: darray[f64] = try MonomialBases::lifted(measured.values[:], measured.width, &basis) if rule.once else try vectors_now(measured.width, &basis, true, cases.labels.count.i64())
                try add_cuts(&found, place.i64(), seen[:], measured.width, &basis, cases, rule)
