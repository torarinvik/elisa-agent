"""
Directions fitted by least squares to a number that each case should have (THEORY §36.41 to §36.43), also among the products of
the numbers of a vector, up to the degree that explains what the cases should have.
"""
include "./monomials.elisa.inc"
include "estimation/least_squares.elisa"
include "estimation/polynomial.elisa"

# The directions of the degrees that have one, and where the numbers of each end.
struct PolynomialGrowth:
    degrees: mutable darray[i64]
    ends: mutable darray[i64]
    directions: mutable darray[f64]

struct PolynomialRule:
    # The highest degree and how many products a vector may have.
    degree: usize
    products: usize
    # Singular values below this times the longer side of the design, relative to the largest, count as nought.
    precision: f64
    # Growing ends when no case is farther than this from what a direction and an offset say of it.
    tolerance: f64
    # Whether the cases are measured once, or anew for each fit and each comparison.
    once: bool

module Regressions:
    public:
        # The spacing of FP64 numbers at one.
        const Precision: f64 = 2.220446049250313e-16

    private:
        def told(reason: CenteredFitError) -> VectorError:
            match reason:
                CenteredFitError.Shape: VectorError.Malformed
                CenteredFitError.Numeric: VectorError.Infinite
                CenteredFitError.Unsettled: VectorError.Unfitted

        # Fits a direction among products and says whether it explains the numbers of the cases.
        def explained(values: view[f64], width: usize, targets: view[f64], basis: Monomials&, rule: PolynomialRule&, direction: mutable view[f64]) -> bool error[VectorError] can[Memory.Allocate, Abort.Panic]:
            cutoff: f64 = rule.precision * (targets.len if targets.len >= direction.len else direction.len).f64()
            catch Polynomial::fit(values, width, targets, basis.offsets[:], basis.indices[:], cutoff, rule.tolerance, direction):
                explained: explained
                error reason: raise told(reason)

        # Whether what a direction says of the cases, with an offset, is nowhere farther than the tolerance from their numbers.
        def near(values: view[f64], width: usize, targets: view[f64], basis: Monomials&, tolerance: f64, direction: view[f64]) -> bool error[VectorError] can[Memory.Allocate, Abort.Panic]:
            left: mutable darray[f64] = [0.0 for _ in targets]
            _ = |left|
                catch Polynomial::project(values, width, basis.offsets[:], basis.indices[:], direction, left[:]):
                    _: pass
                    error reason: raise told(reason)
                left[0:targets.len] <-
                    [target - left_value for target, left_value in targets.zip(left[0:targets.len])]
            offset: f64 =
                partials: mutable darray[f64] = [0.0 for _ in targets]
                get Centering::mean(left[:], partials[:]) else raise VectorError.Infinite
            raise VectorError.Infinite if any number in left where number - offset - (number - offset) != 0.0
            not any number in left where number - offset > tolerance or offset - number > tolerance

        # The same with the cases measured anew for the fit and for the comparison.
        def explained_anew(width: usize, targets: view[f64], basis: Monomials&, rule: PolynomialRule&, direction: mutable view[f64]) -> bool error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            _ = |direction|
                values: darray[f64] = try Vectors::anew(targets.len.i64(), width)
                _ = try explained(values[:], width, targets, basis, rule, direction)
            return false if nought(direction)
            values: darray[f64] = try Vectors::anew(targets.len.i64(), width)
            try near(values[:], width, targets, basis, rule.tolerance, direction)

        # Adds the direction among the products up to a degree if it is not nought, and says whether it explains the numbers.
        def fitted(growth: mutable PolynomialGrowth&, values: view[f64], width: usize, targets: view[f64], basis: Monomials&, rule: PolynomialRule&, degree: i64) -> bool error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            enough, direction =
                direction: mutable darray[f64] = [0.0 for _ in 0..<MonomialBases::count(basis)]
                enough: bool = |direction|
                    try explained(values, width, targets, basis, rule, direction[:]) if rule.once else try explained_anew(width, targets, basis, rule, direction[:])
                (enough, direction)
            return false if nought(direction[:])
            growth.degrees.push(degree)
            growth.directions.extend(direction[:])
            growth.ends.push(growth.directions.count.i64())
            enough

        def nothing() -> PolynomialGrowth can[Memory.Allocate]:
            PolynomialGrowth{degrees: [], ends: [], directions: []}

        def nought(direction: view[f64]) -> bool:
            not any number in direction where number != 0.0

        def sound(values: view[f64], width: usize, targets: view[f64], rule: PolynomialRule&) -> bool:
            return false if targets.len < 2 or rule.degree == 0 or rule.products == 0 or (rule.once and width <= rule.products and values.len != targets.len * width)
            rule.precision > 0.0 and rule.precision - rule.precision == 0.0 and rule.tolerance >= 0.0 and rule.tolerance - rule.tolerance == 0.0

    public:
        # The solution of least norm of design × solution ≈ targets, which are given row by row: a row for each of `columns`.
        # Directions that the design does not settle stay at nought.
        def solved(design: view[f64], columns: usize, targets: view[f64]) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            raise VectorError.Malformed if columns == 0 or design.len == 0 or design.len % columns != 0 or targets.len % (design.len / columns) != 0
            solution: mutable darray[f64] = [0.0 for _ in 0..<columns * (targets.len / (design.len / columns))]
            _ = |solution|
                rank: i64 =
                    rows: usize = design.len / columns
                    work: mutable darray[f64] = [0.0 for _ in 0..<LeastSquares::work_needed(rows, columns)]
                    LeastSquares::solve(design, targets, columns, Precision * (rows if rows >= columns else columns).f64(), solution[:], work[:])
                raise VectorError.Unfitted if rank < 0
            solution

        # The slope and the offset of the line that comes nearest to a number for each number. Where all are one, the mean.
        def line(inputs: view[f64], targets: view[f64]) -> (slope: f64, offset: f64) error[VectorError] can[Memory.Allocate, Abort.Panic]:
            coefficients: mutable f64[2] = []
            _ = |coefficients|
                partials: mutable darray[f64] = [0.0 for _ in inputs]
                catch LeastSquares::fit_scalar(inputs, targets, partials[:], coefficients[:]):
                    _: pass
                    error reason: raise told(reason)
            (coefficients[0], coefficients[1])

        # The direction and offset that come nearest to what the cases should have, of which the direction is given: of those
        # that serve alike the shortest.
        def slopes(values: view[f64], width: usize, targets: view[f64]) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            return [] if width == 0
            raise VectorError.Malformed if targets.len == 0 or values.len != targets.len * width
            direction: mutable darray[f64] = [0.0 for _ in 0..<width]
            _ = |direction|
                cutoff: f64 = Precision * (targets.len if targets.len >= width else width).f64()
                catch LeastSquares::solve_centered(values, targets, width, cutoff, direction[:]):
                    _: pass
                    error reason: raise told(reason)
            direction

        # Fits a direction among the products up to each degree, until one explains the numbers of the cases or there would be
        # too many products. A degree whose direction is nought is left out.
        def grown(values: view[f64], width: usize, targets: view[f64], rule: PolynomialRule&) -> PolynomialGrowth error[VectorError] can[VectorCaller, Memory.Allocate, Abort.Panic]:
            raise VectorError.Malformed if not sound(values, width, targets, rule)
            for degree in 1..=rule.degree |growth: PolynomialGrowth = nothing(), basis: Monomials = MonomialBases::none()| -> growth:
                break if width == 0 or not MonomialBases::raised(&basis, width, degree, rule.products)
                break if try fitted(&growth, values, width, targets, &basis, rule, degree.i64())
