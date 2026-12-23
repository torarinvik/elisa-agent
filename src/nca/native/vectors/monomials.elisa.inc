"""
The products of the numbers of a vector up to a degree (THEORY §36.21): first the numbers themselves, then for each degree
the products of so many of them, a number taken as often as one likes, by the places of what is multiplied.
"""
include "./measuring.elisa.inc"

# Each product has the places of its factors from one offset to the next.
struct Monomials:
    offsets: mutable darray[i64]
    indices: mutable darray[i64]

module MonomialBases:
    private:
        # Counted with the product of nothing there are C(width + degree, degree) of them up to a degree. The divisor is reduced
        # first, so that the other factor can be multiplied within the budget.
        def size(before: usize, width: usize, degree: usize, most: usize) -> usize:
            reduced, scale =
                divisor: usize =
                    while right != 0 |left: usize = width, right: usize = degree| -> left:
                        left, right <- (right, left % right)
                (before / (degree / divisor), (width + degree) / divisor)
            0 if reduced > (most + 1) / scale else reduced * scale - 1

        # The places after `powers` in order, or as they are where none come after.
        def advance(powers: mutable view[i64], width: usize) -> void can[Abort.Panic]:
            position: usize =
                while end > 0 and powers[end - 1] == (width - 1).i64() |end: usize = powers.len| -> end:
                    end <- end - 1
            return if position == 0
            next: i64 = powers[position - 1] + 1
            for index in position - 1..<powers.len |powers|:
                powers[index] <- next

        def multiplied(values: view[f64], factors: view[i64]) -> f64 can[Abort.Panic]:
            (product * values[factor] for factor in factors with product: f64 = 1.0)

    public:
        def none() -> Monomials can[Memory.Allocate]:
            Monomials{offsets: [0], indices: []}

        def count(basis: Monomials&) -> usize:
            basis.offsets.count - 1

        # Whether there are at most `most` products up to a degree. C(width + degree, degree) is reached over the smaller of the
        # two, so in few steps.
        def fits(width: usize, degree: usize, most: usize) -> bool can[Abort.Panic]:
            for step in 1..=(width if width < degree else degree) |before: usize = 1|:
                before <-
                    terms: usize = size(before, degree if width < degree else width, step, most)
                    return false if terms == 0
                    terms + 1
            true

        # Adds the products of `degree` numbers to those of all degrees below it. False where there would be more than `most`.
        def raised(basis: mutable Monomials&, width: usize, degree: usize, most: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            requires width > 0 and degree > 0 and most > 0
            _ = |basis|
                terms: usize = size(basis.offsets.count, width, degree, most)
                return false if terms == 0
                for _ in basis.offsets.count - 1..<terms |basis, powers: mutable darray[i64] = [0 for _ in 0..<degree]|:
                    basis.indices.extend(powers[:])
                    basis.offsets.push(basis.indices.count.i64())
                    advance(powers[:], width)
            true

        # All products up to a degree.
        def upto(width: usize, degree: usize, most: usize) -> Monomials error[VectorError] can[Memory.Allocate, Abort.Panic]:
            raise VectorError.Malformed if degree == 0 or most == 0
            return none() if width == 0
            for raising in 1..=degree |basis: Monomials = none()| -> basis:
                raise VectorError.Crowded if not raised(&basis, width, raising, most)

        # The products of each of some vectors.
        def lifted(values: view[f64], width: usize, basis: Monomials&) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            for row in 0..<(values.len / width if width > 0 else 0) |products: darray[f64] = []| -> products:
                for term in 0..<count(basis) |products|:
                    products.push(multiplied(values[row * width:(row + 1) * width], basis.indices[basis.offsets[term]:basis.offsets[term + 1]]))
                raise VectorError.Infinite if not Vectors::finite(products[products.count - count(basis):])
