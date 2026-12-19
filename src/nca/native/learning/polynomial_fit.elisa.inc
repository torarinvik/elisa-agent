include "./monomials.elisa.inc"
include "./regression.elisa.inc"

struct PolynomialGrowth:
    degrees: darray[i64]
    ends: darray[i64]
    directions: darray[f64]

module PolynomialFit:
    public:
        def grow(inputs: view[f64], width: usize, targets: view[f64], max_degree: usize, max_terms: usize, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                width == 0 or inputs.len % width != 0 or inputs.len / width != targets.len
                max_degree == 0 or max_terms == 0 or targets.len < 2
                max_degree > 0x7FFFFFFFFFFFFFFF.usize() or max_terms > 0x7FFFFFFFFFFFFFFF.usize()
                not (precision > 0.0) or precision - precision != 0.0
                not (tolerance >= 0.0) or tolerance - tolerance != 0.0
            degrees, ends, directions =
                for degree in 1..=max_degree |offsets: mutable darray[i64] = [0], indices: mutable darray[i64] = [], degrees: mutable darray[i64] = [], ends: mutable darray[i64] = [], directions: mutable darray[f64] = []| -> (degrees, ends, directions):
                    status: DegreeFit = |offsets, indices, directions|
                        terms: usize = basis_size(offsets.len, width, degree, max_terms)
                        if terms == 0:
                            DegreeFit.Exhausted
                        else:
                            raise EpisodeError.InvalidContract if targets.len > 0x0FFFFFFFFFFFFFFF.usize() / terms
                            append_degree(width, degree, terms, offsets, indices) can[Memory.Allocate, Abort.Panic]
                            direction: mutable darray[f64] = [0.0 for _ in 0..<terms]
                            fitted: bool =
                                cutoff: f64 = precision * (targets.len if targets.len >= terms else terms).f64()
                                try (fit(inputs, width, targets, offsets[:], indices[:], cutoff, tolerance, direction[:]) can[Memory.Allocate, Abort.Panic])
                            if all weight in direction where weight == 0.0:
                                DegreeFit.Empty
                            else:
                                directions <- directions.extend(direction[:])
                                DegreeFit.Settled if fitted else DegreeFit.Fitted
                    break if status == DegreeFit.Exhausted
                    continue if status == DegreeFit.Empty
                    degrees <- degrees.push(degree.i64())
                    ends <- ends.push(directions.len.i64())
                    break if status == DegreeFit.Settled
            PolynomialGrowth{degrees: degrees, ends: ends, directions: directions}

        # Fit one complete basis and check its residual after allowing an offset.
        def fit(inputs: view[f64], width: usize, targets: view[f64], offsets: view[i64], indices: view[i64], cutoff: f64, tolerance: f64, direction: mutable view[f64]) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                width == 0 or inputs.len % width != 0 or inputs.len / width != targets.len
                direction.len == 0 or offsets.len == 0 or offsets.len - 1 != direction.len
                targets.len < 2 or targets.len > 0x0FFFFFFFFFFFFFFF.usize() / direction.len
                not (tolerance >= 0.0) or tolerance - tolerance != 0.0
                not (Monomials::valid(offsets, indices, width) can Abort.Panic)
            lifted: darray[f64] =
                for row in 0..<targets.len |output: mutable darray[f64] = [0.0 for _ in 0..<targets.len * direction.len]| -> output:
                    values: view[f64] = inputs[row * width:(row + 1) * width]
                    for term in 0..<direction.len |output|:
                        output[row * direction.len + term] <- Monomials::product(values, indices, offsets[term].usize(), offsets[term + 1].usize()) can Abort.Panic
            _ = try (centered_regression(lifted[:], targets, direction.len.i64(), cutoff, direction) can[Memory.Allocate, Abort.Panic])
            return false if all weight in direction where weight == 0.0
            within_tolerance(lifted[:], targets, direction, tolerance) can[Memory.Allocate, Abort.Panic]

        def project(inputs: view[f64], width: usize, offsets: view[i64], indices: view[i64], direction: view[f64], output: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                (inputs.len != 0 if width == 0 else inputs.len % width != 0 or inputs.len / width != output.len)
                offsets.len == 0 or offsets.len - 1 != direction.len
                not (Monomials::valid(offsets, indices, width) can Abort.Panic)
            raise EpisodeError.InvalidObservation if:
                any value in inputs where value - value != 0.0
                any weight in direction where weight - weight != 0.0
            # Stage the scores so an invalid row cannot expose a partially projected batch.
            scores: darray[f64] =
                for row in 0..<output.len |scores: mutable darray[f64] = [0.0 for _ in output], lifted: mutable darray[f64] = [0.0 for _ in direction], partials: mutable darray[f64] = [0.0 for _ in direction]| -> scores:
                    _ = |lifted|
                        values: view[f64] = inputs[row * width:(row + 1) * width]
                        for term in 0..<direction.len |lifted|:
                            lifted[term] <- Monomials::product(values, indices, offsets[term].usize(), offsets[term + 1].usize()) can Abort.Panic
                    scores[row] <- get (Centering::dot(lifted[:], direction, partials[:]) can Abort.Panic) else raise EpisodeError.InvalidObservation
            for row, score in scores.enumerate() |output|:
                output[row] <- score

    private:
        enum DegreeFit:
            Exhausted
            Empty
            Fitted
            Settled

        def basis_size(previous: usize, width: usize, degree: usize, budget: usize) -> usize:
            # Counts including the constant term are C(width + degree, degree).
            # Reduce the divisor first so the other factor can be multiplied within the budget.
            reduced, scale =
                divisor: usize =
                    while right != 0 |left: mutable usize = width, right: mutable usize = degree| -> left:
                        left, right <- (right, left % right)
                (previous / (degree / divisor), (width + degree) / divisor)
            0 if reduced > (budget + 1) / scale else reduced * scale - 1

        def append_degree(width: usize, degree: usize, terms: usize, offsets: lmut darray[i64], indices: lmut darray[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for _ in offsets.len - 1..<terms |offsets, indices, powers: mutable darray[i64] = [0 for _ in 0..<degree]|:
                indices <- indices.extend(powers[:])
                offsets <- offsets.push(indices.len.i64())
                _ = |powers|
                    position: usize =
                        while end > 0 and powers[end - 1] == (width - 1).i64() |end: mutable usize = degree| -> end:
                            end <- end - 1
                    if position > 0:
                        next: i64 = powers[position - 1] + 1
                        for index in position - 1..<degree |powers|:
                            powers[index] <- next

        def within_tolerance(lifted: view[f64], targets: view[f64], direction: view[f64], tolerance: f64) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            residuals, offset =
                partials: mutable darray[f64] =
                    count: usize = targets.len if targets.len >= direction.len else direction.len
                    [0.0 for _ in 0..<count]
                residuals: darray[f64] = |partials|
                    for row, target in targets.enumerate() |partials, values: mutable darray[f64] = [0.0 for _ in targets]| -> values:
                        predicted: f64 = get (Centering::dot(lifted[row * direction.len:(row + 1) * direction.len], direction, partials[:]) can Abort.Panic) else raise EpisodeError.InvalidObservation
                        values[row] <- target - predicted
                mean: f64 = get (Centering::mean(residuals[:], partials[:]) can Abort.Panic) else raise EpisodeError.InvalidObservation
                (residuals, mean)
            for residual in residuals |within: bool = true| -> within:
                difference: f64 = residual - offset
                raise EpisodeError.InvalidObservation if difference - difference != 0.0
                within <- within and difference >= -tolerance and difference <= tolerance

def fit_polynomial_projection(inputs: view[f64], width: i64, targets: view[f64], offsets: view[i64], indices: view[i64], cutoff: f64, tolerance: f64, direction: mutable view[f64]) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 1
    try (PolynomialFit::fit(inputs, width.usize(), targets, offsets, indices, cutoff, tolerance, direction) can[Memory.Allocate, Abort.Panic])

def grow_polynomial_projections(inputs: view[f64], width: i64, targets: view[f64], max_degree: i64, max_terms: i64, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 1 or max_degree < 1 or max_terms < 1
    try (PolynomialFit::grow(inputs, width.usize(), targets, max_degree.usize(), max_terms.usize(), precision, tolerance) can[Memory.Allocate, Abort.Panic])

def project_polynomial_rows(inputs: view[f64], width: i64, offsets: view[i64], indices: view[i64], direction: view[f64], output: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 0
    try (PolynomialFit::project(inputs, width.usize(), offsets, indices, direction, output) can[Memory.Allocate, Abort.Panic])
