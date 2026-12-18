include "./monomials.elisa.inc"
include "./regression.elisa.inc"

module PolynomialFit:
    public:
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

    private:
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
