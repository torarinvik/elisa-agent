# Affine maps between vectors (§36.19): fitted by least squares of least norm with Elisa
# Learn's Jacobi decomposition, and applied a batch of vectors at a time with its product.
#
# A map from `width` inputs to `responses` outputs is held as (width + 1) × responses numbers,
# row by row: one row for each input and a last row of offsets. Examples and vectors are
# packed row by row as well.
include "estimation/centered_fit.elisa"

module AffineMaps:
    public:
        # The design and working space `fit` needs for `count` examples of `width` inputs.
        def design_needed(count: usize, width: usize) -> usize:
            count * (width + 1)

        def work_needed(count: usize, width: usize) -> usize:
            LeastSquares::work_needed(count, width + 1)

        # Fits `weights` so that each example's inputs, mapped, come nearest its outputs, and
        # returns the rank of the inputs with a column of ones. Directions the examples do not
        # settle stay at nought. InvalidObservation where a number is not finite or the fit
        # finds no finite map; ResourceLimit where the decomposition does not settle.
        def fit(inputs: view[f64], outputs: view[f64], count: usize, width: usize, cutoff: f64, weights: mutable view[f64], design: mutable view[f64], work: mutable view[f64]) -> i64 error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                count == 0 or inputs.len != count * width or outputs.len % count != 0 or not (cutoff >= 0.0)
                weights.len != (width + 1) * (outputs.len / count) or design.len != design_needed(count, width) or work.len != work_needed(count, width)
            raise EpisodeError.InvalidObservation if not finite(inputs) or not finite(outputs)
            for place in 0..<design.len |design|:
                design[place] <- inputs[place / (width + 1) * width + place % (width + 1)] if place % (width + 1) < width else 1.0
            rank: i64 = LeastSquares::solve(design, outputs, width + 1, cutoff, weights, work)
            raise EpisodeError.ResourceLimit if rank < 0
            raise EpisodeError.InvalidObservation if not finite(weights)
            rank

        # Writes the map of each of `count` vectors of `width` inputs to `outputs`.
        # InvalidObservation where an input or an output is not finite.
        def apply(weights: view[f64], count: usize, width: usize, inputs: view[f64], outputs: mutable view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if weights.len % (width + 1) != 0 or inputs.len != count * width or outputs.len != count * (weights.len / (width + 1))
            raise EpisodeError.InvalidObservation if not finite(inputs)
            _ =
                responses: usize = weights.len / (width + 1)
                if width > 0 and responses > 0:
                    Linear::multiply(inputs, weights[0:width * responses], width, outputs)
                for place in 0..<outputs.len |outputs|:
                    outputs[place] <- (outputs[place] if width > 0 else 0.0) + weights[width * responses + place % responses]
            raise EpisodeError.InvalidObservation if not finite(outputs)

    private:
        # Whether every number is finite: the difference of a number with itself is nought
        # unless it is infinite or not a number.
        def finite(values: view[f64]) -> bool:
            not any value in values where value - value != 0.0


# The scalar regression projection shares the centered solver with native Learn callers.
def centered_regression(inputs: view[f64], targets: view[f64], width: i64, cutoff: f64, direction: mutable view[f64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if:
        width < 1 or inputs.len % width.usize() != 0
        direction.len != width.usize() or targets.len != inputs.len / width.usize()
    catch LeastSquares::solve_centered(inputs, targets, width.usize(), cutoff, direction):
        rank: rank
        CenteredFitError.Shape: raise EpisodeError.InvalidContract
        CenteredFitError.Numeric: raise EpisodeError.InvalidObservation
        CenteredFitError.Unsettled: raise EpisodeError.ResourceLimit
