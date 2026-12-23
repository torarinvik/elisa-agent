"""
Affine maps between vectors (THEORY §36.19): fitted by least squares of least norm with Elisa Learn's Jacobi decomposition, and
applied to many vectors at a time with its product.

A map from `width` inputs to `responses` outputs is held as (width + 1) × responses numbers, row by row: one row for each input
and a last row of offsets. Examples and vectors are packed row by row as well.
"""
include "./regressions.elisa.inc"
include "estimation/linear.elisa"

module AffineMaps:
    private:
        # The inputs of the examples with a column of ones after them.
        def widened(inputs: view[f64], count: usize, width: usize) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [inputs[place / (width + 1) * width + place % (width + 1)] if place % (width + 1) < width else 1.0 for place in 0..<count * (width + 1)]

    public:
        # The map under which the inputs of each of `count` examples come nearest its outputs. Directions that the examples do
        # not settle stay at nought.
        def fitted(inputs: view[f64], outputs: view[f64], count: usize, width: usize) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            raise VectorError.Malformed if count == 0 or inputs.len != count * width or outputs.len % count != 0
            raise VectorError.Infinite if not Vectors::finite(inputs) or not Vectors::finite(outputs)
            weights: darray[f64] =
                design: darray[f64] = widened(inputs, count, width)
                try Regressions::solved(design[:], width + 1, outputs)
            raise VectorError.Infinite if not Vectors::finite(weights[:])
            weights

        # Writes the map of each of `count` vectors of `width` inputs to `outputs`.
        def apply(weights: view[f64], count: usize, width: usize, inputs: view[f64], outputs: mutable view[f64]) -> void error[VectorError] can[Abort.Panic]:
            raise VectorError.Malformed if weights.len % (width + 1) != 0 or inputs.len != count * width or outputs.len != count * (weights.len / (width + 1))
            raise VectorError.Infinite if not Vectors::finite(inputs)
            _ = |outputs|
                responses: usize = weights.len / (width + 1)
                Linear::multiply(inputs, weights[0:width * responses], width, outputs) if width > 0 and responses > 0
                for place in 0..<outputs.len |outputs|:
                    outputs[place] <- (outputs[place] if width > 0 else 0.0) + weights[width * responses + place % responses]
            raise VectorError.Unprojected if not Vectors::finite(outputs)
