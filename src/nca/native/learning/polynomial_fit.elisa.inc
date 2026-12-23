include "estimation/polynomial.elisa"
include "./regression.elisa.inc"
include "../vectors/regressions.elisa.inc"

# Vectors that are all given, so that nobody is asked for more.
handler static GivenVectors() for VectorCaller:
    def measure(row: i64, values: mutable darray[f64]&) -> i64:
        -1

module PolynomialFit:
    public:
        def grow(inputs: view[f64], width: usize, targets: view[f64], max_degree: usize, max_terms: usize, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if width == 0
            rule: PolynomialRule = PolynomialRule{degree: max_degree, products: max_terms, precision: precision, tolerance: tolerance, once: true}
            can VectorCaller with GivenVectors():
                catch Regressions::grown(inputs, width, targets, &rule):
                    growth:
                        return growth
                    error reason: raise told(reason)

    private:
        def told(reason: VectorError) -> EpisodeError:
            return EpisodeError.InvalidObservation if reason == VectorError.Infinite
            return EpisodeError.ResourceLimit if reason == VectorError.Unfitted
            EpisodeError.InvalidContract

def fit_polynomial_projection(inputs: view[f64], width: i64, targets: view[f64], offsets: view[i64], indices: view[i64], cutoff: f64, tolerance: f64, direction: mutable view[f64]) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 1
    catch (Polynomial::fit(inputs, width.usize(), targets, offsets, indices, cutoff, tolerance, direction) can[Memory.Allocate, Abort.Panic]):
        result: result
        CenteredFitError.Shape: raise EpisodeError.InvalidContract
        CenteredFitError.Numeric: raise EpisodeError.InvalidObservation
        CenteredFitError.Unsettled: raise EpisodeError.ResourceLimit

def grow_polynomial_projections(inputs: view[f64], width: i64, targets: view[f64], max_degree: i64, max_terms: i64, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 1 or max_degree < 1 or max_terms < 1
    try (PolynomialFit::grow(inputs, width.usize(), targets, max_degree.usize(), max_terms.usize(), precision, tolerance) can[Memory.Allocate, Abort.Panic])

def project_polynomial_rows(inputs: view[f64], width: i64, offsets: view[i64], indices: view[i64], direction: view[f64], output: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 0
    catch (Polynomial::project(inputs, width.usize(), offsets, indices, direction, output) can[Memory.Allocate, Abort.Panic]):
        _:
            return
        CenteredFitError.Shape: raise EpisodeError.InvalidContract
        CenteredFitError.Numeric: raise EpisodeError.InvalidObservation
        CenteredFitError.Unsettled: raise EpisodeError.ResourceLimit
