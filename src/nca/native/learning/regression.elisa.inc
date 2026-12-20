include "estimation/centered_fit.elisa"

# The scalar regression projection shares the centered solver with native Learn callers.
def centered_regression(inputs: view[f64], targets: view[f64], width: i64, cutoff: f64, direction: mutable view[f64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if:
        width < 1 or inputs.len % width.usize() != 0
        direction.len != width.usize() or targets.len != inputs.len / width.usize()
    catch (LeastSquares::solve_centered(inputs, targets, width.usize(), cutoff, direction) can[Memory.Allocate, Abort.Panic]):
        rank: rank
        CenteredFitError.Shape: raise EpisodeError.InvalidContract
        CenteredFitError.Numeric: raise EpisodeError.InvalidObservation
        CenteredFitError.Unsettled: raise EpisodeError.ResourceLimit

def scalar_regression(inputs: view[f64], targets: view[f64], partials: mutable view[f64], coefficients: mutable view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
    catch (LeastSquares::fit_scalar(inputs, targets, partials, coefficients) can Abort.Panic):
        _:
            return
        CenteredFitError.Shape: raise EpisodeError.InvalidContract
        CenteredFitError.Numeric: raise EpisodeError.InvalidObservation
        CenteredFitError.Unsettled: raise EpisodeError.ResourceLimit
