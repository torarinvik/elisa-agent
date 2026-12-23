# Experts in libraries, for a program with a table of open libraries of its own.
include "./libraries/resident.elisa.inc"
include "./library_experts.elisa.inc"

# Keep at most `limit` expert libraries open between calls and report how many remain.
def keep_libraries(limit: i64) -> i64 error[EpisodeError] can[Abort.Panic, Memory.Allocate]:
    raise EpisodeError.InvalidContract if limit < 0
    raise EpisodeError.ReleaseFailed if not (ResidentLibraries::kept(limit) can Global{Read,Write})
    ResidentLibraries::resident() can Global.Read
