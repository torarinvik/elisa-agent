# Experts in libraries, for a program with a table of open libraries of its own.
include "./libraries/resident.elisa.inc"
include "./library_experts.elisa.inc"

module LibraryLimits:
    public:
        # Keep at most `limit` expert libraries open between calls, 64 until this is called, and report how many remain. A library
        # whose file is replaced goes on running as it was until it closes, so a limit of nought makes the next call open the new one.
        def keep(limit: i64) -> i64 error[EpisodeError] can[Abort.Panic, Memory.Allocate]:
            raise EpisodeError.InvalidContract if limit < 0
            raise EpisodeError.ReleaseFailed if not (ResidentLibraries::kept(limit) can Global{Read,Write})
            ResidentLibraries::resident() can Global.Read
