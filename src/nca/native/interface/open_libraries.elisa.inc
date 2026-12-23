"""
The expert libraries that the C library holds open, for its other parts: each is an object of its own, and all share this
table and take turns with it. Programs do not call these functions.
"""
include "../libraries/resident.elisa.inc"
include "./library_turns.elisa.inc"

module OpenLibraries:
    public:
        def opened(path: cstr) -> void&? can[Abort.Panic, Memory.Allocate]:
            ResidentLibraries::opened(path) can Global{Read,Write}

        def settled() -> i32 can[Abort.Panic, Memory.Allocate]:
            (1 if ResidentLibraries::settled() else 0) can Global{Read,Write}

        def begun() -> void:
            LibraryTurns::begun() can Global{Read,Write}

        def ended() -> void:
            LibraryTurns::ended() can Global{Read,Write}

export fn elisa_agent_part_library_opened(path: cstr) -> void&? = OpenLibraries::opened
export fn elisa_agent_part_libraries_settled() -> i32 = OpenLibraries::settled
export fn elisa_agent_part_turn_begun() -> void = OpenLibraries::begun
export fn elisa_agent_part_turn_ended() -> void = OpenLibraries::ended
