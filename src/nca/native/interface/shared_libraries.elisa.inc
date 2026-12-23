"""
The table of open expert libraries for the parts of the C library beside `elisa_agent.elisa`, whose table and turn these are
(`open_libraries.elisa.inc`). A part includes this file in place of `libraries/resident.elisa.inc` and `library_turns.elisa.inc`.
"""
extern elisa_agent_part_library_opened(path: cstr) -> void&?
extern elisa_agent_part_libraries_settled() -> i32
extern elisa_agent_part_turn_begun() -> void
extern elisa_agent_part_turn_ended() -> void

module ResidentLibraries:
    public:
        def opened(path: cstr) -> void&? can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            elisa_agent_part_library_opened(path)

        def settled() -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            elisa_agent_part_libraries_settled() != 0

module LibraryTurns:
    public:
        # Wait for the turn. A thread that has it must not ask for it again.
        def begun() -> void can[Global.Read, Global.Write]:
            elisa_agent_part_turn_begun()

        def ended() -> void can[Global.Read, Global.Write]:
            elisa_agent_part_turn_ended()
