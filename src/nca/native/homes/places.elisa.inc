"""
Where the agents of a user are, what they can be made of and what packages are added for, as the environment says it. The home
is `ELISA_AGENT_HOME`, else `agent` in `ELISAPKG_HOME`, else `~/.elisapkg/agent`. The folders of packages are those in
`ELISA_AGENT_PACKAGES`, with a colon between them, and the index of packages is `ELISA_AGENT_INDEX`, else the public one.
"""
include "./files.elisa.inc"

# The home, the folders of packages with a nought after each, the index and the Python interpreter to install for.
struct AgentPlace:
    home: darray[u8]
    folders: darray[u8]
    index: darray[u8]
    python: darray[u8]

module AgentPlaces:
    private:
        const PublicIndex: sview = "https://github.com/torarinvik/elisa-agent-index"
        const Python: sview = "python3"

        # A path in the folder that a variable names, or nothing where it names none.
        def below(folder: cstr, path: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            stated: mutable darray[u8] = Program::variable(folder)
            stated.extend(path[:]) if stated.count > 0
            stated

        def first(stated: darray[u8], otherwise: darray[u8]) -> darray[u8]:
            stated if stated.count > 0 else otherwise

        def folders() -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            stated: darray[u8] = Program::variable("ELISA_AGENT_PACKAGES")
            return [] if stated.count == 0
            [(0 if byte == 58 else byte) for byte in HomeFiles::ended(stated[:])]

    public:
        # The home, or nothing for a user who has none.
        def home() -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            first(first(Program::variable("ELISA_AGENT_HOME"), below("ELISAPKG_HOME", "/agent")), below("HOME", "/.elisapkg/agent"))

        def index() -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            first(Program::variable("ELISA_AGENT_INDEX"), PublicIndex[:].clone())

        def stated() -> AgentPlace can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            AgentPlace{home: home(), folders: folders(), index: index(), python: Python[:].clone()}
