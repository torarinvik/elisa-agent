"""
What the commands of `elisa-agent` do. The packages installed are those of the package folders in `ELISA_AGENT_PACKAGES`,
whose paths a colon separates.
"""
include "./requests.elisa.inc"
include "./hosts.elisa.inc"
include "./offers.elisa.inc"
include "std:elisacore_program.elisa"

extern write(descriptor: i32, bytes: void&, count: usize) -> isize can[Blocking.IO]

# The home and the folders of packages.
struct AgentPlace:
    home: darray[u8]
    folders: darray[u8]

module AgentCommands:
    private:
        def below(folder: mutable darray[u8], path: sview) -> darray[u8] can[Memory.Allocate]:
            folder <- folder.extend(path[:])
            folder

        def home() -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            stated: darray[u8] = Program::variable("ELISA_AGENT_HOME")
            stated if stated.count > 0 else shared()

        def shared() -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            stated: darray[u8] = Program::variable("ELISAPKG_HOME")
            below(stated, "/agent") if stated.count > 0 else below(Program::variable("HOME"), "/.elisapkg/agent")

        # What the environment names.
        def place() -> AgentPlace can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            folders: darray[u8] =
                stated: darray[u8] = Program::variable("ELISA_AGENT_PACKAGES")
                HomeFiles::ended(stated[:]) if stated.count > 0 else []
            AgentPlace{home: home(), folders: [(0 if byte == 58 else byte) for byte in folders]}

        def said(descriptor: i32, parts: view[sview]) -> void can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            text: darray[u8] =
                for part in parts |text: darray[u8] = []| -> text:
                    text.extend(part[:])
            while place < text.count |place: usize = 0|:
                count: isize = write(descriptor, (&text[place]).cast[void&], text.count - place)
                break if count <= 0
                place <- place + count.usize()

        def told(parts: view[sview]) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            said(1, parts)
            0

        def known(text: view[u8]) -> sview:
            text.sview() if text.len > 0 else "None"

        def decimal(number: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            text: mutable darray[u8] = decimal(number / 10) if number >= 10 else []
            text <- text.push(48 + (number % 10).u8())
            text

        def packages(place: AgentPlace&) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            listing: PackageListing = try AgentOffers::listed(place.folders[:]) can Global{Read,Write}
            for package in 0..<PackageListings::count(&listing):
                texts: darray[sview] = [known(PackageListings::text(&listing, package, column)) for column in 0..<PackageListings::Columns]
                said(1, [texts[0], "  ", texts[1], " ", texts[2], "  ", texts[3], "\n"][:])

        # The path of an agent's lock, which must be there.
        def lock_of(place: AgentPlace&, name: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            path: darray[u8] = try AgentHomes::lock(place.home[:], name[:])
            raise HomeError.NoAgent if not HomeFiles::there(path[:])
            path

        def agents(place: AgentPlace&) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            names: darray[u8] = try AgentHomes::names(place.home[:])
            for name in HomeFiles::separated(names[:]):
                listing: PackageListing = try AgentLocks::read((try lock_of(place, name))[:]) can Global{Read,Write}
                said(1, [name, "  ", decimal(PackageListings::count(&listing))[:].sview(), " packages\n"][:])

        def exported(place: AgentPlace&, name: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            content: darray[u8] = try DigestFiles::contents((try lock_of(place, name))[:]) else raise HomeError.File
            said(1, [content[:].sview()][:])

        def created(place: AgentPlace&, name: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            count: usize = try AgentOffers::created(place.home[:], place.folders[:], name[:]) can Global{Read,Write}
            said(1, ["created agent ", name, " with ", decimal(count)[:].sview(), " packages\n"][:])

        def unmatched(reasons: view[u8]) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            said(2, ["error: this environment does not match the lock:\n"][:])
            for reason in lines(reasons):
                said(2, ["  ", reason, "\n"][:])
            1

        def lines(text: view[u8]) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
            for place, byte in text.enumerate() |parts: darray[sview] = [], start: usize = 0| -> parts:
                if byte == 10:
                    parts.push(text[start:place].sview())
                    start <- place + 1

        def installed(place: AgentPlace&, lock: sview, name: sview) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            taken: TakenLock = try AgentOffers::installed(place.home[:], place.folders[:], HomeFiles::ended(lock[:])[:], name[:]) can Global{Read,Write}
            return unmatched(taken.reasons[:]) if taken.reasons.count > 0
            told(["installed agent ", name, " with ", decimal(taken.packages)[:].sview(), " packages\n"][:])

        def hosted(place: AgentPlace&, asked: AgentRequest&) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            taken: TakenLock = try AgentOffers::taken(place.home[:], place.folders[:], (try lock_of(place, asked.name))[:]) can Global{Read,Write}
            unmatched(taken.reasons[:]) if taken.reasons.count > 0 else try ran(place, asked)

        def ran(place: AgentPlace&, asked: AgentRequest&) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            raise HomeError.NoInstance if asked.action == AgentAction.Resume and asked.instance == 0
            (try AgentHosts::run(place.home[:], asked.name[:], asked.instance, asked.host[:])).i32()

        def done(place: AgentPlace&, asked: AgentRequest&) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            match asked.action:
                AgentAction.Help: said(1, AgentRequests::usage()[:])
                AgentAction.Packages: try packages(place) can Global{Read,Write}
                AgentAction.List: try agents(place) can Global{Read,Write}
                AgentAction.Create: try created(place, asked.name) can Global{Read,Write}
                AgentAction.Export: try exported(place, asked.name)
                AgentAction.Install: return try installed(place, asked.lock, asked.name) can Global{Read,Write}
                AgentAction.Spawn: return try hosted(place, asked) can Global{Read,Write}
                AgentAction.Resume: return try hosted(place, asked) can Global{Read,Write}
            0

        # What a refusal is about.
        def about(asked: AgentRequest&, refusal: HomeError) -> sview:
            return "ELISA_AGENT_PACKAGES" if refusal == HomeError.Packages
            return asked.lock if refusal == HomeError.Lock and asked.lock.len > 0
            asked.name if asked.name.len > 0 else "the agent home"

        def misused(reason: UsageError) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            said(2, [AgentRequests::usage()[0], "elisa-agent: error: ", AgentRequests::reason(reason), "\n"][:])
            2

    public:
        # Does what a line of arguments, without the program's name, asks for, and answers the status to end with.
        def run(words: view[sview]) -> i32 can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            asked: AgentRequest = catch AgentRequests::read(words):
                asked: asked
                error reason: return misused(reason)
            here: AgentPlace = place()
            catch (done(&here, &asked) can Global{Read,Write}):
                status: status
                error refusal:
                    said(2, ["error: ", about(&asked, refusal), " ", HomeFiles::reason(refusal), "\n"][:])
                    1
