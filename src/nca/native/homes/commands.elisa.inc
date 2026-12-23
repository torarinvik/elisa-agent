"""What the commands of `elisa-agent` do."""
include "./requests.elisa.inc"
include "./places.elisa.inc"
include "./offers.elisa.inc"
include "./adding.elisa.inc"

extern write(descriptor: i32, bytes: void&, count: usize) -> isize can[Blocking.IO]

module AgentCommands:
    private:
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
                lock: AgentLock = try AgentLocks::read((try lock_of(place, name))[:]) can Global{Read,Write}
                said(1, [name, "  ", HomePrograms::decimal(PackageListings::count(&lock.packages))[:].sview(), " packages\n"][:])

        def exported(place: AgentPlace&, name: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            content: darray[u8] = try DigestFiles::contents((try lock_of(place, name))[:]) else raise HomeError.File
            said(1, [content[:].sview()][:])

        def created(place: AgentPlace&, name: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            count: usize = try AgentOffers::created(place.home[:], place.folders[:], name[:]) can Global{Read,Write}
            said(1, ["created agent ", name, " with ", HomePrograms::decimal(count)[:].sview(), " packages\n"][:])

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
            told(["installed agent ", name, " with ", HomePrograms::decimal(taken.packages)[:].sview(), " packages\n"][:])

        def hosted(place: AgentPlace&, name: sview, instance: i64, host: view[u8]) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            ended: HostedAgent = try AgentOffers::hosted(place.home[:], place.folders[:], name[:], instance, host) can Global{Read,Write}
            unmatched(ended.reasons[:]) if ended.reasons.count > 0 else ended.status.i32()

        def added(place: AgentPlace&, package: RequestedPackage) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            added: AddedPackage = try AgentAdding::added(place.home[:], wanted(place, package)) can Global{Read,Write}
            if added.problem.count > 0:
                said(2, ["error: ", added.problem[:].sview(), "\n"][:])
                1
            else:
                welcomed(package.name, &added)

        def wanted(place: AgentPlace&, package: RequestedPackage) -> WantedPackage:
            python: sview = package.python if package.python.len > 0 else place.python[:].sview()
            WantedPackage{location: place.index[:].sview(), name: package.name, version: package.version, files: package.files[:], python: python, protocols: HomeDownloads::Secure}

        # Tells what was added, and what there is to know of it.
        def welcomed(name: sview, added: AddedPackage&) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            if added.warning.count > 0:
                said(2, ["warning: ", added.warning[:].sview(), "\n"][:])
            said(1, ["added ", name, " ", added.version[:].sview(), " at ", added.commit[:12].sview(), "\n"][:])
            for notice in lines(added.notices[:]):
                said(1, ["  ", notice, "\n"][:])
            0

        def done(place: AgentPlace&, asked: AgentRequest) -> i32 error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            match asked:
                AgentRequest.Help: said(1, AgentRequests::usage()[:])
                AgentRequest.Packages: try packages(place) can Global{Read,Write}
                AgentRequest.List: try agents(place) can Global{Read,Write}
                AgentRequest.Add(package): return try added(place, package) can Global{Read,Write}
                AgentRequest.Create(name): try created(place, name) can Global{Read,Write}
                AgentRequest.Export(name): try exported(place, name)
                AgentRequest.Install(lock, name): return try installed(place, lock, name) can Global{Read,Write}
                AgentRequest.Spawn(name, host): return try hosted(place, name, 0, host[:]) can Global{Read,Write}
                AgentRequest.Resume(name, instance, host):
                    raise HomeError.NoInstance if instance == 0
                    return try hosted(place, name, instance, host[:]) can Global{Read,Write}
            0

        # What a refusal is about.
        def about(asked: AgentRequest, refusal: HomeError) -> darray[u8] can[Memory.Allocate]:
            name: sview = AgentRequests::name(asked)
            lock: sview = AgentRequests::lock(asked)
            match refusal:
                HomeError.Packages: "what is offered"[:].clone()
                HomeError.Lock: lock[:].clone() if lock.len > 0 else HomePrograms::joined(["agent ", name][:])
                _: HomePrograms::joined(["agent ", name][:]) if name.len > 0 else "the agent home"[:].clone()

        def misused(reason: UsageError) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            said(2, [AgentRequests::usage()[0], "elisa-agent: error: ", AgentRequests::reason(reason), "\n"][:])
            2

    public:
        # Does what a line of arguments, without the program's name, asks for at a place, and answers the status to end with.
        def run(words: view[sview], place: AgentPlace&) -> i32 can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            asked: AgentRequest = catch AgentRequests::read(words):
                asked: asked
                error reason: return misused(reason)
            if place.home.count == 0:
                said(2, ["error: state the agent home in ELISA_AGENT_HOME, for this user has none\n"][:])
                return 1
            catch (done(place, asked) can Global{Read,Write}):
                status: status
                error refusal:
                    said(2, ["error: ", about(asked, refusal)[:].sview(), " ", HomeFiles::reason(refusal), "\n"][:])
                    1
