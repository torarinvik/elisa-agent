"""
The packages that package folders offer to the agents of a home. Folders come as a row of paths, each with a nought. What a
folder lists is checked with all its objects, and what an agent takes from it is kept in the home, blobs included, so that
the home stands by itself.
"""
include "./agents.elisa.inc"
include "./blobs.elisa.inc"
include "./hosts.elisa.inc"
include "./core_version.elisa.inc"

# A lock whose packages a home now keeps, or why the folders do not offer them, a line for each reason.
struct TakenLock:
    reasons: darray[u8]
    packages: usize

# What became of a host program: why the folders do not offer all that its agent needs, a line for each reason, or else the
# status that it ended with, which is less than 0 for the signal that ended it.
struct HostedAgent:
    reasons: darray[u8]
    status: i64

module AgentOffers:
    private:
        def objects_kept(store: view[u8], folder: view[u8]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(DigestFiles::joined(folder, "store"[:])[:]) else raise HomeError.Packages
            for place in 0..<stored.ends.count:
                path: darray[u8] =
                    name: mutable darray[u8] = ArtifactStore::digest(&stored, place).clone()
                    name <- name.extend(".json"[:])
                    DigestFiles::joined(store, name[:])
                if not HomeFiles::there(path[:]):
                    try HomeFiles::written(path[:], ArtifactStore::encoding(&stored, place), HomeFiles::Written)

        def blob_kept(home: view[u8], blobs: view[u8], name: view[u8]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return if HomeFiles::there((try HomeBlobs::path(home, name))[:])
            digits: darray[u8] = try HomeBlobs::admitted(home, DigestFiles::joined(blobs, name)[:])
            raise HomeError.Packages if digits[:].sview() != name.sview()

        def blobs_kept(home: view[u8], folder: view[u8]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            path: darray[u8] = DigestFiles::joined(folder, "blobs/sha256"[:])
            return if not HomeFiles::there(path[:])
            directory: Directory = try Directories::open(HomeFiles::named(path[:])) else raise HomeError.File
            defer block:
                _ = Directories::close(directory)
            while true:
                name: sview = get Directories::next(directory) else break
                if name[0:1] != ".":
                    try blob_kept(home, path[:path.count - 1], name[:])

    public:
        # The packages of the folders in ascending order of their names.
        def listed(folders: view[u8]) -> PackageListing error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return PackageListing{texts: [], ends: []} if folders.len == 0
            found: FoundPackages = try (PackageFolders::found(folders) can Global{Read,Write}) else raise HomeError.Packages
            for place in 0..<found.places.count |texts: darray[u8] = [], ends: darray[i64] = []| -> PackageListing{texts: texts, ends: ends}:
                for column in 0..<PackageListings::Columns |texts, ends|:
                    texts.extend(PackageListings::text(&found.listings[found.folders[place]], found.places[place], column))
                    ends.push(texts.count.i64())

        # Keeps every object and every blob of the folders in a home.
        def kept(home: view[u8], folders: view[u8]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            store: darray[u8] = DigestFiles::joined(home, "store"[:])
            try HomeFiles::folder(HomeFiles::ended(home)[:])
            try HomeFiles::folder(store[:])
            for folder in HomeFiles::separated(folders):
                try objects_kept(store[:store.count - 1], folder[:])
                try blobs_kept(home, folder[:])

        # Makes an agent of all packages of the folders, and answers how many those are.
        def created(home: view[u8], folders: view[u8], name: view[u8]) -> usize error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise HomeError.Name if not AgentHomes::valid(name)
            listing: PackageListing = try listed(folders) can Global{Read,Write}
            try kept(home, folders)
            try AgentHomes::registered(home, name, (try AgentLocks::spelled(CoreRelease::CoreName[:], CoreRelease::CoreVersion[:], &listing))[:])
            PackageListings::count(&listing)

        # Keeps what the lock at a path with its nought names, if the folders offer all of it.
        def taken(home: view[u8], folders: view[u8], lock: view[u8]) -> TakenLock error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            wanted: AgentLock = try AgentLocks::read(lock) can Global{Read,Write}
            reasons: darray[u8] =
                held: PackageListing = try listed(folders) can Global{Read,Write}
                AgentLocks::differences(CoreRelease::CoreName[:], wanted.core[:], CoreRelease::CoreVersion[:], &wanted.packages, &held)
            if reasons.count == 0:
                try kept(home, folders)
            TakenLock{reasons: reasons, packages: PackageListings::count(&wanted.packages)}

        # Does the same, and makes an agent of the lock.
        def installed(home: view[u8], folders: view[u8], lock: view[u8], name: view[u8]) -> TakenLock error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise HomeError.Name if not AgentHomes::valid(name)
            found: TakenLock = try taken(home, folders, lock) can Global{Read,Write}
            if found.reasons.count == 0:
                content: darray[u8] = try DigestFiles::contents(lock) else raise HomeError.File
                try AgentHomes::registered(home, name, content[:])
            found

        # Runs a host program, its path or name and its arguments each with a nought, on a new instance of an agent, or on
        # the one numbered, once the folders offer all that the agent's lock names.
        def hosted(home: view[u8], folders: view[u8], name: view[u8], instance: i64, host: view[u8]) -> HostedAgent error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            found: TakenLock =
                lock: darray[u8] = try AgentHomes::lock(home, name)
                raise HomeError.NoAgent if not HomeFiles::there(lock[:])
                try taken(home, folders, lock[:]) can Global{Read,Write}
            HostedAgent{reasons: found.reasons, status: 0 if found.reasons.count > 0 else try AgentHosts::run(home, name, instance, host)}
