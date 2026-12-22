"""
Installed expert packages, found and opened without a host language. A package folder holds

    agent.lock              the packages: each one's name, distribution, version and reference
    store/DIGEST.json       their objects, as `nca.objects.Store.save` writes them
    blobs/sha256/DIGEST     the files that experts name as their weights

which are the lock, the store and the blobs of an agent's home (`nca.agents`), so nothing here is a format of its own.
The native implementation of an expert is the blob it names as its weights, where that is an expert library whose
own manifest (THEORY §93) says what the expert's object says. The reference of the object therefore covers the code.

A blob is hashed and then opened by its path. Whoever can write to a package folder between the two could put other
code there, so a folder's blobs must be writable only by those trusted to install packages.
"""
include "./store.elisa.inc"
include "./listing.elisa.inc"
include "./opening.elisa.inc"

# The packages of several folders by name.
struct FoundPackages:
    # What each folder lists, and for each package its folder and its place there.
    listings: darray[PackageListing]
    folders: darray[usize]
    places: darray[usize]
    # The objects of all the folders together.
    objects: usize

module PackageFolders:
    public:
        # The packages that `folders`, nought-terminated paths one after another, list, once every object is checked.
        # A name listed twice is refused rather than resolved by an arbitrary rule (THEORY §28.6).
        def found(folders: view[u8]) -> FoundPackages error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Global{Read,Write}]:
            raise PackageError.Folder if folders.len == 0 or folders[folders.len - 1] != 0
            listings, objects =
                for folder in separated(folders) |listings: mutable darray[PackageListing] = [], objects: mutable usize = 0| -> (listings, objects):
                    listing: PackageListing = try (PackageListings::read(DigestFiles::joined(folder, "agent.lock"[:])[:]) can Global{Read,Write})
                    objects <- objects + (try checked(folder, &listing))
                    listings.push(listing)
            try by_name(listings, objects)

        # The encoding of the object that `reference` names.
        def object(folder: view[u8], reference: sview) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            raise PackageError.Missing if not ArtifactObjects::is_reference(reference)
            try ArtifactStore::one(inside(folder, "store")[:], reference[7:][:])

        # The nought-terminated path of the blob that `reference` names, once it holds what it should.
        def blob(folder: view[u8], reference: sview) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            raise PackageError.Missing if not ArtifactObjects::is_reference(reference)
            path: darray[u8] = DigestFiles::joined(inside(folder, "blobs/sha256")[:], reference[7:][:])
            _ = try DigestFiles::promised(path[:], reference[7:][:])
            path

        # The nought-terminated path of the library that implements the expert that `reference` names: its weights,
        # once they hold what they should and the library describes the expert as its object does.
        def library(folder: view[u8], reference: sview) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            encoded: darray[u8] = try object(folder, reference)
            expert: ArtifactObject = try ArtifactStore::decoded(encoded[:])
            raise PackageError.Kind if expert.kind != ObjectKind.Expert
            try ExpertLibraries::confirmed(try blob(folder, get ArtifactObjects::weights(&expert) else raise PackageError.Kind), &expert)

        # The references of the experts in the object that `reference` names, each once, in the order members first
        # name them, as `Store.flatten` gives them.
        def experts(folder: view[u8], reference: sview) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(terminated(folder, "store")[:])
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored)
            _ = try ArtifactStore::admitted(&stored, &objects)
            flattened(&stored, &objects, get ArtifactStore::place(&stored, reference) else raise PackageError.Missing)

        # The references of the claims about the object that `reference` names, in the order they join a store.
        def claims(folder: view[u8], reference: sview) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(terminated(folder, "store")[:])
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored)
            raise PackageError.Missing if ArtifactStore::place(&stored, reference) is null
            for index in try ArtifactStore::admitted(&stored, &objects) |references: mutable darray[u8] = []| -> references:
                if objects[index].kind == ObjectKind.Claim and ArtifactObjects::named(&objects[index])[0] == reference:
                    references.extend(ArtifactStore::reference(&stored, index))

    private:
        # The folder's own part `name`.
        def inside(folder: view[u8], name: sview) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            path: darray[u8] = terminated(folder, name)
            path[0:path.count - 1].clone()

        def terminated(folder: view[u8], name: sview) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            DigestFiles::joined(folder, name[:])

        # The paths in `folders` without their noughts.
        def separated(folders: view[u8]) -> darray[view[u8]] can[Abort.Panic, Memory.Allocate]:
            for index, byte in folders.enumerate() |paths: mutable darray[view[u8]] = [], start: mutable usize = 0| -> paths:
                if byte == 0:
                    paths.push(folders[start:index])
                    start <- index + 1

        # How many objects a folder holds, once each is what it should be and the listed ones are packages.
        def checked(folder: view[u8], listing: PackageListing&) -> usize error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            stored: StoredObjects = try ArtifactStore::read(terminated(folder, "store")[:])
            objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored)
            _ = try ArtifactStore::admitted(&stored, &objects)
            for package in 0..<PackageListings::count(listing):
                place: usize = get ArtifactStore::place(&stored, PackageListings::reference(listing, package)) else raise PackageError.Missing
                raise PackageError.Kind if objects[place].kind == ObjectKind.Claim
            objects.count

        # A package by its name: where it is listed.
        struct ListedPackage:
            name: view[u8]
            folder: usize
            place: usize

        def by_name(listings: darray[PackageListing], objects: usize) -> FoundPackages error[PackageError] can[Abort.Panic, Memory.Allocate]:
            order: mutable darray[ListedPackage] =
                for folder in 0..<listings.count |order: mutable darray[ListedPackage] = []| -> order:
                    order.extend([ListedPackage{name: PackageListings::text(&listings[folder], place, 0), folder: folder, place: place} for place in 0..<PackageListings::count(&listings[folder])])
            sort[ListedPackage](order, earlier)
            raise PackageError.Listing if any index in 1..<order.count where not earlier(order[index - 1], order[index])
            FoundPackages{listings: listings, folders: [one.folder for one in order], places: [one.place for one in order], objects: objects}

        def earlier(left: ListedPackage, right: ListedPackage) -> bool can[Abort.Panic]:
            CanonicalJson::before(left.name, right.name)

        def flattened(stored: StoredObjects&, objects: darray[ArtifactObject]&, root: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            while pending.count > 0 |references: mutable darray[u8] = [], pending: mutable darray[usize] = [root], seen: mutable darray[bool] = [false for _ in 0..<objects.count]| -> references:
                index: usize = pending.pop()
                continue if seen[index]
                seen[index] <- true
                if objects[index].kind == ObjectKind.Expert:
                    references.extend(ArtifactStore::reference(stored, index))
                elif objects[index].kind == ObjectKind.Composite:
                    pending.extend(places_backwards(stored, &objects[index]))

        # The places of a composite's members from the last to the first, as a stack takes them.
        def places_backwards(stored: StoredObjects&, composite: ArtifactObject&) -> darray[usize] can[Abort.Panic, Memory.Allocate]:
            members: darray[sview] = ArtifactObjects::named(composite)
            [get ArtifactStore::place(stored, members[members.count - 1 - index]) else 0 for index in 0..<members.count]
