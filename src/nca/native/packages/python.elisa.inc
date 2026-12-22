# Package folders as Python calls them: paths end with nought, and texts come one after another with their ends.
include "./folders.elisa.inc"

# The objects of a store folder in the order they join a store.
struct AdmittedObjects:
    # The 71 bytes of each reference, and each encoding with where it ends.
    references: darray[u8]
    data: darray[u8]
    ends: darray[i64]
    # Which of them are claims, and the 71 bytes of each one's subject.
    claims: darray[i64]
    subjects: darray[u8]

struct ListedPackages:
    # Each package's name, distribution, version and reference by name, and where each ends.
    texts: darray[u8]
    ends: darray[i64]
    # Which of the given folders each is in.
    folders: darray[i64]

def admitted_objects(folder: view[u8]) -> AdmittedObjects error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
    raise PackageError.Folder if folder.len == 0 or folder[folder.len - 1] != 0
    stored: StoredObjects = try ArtifactStore::read(folder)
    objects: darray[ArtifactObject] = try ArtifactStore::objects(&stored)
    for index in try ArtifactStore::admitted(&stored, &objects) |references: mutable darray[u8] = [], data: mutable darray[u8] = [], ends: mutable darray[i64] = [], claims: mutable darray[i64] = [], subjects: mutable darray[u8] = []| -> AdmittedObjects{references: references, data: data, ends: ends, claims: claims, subjects: subjects}:
        if objects[index].kind == ObjectKind.Claim:
            claims.push(ends.count.i64())
            subjects.extend(ArtifactObjects::named(&objects[index])[0])
        references.extend(ArtifactStore::reference(&stored, index))
        data.extend(ArtifactStore::encoding(&stored, index))
        ends.push(data.count.i64())

def listed_packages(folders: view[u8]) -> ListedPackages error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
    found: FoundPackages = try (PackageFolders::found(folders) can Global{Read,Write})
    for index in 0..<found.places.count |texts: mutable darray[u8] = [], ends: mutable darray[i64] = [], owners: mutable darray[i64] = []| -> ListedPackages{texts: texts, ends: ends, folders: owners}:
        for column in 0..<PackageListings::Columns |texts, ends|:
            texts.extend(PackageListings::text(&found.listings[found.folders[index]], found.places[index], column))
            ends.push(texts.count.i64())
        owners.push(found.folders[index].i64())

# The path, ended by nought, of the library that implements the expert `reference` names in `folder`, a path without one.
def expert_library(folder: view[u8], reference: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    try PackageFolders::library(folder, reference.sview())
