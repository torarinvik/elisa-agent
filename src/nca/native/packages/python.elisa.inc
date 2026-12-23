# Package folders as Python calls them: paths end with nought, and texts come one after another with their ends.
include "./folders.elisa.inc"

struct ListedPackages:
    # Each package's name, distribution, version and reference by name, and where each ends.
    texts: darray[u8]
    ends: darray[i64]
    # Which of the given folders each is in.
    folders: darray[i64]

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
