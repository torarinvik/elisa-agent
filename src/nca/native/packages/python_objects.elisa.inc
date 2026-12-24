"""Stores of package objects for a Python caller, who names objects by reference and holds a store by a handle."""
include "../public/packages/package_folders.elisa"
include "../public/packages/package_scopes.elisa"

# A store and the memory that it lives in.
struct ObjectStore:
    memory: owned region
    kept: mutable PackageStore @memory

# The references of constructors, 71 bytes each, and to how many arguments each is applied.
struct AppliedConstructors:
    references: darray[u8]
    arguments: darray[i64]

# What installing objects takes (`package_scopes.elisa`). `objects` has the references of those that are reached, 71 bytes each. A
# part has two numbers: its object's place among these, and its place within the object. `uses` has the parts of which each part is made, and `offered` those that each object offers; the ends of these rows stand beside them.
struct StoredScopes:
    objects: darray[u8]
    parts: darray[i64]
    uses: darray[i64]
    use_ends: darray[i64]
    offered: darray[i64]
    offered_ends: darray[i64]

module ObjectStores:
    public:
        def empty() -> ObjectStore can[Memory.Allocate]:
            region memory(4096)
            ObjectStore{memory: move memory, kept: PackageStores::empty()}

        def put(store: mutable ObjectStore&, encoding: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            catch PackageStores::put_encoding(&store.kept, encoding):
                number: PackageStores::reference(&store.kept, number)
                error reason: raise refusal(reason)

        # The constructors in types with commas between them, each once in the order they first appear.
        def constructors(types: view[u8]) -> AppliedConstructors error[PackageError] can[Abort.Panic, Memory.Allocate]:
            uses: darray[ConstructorUse] = ArtifactObjects::uses_in(types.sview())
            raise PackageError.Arity if any use in uses where (any other in uses where other.reference == use.reference and other.arguments != use.arguments)
            for place, use in uses.enumerate() |references: mutable darray[u8] = [], arguments: mutable darray[i64] = []| -> AppliedConstructors{references: references, arguments: arguments}:
                continue if any earlier in uses[0:place] where earlier.reference == use.reference
                references.extend(use.reference[:])
                arguments.push(use.arguments)

        # The digits of the digest of the file at a path with its nought.
        def file_digest(path: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            catch HomeBlobs::digest(path):
                digits: digits
                error _: raise PackageError.File

        def count(store: ObjectStore&) -> i64:
            PackageStores::count(&store.kept).i64()

        def has(store: ObjectStore&, reference: view[u8]) -> bool can[Abort.Panic]:
            PackageStores::find(&store.kept, reference.sview()) is not null

        def encoding(store: ObjectStore&, reference: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            PackageStores::encoding(&store.kept, try number_of(store, reference)).clone()

        # The references of all objects in the order they joined, of the claims about one, of what one needs, and of the
        # experts among its members: 71 bytes each, one after another.
        def references(store: ObjectStore&) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            numbers: darray[usize] = [number for number in 0..<PackageStores::count(&store.kept)]
            joined(store, numbers)

        def claims(store: ObjectStore&, reference: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            joined(store, PackageStores::claims(&store.kept, try number_of(store, reference)))

        def needed(store: ObjectStore&, reference: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            joined(store, PackageStores::needed(&store.kept, try number_of(store, reference)))

        def experts(store: ObjectStore&, reference: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            joined(store, PackageStores::experts(&store.kept, try number_of(store, reference)))

        # What installing the objects of some references takes, which stand one after another.
        def scopes(store: ObjectStore&, references: view[u8]) -> StoredScopes error[PackageError] can[Abort.Panic, Memory.Allocate]:
            roots: darray[usize] =
                for place in 0..<references.len / ReferenceBytes |roots: mutable darray[usize] = []| -> roots:
                    roots.push(try number_of(store, references[place * ReferenceBytes:(place + 1) * ReferenceBytes]))
            found: InstallScopes = try PackageScopes::of(&store.kept, roots[:]) else raise PackageError.Kind
            uses, use_ends = parts_used(store, &found)
            offered, offered_ends = rows_of([object.offered for object in found.objects][:])
            StoredScopes{objects: joined(store, [object.object for object in found.objects]), parts: part_numbers(store, &found), uses: uses, use_ends: use_ends, offered: offered, offered_ends: offered_ends}

        # The first reference in an encoding to what the store lacks; empty where there is none.
        def missing(store: ObjectStore&, encoding: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            get PackageStores::missing(&store.kept, encoding) else []

        # A folder's path has no nought.
        def saved(store: ObjectStore&, folder: view[u8]) -> void error[PackageError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            catch PackageStores::saved(&store.kept, folder):
                _: pass
                error reason: raise refusal(reason)

        # Writes a folder of packages, whose names, distributions, versions and references stand one after another in `texts`,
        # and `ends` has where each ends. A distribution or a version that is empty is not known. `files` has paths with a
        # nought after each.
        def folder_written(store: ObjectStore&, folder: view[u8], texts: view[u8], ends: view[i64], files: view[u8]) -> void error[PackageError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            raise PackageError.Listing if ends.len % PackageListings::Columns != 0 or (any end in ends where end < 0 or end > texts.len.i64())
            packages: darray[FolderPackage] =
                for place in 0..<ends.len / PackageListings::Columns |packages: mutable darray[FolderPackage] = []| -> packages:
                    packages.push(try package_of(store, texts, ends, place * PackageListings::Columns))
            catch WrittenPackages::written(folder, &store.kept, packages[:], HomeFiles::separated(files)[:]):
                _: pass
                error reason: raise folder_refusal(reason)

        def add_folder(store: mutable ObjectStore&, folder: view[u8]) -> void error[PackageError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            catch PackageStores::add_folder(&store.kept, folder):
                _: pass
                error reason: raise refusal(reason)

    private:
        const ReferenceBytes: usize = 71

        def rows_of(rows: view[darray[usize]]) -> (numbers: darray[i64], ends: darray[i64]) can[Memory.Allocate]:
            for row in rows |numbers: mutable darray[i64] = [], ends: mutable darray[i64] = []| -> (numbers, ends):
                for number in row |numbers|:
                    numbers.push(number.i64())
                ends.push(numbers.count.i64())

        # The place of every object of the store among those that are reached, or null.
        def places_of(store: ObjectStore&, scopes: InstallScopes&) -> darray[usize?] can[Abort.Panic, Memory.Allocate]:
            for place, object in scopes.objects.enumerate() |places: mutable darray[usize?] = [null for _ in 0..<PackageStores::count(&store.kept)]| -> places:
                places[object.object] <- place

        def place_in(places: view[usize?], object: usize) -> usize can[Abort.Panic]:
            get places[object] else panic("the object of a part was reached")

        def part_numbers(store: ObjectStore&, scopes: InstallScopes&) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            for part in scopes.parts |numbers: mutable darray[i64] = [], places: darray[usize?] = places_of(store, scopes)| -> numbers:
                object, place = match part:
                    ScopePart.Expert(object): (object, 0)
                    ScopePart.Refinement(object, place): (object, place)
                    ScopePart.Export(object, place): (object, place)
                numbers.extend([place_in(places[:], object).i64(), place.i64()][:])

        # The parts of which each part is made: what is private to an export, and the experts beneath an expert.
        def parts_used(store: ObjectStore&, scopes: InstallScopes&) -> (numbers: darray[i64], ends: darray[i64]) can[Abort.Panic, Memory.Allocate]:
            rows: darray[darray[usize]] =
                places: darray[usize?] = places_of(store, scopes)
                for part in scopes.parts |rows: mutable darray[darray[usize]] = []| -> rows:
                    rows.push(parts_of(store, scopes, places[:], part))
            rows_of(rows[:])

        def parts_of(store: ObjectStore&, scopes: InstallScopes&, places: view[usize?], part: ScopePart) -> darray[usize] can[Abort.Panic, Memory.Allocate]:
            match part:
                ScopePart.Expert(object): beneath(store, scopes, places, object)
                ScopePart.Refinement(_, _): []
                ScopePart.Export(object, _): scopes.objects[place_in(places, object)].inner.clone()

        # The experts on which an expert depends, themselves or by what they are part of, each once.
        def beneath(store: ObjectStore&, scopes: InstallScopes&, places: view[usize?], object: usize) -> darray[usize] can[Abort.Panic, Memory.Allocate]:
            dependencies: darray[usize] = PackageStores::parts(&store.kept, object)
            return [] if dependencies.count == 0
            for dependency in dependencies |found: mutable darray[usize] = [], met: mutable darray[bool] = [false for _ in scopes.parts]| -> found:
                for one in PackageStores::needed(&store.kept, dependency) |found, met|:
                    if own_expert(scopes, places[one]) is part:
                        found.push(part) if not met[part]
                        met[part] <- true

        # The part that a reached object is itself, if it is an expert.
        def own_expert(scopes: InstallScopes&, reached: usize?) -> usize? can[Abort.Panic]:
            place: usize = get reached else return null
            return null if scopes.objects[place].offered.count != 1
            part: usize = scopes.objects[place].offered[0]
            part if scopes.parts[part] is ScopePart.Expert(object) and object == scopes.objects[place].object else null

        def text_of[@owner](texts: view[u8] @owner, ends: view[i64], at: usize) -> sview @owner error[PackageError] can[Abort.Panic]:
            start: usize = 0 if at == 0 else ends[at - 1].usize()
            raise PackageError.Listing if start > ends[at].usize()
            texts[start:ends[at].usize()].sview()

        # A text that is empty where it is not known.
        def known[@owner](text: sview @owner) -> sview? @owner:
            text if text.len > 0 else null

        def package_of[@owner](store: ObjectStore&, texts: view[u8] @owner, ends: view[i64], at: usize) -> FolderPackage @owner error[PackageError] can[Abort.Panic]:
            FolderPackage{
                name: try text_of(texts, ends, at), distribution: known(try text_of(texts, ends, at + 1)), version: known(try text_of(texts, ends, at + 2)),
                object: try number_of(store, (try text_of(texts, ends, at + 3))[:])
            }

        def folder_refusal(reason: PackageFolderError) -> PackageError:
            match reason:
                PackageFolderError.Objects(cause): refusal(cause)
                PackageFolderError.Repeated: PackageError.Listing
                PackageFolderError.Claim: PackageError.Kind
                PackageFolderError.Text: PackageError.Text
                PackageFolderError.File: PackageError.File
                PackageFolderError.Changed: PackageError.Changed
                PackageFolderError.Listing: PackageError.Listing
                PackageFolderError.Missing: PackageError.Missing
                PackageFolderError.Library: PackageError.Library

        def number_of(store: ObjectStore&, reference: view[u8]) -> usize error[PackageError] can[Abort.Panic]:
            get PackageStores::find(&store.kept, reference.sview()) else raise PackageError.Missing

        def joined(store: ObjectStore&, numbers: darray[usize]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            for number in numbers |references: mutable darray[u8] = []| -> references:
                references.extend(PackageStores::reference(&store.kept, number)[:])

        def refusal(reason: PackageStoreError) -> PackageError:
            match reason:
                PackageStoreError.Object(spelling): PackageError.NotCanonical if spelling == PackageObjectError.Spelling else PackageError.Fields
                PackageStoreError.Missing: PackageError.Missing
                PackageStoreError.Refused: PackageError.Refused
                PackageStoreError.Arity: PackageError.Arity
                PackageStoreError.Effects: PackageError.Effects
                PackageStoreError.Folder: PackageError.Folder
                PackageStoreError.File: PackageError.File
                PackageStoreError.Digest: PackageError.Digest
                PackageStoreError.Conflict: PackageError.Conflict
