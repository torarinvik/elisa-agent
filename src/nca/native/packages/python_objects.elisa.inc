"""Stores of package objects for a Python caller, who names objects by reference and holds a store by a handle."""
include "../public/package_stores.elisa"
include "../homes/blobs.elisa.inc"

# A store and the memory that it lives in.
struct ObjectStore:
    memory: owned region
    kept: mutable PackageStore @memory

# The references of constructors, 71 bytes each, and to how many arguments each is applied.
struct AppliedConstructors:
    references: darray[u8]
    arguments: darray[i64]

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

        # The first reference in an encoding to what the store lacks; empty where there is none.
        def missing(store: ObjectStore&, encoding: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            get PackageStores::missing(&store.kept, encoding) else []

        # A folder's path has no nought.
        def saved(store: ObjectStore&, folder: view[u8]) -> void error[PackageError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            catch PackageStores::saved(&store.kept, folder):
                _: pass
                error reason: raise refusal(reason)

        def add_folder(store: mutable ObjectStore&, folder: view[u8]) -> void error[PackageError] can[Abort.Panic, Memory{Allocate,Release}, Blocking.IO, Unsafe.PointerCast]:
            catch PackageStores::add_folder(&store.kept, folder):
                _: pass
                error reason: raise refusal(reason)

    private:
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
