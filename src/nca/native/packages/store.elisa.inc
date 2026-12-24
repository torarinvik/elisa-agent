"""
A folder of objects, each in the file its reference names (THEORY §28), read and admitted as `nca.objects.Store`
does: every file holds what its name promises, every reference is present, contracts apply constructors to as many
arguments as they take, and an expert or a composite declares the effects of what it is made of.
"""
include "./objects.elisa.inc"
include "./files.elisa.inc"

# The objects of a folder in ascending order of their digests.
struct StoredObjects:
    # The digests in hexadecimal, and the encodings with where each ends, one after another.
    digests: darray[u8]
    data: darray[u8]
    ends: darray[i64]

module ArtifactStore:
    public:
        # Every object in `folder`, a nought-terminated path; each file holds what its name promises.
        def read(folder: view[u8]) -> StoredObjects error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires folder.len > 0 and folder[folder.len - 1] == 0
            digests: darray[u8] = try DigestFiles::named(folder)
            for index in 0..<digests.count / DigestFiles::Digits |data: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> StoredObjects{digests: digests, data: data, ends: ends}:
                data.extend(try one(folder[0:folder.len - 1], digests[index * DigestFiles::Digits:(index + 1) * DigestFiles::Digits]))
                ends <- ends.push(data.count.i64())

        # The encoding in `folder`, a path without a nought, of the object whose digest is `digits`.
        def one(folder: view[u8], digits: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires digits.len == DigestFiles::Digits
            name: mutable darray[u8] = digits.clone()
            name.extend(".json"[:])
            try DigestFiles::promised(DigestFiles::joined(folder, name[:])[:], digits)

        # The objects, read from their encodings, which they borrow.
        def objects(stored: StoredObjects&) -> darray[ArtifactObject] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            for index in 0..<stored.ends.count |found: mutable darray[ArtifactObject] = []| -> found:
                found.push(try decoded(encoding(stored, index)))

        def decoded(bytes: view[u8]) -> ArtifactObject error[PackageError] can[Abort.Panic, Memory.Allocate]:
            catch ArtifactObjects::read(bytes):
                object:
                    object
                error reason:
                    raise PackageError.NotCanonical if reason == ObjectError.NotCanonical
                    raise PackageError.Fields

        def encoding[@r](stored: StoredObjects& @r, index: usize) -> view[u8] @r can[Abort.Panic]:
            stored.data[(0 if index == 0 else stored.ends[index - 1]).usize():stored.ends[index].usize()]

        def digest[@r](stored: StoredObjects& @r, index: usize) -> view[u8] @r can[Abort.Panic]:
            stored.digests[index * DigestFiles::Digits:(index + 1) * DigestFiles::Digits]

        # The reference of the object at `index`.
        def reference(stored: StoredObjects&, index: usize) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            reference: mutable darray[u8] = []
            reference.extend("sha256:"[:])
            reference.extend(digest(stored, index))
            reference

        # Where the object `reference` names is, or null.
        def place(stored: StoredObjects&, reference: sview) -> usize? can[Abort.Panic]:
            return null if not ArtifactObjects::is_reference(reference)
            first: usize = preceding(stored, reference[7:][:])
            return null if first == stored.ends.count or digest(stored, first).sview() != reference[7:]
            first

        # The order the objects join a store in, each after all it refers to, once every one of them may.
        def admitted(stored: StoredObjects&, objects: darray[ArtifactObject]&) -> darray[usize] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            needs: darray[darray[usize]] =
                for index in 0..<objects.count |needs: mutable darray[darray[usize]] = []| -> needs:
                    needs.push(try needed(stored, &objects[index]))
            for index in 0..<objects.count:
                try may_join(objects, index, needs[index])
            try by_turns(&needs)

        # Whether an object may name another as it does.
        def joins(object: ArtifactObject&, other: ArtifactObject&) -> void error[PackageError] can[Abort.Panic, Memory.Allocate]:
            return if object.kind == ObjectKind.Claim
            if object.kind == ObjectKind.Constructor:
                raise PackageError.Refused if other.kind != ObjectKind.Constructor
                raise PackageError.Arity if arity(object) != arity(other)
            else:
                raise PackageError.Refused if other.kind == ObjectKind.Claim
                raise PackageError.Effects if not ArtifactObjects::covers(object, other)

        # Whether an object may be applied to so many arguments.
        def applied(constructor: ArtifactObject&, arguments: i64) -> void error[PackageError] can[Abort.Panic, Memory.Allocate]:
            raise PackageError.Refused if constructor.kind != ObjectKind.Constructor
            raise PackageError.Arity if arity(constructor) != arguments.f64()

    private:
        # How many objects have digests before `digits`.
        def preceding(stored: StoredObjects&, digits: view[u8]) -> usize can[Abort.Panic]:
            while low < high |low: mutable usize = 0, high: mutable usize = stored.ends.count| -> low:
                middle: usize = low + (high - low) / 2
                if CanonicalJson::before(digest(stored, middle), digits):
                    low <- middle + 1
                else:
                    high <- middle

        # The places of what an object refers to: first the objects it names, then the constructors its contracts use.
        def needed(stored: StoredObjects&, object: ArtifactObject&) -> darray[usize] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            references: mutable darray[sview] = ArtifactObjects::named(object)
            references.extend([use.reference for use in ArtifactObjects::constructors(object)])
            for reference in references |places: mutable darray[usize] = []| -> places:
                places.push(get place(stored, reference) else raise PackageError.Missing)

        def may_join(objects: darray[ArtifactObject]&, index: usize, needs: darray[usize]) -> void error[PackageError] can[Abort.Panic, Memory.Allocate]:
            uses: darray[ConstructorUse] = ArtifactObjects::constructors(&objects[index])
            named: usize = needs.count - uses.count
            for place in needs[0:named]:
                try joins(&objects[index], &objects[place])
            for position, use in uses.enumerate():
                try applied(&objects[needs[named + position]], use.arguments)

        def arity(constructor: ArtifactObject&) -> f64 can[Abort.Panic, Memory.Allocate]:
            CanonicalJson::number(&constructor.document, ArtifactObjects::field(constructor, "arity"))

        # Round by round, the objects whose needs were all met before the round.
        def by_turns(needs: darray[darray[usize]]&) -> darray[usize] error[PackageError] can[Abort.Panic, Memory.Allocate]:
            while order.count < needs.count |order: mutable darray[usize] = [], met: mutable darray[bool] = [false for _ in 0..<needs.count]| -> order:
                ready: darray[usize] = [index for index in 0..<needs.count if not met[index] and (all need in needs[index] where met[need])]
                raise PackageError.Missing if ready.count == 0
                for index in ready |met|:
                    met[index] <- true
                order.extend(ready)
