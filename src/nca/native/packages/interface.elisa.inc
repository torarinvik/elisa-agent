# The C functions for installed packages. The library's own notes in `elisa_agent.elisa` say what holds for all calls.
include "./folders.elisa.inc"
include "./claims.elisa.inc"

module PackageInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Full: i32 = 21
        const Unsigned: i32 = 71

        def refusing(reason: PackageError) -> i32:
            match reason:
                PackageError.Folder: 60
                PackageError.File: 61
                PackageError.Digest: 62
                PackageError.NotCanonical: 63
                PackageError.Fields: 64
                PackageError.Missing: 65
                PackageError.Refused: 66
                PackageError.Arity: 66
                PackageError.Effects: 66
                PackageError.Conflict: 62
                PackageError.Listing: 67
                PackageError.Text: 67
                PackageError.Changed: 61
                PackageError.Kind: 68
                PackageError.Library: 69
                PackageError.Manifest: 70

        # Gives `bytes` where they fit, and in any case how many there are.
        def given(bytes: view[u8], output: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic]:
            size[0] <- bytes.len.u64()
            return Full if bytes.len > output.len
            for index, byte in bytes.enumerate() |output|:
                output[index] <- byte
            Success

        # Packs each package's folder and texts by name.
        def listed(packages: FoundPackages&, texts: mutable view[u8], rows: mutable view[i64], counts: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            joined, ends =
                for index in 0..<packages.places.count |joined: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> (joined, ends):
                    ends.push(packages.folders[index].i64())
                    for column in 0..<PackageListings::Columns |joined, ends|:
                        joined.extend(PackageListings::text(&packages.listings[packages.folders[index]], packages.places[index], column))
                        ends.push(joined.count.i64())
            counts[0] <- packages.places.count.u64()
            counts[1] <- joined.count.u64()
            counts[2] <- packages.objects.u64()
            return Full if joined.count > texts.len or ends.count > rows.len
            for index, byte in joined.enumerate() |texts|:
                texts[index] <- byte
            for index, end in ends.enumerate() |rows|:
                rows[index] <- end
            Success

    public:
        def text(status: i32) -> cstr:
            match status:
                60: "the folder cannot be read"
                61: "a file of the package folder cannot be read"
                62: "a file does not hold what its name promises"
                63: "an object is not in its canonical encoding"
                64: "an object lacks a field, or has one too many or of the wrong kind"
                65: "a reference names nothing in the folder"
                66: "an object may not refer to another as it does"
                67: "the list of packages is damaged or names a package twice"
                68: "the object is not of the kind the call needs"
                69: "the expert library cannot be opened, or its manifest is not well formed"
                70: "the expert library describes another expert than the object does"
                71: "nobody trusted signed the claim"
                _: "unknown status"

        def list(folders: view[u8], texts: mutable view[u8], rows: mutable view[i64], counts: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if counts.len != 3
            catch (PackageFolders::found(folders) can Global{Read,Write}):
                packages: listed(&packages, texts, rows, counts)
                error reason: refusing(reason)

        def object(folder: cstr, reference: view[u8], data: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if size.len != 1
            catch PackageFolders::object(folder[:][:], reference.sview()):
                encoded: given(encoded[:], data, size)
                error reason: refusing(reason)

        def experts(folder: cstr, reference: view[u8], references: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if size.len != 1
            catch PackageFolders::experts(folder[:][:], reference.sview()):
                found: given(found[:], references, size)
                error reason: refusing(reason)

        def claims(folder: cstr, reference: view[u8], references: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if size.len != 1
            catch PackageFolders::claims(folder[:][:], reference.sview()):
                found: given(found[:], references, size)
                error reason: refusing(reason)

        def blob(folder: cstr, reference: view[u8], path: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if size.len != 1
            catch PackageFolders::blob(folder[:][:], reference.sview()):
                found: given(found[:], path, size)
                error reason: refusing(reason)

        def library(folder: cstr, reference: view[u8], path: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if size.len != 1
            catch PackageFolders::library(folder[:][:], reference.sview()):
                found: given(found[:], path, size)
                error reason: refusing(reason)

        # The scheme, the key, the message and the signature, one after another, that decide whether to believe a claim.
        def signed(folder: cstr, reference: view[u8], issuers: view[u8], parts: mutable view[u8], ends: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            return Shape if ends.len != 4 or (issuers.len > 0 and issuers[issuers.len - 1] != 0)
            catch claim_in(folder[:][:], reference.sview(), issuers):
                claim: given_parts(claim, parts, ends)
                error reason: refusing(reason)

    private:
        def claim_in(folder: view[u8], reference: sview, issuers: view[u8]) -> SignedClaim? error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            encoded: darray[u8] = try PackageFolders::object(folder, reference)
            claim: ArtifactObject = try ArtifactStore::decoded(encoded[:])
            raise PackageError.Kind if claim.kind != ObjectKind.Claim
            SignedClaims::read(&claim, issuers)

        def given_parts(found: SignedClaim?, parts: mutable view[u8], ends: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            claim: SignedClaim = get found else return Unsigned
            pieces: darray[view[u8]] = [claim.scheme[:], claim.key[:], claim.message[:], claim.signature[:]]
            for index, piece in pieces.enumerate() |ends, end: mutable usize = 0|:
                end <- end + piece.len
                ends[index] <- end.u64()
            given(joined(pieces)[:], parts, ends[3:4])

        def joined(parts: darray[view[u8]]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            for part in parts |bytes: mutable darray[u8] = []| -> bytes:
                bytes.extend(part)

export fn elisa_agent_packages_list(folders: view[u8], texts: mutable view[u8], rows: mutable view[i64], counts: mutable view[u64]) -> i32 = PackageInterface::list
export fn elisa_agent_package_object(folder: cstr, reference: view[u8], data: mutable view[u8], size: mutable view[u64]) -> i32 = PackageInterface::object
export fn elisa_agent_package_experts(folder: cstr, reference: view[u8], references: mutable view[u8], size: mutable view[u64]) -> i32 = PackageInterface::experts
export fn elisa_agent_package_claims(folder: cstr, reference: view[u8], references: mutable view[u8], size: mutable view[u64]) -> i32 = PackageInterface::claims
export fn elisa_agent_package_blob(folder: cstr, reference: view[u8], path: mutable view[u8], size: mutable view[u64]) -> i32 = PackageInterface::blob
export fn elisa_agent_package_library(folder: cstr, reference: view[u8], path: mutable view[u8], size: mutable view[u64]) -> i32 = PackageInterface::library
export fn elisa_agent_package_claim_signed(folder: cstr, reference: view[u8], issuers: view[u8], parts: mutable view[u8], ends: mutable view[u64]) -> i32 = PackageInterface::signed
