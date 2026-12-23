"""
Files whose names say what they hold. A name is a promise that anyone who can write to the folder could break, so
contents are hashed after they are in memory, and only those bytes are used.
"""
include "std:sha256.elisa"
include "std:posix_file.elisa"
include "std:elisacore_directories.elisa"
include "std:collections.elisa"

error PackageError:
    # A folder cannot be read.
    Folder
    # A file cannot be read.
    File
    # A file does not hold what its name promises.
    Digest
    # An object is not in its canonical encoding.
    NotCanonical
    # An object lacks a field, or has one too many or of the wrong kind.
    Fields
    # An object refers to one that is not in the folder, or a reference names none.
    Missing
    # A claim is named where only what can be installed may be, or something other than a constructor as one.
    Refused
    # A constructor is applied to more or fewer arguments than it takes, or refines one that takes another number.
    Arity
    # An object does not declare the effects of one that it is made of.
    Effects
    # Another content stands under an object's name.
    Conflict
    # The list of packages is damaged, of an unknown version or names one package twice.
    Listing
    # The object is of another kind than the call needs.
    Kind
    # A name or another text is no UTF-8.
    Text
    # A file changed while it was copied.
    Changed
    # The library cannot be opened, or its own manifest is not well formed.
    Library
    # The library describes another expert than the object does.
    Manifest

module DigestFiles:
    public:
        # Hexadecimal digits in a digest.
        const Digits: usize = 64

        # The path of `name` in `folder`, ended by nought.
        def joined(folder: view[u8], name: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            path: mutable darray[u8] = folder.clone()
            path.extend("/"[:])
            path.extend(name)
            path <- path.push(0)
            path

        # Everything in the file at the nought-terminated `path`.
        def contents(path: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires path.len > 0
            stream: mutable heap void& = get fopen(&path[0], "rb") else raise PackageError.File
            defer block:
                _ = fclose(stream)
            buffer: mutable u8[65536] = []
            while true |bytes: mutable darray[u8] = [], buffer| -> bytes:
                count: usize = fread((&buffer[0]).cast[mutable void&], 1, 65536, stream)
                bytes.extend(buffer[0:count])
                if count < 65536:
                    raise PackageError.File if ferror(stream) != 0
                    break

        # The same, once it is known to be what `digits`, a SHA-256 in hexadecimal, promises.
        def promised(path: view[u8], digits: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires path.len > 0 and digits.len == Digits
            bytes: darray[u8] = try contents(path)
            raise PackageError.Digest if not has_digest(bytes[:], digits)
            bytes

        def has_digest(bytes: view[u8], digits: view[u8]) -> bool can[Abort.Panic]:
            requires digits.len == Digits
            digest: u8[32] = Sha256::digest(bytes)
            all index in 0..<32 where CanonicalJson::nibble(digits[2 * index]) * 16 + CanonicalJson::nibble(digits[2 * index + 1]) == digest[index].i32()

        # The digests that name the `.json` files in `folder`, one after another in ascending order.
        def named(folder: view[u8]) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires folder.len > 0 and folder[folder.len - 1] == 0
            found: darray[u8] =
                directory: Directory = catch Directories::open((&folder[0]).cast[cstr]):
                    directory:
                        directory
                    error failure:
                        raise PackageError.Folder
                defer block:
                    _ = Directories::close(directory)
                try names_in(&directory)
            ascending(&found)

    private:
        def names_in(directory: Directory&) -> darray[u8] error[PackageError] can[Abort.Panic, Memory.Allocate, Blocking.IO, Unsafe.PointerCast]:
            while true |digests: mutable darray[u8] = []| -> digests:
                name: sview = get Directories::next(directory) else break
                continue if name.len < 5 or name[name.len - 5:] != ".json"
                raise PackageError.Digest if name.len != Digits.i64() + 5 or (any byte in name[0:Digits.i64()] where CanonicalJson::nibble(byte) < 0)
                digests.extend(name[0:Digits.i64()])

        def ascending(digests: darray[u8]&) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            order: mutable darray[view[u8]] = [digests[index * Digits:(index + 1) * Digits] for index in 0..<digests.count / Digits]
            sort[view[u8]](order, CanonicalJson::before)
            for digest in order |sorted: mutable darray[u8] = []| -> sorted:
                sorted.extend(digest)
