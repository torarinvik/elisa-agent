"""
Large files such as weights, kept once each at `blobs/sha256/DIGEST` in a home. A file is hashed, copied
beside its place and hashed again there before it gets its name. It is on the drive by then, so that whoever finds a digest
finds what it says, after a power cut too. A digest is written with 64 small hexadecimal digits.
"""
include "./files.elisa.inc"

module HomeBlobs:
    private:
        const Room: usize = 65536

        def spelled(digest: u8[32]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for byte in digest[:] |digits: darray[u8] = []| -> digits:
                digits.extend([HomeFiles::digit(byte.u32() >> 4), HomeFiles::digit(byte.u32() & 15)])

        # The digest of a file from here to its end.
        def hashed(source: void&) -> darray[u8] error[HomeError] can[Blocking.IO, Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            buffer: mutable u8[65536] = []
            while true |progress: Sha256Progress = Sha256::begin(), buffer| -> spelled(Sha256::finish(progress)):
                count: usize = fread((&buffer[0]).cast[mutable void&], 1, Room, source)
                progress <- Sha256::update(progress, buffer[0:count])
                if count < Room:
                    raise HomeError.File if ferror(source) != 0
                    break

        def poured(source: void&, copy: void&) -> void error[HomeError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            buffer: mutable u8[65536] = []
            while true |buffer|:
                count: usize = fread((&buffer[0]).cast[mutable void&], 1, Room, source)
                raise HomeError.File if count > 0 and fwrite((&buffer[0]).cast[void&], 1, count, copy) != count
                if count < Room:
                    raise HomeError.File if ferror(source) != 0
                    break

        # Copies a file to one made for it.
        def copied(source: view[u8], staged: mutable view[u8]) -> void error[HomeError] can[Blocking.IO, Abort.Panic, Memory{Allocate,Release}, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(&source[0], "rb") else raise HomeError.File
            defer block:
                _ = fclose(stream)
            copy: mutable heap void& = get PosixFile::create_temporary(staged) else raise HomeError.File
            defer block:
                _ = fclose(copy)
            try poured(stream, copy)
            raise HomeError.File if fflush(copy) != 0

        def settled(source: view[u8], digits: view[u8], staged: mutable view[u8], place: view[u8]) -> void error[HomeError] can[Blocking.IO, Abort.Panic, Memory{Allocate,Release}, Unsafe.PointerCast]:
            try copied(source, staged)
            raise HomeError.Changed if (try digest(staged))[:].sview() != digits.sview()
            try placed(staged, place)

        def kept(source: view[u8], digits: view[u8], place: view[u8]) -> void error[HomeError] can[Blocking.IO, Abort.Panic, Memory{Allocate,Release}, Unsafe.PointerCast]:
            try HomeFiles::folder(HomeFiles::ended(place[:place.len - DigestFiles::Digits - 2])[:])
            staged: mutable darray[u8] = PosixFile::temporary_name(HomeFiles::named(place))
            catch settled(source, digits, staged[:], place):
                _: return
                error reason:
                    _ = unlink(&staged[0])
                    raise reason

    public:
        # The digits of the digest of the file at a path with its nought.
        def digest(path: view[u8]) -> darray[u8] error[HomeError] can[Blocking.IO, Abort.Panic, Memory{Allocate,Release}, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(&path[0], "rb") else raise HomeError.File
            defer block:
                _ = fclose(stream)
            try hashed(stream)

        # Gives a file that stands beside its place, and that holds what it should, its name, once its contents are on the drive.
        # The name is there too when this returns. Nobody may write the file any more.
        def placed(staged: view[u8], place: view[u8]) -> void error[HomeError] can[Blocking.IO, Memory{Allocate,Release}, Abort.Panic, Unsafe.PointerCast]:
            _ =
                stream: mutable heap void& = get fopen(&staged[0], "r+b") else raise HomeError.File
                whole: bool = chmod(HomeFiles::named(staged), HomeFiles::Sealed) == 0 and PosixFile::synchronize(stream)
                raise HomeError.File if fclose(stream) != 0 or not whole
            raise HomeError.File if not PosixFile::replace(HomeFiles::named(staged), HomeFiles::named(place))
            try HomeFiles::settled(place)

        # The path, with its nought, of the blob of a digest.
        def path(home: view[u8], digits: view[u8]) -> darray[u8] error[HomeError] can[Memory.Allocate, Abort.Panic]:
            raise HomeError.Name if digits.len != DigestFiles::Digits or (any digit in digits where CanonicalJson::nibble(digit) < 0)
            folder: mutable darray[u8] = home.clone()
            folder <- folder.extend("/blobs/sha256"[:])
            DigestFiles::joined(folder[:], digits)

        # Keeps a copy of the file at a path with its nought, and answers its digest. What is kept already stays.
        def admitted(home: view[u8], source: view[u8]) -> darray[u8] error[HomeError] can[Blocking.IO, Abort.Panic, Memory{Allocate,Release}, Unsafe.PointerCast]:
            digits: darray[u8] = try digest(source)
            _ =
                place: darray[u8] = try path(home, digits[:])
                if not HomeFiles::there(place[:]):
                    try kept(source, digits[:], place[:])
            digits
