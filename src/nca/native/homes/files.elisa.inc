"""
The files and folders of a home that several programs may use at once. A new file appears whole or not at all. Paths end
with nought.
"""
include "../packages/folders.elisa.inc"

extern mkdir(path: cstr, mode: u32) -> i32 can[Blocking.IO]
extern chmod(path: cstr, mode: u32) -> i32 can[Blocking.IO]
extern access(path: cstr, mode: i32) -> i32 can[Blocking.IO]

error HomeError:
    # A name is not one that an agent may have.
    Name
    # An agent of this name is there already.
    Taken
    # There is no agent of this name.
    NoAgent
    # The agent has no such instance.
    NoInstance
    # A program runs on the instance.
    Running
    # The program to run cannot be found or started.
    Program
    # A file or a folder cannot be read or written.
    File
    # A file changed while it was copied.
    Changed
    # A lock is damaged or of another version.
    Lock

module HomeFiles:
    public:
        # Only its owner may use a folder made so.
        const Private: u32 = 448
        const Shared: u32 = 511
        # Nobody may write a file made so.
        const Sealed: u32 = 256
        const Written: u32 = 384

        # A small hexadecimal digit.
        def digit(value: u32) -> u8:
            (48 + value).u8() if value < 10 else (87 + value).u8()

        def named(path: view[u8]) -> cstr can[Unsafe.PointerCast]:
            requires path.len > 0
            (&path[0]).cast[cstr] can Unsafe.PointerCast

        def there(path: view[u8]) -> bool can[Blocking.IO, Unsafe.PointerCast]:
            access(named(path), 0) == 0

        # Whether this made the folder: false where something of its name is there already.
        def made(path: view[u8], mode: u32) -> bool error[HomeError] can[Blocking.IO, Unsafe.PointerCast]:
            return true if mkdir(named(path), mode) == 0
            raise HomeError.File if not there(path)
            false

        # Makes a folder that only its owner may use, and those above it where they are missing.
        def folder(path: view[u8]) -> void error[HomeError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return if there(path)
            for place in 1..<path.len:
                if path[place] == 47:
                    _ = try made(ended(path[0:place])[:], Shared)
            _ = try made(path, Private)

        # A path with its nought.
        def ended(path: view[u8]) -> darray[u8] can[Memory.Allocate]:
            text: mutable darray[u8] = path.clone()
            text <- text.push(0)
            text

        # Puts a file in place of any earlier one, whole.
        def written(path: view[u8], content: view[u8], mode: u32) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            staged: mutable darray[u8] = PosixFile::temporary_name(named(path))
            filled: bool =
                stream: mutable heap void& = get PosixFile::create_temporary(staged[:]) else raise HomeError.File
                whole: bool = content.len == 0 or fwrite((&content[0]).cast[void&], 1, content.len, stream) == content.len
                fclose(stream) == 0 and whole
            if not (filled and chmod(named(staged[:]), mode) == 0 and PosixFile::replace(named(staged[:]), named(path))):
                _ = unlink(&staged[0])
                raise HomeError.File
