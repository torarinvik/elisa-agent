"""
The files and folders of a home that several programs may use at once. A new file appears whole or not at all. Paths end
with nought.
"""
include "../packages/folders.elisa.inc"

extern mkdir(path: cstr, mode: u32) -> i32 can[Blocking.IO]
extern chmod(path: cstr, mode: u32) -> i32 can[Blocking.IO]
extern access(path: cstr, mode: i32) -> i32 can[Blocking.IO]
extern rmdir(path: cstr) -> i32 can[Blocking.IO]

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
    # A folder of packages lacks something, or holds what it should not.
    Packages
    # Something that a text beside the error tells.
    Refused

# How far a file has come once it is written. After a power cut one that came later may lack its contents.
enum FileReach:
    Drive
    Later

module HomeFiles:
    public:
        # Only its owner may use a folder made so.
        const Private: u32 = 448
        const Shared: u32 = 511
        # Nobody may write a file made so.
        const Sealed: u32 = 256
        const Written: u32 = 384
        # Everybody may read a file made so.
        const Readable: u32 = 420

        # A small hexadecimal digit.
        def digit(value: u32) -> u8:
            (48 + value).u8() if value < 10 else (87 + value).u8()

        # The texts of a row, each of which ends with a nought.
        def separated(texts: view[u8]) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
            for place, byte in texts.enumerate() |parts: darray[sview] = [], start: usize = 0| -> parts:
                if byte == 0:
                    parts.push(texts[start:place].sview())
                    start <- place + 1

        # What to say of a refusal, after whatever was refused.
        def reason(refusal: HomeError) -> sview:
            match refusal:
                HomeError.Name: "is not an agent name: use 1 to 64 lowercase letters, digits, '.', '_' or '-', starting with a letter or digit"
                HomeError.Taken: "already exists"
                HomeError.NoAgent: "does not exist"
                HomeError.NoInstance: "has no such instance"
                HomeError.Running: "already has a running host"
                HomeError.Program: "names a host program that cannot be started"
                HomeError.File: "cannot be read or written"
                HomeError.Changed: "changed while it was admitted"
                HomeError.Lock: "is not an elisa-agent lock of version 1"
                HomeError.Packages: "is not a sound folder of packages"
                HomeError.Refused: "was refused"

        def named(path: view[u8]) -> cstr can[Unsafe.PointerCast]:
            requires path.len > 0
            (&path[0]).cast[cstr] can Unsafe.PointerCast

        def there(path: view[u8]) -> bool can[Blocking.IO, Unsafe.PointerCast]:
            access(named(path), 0) == 0

        # Whether this made the folder, which is then on the drive: false where something of its name is there already.
        def made(path: view[u8], mode: u32) -> bool error[HomeError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            if mkdir(named(path), mode) == 0:
                try settled(path)
                return true
            raise HomeError.File if not there(path)
            false

        # Brings the names of the files in a folder to the drive, given the path of one of them. It need not be there.
        def settled(path: view[u8]) -> void error[HomeError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise HomeError.File if not PosixFile::synchronize_parent(named(path))

        # Makes a folder, which only its owner may use unless `mode` says otherwise, and those above it where they are missing.
        def folder(path: view[u8], mode: u32 = Private) -> void error[HomeError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return if there(path)
            for place in 1..<path.len:
                if path[place] == 47:
                    _ = try made(ended(path[0:place])[:], Shared)
            _ = try made(path, mode)

        # Removes a file, or a folder with all that it holds. What a link leads to stays.
        def removed(path: view[u8]) -> void can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return if unlink(&path[0]) == 0
            _ =
                directory: Directory = try Directories::open(named(path)) else return
                defer block:
                    _ = Directories::close(directory)
                while true:
                    name: sview = get Directories::next(directory) else break
                    removed(DigestFiles::joined(path[:path.len - 1], name[:])[:])
            _ = rmdir(named(path))

        # A path with its nought.
        def ended(path: view[u8]) -> darray[u8] can[Memory.Allocate]:
            text: mutable darray[u8] = path.clone()
            text <- text.push(0)
            text

        # Gives a new file its name once its contents are whole and on the drive. A file of that name stays as it is, and the
        # answer is then whether it holds the same. The name is on the drive once `settled` was called, which one call does for
        # all the files of a folder.
        def published(path: view[u8], content: view[u8]) -> bool error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return try holds(path, content) if there(path)
            return true if try linked(path, content)
            raise HomeError.File if not there(path)
            try holds(path, content)

        # Whether a new file got the name: false where something of that name was there first.
        def linked(path: view[u8], content: view[u8]) -> bool error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            staged: mutable darray[u8] = PosixFile::temporary_name(named(path))
            defer block:
                _ = unlink(&staged[0])
            try filled((get PosixFile::create_temporary(staged[:]) else raise HomeError.File), content)
            PosixFile::link_exclusive(named(staged[:]), named(path))

        # Writes a new file, until it is on the drive unless `reach` says that this comes later, and closes it in any case.
        def filled(stream: mutable heap void&, content: view[u8], reach: FileReach = FileReach.Drive) -> void error[HomeError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            whole: bool = (content.len == 0 or fwrite((&content[0]).cast[void&], 1, content.len, stream) == content.len) and (reach == FileReach.Later or PosixFile::synchronize(stream))
            raise HomeError.File if fclose(stream) != 0 or not whole

        def holds(path: view[u8], content: view[u8]) -> bool error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            catch DigestFiles::contents(path):
                found: found[:].sview() == content.sview()
                error _: raise HomeError.File

        # Puts a file in place of any earlier one, whole and on the drive. It has taken the place even where only its folder could
        # not be brought there. With `Later` it is whole for all who read it, and whoever wrote it brings it to the drive.
        def written(path: view[u8], content: view[u8], mode: u32, reach: FileReach = FileReach.Drive) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            _ =
                staged: mutable darray[u8] = PosixFile::temporary_name(named(path))
                stream: mutable heap void& = get PosixFile::create_temporary(staged[:]) else raise HomeError.File
                catch replaced(stream, named(staged[:]), path, content, mode, reach):
                    _: pass
                    error reason:
                        _ = unlink(&staged[0])
                        raise reason
            if reach == FileReach.Drive:
                try settled(path)

        # Fills a new file and gives it the place of another.
        def replaced(stream: mutable heap void&, staged: cstr, path: view[u8], content: view[u8], mode: u32, reach: FileReach) -> void error[HomeError] can[Blocking.IO, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try filled(stream, content, reach)
            raise HomeError.File if chmod(staged, mode) != 0 or not PosixFile::replace(staged, named(path))
