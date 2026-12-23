"""
Fetching the files of packages into a home with the system's `curl`, which checks whom it asks by their certificate and reads
no settings of the user's. What it fetches is a file that only this user may read, beside its place. The file gets its name
once its size and its digest are those promised, and is removed in every other case.
"""
include "./programs.elisa.inc"
include "./blobs.elisa.inc"

# What a file must be: its digest in small hexadecimal digits, and its size.
struct PromisedFile:
    digits: sview
    bytes: i64

module HomeDownloads:
    private:
        # The time in seconds that a file gets apart from its size, and how many bytes a second it needs beside that.
        const Patience: i64 = 600
        const Slowest: i64 = 65536

        # An address stands after an option, so that none can be read as one.
        def arguments(address: sview, staged: sview, protocols: sview, most: sview, seconds: sview) -> darray[sview] can[Memory.Allocate]:
            ["curl", "-q", "--silent", "--show-error", "--fail", "--globoff", "--user-agent", "elisa-agent",
             "--proto", protocols, "--proto-redir", protocols, "--location", "--max-redirs", "10",
             "--max-filesize", most, "--max-time", seconds, "--connect-timeout", "60", "--speed-limit", "1", "--speed-time", "60",
             "--retry", "3", "--retry-max-time", "180", "--output", staged, "--url", address]

        def asked(address: sview, staged: view[u8], bytes: i64, protocols: sview) -> ToldProgram error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            most: darray[u8] = HomePrograms::decimal(bytes.usize())
            seconds: darray[u8] = HomePrograms::decimal((Patience + bytes / Slowest).usize())
            words: darray[sview] = arguments(address, staged[:staged.len - 1].sview(), protocols, most[:].sview(), seconds[:].sview())
            # Not every version of curl holds to the size where a server does not tell it first.
            try HomePrograms::told_within(words[:], FileLimit{path: staged, most: bytes})

        # Why the file that came is not the one promised, or nothing if it is.
        def differing(staged: view[u8], file: PromisedFile) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            size: i64 = try file_size(HomeFiles::named(staged)) else raise HomeError.File
            return HomePrograms::joined(["it is larger than the ", HomePrograms::decimal(file.bytes.usize())[:].sview(), " bytes in the record"][:]) if size > file.bytes
            digits: darray[u8] = try HomeBlobs::digest(staged)
            return [] if size == file.bytes and digits[:].sview() == file.digits
            HomePrograms::joined([HomePrograms::decimal(size.usize())[:].sview(), " bytes with sha256 ", digits[:].sview(), " do not match the record"][:])

        # What curl says of a failure, or nothing.
        def refused(address: sview, staged: view[u8], bytes: i64, protocols: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            catch asked(address, staged, bytes, protocols):
                done: done.text if done.status != 0 else []
                error reason:
                    raise reason if reason != HomeError.Program
                    "curl, which fetches files, is not installed or cannot be started"[:].clone()

        def fetched(address: sview, staged: view[u8], file: PromisedFile, protocols: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            problem: darray[u8] = try refused(address, staged, file.bytes, protocols)
            # A program stopped for the size of its file says nothing itself.
            problem if problem.count > 0 else try differing(staged, file)

        # Fetches a file from one address to its place, or says why it could not.
        def kept(address: sview, file: PromisedFile, protocols: sview, place: view[u8]) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            staged: mutable darray[u8] = PosixFile::temporary_name(HomeFiles::named(place))
            _ = |staged|
                stream: mutable heap void& = get PosixFile::create_temporary(staged[:]) else raise HomeError.File
                fclose(stream)
            defer block:
                _ = unlink(&staged[0])
            problem: darray[u8] = try fetched(address, staged[:], file, protocols)
            if problem.count == 0:
                try HomeBlobs::placed(staged[:], place)
            problem

    public:
        # The protocols that a package's files may come by, as curl names them.
        const Secure: sview = "=https"

        # Keeps a file in a home, from the first of some addresses that gives it. What is there already stays. Answers why it
        # could not, a line for each address, or nothing.
        def admitted(home: view[u8], file: PromisedFile, addresses: view[sview], protocols: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            place: darray[u8] = try HomeBlobs::path(home, file.digits[:])
            return [] if HomeFiles::there(place[:])
            try HomeFiles::folder(HomeFiles::ended(place[:place.count - 66])[:])
            for address in addresses |problems: darray[u8] = []| -> problems:
                problem: darray[u8] = try kept(address, file, protocols, place[:])
                return [] if problem.count == 0
                problems.extend(HomePrograms::joined([address, ": ", problem[:].sview(), "\n"][:])[:])
