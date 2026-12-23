"""
A copy of an index of packages in a home, which git keeps up to date, and the records in it. The copy only ever moves
forward, so an index whose history was written anew is refused rather than followed.
"""
include "./records.elisa.inc"
include "./hosts.elisa.inc"
include "std:elisacore_program.elisa"

# What a program answered, and what it wrote. Its error messages come where it failed.
struct ToldProgram:
    status: i64
    text: darray[u8]

# The record found, or why there is none.
struct FoundRecord:
    record: darray[u8]
    problem: darray[u8]

module PackageIndexes:
    private:
        # Runs git, and answers what it wrote without the space at its end.
        def git(arguments: view[sview]) -> ToldProgram error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            output: darray[u8] = try scratch()
            defer block:
                _ = unlink(&output[0])
            errors: darray[u8] = try scratch()
            defer block:
                _ = unlink(&errors[0])
            status: i64 =
                unchanged: darray[EnvironmentChange] = []
                try AgentHosts::ran(arguments, unchanged[:], output[:output.count - 1].sview(), errors[:errors.count - 1].sview())
            written: darray[u8] = try DigestFiles::contents(output[:] if status == 0 else errors[:]) else raise HomeError.File
            ToldProgram{status: status, text: trimmed(written[:])}

        # An empty file of its own for what a program writes.
        def scratch() -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            name: mutable darray[u8] =
                folder: mutable darray[u8] = Program::temporary_folder()
                folder <- folder.extend("elisa-agent\0"[:])
                PosixFile::temporary_name(HomeFiles::named(folder[:]))
            _ =
                stream: mutable heap void& = get PosixFile::create_temporary(name[:]) else raise HomeError.File
                fclose(stream)
            name

        def trimmed(text: view[u8]) -> darray[u8] can[Memory.Allocate]:
            while end > 0 and (text[end - 1] == 32 or (text[end - 1] >= 9 and text[end - 1] <= 13)) |end: usize = text.len| -> text[:end].clone():
                end <- end - 1

        def joined(parts: view[sview]) -> darray[u8] can[Memory.Allocate]:
            for part in parts |text: darray[u8] = []| -> text:
                text.extend(part[:])

        # Why git failed at something, or nothing if it did not.
        def failure(done: ToldProgram&, action: sview) -> darray[u8] can[Memory.Allocate]:
            [] if done.status == 0 else joined(["git ", action, " failed: ", done.text[:].sview()][:])

        def pulled(copy: sview, location: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            elsewhere: darray[u8] = try moved(copy, location)
            elsewhere if elsewhere.count > 0 else try fetched(copy)

        def fetched(copy: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            done: ToldProgram = try git(["git", "-C", copy, "pull", "--quiet", "--ff-only"][:])
            failure(&done, "pull")

        # Why a copy cannot follow a location: it follows another, or git cannot say.
        def moved(copy: sview, location: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            origin: ToldProgram = try git(["git", "-C", copy, "remote", "get-url", "origin"][:])
            if origin.status != 0 or origin.text[:].sview() == location:
                failure(&origin, "remote")
            else:
                joined(["the index copy in ", copy, " follows another location; remove it to follow ", location][:])

        def cloned(home: view[u8], copy: sview, location: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            try HomeFiles::folder(HomeFiles::ended(home)[:])
            done: ToldProgram = try git(["git", "clone", "--quiet", "--", location, copy][:])
            failure(&done, "clone")

        # The versions of a package in a folder, the lowest first.
        def versions(folder: view[u8]) -> darray[darray[u8]] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return [] if not HomeFiles::there(folder)
            directory: Directory = try Directories::open(HomeFiles::named(folder)) else raise HomeError.File
            defer block:
                _ = Directories::close(directory)
            found: mutable darray[darray[u8]] =
                while true |found: darray[darray[u8]] = []| -> found:
                    name: sview = get Directories::next(directory) else break
                    found.push(name[0:name.len - 5][:].clone()) if name.len > 5 and name[name.len - 5:] == ".json" and RecordTexts::version(name[0:name.len - 5])
            sort[darray[u8]](found, lower)
            found

        # The order of versions, and of two ways to write the same one by their bytes.
        def lower(left: darray[u8], right: darray[u8]) -> bool can[Abort.Panic]:
            RecordTexts::before(left[:].sview(), right[:].sview()) or (CanonicalJson::before(left[:], right[:]) and not RecordTexts::before(right[:].sview(), left[:].sview()))

        def missing(name: sview, version: sview, published: darray[darray[u8]]&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            return joined(["the index has no package ", name][:]) if published.count == 0
            for place, one in published.enumerate() |text: darray[u8] = joined(["the index has no ", name, " ", version, "; it has "][:])| -> text:
                text.extend(", "[:]) if place > 0
                text.extend(one[:])

    public:
        # Brings the copy of an index in a home up to date, or says why that failed.
        def refreshed(home: view[u8], location: view[u8]) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            copy: darray[u8] = joined([home.sview(), "/index"][:])
            if HomeFiles::there(DigestFiles::joined(copy[:], ".git"[:])[:]):
                try pulled(copy[:].sview(), location.sview())
            else:
                try cloned(home, copy[:].sview(), location.sview())

        # The record of a package at a version, or at its highest one if that is empty.
        def found(index: view[u8], name: view[u8], version: view[u8], local: bool) -> FoundRecord error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            if not AgentHomes::valid(name) or (version.len > 0 and not RecordTexts::version(version.sview())):
                return FoundRecord{record: [], problem: joined([name.sview(), "@", version.sview(), " is not a package name and version"][:])}
            folder: darray[u8] = joined([index.sview(), "/packages/", name.sview(), "/"][:])
            try among(folder[:], try versions(HomeFiles::ended(folder[:])[:]), name.sview(), version.sview(), local) can Global{Read,Write}

    private:
        def among(folder: view[u8], published: darray[darray[u8]], name: sview, version: sview, local: bool) -> FoundRecord error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            chosen: sview = version if version.len > 0 or published.count == 0 else published[published.count - 1][:].sview()
            return FoundRecord{record: [], problem: missing(name, chosen, &published)} if not any one in published where one[:].sview() == chosen
            path: darray[u8] = joined([folder.sview(), chosen, ".json\0"][:])
            record: darray[u8] = try DigestFiles::contents(path[:]) else raise HomeError.File
            FoundRecord{record: record, problem: described(record[:], path[:path.count - 1].sview(), name, chosen, local) can Global{Read,Write}}

        def described(record: view[u8], path: sview, name: sview, version: sview, local: bool) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            problem: darray[u8] = PackageRecords::problem(record, local) can Global{Read,Write}
            problem if problem.count > 0 or (PackageRecords::names(record, name, version) can Global{Read,Write}) else joined([path, " describes another package or version"][:])
