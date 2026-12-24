"""
Adding a published package to a home and to a Python environment. The record in the index says all that is taken: the code at
one commit, the files by their digests, and in a lock what the code needs. A package that stands in the environment as a
working checkout is never replaced.
"""
include "./indexes.elisa.inc"
include "./downloads.elisa.inc"
include "./environments.elisa.inc"
include "./core_version.elisa.inc"

# A package at a version, or at its highest one if that is empty, from the index at a location, with some of the files that
# may be left out. It is installed for the interpreter `python`, and its files come by `protocols`, as curl names them.
struct WantedPackage:
    location: sview
    name: sview
    version: sview
    files: view[sview]
    python: sview
    protocols: sview

# The record of the package added with its version and commit, what its licences oblige to tell and what else to say of it, a
# line each, or why it could not be added.
struct AddedPackage:
    record: darray[u8]
    version: darray[u8]
    commit: darray[u8]
    notices: darray[u8]
    warning: darray[u8]
    problem: darray[u8]

module AgentAdding:
    private:
        # The entry points by which an environment offers packages.
        const Offers: sview = "nca.packages"

        def field[@r](record: JsonValueHandle[r], part: sview, key: sview) -> sview @r:
            held: JsonValueHandle[r] = try json_handle_get(record, part) else return ""
            PackageRecords::text(held, key)

        def files_of[@r](record: JsonValueHandle[r]) -> darray[JsonValueHandle[r]] can[Memory.Allocate]:
            blobs: JsonValueHandle[r] = try json_handle_get(record, "blobs") else return []
            [try json_handle_at(blobs, index) else record for index in 0..<json_handle_array_len(blobs)]

        # The names with commas between them.
        def listed(names: darray[sview]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for place, name in names.enumerate() |text: darray[u8] = []| -> text:
                text.extend(", "[:]) if place > 0
                text.extend(name[:])

        def needs_no_newer_core[@r](said: mutable darray[u8]&, record: JsonValueHandle[r]) -> void error[HomeError] can[Memory.Allocate, Abort.Panic]:
            core: sview = field(record, "requires", "core")
            return if core.len < 3 or not RecordTexts::before(CoreRelease::CoreVersion, core[2:])
            try HomePrograms::refuse(said, [PackageRecords::text(record, "name"), " ", PackageRecords::text(record, "version"), " needs core ", core, ", this is ", CoreRelease::CoreVersion][:])

        def offers[@r](record: JsonValueHandle[r], file: sview) -> bool can[Memory.Allocate, Abort.Panic]:
            any blob in files_of(record) where PackageRecords::optional(blob) and PackageRecords::text(blob, "name") == file

        def has_files[@r](said: mutable darray[u8]&, record: JsonValueHandle[r], wanted: view[sview]) -> void error[HomeError] can[Memory.Allocate, Abort.Panic]:
            unknown: darray[sview] = [file for file in wanted if not offers(record, file)]
            return if unknown.count == 0
            try HomePrograms::refuse(said, [PackageRecords::text(record, "name"), " ", PackageRecords::text(record, "version"), " has no optional blob named ", listed(unknown)[:].sview()][:])

        def git(said: mutable darray[u8]&, arguments: view[sview], action: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            try HomePrograms::needed(said, arguments, ["git ", action, " failed: "][:])

        # Whether the lock in a source is the one that the record promises: a file of the commit itself, no link, with this digest.
        def locks(said: mutable darray[u8]&, source: sview, file: sview, digits: sview) -> bool error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            tracked: bool = |said|
                listing: darray[u8] = try git(said, ["git", "-C", source, "ls-files", "--stage", "--", file][:], "ls-files")
                listing.count > 3 and listing[:3].sview() == "100"
            tracked and (try HomeBlobs::digest(HomePrograms::joined([source, "/", file, "\0"][:])[:]))[:].sview() == digits

        # Brings the code of a record at its commit into a folder.
        def checked_out[@r](said: mutable darray[u8]&, record: JsonValueHandle[r], source: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            _ = try git(said, ["git", "init", "--quiet", source][:], "init")
            _ = try git(said, ["git", "-C", source, "fetch", "--quiet", "--depth", "1", "--", field(record, "code", "git"), field(record, "code", "commit")][:], "fetch")
            _ = try git(said, ["git", "-C", source, "checkout", "--quiet", "--detach", field(record, "code", "commit")][:], "checkout")

        def installed_from[@r](said: mutable darray[u8]&, record: JsonValueHandle[r], held: view[u8], python: sview, workshop: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            name: sview = PackageRecords::text(record, "name")
            source: darray[u8] = HomePrograms::joined([workshop, "/source"][:])
            try checked_out(said, record, source[:].sview())
            if not (try locks(said, source[:].sview(), field(record, "lock", "file"), field(record, "lock", "sha256"))):
                try HomePrograms::refuse(said, ["the lock file of ", name, " does not match the SHA-256 in its record; nothing was installed"][:])
            constraints: darray[u8] = HomePrograms::joined([workshop, "/held.txt\0"][:])
            try HomeFiles::written(constraints[:], held, HomeFiles::Written)
            lock: darray[u8] = HomePrograms::joined([source[:].sview(), "/", field(record, "lock", "file")][:])
            try PythonEnvironments::install_pinned(said, python, name, constraints[:constraints.count - 1].sview(), lock[:].sview(), source[:].sview())

        def installed[@r](said: mutable darray[u8]&, record: JsonValueHandle[r], held: view[u8], python: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            if not json_handle_has(record, "lock"):
                try PythonEnvironments::install(said, python, field(record, "code", "git"), field(record, "code", "commit"))
                return
            workshop: darray[u8] = try HomePrograms::workshop()
            defer block:
                HomeFiles::removed(HomeFiles::ended(workshop[:])[:])
            try installed_from(said, record, held, python, workshop[:].sview())

        def text_at[@r](row: JsonValueHandle[r], index: i64) -> sview @r:
            value: JsonValueHandle[r] = try json_handle_at(row, index) else return ""
            try json_handle_as_string(value) else return ""

        # The entry points that a package says it has.
        def promised[@r](record: JsonValueHandle[r]) -> darray[sview] can[Memory.Allocate]:
            names: JsonValueHandle[r] = try json_handle_get(record, "contributes") else return []
            [text_at(names, index) for index in 0..<json_handle_array_len(names)]

        def contributes[@r](said: mutable darray[u8]&, record: JsonValueHandle[r], python: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            missing: darray[sview] = |said|
                offered: darray[u8] = HomePrograms::joined(["\n", (try PythonEnvironments::contributions(said, python, Offers))[:].sview(), "\n"][:])
                [name for name in promised(record) if not among(offered[:], name)]
            if missing.count > 0:
                try HomePrograms::refuse(said, [PackageRecords::text(record, "name"), " was installed but does not contribute ", listed(missing)[:].sview()][:])

        # Whether a line of a text, which begins and ends with the end of a line, is this one.
        def among(lines: view[u8], name: sview) -> bool can[Memory.Allocate, Abort.Panic]:
            for place, byte in lines.enumerate() |found: bool = false, start: usize = 0| -> found:
                if byte == 10:
                    found <- found or lines[start:place].sview() == name
                    start <- place + 1

        # The addresses that a file can be fetched from, each with a nought.
        def addresses[@r](blob: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            sources: JsonValueHandle[r] = try json_handle_get(blob, "sources") else return []
            for index in 0..<json_handle_array_len(sources) |texts: darray[u8] = []| -> texts:
                texts.extend(PackageRecords::address_of(try json_handle_at(sources, index) else sources)[:])
                texts.push(0)

        def fetched[@r](said: mutable darray[u8]&, home: view[u8], blob: JsonValueHandle[r], protocols: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            problems: darray[u8] =
                offered: darray[u8] = addresses(blob)
                try HomeDownloads::admitted(home, PromisedFile{digits: PackageRecords::text(blob, "sha256"), bytes: PackageRecords::size(blob)}, HomeFiles::separated(offered[:])[:], protocols)
            if problems.count > 0:
                try HomePrograms::refuse(said, ["blob ", PackageRecords::text(blob, "name"), " could not be fetched:\n", problems[:problems.count - 1].sview()][:])

        # Keeps the record of a package that was added.
        def noted(home: view[u8], name: sview, record: view[u8]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            folder: darray[u8] = DigestFiles::joined(home, "added"[:])
            try HomeFiles::folder(folder[:])
            try HomeFiles::written(HomePrograms::joined([folder[:folder.count - 1].sview(), "/", name, ".json\0"][:])[:], record, HomeFiles::Written)

        def license[@r](part: JsonValueHandle[r]) -> sview @r:
            PackageRecords::text(part, "license") if PackageRecords::text(part, "license").len > 0 else "no licence stated"

        def notices[@r](record: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            code: JsonValueHandle[r] = try json_handle_get(record, "code") else return []
            for blob in files_of(record) |text: darray[u8] = HomePrograms::joined(["code: ", license(code), "\n"][:])| -> text:
                text.extend(HomePrograms::joined([PackageRecords::text(blob, "name"), ": ", license(blob), "; " if PackageRecords::text(blob, "attribution").len > 0 else "", PackageRecords::text(blob, "attribution"), "\n"][:])[:])

        def taken[@r](said: mutable darray[u8]&, home: view[u8], wanted: WantedPackage, record: JsonValueHandle[r]) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            try needs_no_newer_core(said, record)
            try has_files(said, record, wanted.files)
            _ = |said|
                holdings: EnvironmentHoldings = try PythonEnvironments::holdings(said, wanted.python, wanted.name)
                if holdings.checkout:
                    try HomePrograms::refuse(said, [wanted.name, " is installed here from a working checkout (editable); adding the published version would replace that work. Use another environment, or uninstall it first"][:])
                try installed(said, record, holdings.held[:], wanted.python)
            try contributes(said, record, wanted.python)
            for blob in files_of(record):
                if not PackageRecords::optional(blob) or (any file in wanted.files where file == PackageRecords::text(blob, "name")):
                    try fetched(said, home, blob, wanted.protocols)

        def unpinned[@r](record: JsonValueHandle[r]) -> darray[u8] can[Memory.Allocate]:
            return [] if json_handle_has(record, "lock")
            HomePrograms::joined([PackageRecords::text(record, "name"), " ", PackageRecords::text(record, "version"), " has no lock, so its dependencies are not pinned"][:])

        def added_from[@r](said: mutable darray[u8]&, home: view[u8], wanted: WantedPackage, record: view[u8]) -> AddedPackage error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](record.sview()) can Global{Read,Write}
            package: JsonValueHandle[r] = json_handle_from_result(document)
            try taken(said, home, wanted, package)
            try noted(home, wanted.name, record)
            AddedPackage{record: record.clone(), version: PackageRecords::text(package, "version")[:].clone(), commit: field(package, "code", "commit")[:].clone(), notices: notices(package), warning: unpinned(package), problem: []}

        def refused(problem: darray[u8]) -> AddedPackage can[Memory.Allocate]:
            AddedPackage{record: [], version: [], commit: [], notices: [], warning: [], problem: problem}

        def added_record(home: view[u8], wanted: WantedPackage, record: view[u8]) -> AddedPackage error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            said: mutable darray[u8] = []
            catch (added_from(&said, home, wanted, record) can Global{Read,Write}):
                added: added
                error reason:
                    raise reason if reason != HomeError.Refused
                    refused(said)

        def parsed_notices[@r](record: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            document: JsonParseResult[r] = json_parse_checked[r](record) can Global{Read,Write}
            notices(json_handle_from_result(document)) if document.code == JsonErrorCode.OK else []

    public:
        # What the licences of the parts of a sound record oblige to tell, a line each.
        def obligations(record: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            parsed_notices(record.sview()) can Global{Read,Write}

        # Adds a package, or answers why it could not be added.
        def added(home: view[u8], wanted: WantedPackage) -> AddedPackage error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            found: FoundRecord = try looked_up(home, wanted) can Global{Read,Write}
            refused(found.problem) if found.problem.count > 0 else (try added_record(home, wanted, found.record[:]) can Global{Read,Write})

    private:
        # The record wanted, once the copy of the index is up to date.
        def looked_up(home: view[u8], wanted: WantedPackage) -> FoundRecord error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            stale: darray[u8] = try PackageIndexes::refreshed(home, wanted.location[:])
            FoundRecord{record: [], problem: stale} if stale.count > 0 else (try in_copy(home, wanted) can Global{Read,Write})

        def in_copy(home: view[u8], wanted: WantedPackage) -> FoundRecord error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            index: darray[u8] = HomePrograms::joined([home.sview(), "/index"][:])
            try PackageIndexes::found(index[:], wanted.name[:], wanted.version[:], not remote(wanted.location)) can Global{Read,Write}

        # Whether a location is an address, not a path on this machine.
        def remote(location: sview) -> bool can[Abort.Panic]:
            any place in 0..<location.len where location.len - place >= 3 and location[place:place + 3] == "://"
