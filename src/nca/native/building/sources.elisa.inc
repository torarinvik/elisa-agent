"""The sources of Python packages that are built by themselves. Whatever is built from a source says what the source is."""
include "./tools.elisa.inc"
include "std:elisacore_directories.elisa"

const enum SourceRole of u8:
    # Only other sources include it.
    Part = 0
    # It exports a Python extension.
    Kernel = 1
    # It exports a step or a fit of the expert interface, for a library of its own.
    Expert = 2

# A folder of a package, whose name its sources have before their own.
struct PackageFolder:
    package: darray[u8]
    path: darray[u8]

# A source by its path, and by its name in its package, with full stops between the folders.
struct NamedSource:
    path: darray[u8]
    name: darray[u8]
    role: SourceRole
    # The package that was asked for and has it, or nothing for a source that was named by its path.
    package: darray[u8]

module PackageSources:
    public:
        def role_of(text: view[u8]) -> SourceRole can[Abort.Panic]:
            return SourceRole.Kernel if (any place in line_starts(text) where exports_kernel(text[place:].sview()))
            return SourceRole.Expert if (any place in line_starts(text) where exports_expert(text[place:].sview()))
            SourceRole.Part

        # The kernels and the experts below folders, each once, in the order of their paths.
        def found(folders: view[PackageFolder]) -> darray[NamedSource] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            sources: mutable darray[NamedSource] =
                for folder in folders |sources: mutable darray[NamedSource] = []| -> sources:
                    sources <- try gathered(sources, folder.path[:], folder.package[:].sview(), folder.package[:].sview())
            sort[NamedSource](sources, earlier)
            for place, source in sources.enumerate() |single: darray[NamedSource] = []| -> single:
                if place == 0 or sources[place - 1].path[:].sview() != source.path[:].sview():
                    single.push(source.clone())

        # Whether a word names a source: by its own name, by its name in its package, or by that without the core's.
        def is_named(source: NamedSource&, word: sview) -> bool can[Abort.Panic]:
            whole: sview = source.name[:].sview()
            own: sview = whole[(sview_find_last_byte(whole, 46) + 1).usize():]
            word == own or word == whole or (sview_starts_with(whole, Core) and word == whole[Core.len:])

    private:
        const Core: sview = "nca."
        const Ending: sview = ".elisa"
        const Steps: sview[4] = ["nca_step_v1(", "nca_step_v2(", "nca_step_v3(", "nca_fit_v1("]

        def line_starts(text: view[u8]) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            starts: mutable darray[usize] = [0]
            starts.extend([place + 1 for place, byte in text.enumerate() if byte == 10])
            starts

        def in_name(byte: u8) -> bool:
            (byte >= 48 and byte <= 57) or (byte >= 65 and byte <= 90) or (byte >= 97 and byte <= 122) or byte == 95 or byte > 127

        def exports_kernel(line: sview) -> bool can[Abort.Panic]:
            opening: sview = "export pymodule "
            return false if not sview_starts_with(line, opening)
            length: usize =
                for byte in line[opening.len:] |length: usize = 0| -> length:
                    break if not in_name(byte)
                    length <- length + 1
            length > 0 and opening.len + length < line.len and line[opening.len + length] == 58

        def exports_expert(line: sview) -> bool can[Abort.Panic]:
            opening: sview = "export fn "
            sview_starts_with(line, opening) and (any step in Steps[:] where sview_starts_with(line[opening.len:], step))

        # Adds the sources in a folder and in those below it. Links to other folders are not followed.
        def gathered(sources: mutable darray[NamedSource], folder: view[u8], name: sview, package: sview) -> darray[NamedSource] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for entry in try entries(folder) |sources| -> sources:
                path: darray[u8] = BuildPlaces::within(folder, entry[:].sview())
                if BuildPlaces::is_folder(path[:]):
                    if not file_link(HomeFiles::named(HomeFiles::ended(path[:])[:])):
                        sources <- try gathered(sources, path[:], HomePrograms::joined([name, ".", entry[:].sview()][:])[:].sview(), package)
                elif sview_ends_with(entry[:].sview(), Ending) and entry.count > Ending.len:
                    role: SourceRole = role_of((try DigestFiles::contents(HomeFiles::ended(path[:])[:]) else raise HomeError.File)[:])
                    if role != SourceRole.Part:
                        sources.push(NamedSource{path: path.clone(), name: HomePrograms::joined([name, ".", entry[:entry.count - Ending.len].sview()][:]), role: role, package: package[:].clone()})

        def entries(folder: view[u8]) -> darray[darray[u8]] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            directory: Directory = try Directories::open(HomeFiles::named(HomeFiles::ended(folder)[:])) else raise HomeError.File
            defer block:
                _ = Directories::close(directory)
            while true |names: darray[darray[u8]] = []| -> names:
                name: sview = get Directories::next(directory) else break
                names.push(name[:].clone())

        def earlier(left: NamedSource, right: NamedSource) -> bool can[Abort.Panic]:
            CanonicalJson::before(left.path[:], right.path[:])
