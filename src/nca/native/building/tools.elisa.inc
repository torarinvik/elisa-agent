"""What builds native code: the compiler, its run-time object, and the folders whose sources a build includes."""
include "../homes/programs.elisa.inc"
include "std:elisacore_runtime_strings.elisa"
include "std:whole_files.elisa"

# Paths without a nought. What was not found is empty.
struct BuildTools:
    compiler: darray[u8]
    # The run-time object that belongs to the compiler, which experts are linked with.
    runtime: darray[u8]
    # The folder of the core's native sources, whose `abi` and `public` every build includes.
    core: darray[u8]
    # The folder of Elisa Learn's sources, or nothing for a build that includes none of them.
    learn: darray[u8]

module BuildPlaces:
    public:
        # The files of Elisa Learn that the core includes.
        const LearnSources: sview[15] = [
            "estimation/centered_fit.elisa",
            "estimation/confidence/binomial.elisa",
            "estimation/confidence/poisson_binomial.elisa",
            "estimation/confidence/probability.elisa",
            "estimation/exact_sum.elisa",
            "estimation/least_squares.elisa",
            "estimation/linear.elisa",
            "estimation/log_mixture.elisa",
            "estimation/log_weights.elisa",
            "estimation/partitions.elisa",
            "estimation/polynomial.elisa",
            "estimation/prototypes.elisa",
            "estimation/similarity.elisa",
            "estimation/softmax.elisa",
            "estimation/temperature.elisa"]

        # Where a compiler's own folder has its run-time object.
        const Built: sview = "build/runtime/elisacore_runtime.o"

        # The tools that the environment names, or else those that are installed. What a caller chose goes before these.
        def tools(core: view[u8], compiler: sview, runtime: sview, learn: sview) -> BuildTools can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            found: darray[u8] =
                named: darray[u8] = either(compiler, Program::variable("ELISA_STAGE1"))
                named if named.count > 0 else installed()
            object: darray[u8] = either(runtime, Program::variable("ELISA_RUNTIME_OBJ"))
            BuildTools{
                compiler: found.clone(), runtime: object if object.count > 0 or found.count == 0 else object_of(found[:]),
                core: core.clone(), learn: either(learn, Program::variable("ELISA_LEARN_SOURCES"))}

        # The files of Elisa Learn that its folder lacks, or none where no folder is named.
        def lacking(tools: BuildTools&) -> darray[sview] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return [] if tools.learn.count == 0
            [name for name in LearnSources[:] if not is_file(within(tools.learn[:], name)[:])]

        # The folder that a path is in, as the path names it.
        def folder_of(path: view[u8]) -> view[u8] can[Abort.Panic]:
            stroke: i64 = sview_find_last_byte(path.sview(), 47)
            return path[0:0] if stroke < 0
            path[:max(stroke, 1).usize()]

        # The last name in a path.
        def name_of(path: sview) -> sview can[Abort.Panic]:
            path[(sview_find_last_byte(path, 47) + 1).usize():]

        # The path of what a folder holds. Nothing is the folder that the program was started in.
        def within(folder: view[u8], name: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            HomePrograms::joined([folder.sview(), "/" if folder.len > 0 and folder[folder.len - 1] != 47 else "", name][:])

        # What stands at a path, with its links followed, or the path itself where nothing does.
        def followed(path: view[u8]) -> darray[u8] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            real: darray[u8] = get file_followed(HomeFiles::named(HomeFiles::ended(path)[:])) else return path.clone()
            real[:real.count - 1].clone()

        # The compiler's own program, which launchers of it start, or nothing where it is not found.
        def compiled_product(tools: BuildTools&) -> darray[u8] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            candidates: darray[darray[u8]] =
                launcher: darray[u8] = followed(tools.compiler[:])
                installation: view[u8] = folder_of(folder_of(launcher[:]))
                [Program::variable("ELISA_STAGE1_BIN"), within(installation, Product), within(installation, BundledProduct), launcher]
            first_where(candidates, is_program)

        # The ordinary files right in a folder by their paths, in order, or none where there is no such folder.
        def files_in(folder: view[u8]) -> darray[darray[u8]] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            directory: Directory = try Directories::open(HomeFiles::named(HomeFiles::ended(folder)[:])) else return []
            defer block:
                _ = Directories::close(directory)
            files: mutable darray[darray[u8]] =
                while true |files: darray[darray[u8]] = []| -> files:
                    path: darray[u8] =
                        name: sview = get Directories::next(directory) else break
                        within(folder, name)
                    files.push(path) if is_file(path[:])
            sort[darray[u8]](files, earlier)
            files

        def is_file(path: view[u8]) -> bool can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            kind_of(path) == Ordinary

        def is_folder(path: view[u8]) -> bool can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            kind_of(path) == Folder

    private:
        # The bits of a file's status that say what kind it is.
        const Kinds: u32 = 61440
        const Ordinary: u32 = 32768
        const Folder: u32 = 16384
        const MayRun: i32 = 1
        const Product: sview = "bin/elisac-stage1"
        const BundledProduct: sview = "lang/bundled/compiler/bin/elisac-stage1"
        const Object: sview = "elisacore_runtime.o"
        const Bundled: sview = "lang/bundled/compiler/build/runtime/elisacore_runtime.o"

        def kind_of(path: view[u8]) -> u32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return 0 if path.len == 0
            (get file_status(HomeFiles::named(HomeFiles::ended(path)[:])) else 0) & Kinds

        def earlier(left: darray[u8], right: darray[u8]) -> bool can[Abort.Panic]:
            CanonicalJson::before(left[:], right[:])

        # Whether a file is a program by itself, and no script that the system starts another program for.
        def is_program(path: view[u8]) -> bool can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return false if not is_file(path)
            content: darray[u8] = try DigestFiles::contents(HomeFiles::ended(path)[:]) else return false
            not sview_starts_with(content[:].sview(), "#!")

        def either(chosen: sview, otherwise: darray[u8]) -> darray[u8] can[Memory.Allocate]:
            chosen[:].clone() if chosen.len > 0 else otherwise

        def may_run(path: view[u8]) -> bool can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            is_file(path) and access(HomeFiles::named(HomeFiles::ended(path)[:]), MayRun) == 0

        # The compiler that the system finds by its name, or nothing.
        def installed() -> darray[u8] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            candidates: darray[darray[u8]] =
                folders: darray[u8] = [(0 if byte == 58 else byte) for byte in HomeFiles::ended(Program::variable("PATH")[:])]
                [within(folder[:], "elisac-stage1") for folder in HomeFiles::separated(folders[:])]
            first_where(candidates, may_run)

        # The object that was installed with a compiler: beside it, or in the compiler's own folder or the bundle that its
        # launcher belongs to.
        def object_of(compiler: view[u8]) -> darray[u8] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            candidates: darray[darray[u8]] =
                beside: view[u8] = folder_of(compiler)
                [within(beside, Object), within(folder_of(beside), Built), within(folder_of(beside), Bundled)]
            first_where(candidates, is_file)

        def first_where(paths: darray[darray[u8]], holds: fn(view[u8]) -> bool can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]) -> darray[u8] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for path in paths:
                return path.clone() if holds(path[:])
            []
