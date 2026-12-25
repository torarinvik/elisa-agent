"""What the build program does, and what it says."""
include "./requests.elisa.inc"
include "./sources.elisa.inc"
include "./builds.elisa.inc"

# What a Python says of itself, and where it finds the packages it was asked about.
struct AskedPython:
    program: darray[u8]
    suffix: darray[u8]
    folders: darray[PackageFolder]
    # For each package that was asked about, the folders in which those stand that it requires.
    required: darray[PackageFolder]

error BuildRefusal:
    # Something that a text beside the error tells, about the line of arguments or about the build.
    Words
    Work
    Build(reason: BuildError, source: darray[u8])

module BuildCommands:
    private:
        const Python: sview = "python3"
        const Core: sview = "nca.native"
        # The import of memory stores of the earlier format, which links with the system's SQLite library.
        const OldStores: sview = "old_stores.elisa"
        # Writes the program, the ending of its extensions, and for each folder of each package its name and its path, with a
        # nought after each. Behind them come, by the package's name after a plus, the folders in which the packages stand that
        # its distribution requires, itself or through others. Of these only those count that require the core. A distribution
        # has the name of its package, with hyphens.
        const Question: sview = "import importlib.util, os, re, sys, sysconfig\nfrom importlib import metadata\ntold = [sys.executable, sysconfig.get_config_var('EXT_SUFFIX')]\ndef found(name):\n    try:\n        spec = importlib.util.find_spec(name)\n    except ModuleNotFoundError:\n        spec = None\n    return list((spec and spec.submodule_search_locations) or ())\ndef required(name):\n    try:\n        lines = [line for line in metadata.requires(name) or () if 'extra' not in line.partition(';')[2]]\n    except metadata.PackageNotFoundError:\n        lines = []\n    return [re.match(r'[\\w.-]*', line)[0].replace('-', '_') for line in lines]\nfor name in sys.argv[1:]:\n    for place in found(name):\n        told += [name, place]\n    met, left = [], required(name.partition('.')[0])\n    for one in left:\n        if one not in met and 'nca' in required(one):\n            met.append(one)\n            left += required(one)\n            for place in found(one):\n                told += ['+' + name, os.path.dirname(place)]\nsys.stdout.buffer.write(b''.join(os.fsencode(text) + b'\\0' for text in told))\n"

        def refuse(why: mutable darray[u8]&, parts: view[sview]) -> void error[BuildRefusal] can[Memory.Allocate]:
            why.extend(HomePrograms::joined(parts)[:])
            raise BuildRefusal.Words

        # Texts with a comma between them.
        def listed(texts: view[sview]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for place, text in texts.enumerate() |list: darray[u8] = []| -> list:
                list.extend(", "[:]) if place > 0
                list.extend(text[:])

        def asked(why: mutable darray[u8]&, python: sview, packages: view[sview]) -> AskedPython error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            told: darray[u8] = |why|
                words: mutable darray[sview] = [python, "-c", Question]
                words.extend(packages)
                try HomePrograms::needed(why, words[:], ["asking ", python, " for its packages failed: "][:]) else raise BuildRefusal.Work
            texts: darray[sview] = HomeFiles::separated(told[:])
            raise BuildRefusal.Work if texts.count < 2
            folders: darray[PackageFolder] = [PackageFolder{package: texts[place * 2][:].clone(), path: texts[place * 2 + 1][:].clone()} for place in 1..<texts.count / 2 if not is_required(texts[place * 2])]
            required: darray[PackageFolder] = [PackageFolder{package: texts[place * 2][1:].clone(), path: texts[place * 2 + 1][:].clone()} for place in 1..<texts.count / 2 if is_required(texts[place * 2])]
            for package in packages:
                if not any folder in folders where folder.package[:].sview() == package:
                    try refuse(why, ["'", package, "' is not an installed Python package"][:])
            AskedPython{program: texts[0][:].clone(), suffix: texts[1][:].clone(), folders: folders, required: required}

        def is_required(name: sview) -> bool:
            sview_starts_with(name, "+")

        # The words with which a source of a package includes those of the packages that it requires, as in
        # `include "hypothetical_parts/native/part.elisa"`.
        def include_words[@storage](python: AskedPython& @storage, package: sview) -> darray[sview @storage] can[Memory.Allocate, Abort.Panic]:
            for folder in python.required |words: darray[sview] = []| -> words:
                words.extend(["-I", folder.path[:].sview()]) if folder.package[:].sview() == package

        # The sources that the names ask for, or all but the import of old stores.
        def chosen(why: mutable darray[u8]&, tools: BuildTools&, sources: view[NamedSource], names: view[sview]) -> darray[NamedSource] error[BuildRefusal] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return [source.clone() for source in sources if not is_old(tools, source.path[:])] if names.len == 0
            _ = |why|
                unknown: mutable darray[sview] = [name for name in names if not any source in sources where PackageSources::is_named(&source, name)]
                if unknown.count > 0:
                    sort[sview](unknown, before)
                    try refuse(why, ["unknown kernels: ", listed(unknown[:])[:].sview()][:])
            [source.clone() for source in sources if any name in names where PackageSources::is_named(&source, name)]

        def before(left: sview, right: sview) -> bool can[Abort.Panic]:
            CanonicalJson::before(left[:], right[:])

        def is_old(tools: BuildTools&, source: view[u8]) -> bool can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            BuildPlaces::followed(source)[:].sview() == BuildPlaces::followed(BuildPlaces::within(tools.core[:], OldStores)[:])[:].sview()

        # Builds everything, some products at once, and only then gives each product its place.
        def built(tools: BuildTools&, python: AskedPython&, sources: view[NamedSource], again: bool, together: usize) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            stage: mutable BuildStage =
                common: InputDigest? = try (LibraryBuilds::common(tools) can Global.Read) else raise BuildRefusal.Build(BuildError.Learn, [])
                LibraryBuilds::opened((StopRequests::held() can Global{Read,Write}), common, again)
            defer block:
                LibraryBuilds::closed(&stage)
            for role in [SourceRole.Expert, SourceRole.Kernel] |stage|:
                for source in sources |stage|:
                    if source.role == role:
                        catch (one(&stage, tools, python, &source) can Global{Read,Write}):
                            _: pass
                            error reason: raise BuildRefusal.Build(reason, source.path.clone())
            _ = try made(&stage, tools, together) can Global{Read,Write}
            try (LibraryBuilds::settled(&stage, tools) can Global.Read) else raise BuildRefusal.Build(BuildError.Folder, [])
            BuildSteps::said(1, ["built ", HomePrograms::decimal(stage.built)[:].sview(), ", kept ", HomePrograms::decimal(stage.kept)[:].sview(), "\n"][:])

        # Makes what a stage has planned. A refusal names the source.
        def made(stage: mutable BuildStage&, tools: BuildTools&, together: usize) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            failing: mutable darray[u8] = []
            catch (LibraryBuilds::made(stage, tools, together, &failing) can Global{Read,Write}):
                _: pass
                error reason: raise BuildRefusal.Build(reason, failing)

        # The words that the compiler gets for this source alone.
        def own_words[@storage](tools: BuildTools&, python: AskedPython& @storage, source: NamedSource&) -> darray[sview @storage] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return ["-l", "sqlite3"] if is_old(tools, source.path[:])
            words: mutable darray[sview] = include_words(python, source.package[:].sview())
            words.extend(library_words(tools)) if source.role == SourceRole.Kernel and source.package[:].sview() != Core
            words

        # The words with which a package's kernels and programs are linked with the library that Elisa Learn's large matrix products
        # go to on a Mac. The core has none of those.
        static if ELISA_TARGET_OS_MACOS:
            def library_words(tools: BuildTools&) -> darray[sview] can[Memory.Allocate]:
                ["-link", "-framework Accelerate"] if tools.learn.count > 0 else []
        static else:
            def library_words(_: BuildTools&) -> darray[sview] can[Memory.Allocate]:
                []

        def one(stage: mutable BuildStage&, tools: BuildTools&, python: AskedPython&, source: NamedSource&) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            path: sview = source.path[:].sview()
            if source.role == SourceRole.Expert:
                try LibraryBuilds::expert(stage, tools, path, LibraryBuilds::beside(path, ".so")[:].sview(), own_words(tools, python, source)[:]) can Global{Read,Write}
            else:
                try LibraryBuilds::kernel(stage, tools, PythonTarget{program: python.program[:].sview(), suffix: python.suffix[:].sview()}, path, own_words(tools, python, source)[:]) can Global{Read,Write}

        def expert(tools: BuildTools&, source: sview, place: sview) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            stage: mutable BuildStage = LibraryBuilds::opened(StopRequests::held() can Global{Read,Write})
            defer block:
                LibraryBuilds::closed(&stage)
            _ = |stage|
                words: darray[sview] = []
                catch (LibraryBuilds::expert(&stage, tools, source, place, words[:]) can Global{Read,Write}):
                    _: pass
                    error reason: raise BuildRefusal.Build(reason, source[:].clone())
            _ = try made(&stage, tools, 1) can Global{Read,Write}
            try (LibraryBuilds::settled(&stage, tools) can Global.Read) else raise BuildRefusal.Build(BuildError.Folder, place[:].clone())

        def told_tools(tools: BuildTools&) -> void can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            BuildSteps::said(1, ["ELISA_STAGE1=", tools.compiler[:].sview(), "\n"][:]) if tools.compiler.count > 0
            BuildSteps::said(1, ["ELISA_RUNTIME_OBJ=", tools.runtime[:].sview(), "\n"][:]) if tools.runtime.count > 0

        # The words of every build, and those of the packages that the line names.
        def told_flags(why: mutable darray[u8]&, tools: BuildTools&, request: BuildRequest&) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            for word in try LibraryBuilds::flags(tools) else raise BuildRefusal.Build(BuildError.Learn, []):
                BuildSteps::said(1, [word[:].sview(), "\n"][:])
            return if request.packages.count == 0
            for word in library_words(tools):
                BuildSteps::said(1, [word, "\n"][:])
            python: AskedPython = try asked(why, asked_program(request), request.packages[:])
            for package in request.packages:
                for word in include_words(&python, package):
                    BuildSteps::said(1, [word, "\n"][:])

        def asked_program(request: BuildRequest&) -> sview:
            request.python if request.python.len > 0 else Python

        # The packages whose sources a request selects from, of which there are none where it names the sources.
        def packages(request: BuildRequest&) -> darray[sview] can[Memory.Allocate]:
            return request.packages.clone() if request.packages.count > 0
            [] if request.sources.count > 0 else [Core]

        def selects(request: BuildRequest&) -> bool:
            request.names.count + request.packages.count + request.sources.count > 0

        def packages_built(why: mutable darray[u8]&, tools: BuildTools&, request: BuildRequest&) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            python: AskedPython = try asked(why, asked_program(request), packages(request)[:])
            sources: darray[NamedSource] = |why|
                if request.sources.count > 0:
                    [NamedSource{path: source[:].clone(), name: [], role: SourceRole.Kernel, package: []} for source in request.sources]
                else:
                    found: darray[NamedSource] = try PackageSources::found(python.folders[:]) else raise BuildRefusal.Work
                    try chosen(why, tools, found[:], request.names[:])
            if tools.runtime.count == 0 and (any source in sources where source.role == SourceRole.Expert):
                try refuse(why, ["building standalone experts needs --runtime or ELISA_RUNTIME_OBJ"][:])
            try built(tools, &python, sources[:], request.again, request.jobs if request.jobs > 0 else BuildSteps::usual_number()) can Global{Read,Write}

        def done(why: mutable darray[u8]&, tools: BuildTools&, request: BuildRequest&) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            match request.question:
                BuildQuestion.Tools: told_tools(tools)
                BuildQuestion.Flags: try told_flags(why, tools, request)
                _: try building(why, tools, request) can Global{Read,Write}

        def building(why: mutable darray[u8]&, tools: BuildTools&, request: BuildRequest&) -> void error[BuildRefusal] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            if tools.compiler.count == 0:
                try refuse(why, ["no compiler: install elisac-stage1, pass --compiler or set ELISA_STAGE1"][:])
            if request.expert.len > 0:
                if selects(request) or request.output.len == 0 or tools.runtime.count == 0:
                    try refuse(why, ["--expert needs --output and --runtime and takes no kernel selectors"][:])
                try expert(tools, request.expert, request.output) can Global{Read,Write}
            else:
                if request.output.len > 0:
                    try refuse(why, ["--output requires --expert"][:])
                if request.sources.count > 0 and request.names.count + request.packages.count > 0:
                    try refuse(why, ["--source takes no names and no packages"][:])
                try packages_built(why, tools, request) can Global{Read,Write}

        def reason(tools: BuildTools&, refusal: BuildError) -> darray[u8] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            match refusal:
                BuildError.Name: "expected a .so or .dylib output"[:].clone()
                BuildError.Place: "expert output must be distinct from its inputs"[:].clone()
                BuildError.Learn: HomePrograms::joined(["Incomplete Elisa Learn source folder ", tools.learn[:].sview(), ", missing ", listed(BuildPlaces::lacking(tools)[:])[:].sview()][:])
                BuildError.Folder: "the folder of the product cannot be written"[:].clone()
                BuildError.Program: "the compiler or the linker cannot be started"[:].clone()
                BuildError.Refused(status): HomePrograms::joined(["the compiler or the linker ended with status ", number(status)[:].sview()][:])
                BuildError.Product: "the compiler or the linker left no product"[:].clone()
                BuildError.Stopped(_): "stopped"[:].clone()

        def number(value: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            HomePrograms::joined(["-" if value < 0 else "", HomePrograms::decimal((-value if value < 0 else value).usize())[:].sview()][:])

        # Whether a refusal is about what the line asks for, and not about how the work went.
        def is_misuse(refusal: BuildError) -> bool:
            match refusal:
                BuildError.Name: true
                BuildError.Place: true
                BuildError.Learn: true
                _: false

        def failed(tools: BuildTools&, refusal: BuildRefusal, why: view[u8]) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            match refusal:
                BuildRefusal.Words: misused(why.sview())
                BuildRefusal.Work:
                    BuildSteps::said(2, ["error: ", why.sview() if why.len > 0 else "a package's sources cannot be read", "\n"][:])
                    1
                BuildRefusal.Build(reason, source):
                    BuildSteps::said(2, ["error: ", reason(tools, reason)[:].sview(), " in building " if source.count > 0 else "", source[:].sview(), "\n"][:])
                    match reason:
                        BuildError.Stopped(request): 128 + request.i32()
                        _: 2 if is_misuse(reason) else 1

        def misused(why: sview) -> i32 can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            BuildSteps::said(2, [BuildRequests::usage(), "python -m nca.native: error: ", why, "\n"][:])
            2

    public:
        # Does what a line of arguments, without the program's name, asks for, and answers the status to end with: 2 where the
        # line is refused, and 1 where the work failed. CORE is the folder of the core's native sources.
        def run(words: view[sview], core: view[u8]) -> i32 can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            request: BuildRequest = catch BuildRequests::read(words):
                request: request
                error reason: return misused("--jobs takes a whole number above 0" if reason == UsageError.Number else AgentRequests::reason(reason))
            if request.question == BuildQuestion.Help:
                BuildSteps::said(1, [BuildRequests::usage(), BuildRequests::help()][:])
                return 0
            tools: BuildTools = BuildPlaces::tools(core, request.compiler, request.runtime, request.learn)
            why: mutable darray[u8] = []
            catch (done(&why, &tools, &request) can Global{Read,Write}):
                _: 0
                error refusal: failed(&tools, refusal, why[:])
