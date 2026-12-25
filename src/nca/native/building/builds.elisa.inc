"""
Building native libraries. Every product is made in a folder of its own beside the place where it goes, and takes that place
once all products of a build are there. A build that fails leaves what was installed as it was. A product whose inputs did not
change stays where it is.
"""
include "./marks.elisa.inc"

error BuildError:
    # The library's name ends in neither `.so` nor `.dylib`.
    Name
    # The library would take the place of a file that it is made of.
    Place
    # Files are missing in the folder of Elisa Learn's sources. `BuildPlaces::lacking` names them.
    Learn
    # The folder for the library cannot be written.
    Folder
    # A program that the build needs cannot be started.
    Program
    # The compiler or the linker refused the source, and has said why. Less than 0 is the signal that ended it.
    Refused(status: i64)
    # The compiler or the linker succeeded without a product.
    Product
    # The user or the system asked this program to stop.
    Stopped(request: i64)

# For which Python a kernel is built: its program, and how the names of its extensions end.
struct PythonTarget:
    program: sview
    suffix: sview

# A product and the place that it is to take, each with its nought.
struct StagedProduct:
    staged: darray[u8]
    place: darray[u8]

struct BuildStage:
    # How this program meets requests to stop, for the programs that it starts.
    requests: StopHandling
    # Those that the products are made in, without their noughts.
    folders: mutable darray[darray[u8]]
    products: mutable darray[StagedProduct]
    # What every product of this build is made from. Without it, everything is built and nothing gets a mark.
    common: InputDigest?
    # Whether to build what did not change too.
    again: bool
    marks: mutable darray[ProductMark]
    built: mutable usize
    kept: mutable usize

module LibraryBuilds:
    public:
        def opened(requests: StopHandling, common: InputDigest? = null, again: bool = false) -> BuildStage:
            BuildStage{requests: requests, folders: [], products: [], common: common, again: again, marks: [], built: 0, kept: 0}

        # What to open a build with that keeps what did not change.
        def common(tools: BuildTools&) -> InputDigest? error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            words: darray[darray[u8]] = try flags(tools)
            BuildMarks::common(tools, words[:]) can Global.Read

        # Builds the library of an expert, which needs no Python.
        def expert(stage: mutable BuildStage&, tools: BuildTools&, source: sview, place: sview) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            raise BuildError.Name if not (sview_ends_with(place, ".so") or sview_ends_with(place, ".dylib"))
            raise BuildError.Place if replaces_an_input(tools, source, place)
            places: darray[darray[u8]] = [place[:].clone()]
            request: ProductRequest = ProductRequest{source: source, particulars: ["expert"][:], places: places[:]}
            before: InputDigest? = try inputs(stage, tools, &request)
            return if stays(stage, before, &request)
            try expert_in(stage, tools, source, (try staged_in(stage, place))[:], BuildPlaces::name_of(place)) can Global{Read,Write}
            try noted(stage, last_folder(stage)[:], place)
            try marked(stage, tools, &request, before)

        # Builds a kernel, an extension of a Python, beside its source. LINKS names what else it is linked with.
        def kernel(stage: mutable BuildStage&, tools: BuildTools&, target: PythonTarget, source: sview, links: view[sview]) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            # The compiler writes what the extension holds beside it, for programs that check types.
            places: darray[darray[u8]] = [beside(source, target.suffix), beside(source, ".pyi")]
            particulars: mutable darray[sview] = ["kernel", target.program, target.suffix]
            particulars.extend(links)
            request: ProductRequest = ProductRequest{source: source, particulars: particulars[:], places: places[:]}
            before: InputDigest? = try inputs(stage, tools, &request)
            return if stays(stage, before, &request)
            try compiled(stage, tools, EnvironmentChange{name: "PYTHON_BIN", value: target.program}, kernel_words(source, links, (try staged_in(stage, source))[:], target.suffix)[:]) can Global{Read,Write}
            _ = |stage|
                folder: darray[u8] = last_folder(stage)
                for place in places |stage|:
                    if place[:].sview() == places[0][:].sview() or BuildPlaces::is_file(made_as(folder[:], place[:].sview())[:]):
                        try noted(stage, folder[:], place[:].sview())
            try marked(stage, tools, &request, before)

        # Gives every product its place, and then its mark. One that got no mark is built again the next time, as where the
        # compiler was replaced meanwhile or the mark cannot be written.
        def settled(stage: BuildStage&, tools: BuildTools&) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for product in stage.products:
                raise BuildError.Folder if not PosixFile::replace(HomeFiles::named(product.staged[:]), HomeFiles::named(product.place[:]))
            if stage.marks.count > 0 and BuildMarks::same(stage.common, (try common(tools) can Global.Read)):
                for mark in stage.marks:
                    catch BuildMarks::written(&mark):
                        _: pass
                        error _: pass

        # Removes what the build left, which is everything where it was not settled.
        def closed(stage: BuildStage&) -> void can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for folder in stage.folders:
                HomeFiles::removed(HomeFiles::ended(folder[:])[:])

        # The words with which the core compiles all native code.
        def flags(tools: BuildTools&) -> darray[darray[u8]] error[BuildError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise BuildError.Learn if BuildPlaces::lacking(tools).count > 0
            words: mutable darray[darray[u8]] = [
                "-Wnever-leak=strict"[:].clone(), "-fstrict-fp"[:].clone(), "-I"[:].clone(), BuildPlaces::within(tools.core[:], "abi"), "-I"[:].clone(),
                BuildPlaces::within(tools.core[:], "public")]
            if tools.learn.count > 0:
                words.extend(["-I"[:].clone(), BuildPlaces::followed(tools.learn[:])])
            words

        # A path of the same name with another ending.
        def beside(path: sview, ending: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            HomePrograms::joined([without_ending(path), ending][:])

        # A path without what its last name ends with from the last full stop on.
        def without_ending(path: sview) -> sview can[Abort.Panic]:
            stop: i64 = sview_find_last_byte(path, 46)
            path[:stop.usize()] if stop > sview_find_last_byte(path, 47) + 1 else path

    private:
        # How often to look whether this program was asked to stop, and how long one that it started has to do so.
        const Look: u32 = 500
        const Farewell: u32 = 5000
        const Object: sview = "expert.o"

        static if ELISA_TARGET_OS_MACOS:
            def shared(library: sview) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
                ["-dynamiclib"[:].clone(), "-install_name"[:].clone(), HomePrograms::joined(["@rpath/", BuildPlaces::name_of(library)][:])]
        static else:
            def shared(_: sview) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
                ["-shared"[:].clone(), "-Wl,-z,defs"[:].clone()]

        def replaces_an_input(tools: BuildTools&, source: sview, place: sview) -> bool can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            taken: darray[u8] = BuildPlaces::followed(place[:])
            inputs: sview[3] = [source, tools.compiler[:].sview(), tools.runtime[:].sview()]
            any input in inputs[:] where input.len > 0 and BuildPlaces::followed(input[:])[:].sview() == taken[:].sview()

        def expert_in(stage: BuildStage&, tools: BuildTools&, source: sview, folder: view[u8], name: sview) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            try compiled(stage, tools, EnvironmentChange{name: "ELISA_STAGE1_PIC", value: "1"}, owned(["-O2", "-emit", "obj", "-o", BuildPlaces::within(folder, Object)[:].sview(), source][:])[:]) can Global{Read,Write}
            words: mutable darray[darray[u8]] = ["cc"[:].clone()]
            words.extend(shared(name))
            words.extend(owned([BuildPlaces::within(folder, Object)[:].sview(), tools.runtime[:].sview(), "-ldl", "-lm", "-o", BuildPlaces::within(folder, name)[:].sview()][:]))
            try ran(stage, words[:], null) can Global{Read,Write}

        def kernel_words(source: sview, links: view[sview], folder: view[u8], suffix: sview) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[darray[u8]] = owned(links)
            words.extend(owned(["-emit", "pymodule-so", "-o", made_as(folder, beside(source, suffix)[:].sview())[:].sview(), source][:]))
            words

        def owned(texts: view[sview]) -> darray[darray[u8]] can[Memory.Allocate]:
            [text[:].clone() for text in texts]

        # Where a product is made that is to take a place.
        def made_as(folder: view[u8], place: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            BuildPlaces::within(folder, BuildPlaces::name_of(place))

        # Runs the compiler with the core's words and then with others. One variable of its environment is changed.
        def compiled(stage: BuildStage&, tools: BuildTools&, change: EnvironmentChange, others: view[darray[u8]]) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            words: mutable darray[darray[u8]] = [tools.compiler.clone()]
            words.extend(try flags(tools))
            words.extend(others)
            try ran(stage, words[:], change) can Global{Read,Write}

        # A new folder beside the place of a product, which only this user may use, by its path without a nought.
        def staged_in(stage: mutable BuildStage&, place: sview) -> darray[u8] error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            name: mutable darray[u8] = PosixFile::temporary_name(HomeFiles::named(HomeFiles::ended(place[:])[:]))
            _ =
                stream: mutable heap void& = get PosixFile::create_temporary(name[:]) else raise BuildError.Folder
                fclose(stream)
            _ = unlink(&name[0])
            raise BuildError.Folder if not (try HomeFiles::made(name[:], HomeFiles::Private) else false)
            stage.folders.push(name[:name.count - 1].clone())
            name[:name.count - 1].clone()

        def last_folder(stage: BuildStage&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            stage.folders[stage.folders.count - 1].clone()

        def inputs(stage: BuildStage&, tools: BuildTools&, request: ProductRequest&) -> InputDigest? error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            return null if stage.common is null
            words: darray[darray[u8]] = try flags(tools)
            BuildMarks::inputs(tools, words[:], stage.common, request)

        # Whether the product that is there is kept.
        def stays(stage: mutable BuildStage&, inputs: InputDigest?, request: ProductRequest&) -> bool can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return false if stage.again or not BuildMarks::holds(inputs, request)
            stage.kept <- stage.kept + 1
            true

        # Counts a product, and notes its mark where its inputs are still those from before it was made.
        def marked(stage: mutable BuildStage&, tools: BuildTools&, request: ProductRequest&, before: InputDigest?) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            stage.built <- stage.built + 1
            return if not BuildMarks::same(before, try inputs(stage, tools, request))
            files: darray[darray[u8]] =
                folder: darray[u8] = last_folder(stage)
                [made_as(folder[:], place[:].sview()) for place in request.places]
            made_from: InputDigest = get before else return
            stage.marks.push(get BuildMarks::mark(made_from, request, files[:]) else return)

        # Notes the product in a folder that is to take a place.
        def noted(stage: mutable BuildStage&, folder: view[u8], place: sview) -> void error[BuildError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise BuildError.Product if not BuildPlaces::is_file(made_as(folder, place)[:])
            stage.products.push(StagedProduct{staged: HomeFiles::ended(made_as(folder, place)[:]), place: HomeFiles::ended(place[:])})

        # Runs a program to its end. What it writes goes where this program's own goes.
        def ran(stage: BuildStage&, words: view[darray[u8]], change: EnvironmentChange?) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic]:
            end: ProcessEnd? =
                group: ChildGroup[Held] = try ChildProcesses::group() else raise BuildError.Program
                end: ProcessEnd? = started(&group, stage, words, change) can Global{Read,Write}
                closed_after(move group, end)
            _ =
                request: StopRequest = StopRequests::asked() can Global{Read,Write}
                raise BuildError.Stopped(request.i32().i64()) if request != StopRequest.None
            match get end else raise BuildError.Program:
                ProcessEnd.Exited(status): raise BuildError.Refused(status.i64()) if status != 0
                ProcessEnd.Signalled(signal): raise BuildError.Refused(-signal.i64())

        def started(group: ChildGroup[Held]&, stage: BuildStage&, words: view[darray[u8]], change: EnvironmentChange?) -> ProcessEnd? can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic]:
            arguments: darray[sview] = [word[:].sview() for word in words]
            changes: darray[EnvironmentChange] = [change] if change is not null else []
            command: ProcessCommand = ProcessCommand{arguments: arguments[:], changes: changes[:], output: "", errors: "", requests: stage.requests}
            catch ChildProcesses::start(group, &command):
                child: waited(child) can Global{Read,Write}
                error _: null

        def closed_after(group: ChildGroup[Held], end: ProcessEnd?) -> ProcessEnd?:
            ChildProcesses::close(move group)
            end

        # How a program ended. It is asked to stop once this one is.
        def waited(child: Child) -> ProcessEnd? can[Blocking.IO, Thread.Sleep, Abort.Panic]:
            _ =
                children: mutable Child[1] = [child]
                while (StopRequests::asked() can Global{Read,Write}) == StopRequest.None |children|:
                    if ChildProcesses::first_ended(children[:], Look) is found:
                        return found.end
                ChildProcesses::stop(children[:], Farewell)
            null
