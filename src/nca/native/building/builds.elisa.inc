"""
Building native libraries. A build is planned first, made with several programs at once, and then settled: every product is made
in a folder of its own beside the place where it goes, and takes that place once all products of the build are there. A build
that fails leaves what was installed as it was. A product whose inputs did not change stays where it is.
"""
include "./making.elisa.inc"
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

const enum ProductKind of u8:
    # An extension of a Python.
    Kernel = 0
    # A library that needs none.
    Expert = 1

# A product that is to be made.
struct PlannedProduct:
    kind: ProductKind
    request: ProductRequest
    # What it is made from as long as nobody changes that meanwhile, where it can be told.
    inputs: InputDigest?
    # The folder that it is made in, without a nought, once its first program is started.
    folder: mutable darray[u8]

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
    planned: mutable darray[PlannedProduct]
    marks: mutable darray[ProductMark]
    built: mutable usize
    kept: mutable usize

module LibraryBuilds:
    public:
        def opened(requests: StopHandling, common: InputDigest? = null, again: bool = false) -> BuildStage:
            BuildStage{requests: requests, folders: [], products: [], common: common, again: again, planned: [], marks: [], built: 0, kept: 0}

        # What to open a build with that keeps what did not change.
        def common(tools: BuildTools&) -> InputDigest? error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            words: darray[darray[u8]] = try flags(tools)
            BuildMarks::common(tools, words[:]) can Global.Read

        # Plans the library of an expert, which needs no Python. WORDS are those that the compiler gets for this source alone.
        def expert(stage: mutable BuildStage&, tools: BuildTools&, source: sview, place: sview, words: view[sview]) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            raise BuildError.Name if not (sview_ends_with(place, ".so") or sview_ends_with(place, ".dylib"))
            raise BuildError.Place if replaces_an_input(tools, source, place)
            try planned(stage, tools, ProductKind.Expert, ProductRequest{source: source[:].clone(), particulars: owned(["expert"][:]), words: owned(words), places: [place[:].clone()]})

        # Plans a kernel, an extension of a Python, beside its source. WORDS are those that the compiler gets for this source alone.
        def kernel(stage: mutable BuildStage&, tools: BuildTools&, target: PythonTarget, source: sview, words: view[sview]) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            # The compiler writes what the extension holds beside it, for programs that check types.
            try planned(stage, tools, ProductKind.Kernel, ProductRequest{source: source[:].clone(), particulars: owned(["kernel", target.program, target.suffix][:]), words: owned(words), places: [beside(source, target.suffix), beside(source, ".pyi")]})

        # Makes what was planned, at most TOGETHER products at once and those of the largest sources first. When one fails or
        # this program is asked to stop, the programs that run are asked to stop too, and have ended when this answers. FAILING
        # then gets the source of the product that the failure is about.
        def made(stage: mutable BuildStage&, tools: BuildTools&, together: usize, failing: mutable darray[u8]&) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            requires together > 0
            return if stage.planned.count == 0
            running: mutable RunningSteps = BuildSteps::none(min(together, stage.planned.count))
            group: ChildGroup[Held] = try ChildProcesses::group() else raise BuildError.Program
            catch (carried_out(stage, tools, &running, &group) can Global{Read,Write}):
                _: ChildProcesses::close(move group)
                error reason:
                    ChildProcesses::stop(running.children[:], Farewell)
                    ChildProcesses::close(move group)
                    failing.extend(stage.planned[running.current].request.source[:])
                    raise reason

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
        # How often to look whether this program was asked to stop, and how long those that it started have to do so.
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

        def owned(texts: view[sview]) -> darray[darray[u8]] can[Memory.Allocate]:
            [text[:].clone() for text in texts]

        # Where a product is made that is to take a place.
        def made_as(folder: view[u8], place: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            BuildPlaces::within(folder, BuildPlaces::name_of(place))

        # Adds a product to the plan, unless the one that is there is made from the same.
        def planned(stage: mutable BuildStage&, tools: BuildTools&, kind: ProductKind, request: ProductRequest) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            made_from: InputDigest? = try inputs(stage, tools, &request)
            if stage.again or not BuildMarks::holds(made_from, &request):
                stage.planned.push(PlannedProduct{kind: kind, request: request, inputs: made_from, folder: []})
            else:
                stage.kept <- stage.kept + 1

        # The numbers of the planned products, those that are made from most first and equal ones as they were planned.
        def largest_first(stage: BuildStage&) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            ordered: mutable darray[(read: usize, number: usize)] = [((made_from.read if product.inputs is made_from else 0), number) for number, product in stage.planned.enumerate()]
            sort[(read: usize, number: usize)](ordered, is_larger)
            [size.number for size in ordered]

        def is_larger(left: (read: usize, number: usize), right: (read: usize, number: usize)) -> bool:
            left.read > right.read or (left.read == right.read and left.number < right.number)

        def carried_out(stage: mutable BuildStage&, tools: BuildTools&, running: mutable RunningSteps&, group: ChildGroup[Held]&) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            order: darray[usize] = largest_first(stage)
            while true |next: usize = 0, stage, running|:
                for place in 0..<running.children.count |next, stage, running|:
                    if next < order.count and BuildSteps::is_free(running, place):
                        try begun(stage, tools, running, group, place, order[next])
                        next <- next + 1
                break if not ChildProcesses::any_running(running.children[:])
                if ChildProcesses::first_ended(running.children[:], Look) is found:
                    try continued(stage, tools, running, group, found) can Global{Read,Write}
                try unless_stopped(running) can Global{Read,Write}

        # A request to stop is about the first product that a program still works for.
        def unless_stopped(running: mutable RunningSteps&) -> void error[BuildError] can[Abort.Panic]:
            request: StopRequest = StopRequests::asked() can Global{Read,Write}
            return if request == StopRequest.None
            for place in 0..<running.children.count |running|:
                if not BuildSteps::is_free(running, place):
                    running.current <- running.products[place]
                    break
            raise BuildError.Stopped(request.i32().i64())

        # Starts the first program for a product.
        def begun(stage: mutable BuildStage&, tools: BuildTools&, running: mutable RunningSteps&, group: ChildGroup[Held]&, place: usize, number: usize) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            running.current <- number
            running.products[place] <- number
            running.steps[place] <- 0
            stage.planned[number].folder <- try staged_in(stage, stage.planned[number].request.places[0][:].sview())
            first: BuildStep = get (try step(tools, &stage.planned[number], 0)) else raise BuildError.Product
            try started(stage, running, group, place, &first)

        # Goes on with a product after one of its programs has ended: with the next one, or by noting what was made.
        def continued(stage: mutable BuildStage&, tools: BuildTools&, running: mutable RunningSteps&, group: ChildGroup[Held]&, found: EndedChild) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            number: usize = running.products[found.index]
            running.current <- number
            BuildSteps::shown(stage.planned[number].folder[:]) if running.children.count > 1
            # A program may end before this one looks whether both were asked to stop.
            try unless_stopped(running) can Global{Read,Write}
            match found.end:
                ProcessEnd.Exited(status): raise BuildError.Refused(status.i64()) if status != 0
                ProcessEnd.Signalled(signal): raise BuildError.Refused(-signal.i64())
            running.steps[found.index] <- running.steps[found.index] + 1
            following: BuildStep? = try step(tools, &stage.planned[number], running.steps[found.index])
            if following is next:
                try started(stage, running, group, found.index, &next)
            else:
                try finished(stage, tools, number) can Global{Read,Write}

        # Starts a program. Where several run at once, each writes to files of its own.
        def started(stage: BuildStage&, running: mutable RunningSteps&, group: ChildGroup[Held]&, place: usize, next: BuildStep&) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic]:
            folder: view[u8] = stage.planned[running.products[place]].folder[:]
            running.children[place] <- get BuildSteps::started(group, stage.requests, next, folder if running.children.count > 1 else folder[:0]) else raise BuildError.Program

        # The program that a product needs in its place, or null after the last one.
        def step(tools: BuildTools&, product: PlannedProduct&, number: usize) -> BuildStep? error[BuildError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            object: darray[u8] = BuildPlaces::within(product.folder[:], Object)
            library: darray[u8] = made_as(product.folder[:], product.request.places[0][:].sview())
            source: sview = product.request.source[:].sview()
            match product.kind:
                ProductKind.Kernel:
                    return null if number > 0
                    words: mutable darray[darray[u8]] = try compiler_words(tools, &product.request)
                    words.extend(owned(["-emit", "pymodule-so", "-o", library[:].sview(), source][:]))
                    BuildStep{words: words, variable: "PYTHON_BIN", value: product.request.particulars[1].clone(), objects: BuildMarks::objects_of(product.request)}
                ProductKind.Expert:
                    return null if number > 1
                    return BuildStep{words: linker_words(tools, object[:].sview(), library[:].sview()), variable: "", value: []} if number == 1
                    words: mutable darray[darray[u8]] = try compiler_words(tools, &product.request)
                    words.extend(owned(["-O2", "-emit", "obj", "-o", object[:].sview(), source][:]))
                    BuildStep{words: words, variable: "ELISA_STAGE1_PIC", value: "1"[:].clone(), objects: BuildMarks::objects_of(product.request)}

        def compiler_words(tools: BuildTools&, request: ProductRequest&) -> darray[darray[u8]] error[BuildError] can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            words: mutable darray[darray[u8]] = [tools.compiler.clone()]
            words.extend(try flags(tools))
            words.extend([word.clone() for word in request.words])
            words

        def linker_words(tools: BuildTools&, object: sview, library: sview) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[darray[u8]] = ["cc"[:].clone()]
            words.extend(shared(library))
            words.extend(owned([object, tools.runtime[:].sview(), "-ldl", "-lm", "-o", library][:]))
            words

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

        def inputs(stage: BuildStage&, tools: BuildTools&, request: ProductRequest&) -> InputDigest? error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            return null if stage.common is null
            words: darray[darray[u8]] = try flags(tools)
            BuildMarks::inputs(tools, words[:], stage.common, request)

        # Notes a product that was made, so that it takes its place, and its mark where its inputs are still those from before.
        def finished(stage: mutable BuildStage&, tools: BuildTools&, number: usize) -> void error[BuildError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            product: PlannedProduct = stage.planned[number]
            files: darray[darray[u8]] = [made_as(product.folder[:], path[:].sview()) for path in product.request.places]
            raise BuildError.Product if not BuildPlaces::is_file(files[0][:])
            for place, file in files.enumerate() |stage|:
                if BuildPlaces::is_file(file[:]):
                    stage.products.push(StagedProduct{staged: HomeFiles::ended(file[:]), place: HomeFiles::ended(product.request.places[place][:])})
            stage.built <- stage.built + 1
            return if not BuildMarks::same(product.inputs, try inputs(stage, tools, &product.request))
            made_from: InputDigest = get product.inputs else return
            stage.marks.push(get BuildMarks::mark(made_from, &product.request, files[:]) else return)
