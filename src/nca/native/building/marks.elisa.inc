"""
What a product was made from. The mark of a product is one digest of its inputs and of its own bytes, so it never agrees with a
product that was deleted, cut short, or put in its place by another build. Whatever cannot be told for certain has no mark, and
is built. The system's linker, its libraries and Python's headers are not part of a mark.
"""
include "./tools.elisa.inc"

# The variables of this program's environment, each as `NAME=value`, with nought after the last.
@link_name("environ")
extern environment_table: uintptr&

struct InputDigest:
    bytes: u8[32]
    # How many bytes the files hold that it is of.
    read: usize = 0

# A product as far as its own request says what it is.
struct ProductRequest:
    source: darray[u8]
    # What it is made for.
    particulars: darray[darray[u8]]
    # The words that it is made with beside those of every build.
    words: darray[darray[u8]]
    # The files that it consists of, by their paths. One that the compiler did not make is missing.
    places: darray[darray[u8]]

# The file of a mark by its path without a nought, and the digest that it is to hold.
struct ProductMark:
    place: darray[u8]
    digest: InputDigest

module BuildMarks:
    public:
        # What goes into every product: the words of every build, the compiler with what it links in, and the environment that
        # it reads. Null where the compiler's own program is not found or cannot be read.
        def common(tools: BuildTools&, words: view[darray[u8]]) -> InputDigest? can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe{PointerCast,UncheckedIndex}]:
            product: darray[u8] = BuildPlaces::compiled_product(tools)
            return null if product.count == 0
            text: mutable darray[u8] = parts(Version, [word[:].sview() for word in words][:])
            text.extend(parts("environment", (settings() can Global.Read)[:])[:])
            digest_with(text, compiler_files(tools, product.clone(), BuildPlaces::folder_of(BuildPlaces::folder_of(product[:])))[:])

        # What goes into one product, given what goes into every one. The compiler names the files that its source includes.
        def inputs(tools: BuildTools&, words: view[darray[u8]], common: InputDigest?, request: ProductRequest&) -> InputDigest? can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            text: darray[u8] =
                shared: InputDigest = get common else return null
                particulars: mutable darray[sview] = [word[:].sview() for word in request.particulars]
                particulars.extend([word[:].sview() for word in request.words])
                HomePrograms::joined([parts("product", particulars[:])[:].sview(), shared.bytes[:].sview()][:])
            included: darray[u8] =
                every: mutable darray[darray[u8]] = words.clone()
                every.extend([word.clone() for word in request.words])
                get listed(tools, every[:], request.source[:].sview()) else return null
            digest_with(text, lines(included[:])[:])

        # Whether the product that is there was made from these inputs.
        def holds(inputs: InputDigest?, request: ProductRequest&) -> bool can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return false if not BuildPlaces::is_file(request.places[0][:])
            expected: ProductMark =
                made_from: InputDigest = get inputs else return false
                get mark(made_from, request, request.places[:]) else return false
            found: darray[u8] = try DigestFiles::contents(HomeFiles::ended(expected.place[:])[:]) else return false
            found[:].sview() == expected.digest.bytes[:].sview()

        # The mark of a product whose files still stand at other paths.
        def mark(inputs: InputDigest, request: ProductRequest&, files: view[darray[u8]]) -> ProductMark? can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            digests: darray[u8] =
                for file in files |digests: mutable darray[u8] = inputs.bytes[:].clone()| -> digests:
                    if BuildPlaces::is_file(file[:]):
                        content: InputDigest = get digest_of(file[:]) else return null
                        digests.extend(content.bytes[:])
                    digests.push(0)
            place: darray[u8] = BuildPlaces::within(folder_of(request)[:], HomePrograms::joined([BuildPlaces::name_of(request.places[0][:].sview()), Ending][:])[:].sview())
            ProductMark{place: place, digest: InputDigest{bytes: Sha256::digest(digests[:])}}

        def written(mark: ProductMark&) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            try HomeFiles::folder(HomeFiles::ended(BuildPlaces::folder_of(mark.place[:]))[:], HomeFiles::Shared)
            try HomeFiles::written(HomeFiles::ended(mark.place[:])[:], mark.digest.bytes[:], HomeFiles::Readable, FileReach.Later)

        # The folder beside a product where the compiler keeps the objects of its sources, or nothing where the environment names one.
        def objects_of(request: ProductRequest&) -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            BuildPlaces::within(folder_of(request)[:], "objects") if Program::variable("ELISA_STAGE1_OBJECT_CACHE_DIR").count == 0 else []

        def same(left: InputDigest?, right: InputDigest?) -> bool can[Abort.Panic]:
            first: InputDigest = get left else return false
            second: InputDigest = get right else return false
            first.bytes[:].sview() == second.bytes[:].sview()

    private:
        # Changes with what a mark covers.
        const Version: sview = "elisa-agent-build 1"
        # Python keeps what it can make again in such a folder, which every package leaves out of its history and its archives.
        const Folder: sview = "__pycache__"
        const Ending: sview = ".built"
        # The variables that may change what the compiler makes, by how their names begin. Two of them only name what a mark
        # covers by its contents.
        const Settings: sview[6] = ["ELISA", "LLVM_CONFIG=", "PYTHON_CONFIG=", "MACOSX_DEPLOYMENT_TARGET=", "SDKROOT=", "DEVELOPER_DIR="]
        const Named: sview[2] = ["ELISA_STAGE1=", "ELISA_LEARN_SOURCES="]

        def folder_of(request: ProductRequest&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            BuildPlaces::within(BuildPlaces::folder_of(request.places[0][:]), Folder)

        # Texts so that no two lists of texts come out alike.
        def parts(title: sview, texts: view[sview]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for text in texts |joined: darray[u8] = part(title)| -> joined:
                joined.extend(part(text)[:])

        def part(text: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            HomePrograms::joined([HomePrograms::decimal(text.len.usize())[:].sview(), ":", text][:])

        def setting_at(place: usize) -> cstr? can[Unsafe{PointerCast,UncheckedIndex}]:
            address: uintptr =
                table: uintptr& = environment_table
                table[place] can Global.Read
            return null if address == 0
            address.cast[u8&].cast[cstr] can Unsafe.PointerCast

        def settings() -> darray[sview] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,UncheckedIndex}]:
            found: mutable darray[sview] =
                while true |place: usize = 0, found: darray[sview] = []| -> found:
                    setting: cstr = get (setting_at(place) can Global.Read) else break
                    place <- place + 1
                    found.push(setting[:]) if is_covered(setting[:])
            sort[sview](found, before)
            found

        def is_covered(setting: sview) -> bool can[Abort.Panic]:
            (any name in Settings[:] where sview_starts_with(setting, name)) and not (any name in Named[:] where sview_starts_with(setting, name))

        def before(left: sview, right: sview) -> bool can[Abort.Panic]:
            CanonicalJson::before(left[:], right[:])

        # The files that make up the compiler: its launcher, its program, the scripts beside it, and the run-time objects.
        def compiler_files(tools: BuildTools&, product: darray[u8], installation: view[u8]) -> darray[darray[u8]] can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            files: mutable darray[darray[u8]] = [
                tools.compiler.clone(), product, tools.runtime.clone(), Program::variable("ELISA_RUNTIME_OBJ"),
                BuildPlaces::within(installation, BuildPlaces::Built)]
            files.extend(BuildPlaces::files_in(BuildPlaces::within(installation, "scripts")[:]))
            [file.clone() for file in files if BuildPlaces::is_file(file[:])]

        # The files that a source is made of, itself among them, one on a line, or null where the compiler does not say. Its own
        # program answers in a tenth of the time that a launcher takes, which is asked only where that program cannot.
        def listed(tools: BuildTools&, words: view[darray[u8]], source: sview) -> darray[u8]? can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            told: darray[u8]? =
                product: darray[u8] = BuildPlaces::compiled_product(tools)
                told_files(product[:].sview(), words, source)
            get told else told_files(tools.compiler[:].sview(), words, source)

        def told_files(program: sview, words: view[darray[u8]], source: sview) -> darray[u8]? can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            told: ToldProgram =
                arguments: mutable darray[sview] = [program]
                arguments.extend([word[:].sview() for word in words])
                arguments.extend(["-emit", "deps", source])
                try HomePrograms::told(arguments[:]) else return null
            told.text if told.status == 0 and told.text.count > 0 else null

        def lines(text: view[u8]) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            ended: darray[u8] = [(0 if byte == 10 else byte) for byte in HomePrograms::joined([text.sview(), "\n"][:])]
            [line[:].clone() for line in HomeFiles::separated(ended[:])]

        # The digest of a text and of files by their paths and contents, or null where one cannot be read.
        def digest_with(text: mutable darray[u8], files: view[darray[u8]]) -> InputDigest? can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            read: usize =
                for file in files |text, read: usize = 0| -> read:
                    content: InputDigest = get digest_of(file[:]) else return null
                    text.extend(part(file[:].sview())[:])
                    text.extend(content.bytes[:])
                    read <- read + content.read
            InputDigest{bytes: Sha256::digest(text[:]), read: read}

        def digest_of(file: view[u8]) -> InputDigest? can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return null if file.len == 0
            content: darray[u8] = try DigestFiles::contents(HomeFiles::ended(file)[:]) else return null
            InputDigest{bytes: Sha256::digest(content[:]), read: content.count}
