"""Running the programs that make several products, some of them at once."""
include "./tools.elisa.inc"

extern write(descriptor: i32, bytes: void&, count: usize) -> isize can[Blocking.IO]

# One run of a program. Its environment is this program's, with one variable changed.
struct BuildStep:
    words: darray[darray[u8]]
    variable: sview
    value: darray[u8]
    # Where the compiler keeps the objects that it made, for sources that an edit changes nothing of. Nothing for another program.
    objects: darray[u8] = []

# The programs that run. Each has a place, which another one gets once it has ended.
struct RunningSteps:
    children: mutable darray[Child]
    # By place the product that the program works for, and which of that product's steps it is.
    products: mutable darray[usize]
    steps: mutable darray[usize]
    # The product that something was last done for, which a failure is about.
    current: mutable usize

module BuildSteps:
    private:
        # What a program writes goes to files of these names while others run beside it.
        const Output: sview = "written"
        const Errors: sview = "errors"
        const UsualAtMost: usize = 8
        const KeptObjects: sview = "ELISA_STAGE1_OBJECT_CACHE_DIR"

        def copied(descriptor: i32, folder: view[u8], name: sview) -> void can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            text: darray[u8] = try DigestFiles::contents(HomeFiles::ended(BuildPlaces::within(folder, name)[:])[:]) else return
            said(descriptor, [text[:].sview()][:])

    public:
        # Writes texts one after another to a file of this program that is open.
        def said(descriptor: i32, parts: view[sview]) -> void can[Memory.Allocate, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            text: darray[u8] = HomePrograms::joined(parts)
            while place < text.count |place: usize = 0|:
                count: isize = write(descriptor, (&text[place]).cast[void&], text.count - place)
                break if count <= 0
                place <- place + count.usize()

        # Half as many as the machine has cores, which leaves it usable meanwhile, and not so many that a
        # large machine runs out of memory.
        def usual_number() -> usize:
            min(max(perf_cores() / 2, 1).usize(), UsualAtMost)

        def none(places: usize) -> RunningSteps can[Memory.Allocate]:
            requires places > 0
            RunningSteps{children: [Child{number: 0, handle: 0} for _ in 0..<places], products: [0 for _ in 0..<places], steps: [0 for _ in 0..<places], current: 0}

        def is_free(running: RunningSteps&, place: usize) -> bool can[Abort.Panic]:
            running.children[place].handle == 0

        # Starts a program. What it writes goes to files in FOLDER, or where this program's own goes if there is none. Null
        # where it cannot be started.
        def started(group: ChildGroup[Held]&, requests: StopHandling, step: BuildStep&, folder: view[u8]) -> Child? can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic]:
            arguments: darray[sview] = [word[:].sview() for word in step.words]
            changes: mutable darray[EnvironmentChange] = [EnvironmentChange{name: step.variable, value: step.value[:].sview()}] if step.variable.len > 0 else []
            changes <- changes.push(EnvironmentChange{name: KeptObjects, value: step.objects[:].sview()}) if step.objects.count > 0
            output: darray[u8] = BuildPlaces::within(folder, Output) if folder.len > 0 else []
            errors: darray[u8] = BuildPlaces::within(folder, Errors) if folder.len > 0 else []
            command: ProcessCommand = ProcessCommand{arguments: arguments[:], changes: changes[:], output: output[:].sview(), errors: errors[:].sview(), requests: requests}
            catch ChildProcesses::start(group, &command):
                child: child
                error _: null

        # Writes what a program wrote to files in FOLDER, now that it has ended, so that no line of another stands within.
        def shown(folder: view[u8]) -> void can[Memory{Allocate,Release}, Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            copied(1, folder, Output)
            copied(2, folder, Errors)
