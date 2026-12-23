"""
The host of native experts: expert libraries with ordered ports, which take bytes and answer with bytes. It keeps every value
of a run in one buffer, so nothing is copied between two experts. Include `experts.elisa.inc` beside it, or another table of
open libraries.
"""
include "../library_experts.elisa.inc"
include "../graph_execution.elisa.inc"
include "../public/dispatching.elisa"
include "../caching/named_places.elisa.inc"

# The expert with number e stands in library `paths[path_starts[e]:]`, whose text ends with a zero byte, under a version of
# the expert interface, and answers with at most `capacities[e]` bytes. A composite has no library: its capacity is the greatest
# of those that it calls.
struct PortTable:
    paths: mutable darray[u8]
    path_starts: mutable darray[i64]
    versions: mutable darray[i32]
    capacities: mutable darray[i64]

struct ExpertDispatcher:
    memory: owned region
    catalog: mutable CatalogState @memory
    ports: mutable PortTable @memory
    # The names of the effects, by whose places they are numbered.
    effects: mutable NamedPlaces @memory

error PortError:
    # A library cannot be opened, or has no step of this version.
    Unavailable(expert: ExpertNumber)
    # An answer may have this many bytes, and there is less room for each.
    Room(needed: i64)
    # A composite has work of its own, and the caller does none.
    Unhosted(expert: ExpertNumber)
    # A library is no text without zero bytes, its version is none, or its answers have no room.
    Library
    # The values do not end one after another within the bytes, or no expert is there for the cases.
    Values
    ReleaseFailed

# Value v is `bytes[bounds[v]:bounds[v + 1]]`, and `bytes` is filled up to the last bound.
struct ByteValues:
    bytes: mutable darray[u8]
    bounds: mutable darray[i64]

# Where the values of a library's ports begin and end while it is asked.
struct PortRoom:
    starts: mutable darray[i64]
    stops: mutable darray[i64]

# What a run works with: the values and the open library of each expert that it may ask.
struct PortRun:
    values: mutable ByteValues
    steps: darray[BoundStep?]
    room: mutable PortRoom

extend Native:
    private:
        def used(values: ByteValues&) -> i64 can[Abort.Panic]:
            values.bounds[values.bounds.count - 1]

        def value_count(values: ByteValues&) -> i64:
            values.bounds.count.i64() - 1

        # Where bytes of this length may be written behind the values.
        def room_for(values: mutable ByteValues&, length: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            first: i64 = used(values)
            if (first + length).usize() > values.bytes.count:
                values.bytes.resize(max((first + length).usize(), 2 * values.bytes.count))
            first

        def message_kept(values: mutable ByteValues&, bytes: view[u8]) -> ValueNumber can[Memory.Allocate, Abort.Panic]:
            _ = |values|
                first: i64 = room_for(values, bytes.len.i64())
                for place, byte in bytes.enumerate() |values|:
                    values.bytes[first + place.i64()] <- byte
                values.bounds.push(first + bytes.len.i64())
            ValueNumber{number: value_count(values) - 1}

        # Lets a library write its answer to one case behind the values.
        def port_reply(step: BoundStep, capacity: i64, given: view[ValueNumber], values: mutable ByteValues&, room: mutable PortRoom&) -> Reply can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            first: i64 = room_for(values, capacity)
            for port, value in given.enumerate() |values, room|:
                room.starts[port] <- values.bounds[value.number]
                room.stops[port] <- values.bounds[value.number + 1]
            nothing: u8[1] = [0]
            invoke_ports(step, true, nothing[0:0], room.starts[0:given.len], room.stops[0:given.len], nothing[0:0], values.bytes[:], first, capacity)

        # Keeps the answer, or gives null where the library stopped.
        def port_answer(reply: Reply, values: mutable ByteValues&) -> ValueNumber? can[Memory.Allocate, Abort.Panic]:
            return null if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0)
            values.bounds.push(used(values) + reply.length)
            ValueNumber{number: value_count(values) - 1}

        # Takes the whole run: what grows behind a part of it would belong to whoever installs the handler, and end with that.
        handler static PortHost(ports: PortTable&, port_run: mutable PortRun&) for ExpertHost:
            def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64:
                asked_library(ports, port_run, expert, cases, answers)

            # `prepared` refuses composites with work of their own unless the caller handles `ExpertHost` itself.
            def work(operation: OperationNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64:
                0

            def choose(operation: OperationNumber, cases: CaseTable, choices: mutable view[i64]) -> i64:
                0

        def asked_library(ports: PortTable&, run: mutable PortRun&, expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            step: BoundStep = get run.steps[expert.number] else return 0
            for case in 0..<cases.count |run, answers|:
                answers[case] <- get port_answer(port_reply(step, ports.capacities[expert.number], cases.values[case * cases.arity:(case + 1) * cases.arity], &run.values, &run.room), &run.values) else return case
            cases.count

        # Opens the libraries of an expert and of all that it calls. `works` says that the caller does composites' own work.
        def open_steps(dispatcher: ExpertDispatcher&, expert: ExpertNumber, works: bool, steps: darray[BoundStep?]) -> darray[BoundStep?] error[PortError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            entry: InstalledExpert = dispatcher.catalog.experts[expert.number]
            return steps if entry.steps == 0 and steps[expert.number] != null
            if entry.steps == 0:
                opened: mutable darray[BoundStep?] = steps
                opened[expert.number] <- (try library_step(&dispatcher.ports, expert) can Global{Read,Write})
                opened
            else:
                for step in dispatcher.catalog.steps[entry.first_step:entry.first_step + entry.steps] |opened: darray[BoundStep?] = steps| -> opened:
                    raise PortError.Unhosted(expert) if not works and (step.kind == StepKind.Own or step.kind == StepKind.Branch)
                    if step.kind == StepKind.Call:
                        opened <- (try open_steps(dispatcher, ExpertNumber{number: step.number}, works, opened) can Global{Read,Write})

        def library_step(ports: PortTable&, expert: ExpertNumber) -> BoundStep error[PortError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            path: cstr = (&ports.paths[ports.path_starts[expert.number]]).cast[cstr] can Unsafe.PointerCast
            get (bound_step(path, ports.versions[expert.number]) can Global{Read,Write}) else raise PortError.Unavailable(expert)

        # The bytes of all values that cases are given, one value after another.
        def byte_values(payload: view[u8], ends: view[i64]) -> ByteValues error[PortError] can[Memory.Allocate, Abort.Panic]:
            bounds: darray[i64] =
                for stop in ends |bounds: darray[i64] = [0], start: i64 = 0| -> bounds:
                    raise PortError.Values if stop < start or stop > payload.len.i64()
                    bounds.push(stop)
                    start <- stop
            ByteValues{bytes: payload.clone(), bounds: bounds}

        # Refuses a run whose answers could be longer than `output.len / count` bytes, before anything is asked. A composite may
        # answer with what it was given.
        def room_checked(dispatcher: ExpertDispatcher&, experts: view[ExpertNumber], values: ByteValues&, count: usize, output: usize) -> void error[PortError] can[Abort.Panic]:
            return if count == 0
            longest: i64 = (max(most, values.bounds[value + 1] - values.bounds[value]) for value in 0..<value_count(values) with most: i64 = 0)
            for expert in experts:
                needed: i64 = max(dispatcher.ports.capacities[expert.number], longest if dispatcher.catalog.experts[expert.number].steps > 0 else 0)
                raise PortError.Room(needed) if needed > (output / count).i64()

        # Writes each answer to its own `output.len / count` bytes.
        def written_answers(values: ByteValues&, answers: view[ValueNumber], output: mutable view[u8], lengths: mutable view[i64]) -> void can[Abort.Panic]:
            capacity: i64 = output.len.i64() / answers.len.i64() if answers.len > 0 else 0
            for case, answer in answers.enumerate():
                if answer.number < 0:
                    lengths[case] <- 0
                else:
                    first: i64 = values.bounds[answer.number]
                    lengths[case] <- values.bounds[answer.number + 1] - first
                    for place in 0..<lengths[case]:
                        output[case.i64() * capacity + place] <- values.bytes[first + place]

    public:
        def dispatcher() -> ExpertDispatcher can[Memory.Allocate]:
            region memory(4096)
            ExpertDispatcher{memory: move memory, catalog: Catalogs::no_experts(), ports: PortTable{paths: [], path_starts: [], versions: [], capacities: []}, effects: Places::none()}

        # Keeps where an expert's library is, whose number is the next.
        def library_added(ports: mutable PortTable&, path: view[u8], version: i32, capacity: i64) -> void can[Memory.Allocate]:
            ports.path_starts.push(ports.paths.count.i64())
            ports.paths.extend(path)
            ports.paths.push(0)
            ports.versions.push(version)
            ports.capacities.push(capacity)

        # Keeps that an expert has no library, as it is the host's own or a composite whose answers have so many bytes at most.
        def unlibraried(ports: mutable PortTable&, capacity: i64) -> void can[Memory.Allocate]:
            nothing: u8[1] = [0]
            library_added(ports, nothing[0:0], 0, capacity)

        # The most bytes that an expert which these steps call answers with.
        def longest_answer(ports: PortTable&, steps: view[Step]) -> i64 can[Abort.Panic]:
            for step in steps |most: i64 = 0| -> most:
                if step is Step.Call(expert, first, count):
                    most <- max(most, ports.capacities[expert.number])

        def library_fits(path: view[u8], version: i32, capacity: i64) -> bool:
            path.len > 0 and version >= 1 and version <= 2 and capacity > 0 and not (any byte in path where byte == 0)

        # Opens the libraries that a run needs, once `Dispatch::permitted` allows it. Each of `count` cases has an equal share
        # of `output` bytes for its answer. Composites with work of their own are refused unless the caller `works`: it then
        # handles `ExpertHost` itself with a run of this kind, asking `asked` for experts, and reads and keeps the values of its
        # own work with `value_bytes` and `value_kept`.
        def prepared(dispatcher: ExpertDispatcher&, experts: view[ExpertNumber], works: bool, payload: view[u8], byte_ends: view[i64], count: usize, output: usize) -> PortRun error[PortError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            values: ByteValues = try byte_values(payload, byte_ends)
            try room_checked(dispatcher, experts, &values, count, output)
            steps: darray[BoundStep?] =
                for expert in experts |steps: darray[BoundStep?] = [null for _ in dispatcher.catalog.experts]| -> steps:
                    steps <- (try open_steps(dispatcher, expert, works, steps) can Global{Read,Write})
            PortRun{values: values, steps: steps, room: PortRoom{starts: [0 for _ in 0..<most_ports(&dispatcher.catalog)], stops: [0 for _ in 0..<most_ports(&dispatcher.catalog)]}}

        # The numbers of the values that the cases were given.
        def given_values(run: PortRun&) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            [ValueNumber{number: number} for number in 0..<value_count(&run.values)]

        # `ExpertHost.run` for an expert in a library.
        def asked(dispatcher: ExpertDispatcher&, run: mutable PortRun&, expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            asked_library(&dispatcher.ports, run, expert, cases, answers)

        # The bytes of a value, until another is kept.
        def value_bytes[@storage](run: PortRun& @storage, value: ValueNumber) -> view[u8] @storage can[Abort.Panic]:
            run.values.bytes[run.values.bounds[value.number]:run.values.bounds[value.number + 1]]

        # Keeps a value of the caller's among those of the run.
        def value_kept(run: mutable PortRun&, bytes: view[u8]) -> ValueNumber can[Memory.Allocate, Abort.Panic]:
            message_kept(&run.values, bytes)

        # Runs an expert of its own on each case, or the only one on all of them.
        def dispatched(dispatcher: ExpertDispatcher&, revision: i64, experts: view[ExpertNumber], granted: DeclaredEffects, allowed: Allowance, run: mutable PortRun&, value_ends: view[i64], answers: mutable view[ValueNumber], ends: mutable view[CaseEnd]) -> DispatchReport error[DispatchError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise DispatchError.Shape if answers.len != ends.len
            values: darray[ValueNumber] = given_values(run)
            can ExpertHost with PortHost(&dispatcher.ports, run):
                return try Dispatch::run_cases(&dispatcher.catalog, revision, experts, granted, allowed, values[:], value_ends, answers, ends)

        # Writes the answers of a run and lets go of what its experts hold. Fails where one does not let go.
        def finished(run: PortRun&, answers: view[ValueNumber], output: mutable view[u8], lengths: mutable view[i64]) -> void error[PortError] can[Abort.Panic, Global{Read,Write}]:
            requires lengths.len == answers.len
            written_answers(&run.values, answers, output, lengths)
            raise PortError.ReleaseFailed if not (settled() can Global{Read,Write})

    private:
        def most_ports(state: CatalogState&) -> i64 can[Abort.Panic]:
            (max(most, expert.arity) for expert in state.experts with most: i64 = 0)
