"""
Routes between types as C calls them: which experts lead from one type to another, and asking them.

`experts_find` lists the experts in a folder that take one value and give one, in two arrays the caller owns,
numbers and bytes. `size` receives the numbers and bytes that takes, the experts and the types they name. With
too little memory lent it answers 7, so a first call may lend none. The experts come in the byte order of
their paths, which is their number everywhere below. `experts_type` gives a type's handle from its name.

`route_find` writes the experts of the cheapest route from one type to another within a budget, and `found`
receives its cost, or -1 if there is none, and its length. If `path` is shorter it answers 7.

`route_run` asks experts about a batch of messages laid end to end, each ending at `ends`. With `cheapest` nonzero
it follows the cheapest route, through values of at most `middle` bytes. Otherwise it asks, for each message, the
expert between the two types that has earned most for its cost: `confirmed` and `paid` hold a number for each
expert, how often it was judged and the rewards it was paid, and `feedback` the reward for each message, from 0 to
1, or -1 where no one judged it, as on a route of several experts. Each message has `capacity` bytes in
`answers`, and receives the length of its answer, 0 for none, and the expert that gave it, or -1. `spent` receives
what the batch cost, the experts asked and the answers accepted. The budget is for the whole batch, and an
answer less sure than `confidence` is not accepted. A failed call leaves the evidence as it was.
"""
include "../../live/catalogue.elisa.inc"
include "../library_turns.elisa.inc"

module RouteInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
        const Shape: i32 = 20
        const Folder: i32 = 31
        const Failed: i32 = 35
        const Malformed: i32 = 90
        const Exceeded: i32 = 91

        const Format: u64 = 1
        # The format, the experts, the types and the bytes of the paths.
        const Header: usize = 4

        # A catalogue at rest in the caller's arrays.
        struct Resting:
            paths: view[u8]
            columns: darray[i64]
            names: view[u8]
            name_ends: darray[i64]

        def refused(reason: EpisodeError) -> i32:
            match reason:
                EpisodeError.InvalidContract: Malformed
                EpisodeError.InvalidObservation: Shape
                EpisodeError.Unavailable: Failed
                EpisodeError.InvalidResponse: Failed
                EpisodeError.ReleaseFailed: Failed
                EpisodeError.UnsupportedWitness: Malformed
                EpisodeError.ResourceLimit: Exceeded
                EpisodeError.InvocationLimit: Exceeded
                EpisodeError.PriceLimit: Exceeded

        def resting(numbers: view[u64], bytes: view[u8]) -> Resting? can[Abort.Panic, Memory.Allocate]:
            return null if numbers.len < Header or numbers[0] != Format or numbers[1] > numbers.len.u64() or numbers[2] > numbers.len.u64() or numbers[3] > bytes.len.u64()
            types_at: usize = Header + PackedExperts::Columns * numbers[1].usize()
            return null if types_at + numbers[2].usize() > numbers.len
            name_ends: darray[i64] = [end.i64() for end in numbers[types_at:types_at + numbers[2].usize()]]
            names: view[u8] = bytes[numbers[3].usize():bytes.len]
            for end in name_ends |start: mutable i64 = 0|:
                return null if end < start or end.usize() > names.len
                start <- end
            Resting{paths: bytes[0:numbers[3].usize()], columns: [number.i64() for number in numbers[Header:types_at]], names: names, name_ends: name_ends}

        def cheapest(numbers: view[u64], bytes: view[u8], source: i64, target: i64, budget: i64) -> Route error[EpisodeError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            catalogue: Resting = get resting(numbers, bytes) else raise EpisodeError.InvalidContract
            experts: darray[Expert] = try PackedExperts::unpacked(catalogue.paths, catalogue.columns[:])
            try Routes::minimum(experts, source, target, budget)

    public:
        def find(folder: cstr, numbers: mutable view[u64], bytes: mutable view[u8], size: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if size.len != 4
            LibraryTurns::begun() can Global{Read,Write}
            catch (Catalogues::found(folder) can Global{Read,Write}):
                catalogue:
                    LibraryTurns::ended() can Global{Read,Write}
                    size[0] <- (Header + catalogue.columns.count + catalogue.name_ends.count).u64()
                    size[1] <- (catalogue.paths.count + catalogue.names.count).u64()
                    size[2] <- (catalogue.columns.count / PackedExperts::Columns).u64()
                    size[3] <- catalogue.name_ends.count.u64()
                    return Small if size[0] > numbers.len.u64() or size[1] > bytes.len.u64()
                    for index, value in [Format, size[2], size[3], catalogue.paths.count.u64()].enumerate() |numbers|:
                        numbers[index] <- value
                    for index, value in catalogue.columns.enumerate() |numbers|:
                        numbers[Header + index] <- value.u64()
                    for index, value in catalogue.name_ends.enumerate() |numbers|:
                        numbers[Header + catalogue.columns.count + index] <- value.u64()
                    for index, value in catalogue.paths.enumerate() |bytes|:
                        bytes[index] <- value
                    for index, value in catalogue.names.enumerate() |bytes| -> Success:
                        bytes[catalogue.paths.count + index] <- value
                error _:
                    LibraryTurns::ended() can Global{Read,Write}
                    Folder

        # `handle` receives -1 for a type no expert names.
        def type_of(numbers: view[u64], bytes: view[u8], name: view[u8], handle: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if handle.len != 1
            catalogue: Resting = get resting(numbers, bytes) else return Shape
            handle[0] <- Catalogues::handle(catalogue.names, catalogue.name_ends[:], name)
            Success

        def route(numbers: view[u64], bytes: view[u8], source: i64, target: i64, budget: i64, path: mutable view[i64], found: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if found.len != 2
            catch cheapest(numbers, bytes, source, target, budget):
                best:
                    found[0] <- best.cost
                    found[1] <- best.indices.count.i64()
                    return Small if best.indices.count > path.len
                    for index, expert in best.indices.enumerate() |path| -> Success:
                        path[index] <- expert
                error reason:
                    refused(reason)

        def run(numbers: view[u64], bytes: view[u8], cheapest_route: u32, source: i64, target: i64, budget: i64, confidence: f64, middle: i64, capacity: i64, confirmed: mutable view[i64], paid: mutable view[f64], payload: view[u8], ends: view[i64], feedback: view[f64], answers: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], spent: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if spent.len != Outcomes::Counters
            catalogue: Resting = get resting(numbers, bytes) else return Shape
            experts: darray[Expert] =
                catch PackedExperts::unpacked(catalogue.paths, catalogue.columns[:]):
                    unpacked: unpacked
                    error reason: return refused(reason)
            LibraryTurns::begun() can Global{Read,Write}
            catch (Native::execute(cheapest_route != 0, middle, experts, confirmed, paid, Episode{input_type: source, output_type: target, budget: budget, confidence: confidence, capacity: capacity}, [], payload, ends, feedback, answers, lengths, choices) can Global{Read,Write}):
                outcome:
                    LibraryTurns::ended() can Global{Read,Write}
                    Outcomes::written(outcome, spent)
                    Success
                error reason:
                    LibraryTurns::ended() can Global{Read,Write}
                    refused(reason)

export fn elisa_agent_experts_find(folder: cstr, numbers: mutable view[u64], bytes: mutable view[u8], size: mutable view[u64]) -> i32 = RouteInterface::find
export fn elisa_agent_experts_type(numbers: view[u64], bytes: view[u8], name: view[u8], handle: mutable view[i64]) -> i32 = RouteInterface::type_of
export fn elisa_agent_route_find(numbers: view[u64], bytes: view[u8], source: i64, target: i64, budget: i64, path: mutable view[i64], found: mutable view[i64]) -> i32 = RouteInterface::route
export fn elisa_agent_route_run(numbers: view[u64], bytes: view[u8], cheapest: u32, source: i64, target: i64, budget: i64, confidence: f64, middle: i64, capacity: i64, confirmed: mutable view[i64], paid: mutable view[f64], payload: view[u8], ends: view[i64], feedback: view[f64], answers: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], spent: mutable view[i64]) -> i32 = RouteInterface::run
