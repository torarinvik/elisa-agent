"""
A live loop at rest, as two arrays: numbers of 64 bits, and bytes. A host owns both, so a loop can wait
between calls, be copied, and go on in another process, while nothing of it stays in the library.

The numbers start with the 16 of `LoopHeader`. Then come 4 for each expert, 10 for each route and 2 for
each input. The bytes hold the experts' paths, the memory's path, the inputs' names, the routes' last
answers and the streams' states. Cells hold no evidence about experts and no parameters fitted to a
stream: a loop that rests between calls is given neither.
"""
include "./loop.elisa.inc"

@intrinsic("elisa.f64_to_bits")
extern loop_number_bits(value: f64) -> u64

@intrinsic("elisa.f64_from_bits")
extern loop_number_from_bits(bits: u64) -> f64

# How many numbers and bytes a loop takes at rest.
struct LoopSize:
    numbers: usize
    bytes: usize

# What the first numbers say of the rest.
struct LoopHeader:
    steps: u64
    inputs: usize
    experts: usize
    routes: usize
    terms: LiveTerms
    # The working memory's receipt, if the loop has one.
    receipt: PageReceipt?
    # The bytes of the experts' paths, of the memory's path and of one stream's state.
    paths: usize
    memory_path: usize
    stream: usize

module LoopCells:
    public:
        def measured(loop: LiveLoop&) -> LoopSize can[Abort.Panic, Memory.Allocate]:
            LoopSize{numbers: numbers_of(loop).count, bytes: bytes_of(loop).count}

        # Put a loop to rest in cells that have at least its size.
        def kept(loop: LiveLoop&, numbers: mutable view[u64], bytes: mutable view[u8]) -> void error[LiveError] can[Abort.Panic, Memory.Allocate]:
            resting_numbers: darray[u64] = numbers_of(loop)
            resting_bytes: darray[u8] = bytes_of(loop)
            raise LiveError.Step if resting_numbers.count > numbers.len or resting_bytes.count > bytes.len
            for index, value in resting_numbers.enumerate() |numbers|:
                numbers[index] <- value
            for index, value in resting_bytes.enumerate() |bytes|:
                bytes[index] <- value

        # The loop at rest in these cells. It borrows its memory's path and names from `bytes`.
        def woken(numbers: view[u64], bytes: view[u8]) -> LiveLoop error[LiveError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            header: LoopHeader = try header_of(numbers)
            columns_end: usize = HeaderNumbers + PackedExperts::Columns * header.experts
            route_numbers: view[u64] = numbers[columns_end:columns_end + RouteNumbers * header.routes]
            memory, names_end =
                input_numbers: view[u64] =
                    first: usize = columns_end + route_numbers.len
                    numbers[first:first + InputNumbers * header.inputs]
                names: usize = input_numbers[input_numbers.len - 1].usize() if header.inputs > 0 else 0
                (try memory_from(&header, input_numbers, bytes), header.paths + header.memory_path + names)
            raise LiveError.Step if names_end > bytes.len
            routes: darray[LiveRoute] = try routes_from(route_numbers, header.inputs)
            answers: usize = (total + route.capacity for route in routes with total: usize = 0)
            raise LiveError.Step if answers > bytes.len - names_end
            streams: darray[LiveStream] = try streams_from(route_numbers, &header, bytes, names_end + answers)
            LiveLoop{streams: streams, table: LiveTable{paths: darray[u8](bytes[0:header.paths]), columns: [number.i64() for number in numbers[HeaderNumbers:columns_end]], routes: routes, terms: header.terms, inputs: header.inputs}, confirmed: [0 for _ in 0..<header.experts], paid: [0.0 for _ in 0..<header.experts], states: [route_numbers[RouteNumbers * (cell / 2) + RouteState + cell % 2].i64() for cell in 0..<(2 * header.routes)], carries: darray[u8](bytes[names_end:names_end + answers]), memory: memory, steps: header.steps}

        def header_of(numbers: view[u64]) -> LoopHeader error[LiveError] can[Abort.Panic]:
            raise LiveError.Step if numbers.len < HeaderNumbers or numbers[0] != Format
            raise LiveError.Step if any number in [numbers[2], numbers[3], numbers[4], numbers[13], numbers[14], numbers[15]] where number > Largest
            receipt: PageReceipt? = PageReceipt{store: numbers[8], generation: numbers[9], transaction: numbers[10], clock: numbers[11], entries: numbers[12].usize()} if numbers[7] == 1 else null
            header = LoopHeader{steps: numbers[1], inputs: numbers[2].usize(), experts: numbers[3].usize(), routes: numbers[4].usize(), terms: LiveTerms{budget: numbers[5].i64(), confidence: loop_number_from_bits(numbers[6])}, receipt: receipt, paths: numbers[13].usize(), memory_path: numbers[14].usize(), stream: numbers[15].usize()}
            raise LiveError.Step if numbers.len < HeaderNumbers + PackedExperts::Columns * header.experts + RouteNumbers * header.routes + InputNumbers * header.inputs
            header

    private:
        const Format: u64 = 1
        const HeaderNumbers: usize = 16
        # A route's input, output, their types, its capacity, its state of 2 and its stream of 3.
        const RouteNumbers: usize = 10
        const RouteState: usize = 5
        const RouteStream: usize = 7
        # An input's retention, and where its name ends among the names.
        const InputNumbers: usize = 2
        # The most of anything a header may state, so that sums of them cannot overflow.
        const Largest: u64 = 1099511627776

        const Fitted: u64 = 1
        const Reviewed: u64 = 2

        def flag(value: bool, weight: u64 = 1) -> u64:
            weight if value else 0

        def numbers_of(loop: LiveLoop&) -> darray[u64] can[Abort.Panic, Memory.Allocate]:
            receipt: PageReceipt = held.receipt if loop.memory is held else PageReceipt{store: 0, generation: 0, transaction: 0, clock: 0, entries: 0}
            numbers: mutable darray[u64] =
                path: usize = held.path[:].len.usize() + 1 if loop.memory is held else 0
                stream: usize = (most if most > stream.state.count else stream.state.count for stream in loop.streams with most: usize = 0)
                [Format, loop.steps, loop.table.inputs.u64(), (loop.table.columns.count / PackedExperts::Columns).u64(), loop.table.routes.count.u64(), loop.table.terms.budget.u64(), loop_number_bits(loop.table.terms.confidence), flag(loop.memory != null), receipt.store, receipt.generation, receipt.transaction, receipt.clock, receipt.entries.u64(), loop.table.paths.count.u64(), path.u64(), stream.u64()]
            numbers.extend([column.u64() for column in loop.table.columns])
            for place, route in loop.table.routes.enumerate() |numbers|:
                numbers.extend([route.input.u64(), route.output.u64(), route.input_type.u64(), route.output_type.u64(), route.capacity.u64(), loop.states[2 * place].u64(), loop.states[2 * place + 1].u64()])
                numbers.extend([index.u64() + 1 if loop.streams[place].expert is index else 0, flag(loop.streams[place].fitted, Fitted) + flag(loop.streams[place].reviewed, Reviewed), flag(loop.streams[place].pending)])
            for place in 0..<loop.table.inputs |numbers, end: mutable u64 = 0| -> numbers:
                if loop.memory is held:
                    end += held.names[place].len.u64()
                    numbers.extend([held.limits[place].u64(), end])
                else:
                    numbers.extend([0, 0])

        def bytes_of(loop: LiveLoop&) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            named: darray[u8] =
                if loop.memory is held:
                    ending: u8[1] = [0]
                    for name in held.names |bytes: mutable darray[u8] = loop.table.paths.clone().joined(held.path[:]).joined(ending[:])| -> bytes:
                        bytes.extend(name[:])
                else:
                    loop.table.paths.clone()
            for stream in loop.streams |bytes: mutable darray[u8] = named.joined(loop.carries[:])| -> bytes:
                bytes.extend(stream.state[:])

        def joined(bytes: mutable darray[u8], part: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            bytes.extend(part)
            bytes

        def routes_from(numbers: view[u64], inputs: usize) -> darray[LiveRoute] error[LiveError] can[Abort.Panic, Memory.Allocate]:
            for place in 0..<(numbers.len / RouteNumbers) |routes: mutable darray[LiveRoute] = [], offset: mutable usize = 0| -> routes:
                offset += |routes|
                    cells: view[u64] = numbers[RouteNumbers * place:RouteNumbers * (place + 1)]
                    raise LiveError.Step if cells[0] >= inputs.u64() or cells[4] < 1 or cells[4] > Largest or offset.u64() > Largest
                    routes.push(LiveRoute{input: cells[0].usize(), output: cells[1].usize(), input_type: cells[2].i64(), output_type: cells[3].i64(), offset: offset, capacity: cells[4].usize()})
                    cells[4].usize()

        def memory_from(header: LoopHeader&, inputs: view[u64], bytes: view[u8]) -> LiveMemory? error[LiveError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            receipt: PageReceipt = get header.receipt else return null
            names: darray[sview] =
                names_at: usize = header.paths + header.memory_path
                raise LiveError.Step if header.memory_path < 2 or names_at > bytes.len or bytes[names_at - 1] != 0
                for place in 0..<header.inputs |names: mutable darray[sview] = [], start: mutable usize = 0| -> names:
                    end: u64 = inputs[InputNumbers * place + 1]
                    raise LiveError.Step if end < start.u64() or end > (bytes.len - names_at).u64()
                    names.push(bytes[names_at + start:names_at + end.usize()].sview())
                    start <- end.usize()
            LiveMemory{path: (&bytes[header.paths]).cast[cstr], receipt: receipt, names: names, limits: [inputs[InputNumbers * place].i64() for place in 0..<header.inputs]}

        # The routes' streams, whose states start at `first` in the bytes, once these are known to hold them all.
        def streams_from(numbers: view[u64], header: LoopHeader&, bytes: view[u8], first: usize) -> darray[LiveStream] error[LiveError] can[Abort.Panic, Memory.Allocate]:
            for place in 0..<header.routes |streams: mutable darray[LiveStream] = [], start: mutable usize = first| -> streams:
                _ = |streams|
                    cells: view[u64] = numbers[RouteNumbers * place + RouteStream:RouteNumbers * (place + 1)]
                    stop: usize = start + header.stream if cells[0] > 0 else start
                    raise LiveError.Step if cells[0] > header.experts.u64() or stop > bytes.len
                    streams.push(LiveStream{expert: cells[0].usize() - 1 if cells[0] > 0 else null, parameters: Live::initial_parameters(), fitted: cells[1] & Fitted != 0, reviewed: cells[1] & Reviewed != 0, pending: cells[2] != 0, state: darray[u8](bytes[start:stop])})
                start += streams[place].state.count
