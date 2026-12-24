"""
Rows of learned work, each on what the one before it gives, from the bytes of one value to those of another.

Bytes are numbers of eight bytes each, little-endian, where the work reads numbers, and a label as they stand where a table
does. A key is twice the place of a label, or one more than twice a code.
"""
include "./work.elisa.inc"
include "../memory/keys.elisa.inc"
include "../abi/numeric_wire.elisa"

@intrinsic("elisa.f64_to_bits")
extern chain_number_bits(value: f64) -> u64

# What a chain has there, as far as its works tell.
enum ChainShape:
    Given
    Numbers(count: usize)
    Code
    Label

struct WorkChain:
    state: mutable LearnedState
    operations: mutable darray[LearnedOperation]
    labels: mutable KeyTable
    # What the last work gives.
    last: mutable ChainShape

# What a chain has between two works.
enum ChainValue:
    # What it was given, where that is none of the labels.
    Unknown
    Numbers(numbers: darray[f64])
    Code(code: usize)
    Label(place: usize)

struct ChainRun:
    values: mutable darray[ChainValue]

handler static InChain(run: mutable ChainRun&) for LearnedHost:
    def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64:
        0
    def key(value: ValueNumber) -> ValueKey?:
        WorkChains::key_of(run, value)
    def labelled(key: ValueKey) -> ValueNumber?:
        WorkChains::noted(run, WorkChains::value_of(key))
    def read(value: ValueNumber, numbers: mutable darray[f64]&) -> usize?:
        WorkChains::read(run, value, numbers)
    def number(made: f64) -> ValueNumber?:
        WorkChains::noted(run, ChainValue.Numbers([made]))
    def vector(made: view[f64]) -> ValueNumber?:
        WorkChains::noted(run, ChainValue.Numbers(made.clone()))
    def code(made: usize) -> ValueNumber?:
        WorkChains::noted(run, ChainValue.Code(made))
    def pair(left: ValueNumber, right: ValueNumber) -> ValueNumber?:
        null

# Keys for codes, which is all that fitting asks for. A value goes by its key.
handler static CodeKeys() for LearnedHost:
    def run(expert: ExpertNumber, cases: CaseTable, answers: mutable view[ValueNumber], asks: mutable view[bool]) -> i64:
        0
    def key(value: ValueNumber) -> ValueKey?:
        ValueKey{number: value.number.usize()}
    def labelled(key: ValueKey) -> ValueNumber?:
        ValueNumber{number: key.number.i64()}
    def read(value: ValueNumber, numbers: mutable darray[f64]&) -> usize?:
        null
    def number(made: f64) -> ValueNumber?:
        null
    def vector(made: view[f64]) -> ValueNumber?:
        null
    def code(made: usize) -> ValueNumber?:
        ValueNumber{number: WorkChains::code_key(made).number.i64()}
    def pair(left: ValueNumber, right: ValueNumber) -> ValueNumber?:
        null

module WorkChains:
    public:
        const NumberBytes: usize = 8

        def label_key(place: usize) -> ValueKey:
            ValueKey{number: 2 * place}

        def code_key(code: usize) -> ValueKey:
            ValueKey{number: 2 * code + 1}

        def value_of(key: ValueKey) -> ChainValue:
            ChainValue.Label(key.number / 2) if key.number % 2 == 0 else ChainValue.Code(key.number / 2)

        def key_of(run: ChainRun&, value: ValueNumber) -> ValueKey? can[Abort.Panic]:
            match run.values[value.number]:
                ChainValue.Unknown: null
                ChainValue.Numbers(_): null
                ChainValue.Code(code): code_key(code)
                ChainValue.Label(place): label_key(place)

        def noted(run: mutable ChainRun&, value: ChainValue) -> ValueNumber can[Memory.Allocate]:
            run.values.push(value)
            ValueNumber{number: run.values.count.i64() - 1}

        def read(run: ChainRun&, value: ValueNumber, numbers: mutable darray[f64]&) -> usize? can[Memory.Allocate, Abort.Panic]:
            match run.values[value.number]:
                ChainValue.Numbers(kept):
                    numbers.extend(kept[:])
                    kept.count
                _: null

        def numbers_in(bytes: view[u8]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            requires bytes.len % NumberBytes == 0
            [Binary64::little_endian(bytes[place * NumberBytes:(place + 1) * NumberBytes]) for place in 0..<bytes.len / NumberBytes]

        def bytes_of(numbers: view[f64]) -> darray[u8] can[Memory.Allocate]:
            [(chain_number_bits(number) >> (8 * byte)).u8() for number in numbers for byte in 0.u64()..<8]

        # A row of works, or null where one of them cannot follow the one before it, its numbers are unsound, or a table names
        # a label that there is not. Labels are all different.
        def opened(works: view[LearnedWork], labels: view[darray[u8]]) -> WorkChain? can[Memory.Allocate, Abort.Panic]:
            chain: mutable WorkChain = WorkChain{state: nothing(), operations: [], labels: get table_of(labels) else return null, last: ChainShape.Given}
            chain.last <-
                for work in works |chain, shape: ChainShape = ChainShape.Given| -> shape:
                    return null if not names_labels(work, labels.len)
                    operation: LearnedOperation = |chain|
                        catch KeptWorks::kept(&chain.state, work):
                            operation: operation
                            error _: return null
                    chain.operations.push(operation)
                    shape <- get shape_after(&chain.state, shape, operation) else return null
            chain

        # Whether there is a last work and it gives numbers.
        def gives_numbers(chain: WorkChain&) -> bool:
            chain.last is ChainShape.Numbers(_)

        # Whether the last work gives what has bytes.
        def ends_well(chain: WorkChain&) -> bool:
            gives_numbers(chain) or chain.last is ChainShape.Label

        # What the works make of a value, or null where one of them makes nothing of it.
        def made(chain: WorkChain&, given: view[u8]) -> ChainValue? can[Memory.Allocate, Abort.Panic]:
            run: mutable ChainRun = ChainRun{values: [get read_by(chain, given) else return null]}
            numbers: mutable darray[f64] = []
            can LearnedHost with InChain(&run):
                for operation in chain.operations |run, numbers, value: ValueNumber = ValueNumber{number: 0}|:
                    value <- get LearnedWorks::worked(&chain.state, operation, value, &numbers) else return null
            run.values[run.values.count - 1]

        # The bytes of what the works make of a value. A code has none.
        def answer(chain: WorkChain&, given: view[u8]) -> darray[u8]? can[Memory.Allocate, Abort.Panic]:
            match get made(chain, given) else return null:
                ChainValue.Numbers(numbers): bytes_of(numbers[:])
                ChainValue.Label(place): KeyTables::key(&chain.labels, place.i64()).clone()
                _: null

    private:
        # A value as the first of the works reads it, or null where that takes numbers and these are no whole ones.
        def read_by(chain: WorkChain&, given: view[u8]) -> ChainValue? can[Memory.Allocate, Abort.Panic]:
            return null if chain.operations.count == 0
            if chain.operations[0] is LearnedOperation.Table(_, _):
                place: i64 = KeyTables::number(&chain.labels, 0, given)
                ChainValue.Label(place.usize()) if place >= 0 else ChainValue.Unknown
            else:
                ChainValue.Numbers(numbers_in(given)) if given.len % NumberBytes == 0 else null

        def nothing() -> LearnedState can[Memory.Allocate]:
            LearnedState{made: [], places: NumberMaps::empty(), operations: [], places_of_operations: NumberMaps::empty(), tables: [], numbers: [], bases: []}

        def table_of(labels: view[darray[u8]]) -> KeyTable? can[Memory.Allocate, Abort.Panic]:
            table: mutable KeyTable = KeyTables::empty()
            for label in labels |table|:
                return null if KeyTables::number(&table, 0, label[:]) >= 0
                _ = KeyTables::added(&table, 0, label[:])
            table

        def names_labels(work: LearnedWork, count: usize) -> bool:
            match work:
                LearnedWork.Table(entries, otherwise): names(otherwise, count) and all entry in entries where names(entry.target, count)
                _: true

        def names(key: ValueKey, count: usize) -> bool:
            key.number % 2 == 0 and key.number / 2 < count

        # What an operation gives after such a value, or null where it takes no such value.
        def shape_after(state: LearnedState&, before: ChainShape, operation: LearnedOperation) -> ChainShape? can[Abort.Panic]:
            match operation:
                LearnedOperation.Table(_, _): null if before is ChainShape.Numbers(_) else ChainShape.Label
                LearnedOperation.Projection(_, count): ChainShape.Numbers(1) if reads(before, count) else null
                LearnedOperation.Line(_, _): ChainShape.Numbers(1) if reads(before, 1) else null
                LearnedOperation.Map(width, _, count): ChainShape.Numbers(count / (width + 1)) if reads(before, width) else null
                LearnedOperation.Products(dimension, basis): ChainShape.Numbers(state.bases[basis].offsets.count - 1) if reads(before, dimension) else null
                LearnedOperation.Cuts(_, _): ChainShape.Code if reads(before, 1) else null
                LearnedOperation.Nearest(dimension, _, _): ChainShape.Code if reads(before, dimension) else null
                _: null

        def reads(shape: ChainShape, count: usize) -> bool:
            match shape:
                ChainShape.Given: true
                ChainShape.Numbers(given): given == count
                _: false
