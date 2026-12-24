"""
The learned work of composites (THEORY §36): what tables, directions, cuts and centers make of the host's values.
"""
include "../public/learned/values.elisa"
include "../planner/rows.elisa.inc"
include "../vectors/directions.elisa.inc"
include "../vectors/affine.elisa.inc"
include "estimation/polynomial.elisa"

# What one operation of a step does. Tables and bases go by their places, numbers by where they stand.
enum LearnedOperation:
    Table(table: usize, otherwise: ValueKey)
    # The label of a key that has one, as `Known` told.
    Found(table: usize)
    Known(table: usize)
    # The way for a key, from one on, or nought.
    Way(table: usize)
    Answer(answer: NodeAnswer)
    Pair
    Projection(first: usize, count: usize)
    Cuts(first: usize, count: usize)
    Nearest(dimension: usize, first: usize, count: usize)
    Products(dimension: usize, basis: usize)
    Line(slope: f64, offset: f64)
    Map(width: usize, first: usize, count: usize)

struct LearnedState:
    # How each expert is made that was added, and its place here by its number.
    made: mutable darray[Learned]
    places: mutable NumberMap
    # What was learned to do, and its place by the number that the catalog gave out for it.
    operations: mutable darray[LearnedOperation]
    places_of_operations: mutable NumberMap
    tables: mutable darray[NumberMap]
    numbers: mutable darray[f64]
    bases: mutable darray[Monomials]

module LearnedWorks:
    private:
        # Where a key leads in a table. A value without a key is in none.
        def target(state: LearnedState&, table: usize, value: ValueNumber) -> i64? can[LearnedHost, Abort.Panic]:
            found: i64 =
                key: ValueKey = get LearnedHost.key(value) else return null
                NumberMaps::found(&state.tables[table], key.number.i64(), -1)
            found if found >= 0 else null

        def labelled(state: LearnedState&, table: usize, value: ValueNumber, otherwise: ValueKey?) -> ValueNumber? can[LearnedHost, Abort.Panic]:
            if target(state, table, value) is label:
                LearnedHost.labelled(ValueKey{number: label.usize()})
            elif otherwise is label:
                LearnedHost.labelled(label)
            else:
                null

        def answered(answer: NodeAnswer) -> ValueNumber? can[LearnedHost]:
            match answer:
                NodeAnswer.Label(label): LearnedHost.labelled(label)
                NodeAnswer.Code(code): LearnedHost.code(code)

        # Reads the finite numbers of a value, of which there must be so many.
        def read(value: ValueNumber, count: usize, numbers: mutable darray[f64]&) -> bool can[LearnedHost, Memory.Allocate, Abort.Panic]:
            numbers.clear()
            found: usize = get LearnedHost.read(value, numbers) else return false
            found == count and numbers.count == count and Vectors::finite(numbers[:])

        def projected(vector: view[f64], direction: view[f64]) -> ValueNumber? can[LearnedHost, Memory.Allocate, Abort.Panic]:
            catch Directions::score(vector, direction):
                score: LearnedHost.number(score)
                error _: null

        def nearest(vector: view[f64], centers: view[f64]) -> ValueNumber? can[LearnedHost, Abort.Panic]:
            catch VectorPrototypes::nearest(vector, centers):
                place: LearnedHost.code(place.usize())
                error _: null

        def on_line(number: f64, slope: f64, offset: f64) -> ValueNumber? can[LearnedHost]:
            said: f64 = slope * number + offset
            LearnedHost.number(said) if said - said == 0.0 else null

        def mapped(vector: view[f64], weights: view[f64]) -> ValueNumber? can[LearnedHost, Memory.Allocate, Abort.Panic]:
            made: mutable darray[f64] = [0.0 for _ in 0..<weights.len / (vector.len + 1)]
            catch AffineMaps::apply(weights, 1, vector.len, vector, made[:]):
                _: LearnedHost.vector(made[:])
                error _: null

        def multiplied(vector: view[f64], basis: Monomials&) -> ValueNumber? can[LearnedHost, Memory.Allocate, Abort.Panic]:
            products: darray[f64] = Polynomial::monomials(vector, basis.offsets[:], basis.indices[:])
            LearnedHost.vector(products[:]) if Vectors::finite(products[:]) else null

        # What an operation makes of the values of one case, or null where the case stops.
        def made(state: LearnedState&, operation: LearnedOperation, given: view[ValueNumber], numbers: mutable darray[f64]&) -> ValueNumber? can[LearnedHost, Memory.Allocate, Abort.Panic]:
            match operation:
                LearnedOperation.Table(table, otherwise): labelled(state, table, given[0], otherwise)
                LearnedOperation.Found(table): labelled(state, table, given[0], null)
                LearnedOperation.Answer(answer): answered(answer)
                LearnedOperation.Pair: LearnedHost.pair(given[0], given[1])
                LearnedOperation.Projection(first, count):
                    projected(numbers[:], state.numbers[first:first + count]) if read(given[0], count, numbers) else null
                LearnedOperation.Cuts(first, count):
                    LearnedHost.code(Intervals::interval_of(state.numbers[first:first + count], numbers[0]).usize()) if read(given[0], 1, numbers) else null
                LearnedOperation.Nearest(dimension, first, count):
                    nearest(numbers[:], state.numbers[first:first + count]) if read(given[0], dimension, numbers) else null
                LearnedOperation.Products(dimension, basis):
                    multiplied(numbers[:], &state.bases[basis]) if read(given[0], dimension, numbers) else null
                LearnedOperation.Line(slope, offset):
                    on_line(numbers[0], slope, offset) if read(given[0], 1, numbers) else null
                LearnedOperation.Map(width, first, count):
                    mapped(numbers[:], state.numbers[first:first + count]) if read(given[0], width, numbers) else null
                LearnedOperation.Known(table): null
                LearnedOperation.Way(table): null

        def way(state: LearnedState&, operation: LearnedOperation, value: ValueNumber) -> i64? can[LearnedHost, Abort.Panic]:
            match operation:
                LearnedOperation.Known(table): 1 if target(state, table, value) != null else 0
                LearnedOperation.Way(table): get target(state, table, value) else 0
                _: null

        def known_as(state: LearnedState&, operation: OperationNumber) -> LearnedOperation? can[Abort.Panic]:
            place: i64 = NumberMaps::found(&state.places_of_operations, operation.number, -1)
            state.operations[place] if place >= 0 else null

    public:
        # What work that is kept makes of a value, or null where it makes nothing of it. `numbers` is room that is used again.
        def worked(state: LearnedState&, operation: LearnedOperation, value: ValueNumber, numbers: mutable darray[f64]&) -> ValueNumber? can[LearnedHost, Memory.Allocate, Abort.Panic]:
            given: ValueNumber[1] = [value]
            made(state, operation, given[:], numbers)

        def knows(state: LearnedState&, operation: OperationNumber) -> bool can[Abort.Panic]:
            NumberMaps::holds(&state.places_of_operations, operation.number)

        # What was noted for a number, or null.
        def noted(notes: NumberMap&, number: i64) -> i64? can[Abort.Panic]:
            place: i64 = NumberMaps::found(notes, number, -1)
            place if place >= 0 else null

        # Does the work of an operation on each case, and says how many it has done.
        def done(state: LearnedState&, operation: OperationNumber, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64 can[LearnedHost, Memory.Allocate, Abort.Panic]:
            requires answers.len.i64() == cases.count
            known: LearnedOperation = get known_as(state, operation) else return 0
            for case in 0..<cases.count |answers, done: i64 = 0, numbers: darray[f64] = []| -> done:
                answers[case] <- get made(state, known, cases.values[case * cases.arity:(case + 1) * cases.arity], &numbers) else break
                done <- case + 1

        def chosen(state: LearnedState&, operation: OperationNumber, cases: CaseTable, choices: mutable view[i64]) -> i64 can[LearnedHost, Abort.Panic]:
            requires choices.len.i64() == cases.count and cases.arity == 1
            known: LearnedOperation = get known_as(state, operation) else return 0
            for case in 0..<cases.count |choices, done: i64 = 0| -> done:
                choices[case] <- get way(state, known, cases.values[case]) else break
                done <- case + 1

# Keeps learned work with its tables and numbers.
module KeptWorks:
    public:
        def labels(state: mutable LearnedState&, entries: view[Keyed[ValueKey]]) -> usize error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            keys: darray[ValueKey] = [label.key for label in entries]
            targets: darray[usize] = [label.target.number for label in entries]
            try table(state, keys[:], targets[:])

        # A table of ways from one on, in the order of the keys.
        def ways(state: mutable LearnedState&, keys: view[ValueKey]) -> usize error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            ways: darray[usize] = [place + 1 for place in 0..<keys.len]
            try table(state, keys, ways[:])

        # Keeps what the work needs, and says what does it.
        def kept(state: mutable LearnedState&, work: LearnedWork) -> LearnedOperation error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            match work:
                LearnedWork.Table(entries, otherwise): LearnedOperation.Table((try labels(state, entries[:])), otherwise)
                LearnedWork.Products(dimension, degree, most): try products(state, dimension, degree, most)
                LearnedWork.Projection(direction): LearnedOperation.Projection((try numbers(state, direction[:])), direction.count)
                LearnedWork.Cuts(cuts):
                    raise LearnedError.Numbers if not rising(cuts[:])
                    LearnedOperation.Cuts((try numbers(state, cuts[:])), cuts.count)
                LearnedWork.Line(slope, offset):
                    raise LearnedError.Numbers if slope - slope != 0.0 or offset - offset != 0.0
                    LearnedOperation.Line(slope, offset)
                LearnedWork.Map(width, weights):
                    raise LearnedError.Numbers if weights.count % (width + 1) != 0
                    LearnedOperation.Map(width, (try numbers(state, weights[:])), weights.count)
                LearnedWork.Nearest(dimension, centers):
                    raise LearnedError.Numbers if dimension == 0 or centers.count == 0 or centers.count % dimension != 0
                    LearnedOperation.Nearest(dimension, (try numbers(state, centers[:])), centers.count)

    private:
        # Keeps where keys lead, and gives the place of the table.
        def table(state: mutable LearnedState&, keys: view[ValueKey], targets: view[usize]) -> usize error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            requires keys.len == targets.len
            _ = |state|
                map: mutable NumberMap = NumberMaps::empty()
                for place, key in keys.enumerate() |map|:
                    raise LearnedError.Twice(key) if NumberMaps::holds(&map, key.number.i64())
                    NumberMaps::put(&map, key.number.i64(), targets[place].i64())
                state.tables.push(map)
            state.tables.count - 1

        # Keeps finite numbers and gives where they begin.
        def numbers(state: mutable LearnedState&, values: view[f64]) -> usize error[LearnedError] can[Memory.Allocate]:
            raise LearnedError.Numbers if not Vectors::finite(values)
            first: usize = state.numbers.count
            state.numbers.extend(values)
            first

        def rising(cuts: view[f64]) -> bool can[Abort.Panic]:
            all place in 1..<cuts.len where cuts[place - 1] < cuts[place]

        def products(state: mutable LearnedState&, dimension: usize, degree: usize, most: usize) -> LearnedOperation error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            raise LearnedError.Numbers if degree == 0 or most == 0
            catch MonomialBases::upto(dimension, degree, most):
                basis: state.bases.push(basis)
                error _: raise LearnedError.Numbers
            LearnedOperation.Products(dimension, state.bases.count - 1)
