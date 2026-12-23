"""
Composing features from seeds and transformations whose types allow it (THEORY §36.59 to §36.67).

A seed says something of a case, and a transformation makes one thing of what several features say. Types have numbers. The
features come breadth first: those of one level apply a transformation to at least one feature of the level before. Rules
are read from the caller one after another and only when they are reached.
"""
include "std:collections.elisa"
include "../planner/rows.elisa.inc"

error ComposingError:
    # Numbers do not fit together, or a limit is negative.
    Malformed
    # The caller could not go on.
    Stopped
    # The score of a rule is no finite number.
    Unscored

# Rules are numbered as they stand in the caller's library, and types from 0. An answer below 0 stops.
effect LibraryCaller:
    # How many inputs a rule has, or 0 where it cannot be applied here.
    def arity(rule: i64) -> i64

    # The type of an input of a rule, or of its output for the place -1.
    def type_at(rule: i64, place: i64) -> i64

    def score(rule: i64, score: mutable f64&) -> i64

struct ComposingLimits:
    depth: i64
    # How many features there may be, and how many inputs of rules are kept by their types before they are asked for.
    features: i64
    entries: i64
    scored: bool

# The rules read so far. `order` has the rules to be read, in the order in which they are applied.
struct RuleBook:
    order: mutable darray[i64]
    inputs: mutable NumberRows
    outputs: mutable darray[i64]
    # The inputs of the first `kept` rules by their types, as places among `inputs`.
    by_type: mutable ChainTable
    kept: mutable i64
    entries: mutable i64
    # The rule of each input.
    owners: mutable darray[i64]
    # The row with every input of a type that was asked for.
    asked: mutable NumberMap
    found: mutable NumberRows

struct ComposedFeatures:
    # The rule of each feature, or -1 - n for seed n, its type, and the features it is applied to.
    rules: mutable darray[i64]
    types: mutable darray[i64]
    parts: mutable NumberRows
    by_type: mutable ChainTable
    # Where the level before the one in hand begins, and the one in hand.
    before: mutable i64
    level: mutable i64

struct ScoredRule:
    rule: i64
    place: i64
    score: f64

module Composing:
    private:
        def told(answer: i64) -> i64 error[ComposingError]:
            raise ComposingError.Stopped if answer < 0
            answer

        # Reads the next rule: its inputs, none where it cannot be applied.
        def read(book: mutable RuleBook&, limits: ComposingLimits&) -> void error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            place: i64 = book.outputs.count.i64()
            arity: i64 = try told(LibraryCaller.arity(book.order[place]))
            for input in 0..<arity |book|:
                book.inputs.values.push(try told(LibraryCaller.type_at(book.order[place], input)))
                book.owners.push(place)
            book.inputs.ends.push(book.inputs.values.count.i64())
            book.outputs.push((try told(LibraryCaller.type_at(book.order[place], -1))) if arity > 0 else -1)
            if book.kept == place and arity <= limits.entries - book.entries:
                keep(book, place)

        # Keeps the inputs of a rule by their types.
        def keep(book: mutable RuleBook&, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for input in Rows::start(&book.inputs, place)..<book.inputs.ends[place] |book|:
                Chains::add(&book.by_type, book.inputs.values[input], input)
            book.entries <- book.entries + Rows::size(&book.inputs, place)
            book.kept <- place + 1

        # How the inputs of one rule are filled: the cell of a feature for each, those before `pivot_at` from before the
        # level in hand's pivots and those after it from before that level.
        struct Filling:
            first: i64
            pivot_at: i64
            pivot: i64

        def bound(made: ComposedFeatures&, filling: Filling, input: i64) -> i64:
            made.before if filling.first + input < filling.pivot_at else made.level

        # The first cell of the features that may fill an input, or -1.
        def first_cell(book: RuleBook&, made: ComposedFeatures&, filling: Filling, input: i64) -> i64 can[Abort.Panic]:
            cell: i64 = Chains::start(&made.by_type, book.inputs.values[filling.first + input])
            cell if cell >= 0 and made.by_type.items[cell] < bound(made, filling, input) else -1

        def next_cell(made: ComposedFeatures&, filling: Filling, input: i64, cell: i64) -> i64 can[Abort.Panic]:
            next: i64 = made.by_type.next[cell]
            next if next >= 0 and made.by_type.items[next] < bound(made, filling, input) else -1

        # Steps to the next filling, the last input changing fastest. False after the last one.
        def stepped(book: RuleBook&, made: ComposedFeatures&, filling: Filling, cells: mutable view[i64]) -> bool can[Abort.Panic]:
            for back in 0..<cells.len |cells|:
                continue if filling.first + (cells.len - 1 - back).i64() == filling.pivot_at
                return true if step(book, made, filling, cells, (cells.len - 1 - back).i64())
            false

        # Steps one input to its next feature, or back to its first and says that it was the last.
        def step(book: RuleBook&, made: ComposedFeatures&, filling: Filling, cells: mutable view[i64], input: i64) -> bool can[Abort.Panic]:
            next: i64 = next_cell(made, filling, input, cells[input])
            cells[input] <- next if next >= 0 else first_cell(book, made, filling, input)
            next >= 0

        def add(made: mutable ComposedFeatures&, rule: i64, type_number: i64) -> void can[Memory.Allocate, Abort.Panic]:
            Chains::add(&made.by_type, type_number, made.rules.count.i64())
            made.rules.push(rule)
            made.types.push(type_number)
            made.parts.ends.push(made.parts.values.count.i64())

        # Applies the rule of an input to a feature there, with every filling of its other inputs. False once there are
        # enough features.
        def applied(book: RuleBook&, made: mutable ComposedFeatures&, input: i64, pivot: i64, most: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            rule: i64 = book.owners[input]
            filling: Filling = Filling{first: Rows::start(&book.inputs, rule), pivot_at: input, pivot: pivot}
            cells: mutable darray[i64] = [-1 if filling.first + place == input else first_cell(book, made, filling, place) for place in 0..<Rows::size(&book.inputs, rule)]
            return true if any place in 0..<cells.count where cells[place] < 0 and filling.first + place.i64() != input
            while true |made, cells| -> true:
                made.parts.values.extend([pivot if cell < 0 else made.by_type.items[cell] for cell in cells])
                add(made, book.order[rule], book.outputs[rule])
                return false if made.rules.count.i64() >= most
                break if not stepped(book, made, filling, cells[:])

        # Applies inputs of rules that take the type of a feature to it. False once there are enough features.
        def applied_all(book: RuleBook&, made: mutable ComposedFeatures&, inputs: view[i64], pivot: i64, most: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            for input in inputs |made|:
                return false if not applied(book, made, input, pivot, most)
            true

        # The inputs of a type among those kept.
        def kept_inputs(book: RuleBook&, wanted: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |inputs: darray[i64] = [], cell: i64 = Chains::start(&book.by_type, wanted)| -> inputs:
                inputs.push(book.by_type.items[cell])
                cell <- book.by_type.next[cell]

        # The inputs of a type that a rule has, which is read if it was not.
        def inputs_of(book: mutable RuleBook&, rule: i64, wanted: i64, limits: ComposingLimits&) -> darray[i64] error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            if rule == book.outputs.count.i64():
                try read(book, limits)
            [input for input in Rows::start(&book.inputs, rule)..<book.inputs.ends[rule] if book.inputs.values[input] == wanted]

        # Applies to a feature every rule that takes its type, the first of its type: those not read yet are read. False
        # once there are enough.
        def first_grown(book: mutable RuleBook&, made: mutable ComposedFeatures&, pivot: i64, limits: ComposingLimits&) -> bool error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            inputs: darray[i64] = |book, made|
                kept: i64 = book.kept
                known: darray[i64] = kept_inputs(book, made.types[pivot])
                return false if not applied_all(book, made, known[:], pivot, limits.features)
                for rule in kept..<book.order.count.i64() |book, made, inputs: darray[i64] = known| -> inputs:
                    more: darray[i64] = try inputs_of(book, rule, made.types[pivot], limits)
                    return false if not applied_all(book, made, more[:], pivot, limits.features)
                    inputs.extend(more[:])
            noted(book, made.types[pivot], inputs[:])

        # Keeps every input of a type.
        def noted(book: mutable RuleBook&, wanted: i64, inputs: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            NumberMaps::put(&book.asked, wanted, book.found.ends.count.i64())
            Rows::add(&book.found, inputs)
            true

        def grown(book: mutable RuleBook&, made: mutable ComposedFeatures&, pivot: i64, limits: ComposingLimits&) -> bool error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            row: i64 = NumberMaps::found(&book.asked, made.types[pivot], -1)
            return try first_grown(book, made, pivot, limits) if row < 0
            applied_all(book, made, Rows::row(&book.found, row), pivot, limits.features)

        # Puts the rules in the order of their scores, the highest first and equal ones as they stand.
        def ranked(book: mutable RuleBook&) -> void error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            scored: mutable darray[ScoredRule] =
                for rule in book.order |scored: darray[ScoredRule] = []| -> scored:
                    if (try told(LibraryCaller.arity(rule))) > 0:
                        scored.push(ScoredRule{rule: rule, place: scored.count.i64(), score: try score_of(rule)})
            sort[ScoredRule](scored, higher)
            book.order.resize(scored.count)
            for place, one in scored.enumerate() |book|:
                book.order[place] <- one.rule

        def score_of(rule: i64) -> f64 error[ComposingError] can[LibraryCaller, Abort.Panic]:
            score: mutable f64 = 0.0
            _ = |score|
                _: i64 = try told(LibraryCaller.score(rule, &score))
            raise ComposingError.Unscored if not (score - score == 0.0)
            score

        def higher(left: ScoredRule, right: ScoredRule) -> bool:
            left.score > right.score or (left.score == right.score and left.place < right.place)

        # The types from which one of the targets can be made, and the targets.
        def useful(rules: view[i64], targets: view[i64]) -> NumberMap error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            makers: mutable ChainTable = Chains::empty()
            inputs: NumberRows =
                for place, rule in rules.enumerate() |makers, inputs: NumberRows = Rows::empty()| -> inputs:
                    arity: i64 = try told(LibraryCaller.arity(rule))
                    for input in 0..<arity |inputs|:
                        inputs.values.push(try told(LibraryCaller.type_at(rule, input)))
                    inputs.ends.push(inputs.values.count.i64())
                    if arity > 0:
                        Chains::add(&makers, try told(LibraryCaller.type_at(rule, -1)), place.i64())
            reached(&makers, &inputs, targets)

        def reached(makers: ChainTable&, inputs: NumberRows&, targets: view[i64]) -> NumberMap can[Memory.Allocate, Abort.Panic]:
            pending: mutable darray[i64] = targets.clone()
            known: mutable NumberMap = NumberMaps::empty()
            for target in targets |known|:
                NumberMaps::put(&known, target, 1)
            while at < pending.count |pending, known, at: usize = 0| -> known:
                while cell >= 0 |pending, known, cell: i64 = Chains::start(makers, pending[at])|:
                    for type_number in Rows::row(inputs, makers.items[cell]) |pending, known|:
                        continue if NumberMaps::found(&known, type_number, 0) == 1
                        NumberMaps::put(&known, type_number, 1)
                        pending.push(type_number)
                    cell <- makers.next[cell]
                at <- at + 1

        # The rules that can be applied and make something useful.
        def kept_rules(rules: view[i64], useful: NumberMap&) -> darray[i64] error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            for rule in rules |kept: darray[i64] = []| -> kept:
                continue if (try told(LibraryCaller.arity(rule))) == 0
                output: i64 = try told(LibraryCaller.type_at(rule, -1))
                kept.push(rule) if NumberMaps::found(useful, output, 0) == 1

        def book_of(order: darray[i64]) -> RuleBook can[Memory.Allocate]:
            RuleBook{
                order: order, inputs: Rows::empty(), outputs: [], by_type: Chains::empty(), kept: 0, entries: 0, owners: [],
                asked: NumberMaps::empty(), found: Rows::empty()
            }

        # Adds the levels that follow the seeds.
        def deepen(book: mutable RuleBook&, made: mutable ComposedFeatures&, limits: ComposingLimits&) -> void error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            for _ in 0..<limits.depth |book, made|:
                first: i64 = made.level
                made.before <- first
                made.level <- made.rules.count.i64()
                return if first == made.level
                for pivot in first..<made.level |book, made|:
                    return if not (try grown(book, made, pivot, limits))

        def planted(seeds: view[i64], most: i64) -> ComposedFeatures can[Memory.Allocate, Abort.Panic]:
            every: darray[i64] = [number.i64() for number in 0..<seeds.len]
            planted_some(seeds, every[:], most)

        # The features of the seeds that `chosen` has the numbers of, the first `most`.
        def planted_some(seeds: view[i64], chosen: view[i64], most: i64) -> ComposedFeatures can[Memory.Allocate, Abort.Panic]:
            nothing: ComposedFeatures = ComposedFeatures{rules: [], types: [], parts: Rows::empty(), by_type: Chains::empty(), before: 0, level: 0}
            for number in chosen |made: ComposedFeatures = nothing| -> made:
                break if made.rules.count.i64() == most
                continue if number < 0
                add(&made, -1 - number, seeds[number])

        # Lets the rules of an order apply to what was planted.
        def grow(made: mutable ComposedFeatures, order: darray[i64], limits: ComposingLimits&) -> ComposedFeatures error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            return made if limits.depth == 0 or made.rules.count == 0 or made.rules.count.i64() == limits.features
            _ = |made|
                book: mutable RuleBook = book_of(order)
                if limits.scored:
                    try ranked(&book)
                try deepen(&book, &made, limits)
            made

    public:
        # The features from some seeds, which have types, by the rules of a library. With `targets` only what leads to one of
        # these types is composed.
        def composed(seeds: view[i64], rules: i64, targets: view[i64], limits: ComposingLimits&) -> ComposedFeatures error[ComposingError] can[LibraryCaller, Memory.Allocate, Abort.Panic]:
            raise ComposingError.Malformed if rules < 0 or limits.depth < 0 or limits.features < 1 or limits.entries < 0 or (any seed in seeds where seed < 0) or (any target in targets where target < 0)
            every: darray[i64] = [rule for rule in 0..<rules]
            return try grow(planted(seeds, limits.features), every, limits) if targets.len == 0
            allowed: NumberMap = try useful(every[:], targets)
            chosen: darray[i64] = [number.i64() if NumberMaps::found(&allowed, seed, 0) == 1 else -1 for number, seed in seeds.enumerate()]
            try grow(planted_some(seeds, chosen[:], limits.features), (try kept_rules(every[:], &allowed)), limits)
