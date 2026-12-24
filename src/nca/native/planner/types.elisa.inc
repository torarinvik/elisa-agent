"""
Interned type terms (THEORY §1.1): each distinct type has one number, so two types are the same
exactly when their numbers are.

A type is written as a constructor's name, which may take arguments in brackets, as in
`pair[a,seq[b]]`, or as a variable, `?a`. A term's words are its constructor's number and then
its arguments' term numbers. Within one contract the variables are numbered in the order of
their names, and variable k is the term with the one word -1 - k.

A text nests at most `TypeBytes::Deepest` deep. What a search makes of such types can be deeper, and longer
than any memory: twenty rules that each make `pair[?a,?a]` of an `?a` spell a type of a million names. So a
search asks `too_large` before it goes on from a type, and every walk over a term stays short.
"""
include "../abi/manifest.elisa"
include "../planning_parts/word_table.elisa.inc"
include "./rows.elisa.inc"

error PlannerError:
    # Text that is no type or no contract, or a type that nests deeper than any may.
    Malformed
    # A request asks from or for a type with a variable.
    Open
    # The search took more steps or nested deeper than it may, or came to a type too large to go on from.
    Exceeded
    # No expert has this number, or an input is out of range.
    Unknown
    # A price or an error rate is not a number, or a length is negative.
    Price
    # A plan has a map or an expert that what is to run it cannot call.
    Unsupported
    # What the caller was asked got no answer.
    Stopped

struct TypeTable:
    # Names by their bytes, terms by their words, and roots by a constructor and its arity.
    names: mutable WordTable
    terms: mutable WordTable
    roots: mutable WordTable
    # For each term: one more than its greatest variable or 0, its element where it is a
    # sequence or -1, its root or -1 for a variable, how deep its brackets nest, and how
    # many names it is written with, where more than `MostNames` count as one more.
    spans: mutable darray[i64]
    elements: mutable darray[i64]
    root_of: mutable darray[i64]
    depths: mutable darray[i64]
    names_in: mutable darray[i64]

module TypeTerms:
    public:
        # The constructor of finite sequences is always the first name, and its root with one argument the first root.
        const Sequence: i64 = 0
        # The most names, each as often as it is written, that a type made of others may have. What contracts say has a
        # few, and a text of this many still takes less than a megabyte where each is the digest of a constructor.
        const MostNames: i64 = 4096

        # A term read from text, and where the text after it starts.
        struct ReadTerm:
            term: i64
            next: usize

        def empty() -> TypeTable can[Memory.Allocate, Abort.Panic]:
            root: darray[i64] = [Sequence, 1]
            TypeTable{names: starting(widened("seq")[:]), terms: WordTables::empty(), roots: starting(root[:]), spans: [], elements: [], root_of: [], depths: [], names_in: []}

        def ground(types: TypeTable&, term: i64) -> bool can[Abort.Panic]:
            types.spans[term] == 0

        def is_variable(types: TypeTable&, term: i64) -> bool can[Abort.Panic]:
            types.root_of[term] < 0

        # Whether a term nests deeper than a text may spell, or takes more names than a type may have.
        def too_large(types: TypeTable&, term: i64) -> bool can[Abort.Panic]:
            types.depths[term] > TypeBytes::Deepest or types.names_in[term] > MostNames

        # Whether a term, no variable, is the type of a sequence.
        def is_sequence(types: TypeTable&, term: i64) -> bool can[Abort.Panic]:
            constructor(types, term) == Sequence and arity(types, term) == 1

        # Which variable a term is that is one.
        def variable_of(types: TypeTable&, term: i64) -> i64 can[Abort.Panic]:
            -1 - types.terms.words[types.terms.starts[term]]

        def arity(types: TypeTable&, term: i64) -> i64 can[Abort.Panic]:
            types.terms.starts[term + 1] - types.terms.starts[term] - 1

        def argument(types: TypeTable&, term: i64, place: i64) -> i64 can[Abort.Panic]:
            types.terms.words[types.terms.starts[term] + 1 + place]

        def constructor(types: TypeTable&, term: i64) -> i64 can[Abort.Panic]:
            types.terms.words[types.terms.starts[term]]

        def intern(types: mutable TypeTable&, words: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires words.len > 0
            known: i64 = WordTables::find(&types.terms, words)
            if known >= 0:
                known
            else:
                types.elements.push(words[1] if words.len == 2 and words[0] == Sequence else -1)
                types.root_of.push(root(types, words))
                types.spans.push(-words[0] if words[0] < 0 else (types.spans[part] if types.spans[part] > widest else widest for part in words[1:] with widest: i64 = 0))
                types.depths.push((max(deepest, types.depths[part] + 1) for part in words[1:] with deepest: i64 = 0))
                types.names_in.push(min(MostNames + 1, (count + types.names_in[part] for part in words[1:] with count: i64 = 1)))
                WordTables::append(&types.terms, words)
                types.spans.count.i64() - 1

        def sequence_of(types: mutable TypeTable&, element: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: i64[2] = [Sequence, element]
            intern(types, words[:])

        def variable(types: mutable TypeTable&, place: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: i64[1] = [-1 - place]
            intern(types, words[:])

        # `term` with each variable k replaced by `values[k]`, or kept where that is -1 (THEORY §1.2).
        def substituted(types: mutable TypeTable&, term: i64, values: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            return term if ground(types, term)
            if is_variable(types, term):
                value: i64 = values[variable_of(types, term)]
                return value if value >= 0 else term
            words: darray[i64] =
                for place in 0..<arity(types, term) |types, words: darray[i64] = [constructor(types, term)]| -> words:
                    words.push(substituted(types, argument(types, term, place), values))
            intern(types, words[:])

        # Whether variable `place` occurs in `term`.
        def mentions(types: TypeTable&, term: i64, place: i64) -> bool can[Abort.Panic]:
            return variable_of(types, term) == place if is_variable(types, term)
            types.spans[term] > place and (any part in 0..<arity(types, term) where mentions(types, argument(types, term, part), place))

        # Extends `values`, -1 where a variable has none, so that `pattern` becomes `goal`, which has no
        # variable (THEORY §2.1).
        def matches(types: TypeTable&, pattern: i64, goal: i64, values: mutable view[i64]) -> bool can[Abort.Panic]:
            return pattern == goal if ground(types, pattern)
            if is_variable(types, pattern):
                place: i64 = variable_of(types, pattern)
                values[place] <- goal if values[place] < 0 else values[place]
                return values[place] == goal
            return false if types.root_of[pattern] != types.root_of[goal]
            for place in 0..<arity(types, pattern) |values| -> true:
                return false if not matches(types, argument(types, pattern, place), argument(types, goal, place), values)

        # The names of the variables in `text`, sorted, each once.
        def variables_in(types: mutable TypeTable&, text: view[u8]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for mark, byte in text.enumerate() |types, names: darray[i64] = []| -> names:
                continue if byte != TypeBytes::Question
                name: i64 = WordTables::intern(&types.names, widened(text[mark + 1:name_end(text, mark + 1)])[:])
                place: usize = (index + 1 for known in names while name_before(types, known, name) with index: usize = 0)
                names <- inserted(names[:], place, name) if place == names.count or names[place] != name else names

        # The type in canonical form that starts at `start`. `variables` names the variables it may use.
        def read(types: mutable TypeTable&, text: view[u8], start: usize, variables: view[i64]) -> ReadTerm error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            try read_inside(types, text, start, variables, TypeBytes::Deepest)

        # Types without variables in the order of their names.
        def by_name(types: TypeTable&, terms: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            text, ends =
                for term in terms |text: darray[u8] = [], ends: darray[usize] = [0]| -> (text, ends):
                    text <- written(types, term, types.spans[0:0], text)
                    ends.push(text.count)
            sorted: mutable darray[SpelledTerm] = [SpelledTerm{term: term, text: text[ends[index]:ends[index + 1]]} for index, term in terms.enumerate()]
            sort[SpelledTerm](sorted, spelled_before)
            [spelled.term for spelled in sorted]

        def spelling(types: TypeTable&, term: i64, variables: view[i64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written(types, term, variables, [])

        # `text` with the type's canonical form after it.
        def written(types: TypeTable&, term: i64, variables: view[i64], text: mutable darray[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            if is_variable(types, term):
                text <- text.push(TypeBytes::Question)
                named(types, variables[variable_of(types, term)], text)
            elif arity(types, term) == 0:
                named(types, constructor(types, term), text)
            else:
                text <-
                    for place in 0..<arity(types, term) |inside: darray[u8] = named(types, constructor(types, term), text)| -> inside:
                        inside.push(TypeBytes::Open if place == 0 else TypeBytes::Comma)
                        inside <- written(types, argument(types, term, place), variables, inside)
                text <- text.push(TypeBytes::Close)
                text

        # Adds a type's words: the number of its root and then the words of its arguments, or -1 - k for variable k.
        def spell(types: TypeTable&, term: i64, words: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            if is_variable(types, term):
                words.push(-1 - variable_of(types, term))
            else:
                words.push(types.root_of[term])
                for place in 0..<arity(types, term) |words|:
                    spell(types, argument(types, term, place), words)

        # How many arguments each root takes.
        def arities(types: TypeTable&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [WordTables::entry(&types.roots, root)[1] for root in 0..<WordTables::count(&types.roots)]

        # The text of every type from number `first` on, each ended by a space. A variable is a question mark.
        def names_from(types: TypeTable&, first: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for term in first..<types.spans.count.i64() |text: darray[u8] = []| -> text:
                text <- written(types, term, types.spans[0:0], text) if ground(types, term) else text.push(TypeBytes::Question)
                text.push(32)

        # `text` with a name after it.
        def named(types: TypeTable&, name: i64, text: mutable darray[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for byte in WordTables::entry(&types.names, name) |text| -> text:
                text.push(byte.u8())

        # `values` with one more at `place`.
        def inserted(values: view[i64], place: usize, value: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [(values[index] if index < place else (value if index == place else values[index - 1])) for index in 0..<values.len + 1]

    private:
        struct SpelledTerm:
            term: i64
            text: view[u8]

        def spelled_before(left: SpelledTerm, right: SpelledTerm) -> bool:
            before(left.text, right.text)

        # A table whose entry 0 is `words`.
        def starting(words: view[i64]) -> WordTable can[Memory.Allocate, Abort.Panic]:
            table: mutable WordTable = WordTables::empty()
            WordTables::append(&table, words)
            table

        # The number of the root of a term with these words, or -1 for a variable.
        def root(types: mutable TypeTable&, words: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if words[0] < 0
            key: i64[2] = [words[0], words.len.i64() - 1]
            WordTables::intern(&types.roots, key[:])

        # The same where `left` more brackets may be open.
        def read_inside(types: mutable TypeTable&, text: view[u8], start: usize, variables: view[i64], left: i64) -> ReadTerm error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Malformed if start >= text.len
            if text[start] == TypeBytes::Question:
                stop: usize = name_end(text, start + 1)
                raise PlannerError.Malformed if stop == start + 1
                place: i64 = |types|
                    name: i64 = WordTables::find(&types.names, widened(text[start + 1:stop])[:])
                    (index.i64() if known == name else found for index, known in variables.enumerate() with found: i64 = -1)
                raise PlannerError.Open if place < 0
                ReadTerm{term: variable(types, place), next: stop}
            else:
                words, next = |types|
                    stop: usize = name_end(text, start)
                    raise PlannerError.Malformed if stop == start
                    try arguments(types, text, stop, variables, left, [WordTables::intern(&types.names, widened(text[start:stop])[:])])
                ReadTerm{term: intern(types, words[:]), next: next}

        # `words` with the arguments that follow a constructor's name at `start`, and where they end.
        def arguments(types: mutable TypeTable&, text: view[u8], start: usize, variables: view[i64], left: i64, words: mutable darray[i64]) -> (words: darray[i64], next: usize) error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return (words, start) if start >= text.len or text[start] != TypeBytes::Open
            raise PlannerError.Malformed if left == 0
            while text[next] != TypeBytes::Close |types, words, next: usize = start| -> (words, next + 1):
                raise PlannerError.Malformed if next > start and text[next] != TypeBytes::Comma
                next <- |types, words|
                    part: ReadTerm = try read_inside(types, text, next + 1, variables, left - 1)
                    words.push(part.term)
                    part.next
                raise PlannerError.Malformed if next >= text.len

        def widened(text: view[u8]) -> darray[i64] can[Memory.Allocate]:
            [byte.i64() for byte in text]

        # Where the name that starts at `start` ends, or `start` where none does.
        def name_end(text: view[u8], start: usize) -> usize can[Abort.Panic]:
            return start if start >= text.len or not TypeBytes::starts_name(text[start])
            while stop < text.len and TypeBytes::continues_name(text[stop]) |stop: usize = start| -> stop:
                stop <- stop + 1

        # Whether `left` comes before `right` in the order of their elements.
        def before[T](left: view[T], right: view[T]) -> bool can[Abort.Panic]:
            for place, value in left.enumerate() |earlier: bool = left.len < right.len| -> earlier:
                break if place >= right.len
                if value != right[place]:
                    earlier <- value < right[place]
                    break

        def name_before(types: TypeTable&, left: i64, right: i64) -> bool can[Abort.Panic]:
            before(WordTables::entry(&types.names, left), WordTables::entry(&types.names, right))
