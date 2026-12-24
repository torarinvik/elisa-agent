"""
The contracts of installed experts in the order they were installed, and the indexes the planner
finds them by. Rule r is the expert installed after r others.

A contract is written as its inputs, `->` and its output, types and `->` apart by spaces:
`image seq[text] -> label`. One space parts them, so text never means other types than it lists. An
input that is itself a way from some types to another, a slot (THEORY §20.1), stands in parentheses:
`(?a -> ?b) seq[?a] -> seq[?b]`.

An index is a chain, whose rules come in installation order, so a search over the first k rules
stops at the first that is not among them. Results for the first k rules therefore stay valid when
more are installed (THEORY §12, Theorem 12.18).
"""
include "./types.elisa.inc"

# Slot s takes `inputs` row s and gives `targets[s]`. Rule r's slots end at `ends[r]`.
struct SlotTable:
    inputs: mutable NumberRows
    targets: mutable darray[i64]
    ends: mutable darray[i64]

# How often a rule calls a slot, at worst and as expected: a fixed count and one more for each element.
struct SlotCharge:
    fixed: f64
    rate: f64
    expected_fixed: f64
    expected_rate: f64

# Rule r costs `costs[r]` and slot s is called `calls[s]`.
struct PriceTable:
    costs: mutable darray[f64]
    calls: mutable darray[SlotCharge]

# The rules by the constructor of their first input, those whose first input is a variable, and those without inputs.
struct FirstInputs:
    heads: mutable ChainTable
    open: mutable darray[i64]
    none: mutable darray[i64]

struct RuleIndex:
    # Rules without variables in their output, by it, and those of them that take each type
    # that is no sequence. `consumed` has each such type once, and `needs` a rule's.
    producers: mutable ChainTable
    consumers: mutable ChainTable
    consumed: mutable darray[i64]
    needs: mutable NumberRows
    # Every rule whose output is no bare variable by the output's root, and those with variables in it.
    roots: mutable ChainTable
    generic: mutable ChainTable
    # Rules whose output is a bare variable, that make a sequence without variables, and that need no type
    # that is no sequence.
    open: mutable darray[i64]
    sequences: mutable darray[i64]
    unconditional: mutable darray[i64]
    first: mutable FirstInputs

struct RuleTable:
    outputs: mutable darray[i64]
    inputs: mutable NumberRows
    slots: mutable SlotTable
    # The names of each rule's variables in order, and whether its output leaves one of them free (THEORY §2.2).
    variables: mutable NumberRows
    free: mutable darray[bool]
    prices: mutable PriceTable
    index: mutable RuleIndex

# The rules a search may use: the first `limit` without `excluded` and without those from `apart` on other than the
# last. Equal choices have equal numbers.
struct RuleSelection:
    number: i64
    limit: i64
    apart: i64
    excluded: view[i64]

struct Declaration:
    names: darray[i64]
    inputs: darray[i64]
    slots: SlotTable
    output: i64

module Rules:
    private:
        const OpenSlot: u8 = 40
        const CloseSlot: u8 = 41
        const Dash: u8 = 45
        const Arrow: u8 = 62
        const Space: u8 = 32

        def after_space(text: view[u8], start: usize) -> usize can[Abort.Panic]:
            start + 1 if start < text.len and text[start] == Space else start

        def at_arrow(text: view[u8], place: usize) -> bool can[Abort.Panic]:
            place + 1 < text.len and text[place] == Dash and text[place + 1] == Arrow

        # The types from `start` up to an arrow or a parenthesis, and where that is.
        def types_from(types: mutable TypeTable&, text: view[u8], start: usize, names: view[i64]) -> (terms: darray[i64], next: usize) error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            while next < text.len and text[next] != Dash and text[next] != OpenSlot and text[next] != CloseSlot |types, terms: darray[i64] = [], next: usize = after_space(text, start)| -> (terms, next):
                raise PlannerError.Malformed if next > start and text[next - 1] != Space
                next <- |types, terms|
                    part: TypeTerms::ReadTerm = try TypeTerms::read(types, text, next, names)
                    terms.push(part.term)
                    after_space(text, part.next)

        # The one type after the arrow at `start`, and where the text goes on.
        def target_from(types: mutable TypeTable&, text: view[u8], start: usize, names: view[i64]) -> (term: i64, next: usize) error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Malformed if not at_arrow(text, start)
            part: TypeTerms::ReadTerm = try TypeTerms::read(types, text, after_space(text, start + 2), names)
            (part.term, after_space(text, part.next))

        # `text` with the inputs, the arrow and the output after it.
        def arrowed(text: mutable darray[u8], inputs: darray[sview], output: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for input in inputs |text|:
                text <- text.extend(input[:]).push(Space)
            text <- text.extend([Dash, Arrow, Space]).extend(output[:])
            text

        def no_slots() -> SlotTable can[Memory.Allocate]:
            SlotTable{inputs: Rows::empty(), targets: [], ends: []}

        # Whether a variable of the contract does not occur in its output.
        def leaves_free(types: TypeTable&, declared: Declaration&) -> bool can[Abort.Panic]:
            any place in 0..<declared.names.count.i64() where not TypeTerms::mentions(types, declared.output, place)

        # The types without variables that are no sequences among a contract's inputs, each once.
        def needed(types: TypeTable&, inputs: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for term in inputs |found: darray[i64] = []| -> found:
                if TypeTerms::ground(types, term) and types.elements[term] < 0 and not (any known in found where known == term):
                    found.push(term)

        def indexed(index: mutable RuleIndex&, types: TypeTable&, rule: i64, output: i64) -> void can[Memory.Allocate, Abort.Panic]:
            if TypeTerms::is_variable(types, output):
                index.open.push(rule)
                return
            Chains::add(&index.roots, types.root_of[output], rule)
            if not TypeTerms::ground(types, output):
                Chains::add(&index.generic, types.root_of[output], rule)
                return
            Chains::add(&index.producers, output, rule)
            index.sequences.push(rule) if types.elements[output] >= 0
            index.unconditional.push(rule) if Rows::size(&index.needs, rule) == 0
            for place in 0..<Rows::size(&index.needs, rule) |index|:
                term: i64 = Rows::at(&index.needs, rule, place)
                index.consumed.push(term) if Chains::start(&index.consumers, term) < 0
                Chains::add(&index.consumers, term, rule)

        def indexed_by_input(first: mutable FirstInputs&, types: TypeTable&, rule: i64, inputs: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            if inputs.len == 0:
                first.none.push(rule)
            elif TypeTerms::is_variable(types, inputs[0]):
                first.open.push(rule)
            else:
                Chains::add(&first.heads, TypeTerms::constructor(types, inputs[0]), rule)

    public:
        def empty() -> RuleTable can[Memory.Allocate]:
            RuleTable{outputs: [], inputs: Rows::empty(), slots: no_slots(), variables: Rows::empty(), free: [], prices: PriceTable{costs: [], calls: []}, index: RuleIndex{producers: Chains::empty(), consumers: Chains::empty(), consumed: [], needs: Rows::empty(), roots: Chains::empty(), generic: Chains::empty(), open: [], sequences: [], unconditional: [], first: FirstInputs{heads: Chains::empty(), open: [], none: []}}}

        def count(rules: RuleTable&) -> i64:
            rules.outputs.count.i64()

        def read(types: mutable TypeTable&, text: view[u8]) -> Declaration error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Malformed if text.len == 0 or text[0] == Space
            names: darray[i64] = TypeTerms::variables_in(types, text)
            inputs, slots, arrow =
                while next < text.len and not at_arrow(text, next) |types, inputs: darray[i64] = [], slots: SlotTable = no_slots(), next: usize = after_space(text, 0)| -> (inputs, slots, next):
                    if text[next] == OpenSlot:
                        next <- |types, slots|
                            taken, within = try types_from(types, text, next + 1, names[:])
                            target, close = try target_from(types, text, within, names[:])
                            Rows::add(&slots.inputs, taken[:])
                            slots.targets.push(target)
                            raise PlannerError.Malformed if close >= text.len or text[close] != CloseSlot
                            after_space(text, close + 1)
                    else:
                        next <- |types, inputs|
                            taken, stop = try types_from(types, text, next, names[:])
                            raise PlannerError.Malformed if taken.count == 0
                            inputs.extend(taken[:])
                            stop
            output, stop = try target_from(types, text, arrow, names[:])
            raise PlannerError.Malformed if stop != text.len or text[stop - 1] == Space
            Declaration{names: names, inputs: inputs, slots: slots, output: output}

        # A contract without slots or variables.
        def plain(inputs: view[i64], output: i64) -> Declaration can[Memory.Allocate, Abort.Panic]:
            Declaration{names: [], inputs: inputs.clone(), slots: no_slots(), output: output}

        # `calls` has one entry for each slot.
        def add(rules: mutable RuleTable&, types: TypeTable&, declared: Declaration&, cost: f64, calls: view[SlotCharge]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires calls.len == declared.slots.targets.count
            rule: i64 = count(rules)
            rules.outputs.push(declared.output)
            Rows::add(&rules.inputs, declared.inputs[:])
            for slot, target in declared.slots.targets.enumerate() |rules|:
                Rows::add(&rules.slots.inputs, Rows::row(&declared.slots.inputs, slot.i64()))
                rules.slots.targets.push(target)
            rules.slots.ends.push(rules.slots.targets.count.i64())
            Rows::add(&rules.variables, declared.names[:])
            rules.free.push(leaves_free(types, declared))
            rules.prices.costs.push(cost)
            rules.prices.calls.extend(calls)
            Rows::add(&rules.index.needs, needed(types, declared.inputs[:])[:])
            indexed(&rules.index, types, rule, declared.output)
            indexed_by_input(&rules.index.first, types, rule, declared.inputs[:])
            rule

        # A described expert's contract as `read` takes it.
        def written(contract: ManifestContract&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            slots: darray[u8] =
                for slot in contract.slots |text: darray[u8] = []| -> text:
                    text <- arrowed(text.push(OpenSlot), slot.inputs, slot.output).extend([CloseSlot, Space])
            arrowed(slots, contract.inputs, contract.output)

        def allows(chosen: RuleSelection, rule: i64) -> bool can[Abort.Panic]:
            rule < chosen.limit and (rule < chosen.apart or rule == chosen.limit - 1) and not (any other in chosen.excluded where other == rule)

        def generic(rules: RuleTable&, types: TypeTable&, rule: i64) -> bool can[Abort.Panic]:
            not TypeTerms::ground(types, rules.outputs[rule])

        # The first of the numbers of the rule's slots, and the number after its last.
        def slots_of(rules: RuleTable&, rule: i64) -> (first: i64, stop: i64) can[Abort.Panic]:
            (rules.slots.ends[rule - 1] if rule > 0 else 0, rules.slots.ends[rule])
