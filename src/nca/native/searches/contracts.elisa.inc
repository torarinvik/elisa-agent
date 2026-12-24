"""
The experts of a search by the contracts they declare, and the choices of types that a search makes for an expert.

Contracts and the types that free variables may stand for are read from text, one on each line, as the planner reads
them (`planner/rules.elisa.inc`): `(?a -> ?b) seq[?a] -> seq[?b]`.
"""
include "../planner/rules.elisa.inc"

struct ContractTable:
    types: mutable TypeTable
    contracts: darray[Declaration]
    # The universe: the types that a free variable may stand for, each once.
    universe: darray[i64]

# One application of an expert, by the names of types: what it takes, what the parts that fill its slots give, and what it gives.
struct ExpertApplication:
    inputs: view[sview]
    filled: view[sview]
    output: sview

module SearchContracts:
    public:
        def read(contracts: view[u8], universe: view[u8]) -> ContractTable error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            types: mutable TypeTable = TypeTerms::empty()
            declared: darray[Declaration] =
                for line in lines(contracts) |types, declared: darray[Declaration] = []| -> declared:
                    declared.push(try Rules::read(&types, contracts[line.start:line.stop]))
            known: darray[i64] =
                for line in lines(universe) |types, known: darray[i64] = []| -> known:
                    term: i64 = try ground_type(&types, universe[line.start:line.stop])
                    known.push(term) if not listed(known[:], term)
            ContractTable{types: types, contracts: declared, universe: known}

        # A contract without variables or slots.
        def request(types: mutable TypeTable&, text: view[u8]) -> Declaration error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            wanted: Declaration = try Rules::read(types, text)
            raise PlannerError.Open if wanted.names.count > 0 or wanted.slots.targets.count > 0
            wanted

        def listed(terms: view[i64], term: i64) -> bool:
            any known in terms where known == term

        # What the expert's variables stand for where it makes the type, -1 for one that the type leaves free, or nothing
        # where it cannot make it.
        def making(contract: Declaration&, types: TypeTable&, output: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[i64] = [-1 for _ in contract.names]
            return null if not TypeTerms::matches(types, contract.output, output, values[:])
            values

        # The same where no variable stands for a type outside the universe.
        def making_within(universe: view[i64], contract: Declaration&, types: TypeTable&, output: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            values: darray[i64] = get making(contract, types, output) else return null
            return null if any value in values where value >= 0 and not listed(universe, value)
            values

        # Whether one contract, a line of text, is an instance without variables of another.
        def is_instance(declared: view[u8], wanted: view[u8]) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            types: mutable TypeTable = TypeTerms::empty()
            contract: Declaration = try Rules::read(&types, declared)
            ground: Declaration = try Rules::read(&types, wanted)
            instance(&types, &contract, &ground)

        # Whether the expert's variables have values for which its contract is the ground one of `wanted`.
        def instance(types: TypeTable&, contract: Declaration&, wanted: Declaration&) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if contract.inputs.count != wanted.inputs.count or contract.slots.targets.count != wanted.slots.targets.count
            return false if wanted.names.count > 0
            values: mutable darray[i64] = [-1 for _ in contract.names]
            return false if not TypeTerms::matches(types, contract.output, wanted.output, values[:]) or not all_match(types, contract.inputs[:], wanted.inputs[:], values[:])
            for slot, target in contract.slots.targets.enumerate() |values| -> true:
                return false if not TypeTerms::matches(types, target, wanted.slots.targets[slot], values[:])
                return false if not all_match(types, Rows::row(&contract.slots.inputs, slot.i64()), Rows::row(&wanted.slots.inputs, slot.i64()), values[:])

        # The types that an expert calls its slots with, a row for each, where it takes `inputs`, its slots are filled with what
        # gives `filled`, and it gives `output`. Null where its contract has no such instance or leaves such a type open.
        def slots_called(types: mutable TypeTable&, contract: Declaration&, wanted: ExpertApplication) -> NumberRows? error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[i64] = [-1 for _ in contract.names]
            _ = |types, values|
                inputs: darray[i64] = try ground_types(types, wanted.inputs)
                filled: darray[i64] = try ground_types(types, wanted.filled)
                output: i64 = try ground_type(types, wanted.output[:])
                return null if not TypeTerms::matches(types, contract.output, output, values[:]) or not all_match(types, contract.inputs[:], inputs[:], values[:]) or not all_match(types, contract.slots.targets[:], filled[:], values[:])
            for slot in 0..<contract.slots.targets.count |types, called: NumberRows = Rows::empty()| -> called:
                terms: darray[i64] = [TypeTerms::substituted(types, term, values[:]) for term in Rows::row(&contract.slots.inputs, slot.i64())]
                return null if any term in terms where not TypeTerms::ground(types, term)
                Rows::add(&called, terms[:])

        # Writes `values` into `chosen` with the free ones chosen from the universe.
        def fill(universe: view[i64], values: view[i64], digits: view[i64], chosen: mutable view[i64]) -> void can[Abort.Panic]:
            for place, value in values.enumerate() |chosen, free: usize = 0|:
                chosen[place] <- value if value >= 0 else universe[digits[free]]
                free <- free if value >= 0 else free + 1

        # The choice after `digits`, of which the last changes fastest, or false after the last choice.
        def advanced(digits: mutable view[i64], limits: view[i64]) -> bool can[Abort.Panic]:
            for back in 0..<digits.len |digits| -> false:
                place: usize = digits.len - 1 - back
                digits[place] <- digits[place] + 1
                return true if digits[place] < limits[place]
                digits[place] <- 0

    private:
        const Newline: u8 = 10

        # Whether as many types match, one after another.
        def all_match(types: TypeTable&, patterns: view[i64], goals: view[i64], values: mutable view[i64]) -> bool can[Abort.Panic]:
            return false if patterns.len != goals.len
            for place, pattern in patterns.enumerate() |values| -> true:
                return false if not TypeTerms::matches(types, pattern, goals[place], values)

        # The bytes from `start` up to `stop`.
        struct Line:
            start: usize
            stop: usize

        def lines(text: view[u8]) -> darray[Line] can[Memory.Allocate, Abort.Panic]:
            return [] if text.len == 0
            found: mutable darray[Line] =
                for place, byte in text.enumerate() |found: darray[Line] = [], start: usize = 0| -> found:
                    continue if byte != Newline
                    found.push(Line{start: start, stop: place})
                    start <- place + 1
            found <- found.push(Line{start: found[found.count - 1].stop + 1 if found.count > 0 else 0, stop: text.len})
            found

        def ground_types(types: mutable TypeTable&, names: view[sview]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for name in names |types, terms: darray[i64] = []| -> terms:
                terms.push(try ground_type(types, name[:]))

        def ground_type(types: mutable TypeTable&, text: view[u8]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            read: TypeTerms::ReadTerm = try TypeTerms::read(types, text, 0, types.spans[0:0])
            raise PlannerError.Malformed if read.next != text.len
            read.term
