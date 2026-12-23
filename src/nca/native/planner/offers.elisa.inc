"""
What a library can be asked given some evidence, a list of types: for each rule every choice of evidence for its
inputs that its variables allow and that leaves none of them in its output.

Rules without inputs come first. Then come those whose first input has the constructor of the first piece of evidence,
of the next with another constructor, and so on, and last those whose first input is a variable, each group in
installation order. The choices of one rule come in the order of their places in the evidence, the first input's
changing slowest. A search is asked for as many as are wanted and goes on from there.
"""
include "./batches.elisa.inc"

struct OfferSearch:
    evidence: mutable darray[i64]
    # The rules to go through, and the place of the one it is at.
    rules: mutable darray[i64]
    turn: mutable usize
    # For each input chosen, and for the one being chosen, the evidence to try next.
    tried: mutable darray[i64]
    # What the rule's variables stand for before the first input was chosen, after it, and so on, row after row.
    values: mutable darray[i64]
    # How many more rules and choices it may try, or -1 for all.
    allowance: mutable i64

# Offer o asks rule `rules[o]` for `outputs[o]`. The places of its evidence follow those of the offers before.
struct Offers:
    rules: mutable darray[i64]
    outputs: mutable darray[i64]
    places: mutable darray[i64]

module RequestOffers:
    private:
        const Unlimited: i64 = -1

        def group(heads: ChainTable&, constructor: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(heads, constructor), rules: darray[i64] = []| -> rules:
                rules.push(heads.items[cell])
                cell <- heads.next[cell]

        # The rules that may fit, in the order they are tried.
        def ordered(types: TypeTable&, first: FirstInputs&, evidence: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return first.none[:].clone() if evidence.len == 0
            rules: mutable darray[i64] =
                for term in evidence |rules: darray[i64] = first.none[:].clone(), met: darray[i64] = []| -> rules:
                    constructor: i64 = TypeTerms::constructor(types, term)
                    continue if any known in met where known == constructor
                    met.push(constructor)
                    rules.extend(group(&first.heads, constructor)[:])
            rules.extend(first.open[:])
            rules

        # Takes one try from the allowance, or tells that there is none.
        def allowed(search: mutable OfferSearch&) -> bool:
            return false if search.allowance == 0
            search.allowance <- search.allowance - 1 if search.allowance > 0 else search.allowance
            true

        # Gives up the input being chosen, and with the first the rule.
        def withdrawn(search: mutable OfferSearch&) -> void can[Memory.Allocate, Abort.Panic]:
            _ = search.tried.pop()
            search.turn <- search.turn + 1 if search.tried.count == 0 else search.turn

        # Tries the next piece of evidence for the input being chosen.
        def choose(rules: RuleTable&, types: TypeTable&, search: mutable OfferSearch&, rule: i64) -> void can[Memory.Allocate, Abort.Panic]:
            width: usize = Rows::size(&rules.variables, rule).usize()
            input: usize = search.tried.count - 1
            term: i64 = search.evidence[search.tried[input]]
            values: mutable darray[i64] = search.values[input * width:(input + 1) * width].clone()
            search.tried[input] <- search.tried[input] + 1
            if TypeTerms::matches(types, Rows::at(&rules.inputs, rule, input.i64()), term, values[:]):
                search.values.resize((input + 1) * width)
                search.values.extend(values[:])
                search.tried.push(0)

        # Adds the request that the evidence chosen makes, unless its output has a variable.
        def offer(rules: RuleTable&, types: mutable TypeTable&, search: OfferSearch&, rule: i64, found: mutable Offers&) -> void can[Memory.Allocate, Abort.Panic]:
            inputs: usize = search.tried.count - 1
            _ = |types, found|
                output: i64 = |types|
                    width: usize = Rows::size(&rules.variables, rule).usize()
                    TypeTerms::substituted(types, rules.outputs[rule], search.values[inputs * width:(inputs + 1) * width])
                return if not TypeTerms::ground(types, output)
                found.rules.push(rule)
                found.outputs.push(output)
            for input in 0..<inputs |found|:
                found.places.push(search.tried[input] - 1)

        # Begins the rule that the search is at.
        def begin(rules: RuleTable&, search: mutable OfferSearch&, rule: i64) -> void can[Memory.Allocate, Abort.Panic]:
            search.values.resize(0)
            for _ in 0..<Rows::size(&rules.variables, rule) |search|:
                search.values.push(-1)
            search.tried.push(0)

        # Takes the search one step further with the rule it is at, or tells that it may not.
        def step(rules: RuleTable&, types: mutable TypeTable&, search: mutable OfferSearch&, rule: i64, found: mutable Offers&) -> bool can[Memory.Allocate, Abort.Panic]:
            if search.tried.count == 0:
                return false if not allowed(search)
                begin(rules, search, rule)
            elif search.tried.count.i64() > Rows::size(&rules.inputs, rule):
                offer(rules, types, search, rule, found)
                withdrawn(search)
            elif search.tried[search.tried.count - 1] >= search.evidence.count.i64():
                withdrawn(search)
            else:
                return false if not allowed(search)
                choose(rules, types, search, rule)
            true

    public:
        def nothing() -> Offers can[Memory.Allocate]:
            Offers{rules: [], outputs: [], places: []}

        # A search with this evidence that may try `allowance` rules and choices, or all where that is -1.
        def begun(state: PlannerState&, evidence: view[i64], allowance: i64) -> OfferSearch can[Memory.Allocate, Abort.Panic]:
            requires allowance >= Unlimited
            OfferSearch{evidence: evidence.clone(), rules: ordered(&state.search.tables.types, &state.rules.index.first, evidence), turn: 0, tried: [], values: [], allowance: allowance}

        # Adds up to `most` further offers, or all that are left where that is negative.
        def more(state: mutable PlannerState&, search: mutable OfferSearch&, most: i64, found: mutable Offers&) -> void can[Memory.Allocate, Abort.Panic]:
            stop: i64 = found.rules.count.i64() + most
            while search.turn < search.rules.count and (most < 0 or found.rules.count.i64() < stop) and step(&state.rules, &state.search.tables.types, search, search.rules[search.turn], found) |state, search, found|:
                pass
