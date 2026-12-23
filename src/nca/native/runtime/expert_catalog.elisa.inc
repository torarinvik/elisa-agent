"""
Experts by their numbers, and composites of them written as steps.

A composite is a list of steps of which each leads only to later ones, so none runs forever. A step uses values that every
way to it has made: these are its dominators, which is checked once, when the composite is installed. A composite calls only
experts that were installed before it and that do no more than it declares, so whoever may run it may run all of it.
"""

include "../public/expert_number.elisa"

# Numbers that the host gives a meaning, each of a type of its own so that they are not mixed up.
struct EffectNumber:
    number: i64

# Work of the host's or of a composite's own that is no expert, and has no effect that the composite does not declare.
struct OperationNumber:
    number: i64

# A step uses the values `first` to `first + count - 1` of the operands: the inputs of the case by their places, then the
# results of the steps by theirs.
enum Step:
    Call(expert: ExpertNumber, first: i64, count: i64)
    Own(operation: OperationNumber, first: i64, count: i64)
    # The operation answers with a number from nought, which says at which of the `many` targets from `ways` on to go on.
    Branch(operation: OperationNumber, first: i64, count: i64, ways: i64, many: i64)
    # Ends the case with one operand.
    Give(operand: i64)

# What an expert may do. `known` is false where it does not say.
struct DeclaredEffects:
    known: bool
    effects: view[EffectNumber]

enum EffectGrant:
    Granted
    # The expert does not say what it does.
    Unknown
    Refused(effect: EffectNumber)

enum Price:
    # One call at this cost, whatever happens inside.
    Whole(cost: f64)
    # What its calls cost.
    Parts

error CatalogError:
    # There is no such expert.
    Unknown(expert: ExpertNumber)
    # A step takes operands or ways that there are not, or gives an expert another number of inputs than it takes.
    Operands(step: i64)
    # A step leads back, to itself or past the end.
    Forward(step: i64)
    # No way leads to the step.
    Unreached(step: i64)
    # The operand is not there on every way to the step.
    Missing(step: i64, operand: i64)
    # The called expert may have an effect that the composite does not declare, or does not say what it does.
    Undeclared(expert: ExpertNumber, needed: EffectNumber)
    Undescribed(expert: ExpertNumber)
    # The step names an operation that the catalog did not give out.
    Operation(step: i64)
    # Composites stand within one another deeper than a run can follow.
    Depth
    # A cost is no finite number from nought on.
    Cost
    # A composite calls the expert, so it stays as it is.
    InUse(expert: ExpertNumber)
    # An expert is to give way to itself, to one that takes another number of values, or to two others.
    Change(expert: ExpertNumber)

const enum StepKind of i64:
    Call = 0
    Own = 1
    Branch = 2
    Give = 3

# A step whose operands are places in the row of a case: the inputs, then one place for each value on the way to it.
struct PlacedStep:
    kind: StepKind
    # The expert or the operation.
    number: i64
    first: i64
    count: i64
    ways: i64
    many: i64
    # Where the result goes.
    place: i64

struct InstalledExpert:
    arity: i64
    known: bool
    first_effect: i64
    effects: i64
    first_step: i64
    # Nought for an expert that the host runs.
    steps: i64
    # How many values a case has room for.
    width: i64
    # How many composites stand within one another here: nought for an expert that the host runs.
    depth: i64
    whole: bool
    cost: f64
    # What the dearest way through it costs.
    most_calls: i64
    most_funds: f64

struct CatalogState:
    experts: mutable darray[InstalledExpert]
    effects: mutable darray[EffectNumber]
    steps: mutable darray[PlacedStep]
    operands: mutable darray[i64]
    targets: mutable darray[i64]
    # Which experts a composite calls.
    called: mutable darray[bool]
    # How many operations were given out.
    operations: mutable i64
    revision: mutable i64

struct ExpertCatalog:
    memory: owned region
    state: mutable CatalogState @memory

# An expert that gives way to another.
struct ExpertChange:
    earlier: ExpertNumber
    later: ExpertNumber

# How much a catalog held, to forget what was installed since.
struct CatalogMark:
    experts: usize
    steps: usize
    called: darray[bool]

# A step that is being installed: its last dominator or -1, and how many values its dominators make.
struct StepWay:
    reached: bool
    dominator: i64
    before: i64

module Catalogs:
    private:
        # Prices of composites within one another can double with each level, so they stop growing here.
        const MostCalls: i64 = 1000000000000000000

        # A run follows composites within one another by calls of its own. So many levels take about 60 KB of stack, and about
        # 300 KB in a program that was not optimized, which a thread of 512 KB still has. Calls one after another need none.
        const MostNested: i64 = 64

        const Unreached: StepWay = StepWay{reached: false, dominator: -1, before: 0}

        def kept_effects(state: mutable CatalogState&, declared: DeclaredEffects) -> i64 can[Memory.Allocate]:
            first: i64 = state.effects.count.i64()
            state.effects.extend(declared.effects)
            first

        def gives_value(step: Step) -> bool:
            match step:
                Step.Call(expert, first, count): true
                Step.Own(operation, first, count): true
                Step.Branch(operation, first, count, ways, many): false
                Step.Give(operand): false

        # The last step that is on every way to both; each step's dominator comes before it.
        def common(ways: view[StepWay], left: i64, right: i64) -> i64 can[Abort.Panic]:
            while one != other |one: i64 = left, other: i64 = right| -> one:
                if one > other:
                    one <- ways[one].dominator
                else:
                    other <- ways[other].dominator

        # Goes on at `next` after `step`.
        def led(ways: mutable darray[StepWay]&, steps: view[Step], step: i64, next: i64) -> void error[CatalogError] can[Abort.Panic]:
            raise CatalogError.Forward(step) if next <= step or next >= steps.len.i64()
            dominator: i64 = common(ways[:], ways[next].dominator, step) if ways[next].reached else step
            before: i64 = (ways[dominator].before + (1 if gives_value(steps[dominator]) else 0)) if dominator >= 0 else 0
            ways[next] <- StepWay{reached: true, dominator: dominator, before: before}

        # The way to each step.
        def walked(steps: view[Step], targets: view[i64]) -> darray[StepWay] error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            for step, entry in steps.enumerate() |ways: darray[StepWay] = [StepWay{reached: place == 0, dominator: -1, before: 0} for place in 0..<steps.len]| -> ways:
                raise CatalogError.Unreached(step.i64()) if not ways[step].reached
                match entry:
                    Step.Branch(operation, first, count, first_way, many):
                        raise CatalogError.Operands(step.i64()) if first_way < 0 or many < 1 or first_way > targets.len.i64() - many
                        for next in targets[first_way:first_way + many] |ways|:
                            try led(&ways, steps, step.i64(), next)
                    Step.Give(operand):
                        _ = operand
                    _:
                        try led(&ways, steps, step.i64(), step.i64() + 1)

        # The place of an operand in the row of a case.
        def placed(ways: view[StepWay], steps: view[Step], arity: i64, step: i64, operand: i64) -> i64 error[CatalogError] can[Abort.Panic]:
            raise CatalogError.Operands(step) if operand < 0
            return operand if operand < arity
            maker: i64 =
                while on > operand - arity |on: i64 = ways[step].dominator| -> on:
                    on <- ways[on].dominator
            raise CatalogError.Missing(step, operand) if maker != operand - arity or not gives_value(steps[maker])
            arity + ways[maker].before

        def finite_cost(cost: f64) -> f64 error[CatalogError]:
            # What is no number is not below infinity.
            raise CatalogError.Cost if not (cost >= 0.0 and cost < 1.0 / 0.0)
            cost

        # That what `inner` may do is among what is declared.
        def attenuated(state: CatalogState&, inner: ExpertNumber, declared: DeclaredEffects) -> void error[CatalogError] can[Abort.Panic]:
            return if not declared.known
            entry: InstalledExpert = state.experts[inner.number]
            raise CatalogError.Undescribed(inner) if not entry.known
            for needed in state.effects[entry.first_effect:entry.first_effect + entry.effects]:
                raise CatalogError.Undeclared(inner, needed) if not (any own in declared.effects where own.number == needed.number)

        def operand_range(step: Step) -> (first: i64, count: i64):
            match step:
                Step.Call(expert, first, count): (first, count)
                Step.Own(operation, first, count): (first, count)
                Step.Branch(operation, first, count, ways, many): (first, count)
                Step.Give(operand): (operand, 1)

        def checked_call(state: CatalogState&, step: i64, expert: ExpertNumber, count: i64, declared: DeclaredEffects) -> void error[CatalogError] can[Abort.Panic]:
            raise CatalogError.Unknown(expert) if not has(state, expert)
            raise CatalogError.Operands(step) if state.experts[expert.number].arity != count
            try attenuated(state, expert, declared)

        def checked_operation(state: CatalogState&, step: i64, operation: OperationNumber) -> void error[CatalogError]:
            raise CatalogError.Operation(step) if operation.number < 0 or operation.number >= state.operations

        # The places of all operands, step by step.
        def placed_operands(state: CatalogState&, arity: i64, steps: view[Step], operands: view[i64], ways: view[StepWay], declared: DeclaredEffects) -> darray[i64] error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            for step, entry in steps.enumerate() |places: darray[i64] = []| -> places:
                if entry is Step.Give(operand):
                    places.push(try placed(ways, steps, arity, step.i64(), operand))
                else:
                    first, count = operand_range(entry)
                    raise CatalogError.Operands(step.i64()) if first < 0 or count < 0 or first > operands.len.i64() - count
                    match entry:
                        Step.Call(expert, called_first, called_count): try checked_call(state, step.i64(), expert, count, declared)
                        Step.Own(operation, own_first, own_count): try checked_operation(state, step.i64(), operation)
                        Step.Branch(operation, own_first, own_count, ways, many): try checked_operation(state, step.i64(), operation)
                        Step.Give(operand): pass
                    for operand in operands[first:first + count] |places|:
                        places.push(try placed(ways, steps, arity, step.i64(), operand))

        def called_by(steps: view[Step]) -> darray[ExpertNumber] can[Memory.Allocate]:
            for step in steps |called: darray[ExpertNumber] = []| -> called:
                if step is Step.Call(expert, first, count):
                    called.push(expert)

        def placed_step(entry: Step, first: i64, ways: i64, place: i64) -> PlacedStep:
            match entry:
                Step.Call(expert, from, count): PlacedStep{kind: StepKind.Call, number: expert.number, first: first, count: count, ways: 0, many: 0, place: place}
                Step.Own(operation, from, count): PlacedStep{kind: StepKind.Own, number: operation.number, first: first, count: count, ways: 0, many: 0, place: place}
                Step.Branch(operation, from, count, first_way, many): PlacedStep{kind: StepKind.Branch, number: operation.number, first: first, count: count, ways: ways + first_way, many: many, place: place}
                Step.Give(operand): PlacedStep{kind: StepKind.Give, number: 0, first: first, count: 1, ways: 0, many: 0, place: place}

        # How deep composites stand within one that calls these.
        def nested(state: CatalogState&, called: darray[ExpertNumber]) -> i64 error[CatalogError] can[Abort.Panic]:
            depth: i64 = 1 + (max(deepest, state.experts[expert.number].depth) for expert in called with deepest: i64 = 0)
            raise CatalogError.Depth if depth > MostNested
            depth

        # What the dearest way from the first step on costs. Every way ends, since steps only lead forward.
        def dearest_from(state: CatalogState&, first_step: i64) -> (calls: i64, funds: f64) can[Memory.Allocate, Abort.Panic]:
            calls: mutable darray[i64] = [0 for _ in first_step.usize()..<state.steps.count + 1]
            funds: mutable darray[f64] = [0.0 for _ in calls]
            for back in first_step.usize()..<state.steps.count |calls, funds|:
                step: usize = state.steps.count - 1 - back
                entry: PlacedStep = state.steps[first_step.usize() + step]
                if entry.kind == StepKind.Branch:
                    for next in state.targets[entry.ways:entry.ways + entry.many] |calls, funds|:
                        calls[step] <- max(calls[step], calls[next])
                        funds[step] <- max(funds[step], funds[next])
                elif entry.kind != StepKind.Give:
                    paid: bool = entry.kind == StepKind.Call
                    calls[step] <- min(MostCalls, calls[step + 1] + (state.experts[entry.number].most_calls if paid else 0))
                    funds[step] <- funds[step + 1] + (state.experts[entry.number].most_funds if paid else 0.0)
            (calls[0], funds[0])

        # Keeps the steps of a composite and gives the number of the first.
        def kept_steps(state: mutable CatalogState&, arity: i64, steps: view[Step], ways: view[StepWay], places: view[i64], targets: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                first_way: i64 = state.targets.count.i64()
                for step, entry in steps.enumerate() |state, first: i64 = state.operands.count.i64()|:
                    state.steps.push(placed_step(entry, first, first_way, arity + ways[step].before))
                    if entry is Step.Call(expert, called_first, called_count):
                        state.called[expert.number] <- true
                    first <- first + operand_range(entry).count
            state.operands.extend(places)
            state.targets.extend(targets)
            state.steps.count.i64() - steps.len.i64()

        def takes_as_many(state: CatalogState&, change: ExpertChange) -> bool can[Abort.Panic]:
            state.experts[change.earlier.number].arity == state.experts[change.later.number].arity

        # Which expert stands for each: itself, or the one that it gives way to.
        def standing_for(state: CatalogState&, changes: view[ExpertChange]) -> darray[ExpertNumber] error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            for change in changes |experts: darray[ExpertNumber] = [ExpertNumber{number: number.i64()} for number in 0..<state.experts.count]| -> experts:
                raise CatalogError.Unknown(change.earlier) if not has(state, change.earlier)
                raise CatalogError.Unknown(change.later) if not has(state, change.later)
                raise CatalogError.Change(change.earlier) if not takes_as_many(state, change) or change.earlier.number == change.later.number or experts[change.earlier.number].number != change.earlier.number
                experts[change.earlier.number] <- change.later

        def calls_of(state: CatalogState&, expert: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            entry: InstalledExpert = state.experts[expert]
            [step.number for step in state.steps[entry.first_step:entry.first_step + entry.steps] if step.kind == StepKind.Call]

        # The experts that these run, themselves included, without those within one that gives way.
        def reached(state: CatalogState&, experts: view[ExpertNumber], standing: view[ExpertNumber]) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            begun: mutable darray[bool] = [false for _ in standing]
            for expert in experts |begun|:
                begun[expert.number] <- true
            for back in 0..<standing.len |begun| -> begun:
                expert: usize = standing.len - 1 - back
                if begun[expert] and standing[expert].number == expert.i64():
                    for called in calls_of(state, expert) |begun|:
                        begun[called] <- true

        # That the experts which stand for the called ones may do no more than a composite declares.
        def fitting(state: CatalogState&, entry: InstalledExpert, standing: view[ExpertNumber]) -> void error[CatalogError] can[Abort.Panic]:
            for step in state.steps[entry.first_step:entry.first_step + entry.steps]:
                if step.kind == StepKind.Call:
                    try attenuated(state, standing[step.number], DeclaredEffects{known: entry.known, effects: state.effects[entry.first_effect:entry.first_effect + entry.effects]})

        # Installs a composite again, with its calls going to the experts that stand for the called ones.
        def remade(state: mutable CatalogState&, expert: usize, standing: view[ExpertNumber]) -> ExpertNumber error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                entry: InstalledExpert = state.experts[expert]
                try fitting(state, entry, standing)
                depth: i64 = try nested(state, [standing[number] for number in calls_of(state, expert)])
                first_step: i64 = state.steps.count.i64()
                for step in state.steps[entry.first_step:entry.first_step + entry.steps].clone() |state|:
                    if step.kind == StepKind.Call:
                        state.called[standing[step.number].number] <- true
                        state.steps.push(PlacedStep{..step, number: standing[step.number].number})
                    else:
                        state.steps.push(step)
                most_calls, most_funds = (entry.most_calls, entry.most_funds) if entry.whole else dearest_from(state, first_step)
                state.experts.push(InstalledExpert{..entry, first_step: first_step, depth: depth, most_calls: most_calls, most_funds: most_funds})
            state.called.push(false)
            ExpertNumber{number: state.experts.count.i64() - 1}

    public:
        def empty() -> ExpertCatalog can[Memory.Allocate]:
            region memory(4096)
            ExpertCatalog{memory: move memory, state: no_experts()}

        def no_experts() -> CatalogState can[Memory.Allocate]:
            CatalogState{experts: [], effects: [], steps: [], operands: [], targets: [], called: [], operations: 0, revision: 0}

        def has(state: CatalogState&, expert: ExpertNumber) -> bool:
            expert.number >= 0 and expert.number < state.experts.count.i64()

        # Installs an expert that the host runs, on `arity` values.
        def add(state: mutable CatalogState&, arity: i64, declared: DeclaredEffects, cost: f64) -> ExpertNumber error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            requires arity >= 0
            _ = |state|
                paid: f64 = try finite_cost(cost)
                first: i64 = kept_effects(state, declared)
                state.experts.push(InstalledExpert{arity: arity, known: declared.known, first_effect: first, effects: declared.effects.len.i64(), first_step: 0, steps: 0, width: arity, depth: 0, whole: true, cost: paid, most_calls: 1, most_funds: paid})
            state.called.push(false)
            ExpertNumber{number: state.experts.count.i64() - 1}

        # Installs a composite, or nothing where it is refused.
        def compose(state: mutable CatalogState&, arity: i64, steps: view[Step], operands: view[i64], targets: view[i64], declared: DeclaredEffects, price: Price) -> ExpertNumber error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            requires arity >= 0
            raise CatalogError.Unreached(0) if steps.len == 0
            whole, cost =
                match price:
                    Price.Whole(asked): (true, try finite_cost(asked))
                    Price.Parts: (false, 0.0)
            _ = |state|
                first_step, width, depth = |state|
                    ways: darray[StepWay] = try walked(steps, targets)
                    places: darray[i64] = try placed_operands(state, arity, steps, operands, ways[:], declared)
                    deep: i64 = try nested(state, called_by(steps))
                    (kept_steps(state, arity, steps, ways[:], places[:], targets), arity + (max(most, way.before + 1) for way in ways with most: i64 = 0), deep)
                most_calls, most_funds = (1, cost) if whole else dearest_from(state, first_step)
                first_effect: i64 = kept_effects(state, declared)
                state.experts.push(InstalledExpert{arity: arity, known: declared.known, first_effect: first_effect, effects: declared.effects.len.i64(), first_step: first_step, steps: steps.len.i64(), width: width, depth: depth, whole: whole, cost: cost, most_calls: most_calls, most_funds: most_funds})
            state.called.push(false)
            ExpertNumber{number: state.experts.count.i64() - 1}

        # Lets an expert that the host runs declare other effects and another cost. Numbers that a caller holds are then of
        # an older revision.
        def redeclared(state: mutable CatalogState&, expert: ExpertNumber, declared: DeclaredEffects, cost: f64) -> void error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            raise CatalogError.Unknown(expert) if not has(state, expert) or state.experts[expert.number].steps > 0
            raise CatalogError.InUse(expert) if state.called[expert.number]
            _ = |state|
                paid: f64 = try finite_cost(cost)
                first: i64 = kept_effects(state, declared)
                arity: i64 = state.experts[expert.number].arity
                state.experts[expert.number] <- InstalledExpert{arity: arity, known: declared.known, first_effect: first, effects: declared.effects.len.i64(), first_step: 0, steps: 0, width: arity, depth: 0, whole: true, cost: paid, most_calls: 1, most_funds: paid}
            state.revision <- state.revision + 1

        # A number for work or a decision of a composite's own, which nobody else has.
        def operation(state: mutable CatalogState&) -> OperationNumber:
            state.operations <- state.operations + 1
            OperationNumber{number: state.operations - 1}

        # How many values an expert takes.
        def arity(state: CatalogState&, expert: ExpertNumber) -> i64 can[Abort.Panic]:
            requires has(state, expert)
            state.experts[expert.number].arity

        # What an expert declares that it may do.
        def effects[@storage](state: CatalogState& @storage, expert: ExpertNumber) -> DeclaredEffects @storage can[Abort.Panic]:
            requires has(state, expert)
            entry: InstalledExpert = state.experts[expert.number]
            DeclaredEffects{known: entry.known, effects: state.effects[entry.first_effect:entry.first_effect + entry.effects]}

        # What the dearest way through an expert costs.
        def dearest(state: CatalogState&, expert: ExpertNumber) -> (calls: i64, funds: f64) can[Abort.Panic]:
            requires has(state, expert)
            (state.experts[expert.number].most_calls, state.experts[expert.number].most_funds)

        # Whether an expert, and all that it calls, declares that it has no effect.
        def is_pure(state: CatalogState&, expert: ExpertNumber) -> bool can[Abort.Panic]:
            requires has(state, expert)
            state.experts[expert.number].known and state.experts[expert.number].effects == 0

        # Whether an expert is granted all that it may do, or what it is not. Without a policy everything is granted.
        def grant(state: CatalogState&, expert: ExpertNumber, granted: DeclaredEffects) -> EffectGrant can[Abort.Panic]:
            requires has(state, expert)
            return EffectGrant.Granted if not granted.known
            return EffectGrant.Unknown if not state.experts[expert.number].known
            for needed in effects(state, expert).effects:
                return EffectGrant.Refused(needed) if not (any allowed in granted.effects where allowed.number == needed.number)
            EffectGrant.Granted

        # The experts that stand for these once some give way to others: composites that call one of them, however deep, are
        # installed anew, and the earlier ones stay as they are. An error leaves some of the new ones, for `forgotten`.
        def changed(state: mutable CatalogState&, experts: view[ExpertNumber], changes: view[ExpertChange]) -> darray[ExpertNumber] error[CatalogError] can[Memory.Allocate, Abort.Panic]:
            for expert in experts:
                raise CatalogError.Unknown(expert) if not has(state, expert)
            standing: mutable darray[ExpertNumber] = try standing_for(state, changes)
            # A composite calls only experts that were installed before it.
            for expert, is_wanted in reached(state, experts, standing[:]).enumerate() |state, standing|:
                if is_wanted and standing[expert].number == expert.i64() and (any called in calls_of(state, expert) where standing[called].number != called):
                    standing[expert] <- try remade(state, expert, standing[:])
            [standing[expert.number] for expert in experts]

        def mark(state: CatalogState&) -> CatalogMark can[Memory.Allocate]:
            CatalogMark{experts: state.experts.count, steps: state.steps.count, called: state.called.clone()}

        # Forgets the composites that `changed` installed since.
        def forgotten(state: mutable CatalogState&, mark: CatalogMark&) -> void can[Memory.Allocate, Abort.Panic]:
            state.experts.resize(mark.experts)
            state.steps.resize(mark.steps)
            state.called <- mark.called.clone()
