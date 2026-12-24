"""
Where refined values go in a plan, and what that does to the rates of its experts (THEORY §29.7).

A rate that was measured on values of a type says nothing of those that are of a narrower one. So one rule holds: an expert that
receives a refined value, by whatever way, is charged a rate that is vouched for on such values, or nothing bounds the plan. The
walk follows each value from where it is made: through refinements, into the routes of packages and out of them, through what they
require, and into sequences and their elements. The same part of a plan is a step of its own for each way that its values came.

What the walk cannot follow has an unknown origin, which nobody can vouch for, and a form that it does not know has an unknown
charge as well. Values that an expert makes are taken to be such as the rates were measured on.
"""
include "std:collections.elisa"
include "./step_risks.elisa.inc"

# What a value is beside the type that it goes by.
enum ValueOrigin:
    # Made as a value of this type.
    AsTyped
    # Made as one of a narrower type and refined since.
    Narrower(type: i64)
    Unknown

const enum PartForm of i64:
    # Something that the plan is given, or that the slot, the package or the map around it hands on.
    Given
    # Passes its input on under a wider type.
    Refinement
    Expert
    # An expert that is a route of others, which it asks.
    Package
    # Stands in a package for what fills one of its slots.
    Requirement
    # Runs a route on every element of its input.
    Map
    # Any other.
    Unknown

struct SlotFilling:
    node: i64
    # How often it is asked: so many times, and so many for each element.
    fixed: f64
    per_element: f64

# A part of a plan. Parts that it takes from lie before it.
struct PlanPart:
    form: PartForm
    # The number of an expert, or -1 for one that has no rate.
    expert: i64
    inputs: darray[i64]
    slots: darray[SlotFilling]
    # What a package or a map runs, or -1.
    route: i64
    # Whether it is known how often each slot is asked.
    counted: bool

# What whoever has the plan knows of it. Types are numbers that it gives.
effect PlanTypes:
    # The type that a part gives its value under.
    def type_of(node: i64) -> i64
    # The type of the elements of a type of sequences, or null for any other type.
    def element_of(type: i64) -> i64?
    def sequence_of(type: i64) -> i64
    # Which input of a package, or of one of its slots or an expert's, a given value is. `slot` is -1 for a package itself.
    def given_place(given: i64, owner: i64, slot: i64) -> i64?
    # Which slot of a package a requirement stands for.
    def slot_place(requirement: i64, package: i64) -> i64?
    # What the rate of an expert is taken times where its inputs were made as values of these types, or null where nobody
    # vouches for that.
    def certificate(node: i64, types: view[i64]) -> f64?

enum ColumnSubject:
    Expert(number: i64)
    # The charge of an earlier step.
    Step(step: i64)

# What a column of rates is for, and what it is taken times.
struct RateColumn:
    subject: ColumnSubject
    factor: f64

struct FlowCharges:
    table: ChargeTable
    columns: darray[RateColumn]
    # The part of the plan that each step is.
    nodes: darray[i64]

module PlanFlow:
    private:
        # What the given values of a part of a plan are.
        struct FlowContext:
            # Whether any of them may be other than its type says. Without that the others say nothing.
            refined: bool
            # Of each value, or none where none is known.
            origins: darray[ValueOrigin]
            # The part whose inputs they are, and which slot of it, or -1.
            owner: i64
            slot: i64
            # The number of the package around, or -1.
            frame: i64

        struct PlacedFilling:
            slot: i64
            step: i64

        # A package at work, whose requirements are what its slots are filled with there.
        struct PackageFrame:
            node: i64
            context: i64
            fillings: mutable darray[PlacedFilling]

        # A part in a context, and the slot that it fills there where a requirement stands for it, or -1.
        struct PlacedPart:
            node: i64
            context: i64
            slot: i64

        # A part on its way into the table: opened, after its inputs, and after what else it runs, which is found out once.
        struct PartVisit:
            node: i64
            context: i64
            stage: i64
            runs: darray[PlacedPart]

        # A part in a context, and what its value is.
        struct FlowStep:
            node: i64
            origin: ValueOrigin
            # The steps that it takes from, those that it asks beside, and what it is charged itself as `ChargeTable` has it.
            inputs: darray[i64]
            slots: darray[SlotFilling]
            source: i64

        struct FlowWalk:
            steps: mutable darray[FlowStep]
            columns: mutable darray[RateColumn]
            # The step of each part in each context.
            places: mutable dict[NumberPair, i64]
            contexts: mutable darray[FlowContext]
            frames: mutable darray[PackageFrame]
            # Numbers of lists of numbers, each that of the list before its last number, and that one.
            lists: mutable dict[NumberPair, i64]
            context_numbers: mutable dict[i64, i64]
            frame_numbers: mutable dict[i64, i64]

        def list_number(walk: mutable FlowWalk&, numbers: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            for number in numbers |walk, list: i64 = -1| -> list:
                list <- longer_list(walk, NumberPair{first: list, second: number})

        def longer_list(walk: mutable FlowWalk&, list: NumberPair) -> i64 can[Memory.Allocate, Abort.Panic]:
            number: i64 = get walk.lists[list] else walk.lists.count.i64()
            walk.lists.put(list, number) if number == walk.lists.count.i64()
            number

        def origin_code(origin: ValueOrigin) -> i64:
            match origin:
                ValueOrigin.AsTyped: -1
                ValueOrigin.Unknown: -2
                ValueOrigin.Narrower(type): type

        def is_typed(origin: ValueOrigin) -> bool:
            origin is ValueOrigin.AsTyped

        # The number of a context. Where no value is refined, nothing but the package around makes a difference.
        def context_of(walk: mutable FlowWalk&, refined: bool, origins: view[ValueOrigin], owner: i64, slot: i64, frame: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            list: i64 = list_number(walk, context_key(refined, origins, owner, slot, frame)[:])
            if (get walk.context_numbers[list] else -1) < 0:
                walk.context_numbers.put(list, walk.contexts.count.i64())
                walk.contexts.push(FlowContext{refined: refined, origins: [origin for origin in origins], owner: owner, slot: slot, frame: frame})
            get walk.context_numbers[list] else panic("a context has a number")

        def context_key(refined: bool, origins: view[ValueOrigin], owner: i64, slot: i64, frame: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            key: mutable darray[i64] = [frame]
            if refined:
                key.extend([owner, slot][:])
                key.extend([origin_code(origin) for origin in origins][:])
            key

        # A context whose values are what their types say.
        def typed_context(walk: mutable FlowWalk&, frame: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            nothing: ValueOrigin[1] = [ValueOrigin.AsTyped]
            context_of(walk, false, nothing[0:0], -1, -1, frame)

        def values_context(walk: mutable FlowWalk&, origins: view[ValueOrigin], owner: i64, slot: i64, frame: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            context_of(walk, is_refined(origins), origins, owner, slot, frame)

        def is_refined(origins: view[ValueOrigin]) -> bool:
            any origin in origins where not is_typed(origin)

        # The number of a package at work in a context, or -1 for one without slots, whose surroundings make no difference to it.
        # A package that is fed refined values works a second time on such as its rate was measured on.
        def frame_of(walk: mutable FlowWalk&, node: PlanPart&, visit: PartVisit, measured: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if node.slots.count == 0
            list: i64 = list_number(walk, [visit.node, visit.context, 1 if measured else 0][:])
            if (get walk.frame_numbers[list] else -1) < 0:
                walk.frame_numbers.put(list, walk.frames.count.i64())
                walk.frames.push(PackageFrame{node: visit.node, context: visit.context, fillings: []})
            get walk.frame_numbers[list] else panic("a package at work has a number")

        def step_of(walk: FlowWalk&, node: i64, context: i64) -> i64 can[Abort.Panic]:
            get walk.places[NumberPair{first: node, second: context}] else panic("a part is reached after what it takes from")

        def fed(walk: FlowWalk&, node: PlanPart&, context: i64) -> darray[ValueOrigin] can[Memory.Allocate, Abort.Panic]:
            [walk.steps[step_of(walk, input, context)].origin for input in node.inputs]

        def element_origin(sequence: ValueOrigin) -> ValueOrigin can[PlanTypes]:
            match sequence:
                ValueOrigin.AsTyped: ValueOrigin.AsTyped
                ValueOrigin.Unknown: ValueOrigin.Unknown
                ValueOrigin.Narrower(type):
                    element: i64 = get PlanTypes.element_of(type) else return ValueOrigin.Unknown
                    ValueOrigin.Narrower(element)

        def sequence_origin(element: ValueOrigin) -> ValueOrigin can[PlanTypes]:
            match element:
                ValueOrigin.AsTyped: ValueOrigin.AsTyped
                ValueOrigin.Unknown: ValueOrigin.Unknown
                ValueOrigin.Narrower(type): ValueOrigin.Narrower(PlanTypes.sequence_of(type))

        # What else a part runs once its inputs are known, each in the context that it runs in.
        def inner_parts(walk: mutable FlowWalk&, nodes: view[PlanPart], visit: PartVisit) -> darray[PlacedPart] can[PlanTypes, Memory.Allocate, Abort.Panic]:
            node: PlanPart& = &nodes[visit.node]
            match node.form:
                PartForm.Map: [placed(node.route, element_context(walk, node, visit))]
                PartForm.Package: package_parts(walk, node, visit)
                PartForm.Expert: filling_parts(walk, node, visit)
                PartForm.Requirement: required_parts(walk, nodes, visit)
                _: []

        def placed(node: i64, context: i64) -> PlacedPart:
            PlacedPart{node: node, context: context, slot: -1}

        def element_context(walk: mutable FlowWalk&, node: PlanPart&, visit: PartVisit) -> i64 can[PlanTypes, Memory.Allocate, Abort.Panic]:
            elements: darray[ValueOrigin] = [element_origin(sequence) for sequence in fed(walk, node, visit.context)]
            values_context(walk, elements[:], visit.node, -1, walk.contexts[visit.context].frame)

        # Its route on what it is fed, and where that is refined also on such values as its rate was measured on.
        def package_parts(walk: mutable FlowWalk&, node: PlanPart&, visit: PartVisit) -> darray[PlacedPart] can[Memory.Allocate, Abort.Panic]:
            origins: darray[ValueOrigin] = fed(walk, node, visit.context)
            here: PlacedPart = placed(node.route, values_context(walk, origins[:], visit.node, -1, frame_of(walk, node, visit, false)))
            [here, placed(node.route, typed_context(walk, frame_of(walk, node, visit, true)))] if is_refined(origins[:]) else [here]

        # What fills an expert's slots. An expert that is fed refined values may hand on what it got, and nobody sees which.
        def filling_parts(walk: mutable FlowWalk&, node: PlanPart&, visit: PartVisit) -> darray[PlacedPart] can[Memory.Allocate, Abort.Panic]:
            refined: bool = is_refined(fed(walk, node, visit.context)[:])
            nothing: ValueOrigin[1] = [ValueOrigin.Unknown]
            for slot, filling in node.slots.enumerate() |walk, parts: mutable darray[PlacedPart] = []| -> parts:
                parts.push(placed(filling.node, context_of(walk, refined, nothing[0:0], visit.node, slot.i64(), walk.contexts[visit.context].frame)))

        # What a requirement stands for: the filling of its package's slot, where the package was applied. None where that is
        # not known.
        def required_parts(walk: mutable FlowWalk&, nodes: view[PlanPart], visit: PartVisit) -> darray[PlacedPart] can[PlanTypes, Memory.Allocate, Abort.Panic]:
            place: i64 = required_slot(walk, nodes, visit)
            return [] if place < 0
            package, around =
                frame: i64 = walk.contexts[visit.context].frame
                (walk.frames[frame].node, walk.contexts[walk.frames[frame].context].frame)
            context: i64 = values_context(walk, fed(walk, &nodes[visit.node], visit.context)[:], package, place, around)
            [PlacedPart{node: nodes[package].slots[place].node, context: context, slot: place}]

        # The slot of the package around that a requirement stands for, or -1.
        def required_slot(walk: FlowWalk&, nodes: view[PlanPart], visit: PartVisit) -> i64 can[PlanTypes, Abort.Panic]:
            frame: i64 = walk.contexts[visit.context].frame
            return -1 if frame < 0
            place: i64 = get PlanTypes.slot_place(visit.node, walk.frames[frame].node) else return -1
            place if place < nodes[walk.frames[frame].node].slots.count.i64() else -1

        # What a given value is in its context.
        def given_origin(walk: FlowWalk&, nodes: view[PlanPart], visit: PartVisit) -> ValueOrigin can[PlanTypes, Abort.Panic]:
            context: FlowContext& = &walk.contexts[visit.context]
            return ValueOrigin.AsTyped if not context.refined
            place: i64 =
                if nodes[context.owner].form == PartForm.Map:
                    0
                else:
                    get PlanTypes.given_place(visit.node, context.owner, context.slot) else return ValueOrigin.Unknown
            context.origins[place] if place >= 0 and place < context.origins.count.i64() else ValueOrigin.Unknown

        # The charge of an expert or a package that is fed these values, as `ChargeTable` has it. `subject` is what is charged for
        # such as the rate was measured on.
        def charged(walk: mutable FlowWalk&, node: PlanPart&, visit: PartVisit, subject: ColumnSubject) -> i64 can[PlanTypes, Memory.Allocate, Abort.Panic]:
            walk.columns.push(RateColumn{subject: subject, factor: get factor_of(walk, node, visit) else return -2})
            -2 - walk.columns.count.i64()

        # What a rate is taken times on what a part is fed, or null where nobody vouches for that.
        def factor_of(walk: FlowWalk&, node: PlanPart&, visit: PartVisit) -> f64? can[PlanTypes, Memory.Allocate, Abort.Panic]:
            types: darray[i64] =
                origins: darray[ValueOrigin] = fed(walk, node, visit.context)
                return 1.0 if not is_refined(origins[:])
                return null if any origin in origins where origin is ValueOrigin.Unknown
                [made_type(origin, node.inputs[input]) for input, origin in origins.enumerate()]
            PlanTypes.certificate(visit.node, types[:])

        def made_type(origin: ValueOrigin, input: i64) -> i64 can[PlanTypes]:
            match origin:
                ValueOrigin.Narrower(type): type
                _: PlanTypes.type_of(input)

        # What a part gives, in this context. `parts` is what else it ran.
        def given_by(walk: FlowWalk&, nodes: view[PlanPart], visit: PartVisit, parts: view[PlacedPart]) -> ValueOrigin can[PlanTypes, Abort.Panic]:
            match nodes[visit.node].form:
                PartForm.Given: given_origin(walk, nodes, visit)
                PartForm.Refinement:
                    input: i64 = nodes[visit.node].inputs[0]
                    before: ValueOrigin = walk.steps[step_of(walk, input, visit.context)].origin
                    ValueOrigin.Narrower(PlanTypes.type_of(input)) if is_typed(before) else before
                PartForm.Expert: ValueOrigin.AsTyped
                PartForm.Package: part_origin(walk, parts[0])
                PartForm.Requirement: ValueOrigin.Unknown if parts.len == 0 else part_origin(walk, parts[0])
                PartForm.Map: sequence_origin(part_origin(walk, parts[0]))
                PartForm.Unknown: ValueOrigin.Unknown

        def part_origin(walk: FlowWalk&, part: PlacedPart) -> ValueOrigin can[Abort.Panic]:
            walk.steps[step_of(walk, part.node, part.context)].origin

        # Adds the step of a part, after all that it runs.
        def add_step(walk: mutable FlowWalk&, nodes: view[PlanPart], visit: PartVisit) -> void can[PlanTypes, Memory.Allocate, Abort.Panic]:
            step: FlowStep = |walk|
                FlowStep{
                    node: visit.node,
                    origin: given_by(walk, nodes, visit, visit.runs[:]),
                    inputs: [step_of(walk, input, visit.context) for input in nodes[visit.node].inputs],
                    slots: asked_beside(walk, nodes, visit, visit.runs[:]),
                    source: source_of(walk, nodes, visit, visit.runs[:])}
            walk.places.put(NumberPair{first: visit.node, second: visit.context}, walk.steps.count.i64())
            walk.steps.push(step)

        # What a part asks beside its inputs, by its steps. A slot of a package that is asked in several contexts is charged in
        # each as often as it is asked in all.
        def asked_beside(walk: mutable FlowWalk&, nodes: view[PlanPart], visit: PartVisit, parts: view[PlacedPart]) -> darray[SlotFilling] can[PlanTypes, Memory.Allocate, Abort.Panic]:
            node: PlanPart& = &nodes[visit.node]
            match node.form:
                PartForm.Map: [SlotFilling{node: step_of(walk, parts[0].node, parts[0].context), fixed: 0.0, per_element: 1.0}]
                PartForm.Expert: [asked_as(filling, step_of(walk, parts[slot].node, parts[slot].context)) for slot, filling in node.slots.enumerate()]
                PartForm.Package: package_fillings(walk, node, walk.contexts[parts[0].context].frame)
                PartForm.Requirement:
                    note_filling(walk, visit, parts[0]) if parts.len > 0
                    []
                _: []

        def asked_as(filling: SlotFilling, step: i64) -> SlotFilling:
            SlotFilling{node: step, fixed: filling.fixed, per_element: filling.per_element}

        def package_fillings(walk: FlowWalk&, node: PlanPart&, frame: i64) -> darray[SlotFilling] can[Memory.Allocate, Abort.Panic]:
            return [] if frame < 0
            [asked_as(node.slots[filling.slot], filling.step) for filling in walk.frames[frame].fillings]

        # Notes in which step the filling that a requirement stands for runs.
        def note_filling(walk: mutable FlowWalk&, visit: PartVisit, part: PlacedPart) -> void can[Memory.Allocate, Abort.Panic]:
            placed: PlacedFilling = PlacedFilling{slot: part.slot, step: step_of(walk, part.node, part.context)}
            frame: i64 = walk.contexts[visit.context].frame
            if not (any filling in walk.frames[frame].fillings where filling.slot == placed.slot and filling.step == placed.step):
                walk.frames[frame].fillings.push(placed)

        # What a part is charged itself, as `ChargeTable` has it.
        def source_of(walk: mutable FlowWalk&, nodes: view[PlanPart], visit: PartVisit, parts: view[PlacedPart]) -> i64 can[PlanTypes, Memory.Allocate, Abort.Panic]:
            node: PlanPart& = &nodes[visit.node]
            return -2 if not node.counted
            match node.form:
                PartForm.Expert: expert_source(walk, node, visit, parts)
                PartForm.Package:
                    # The last part is its route on such values as its rate was measured on.
                    route: i64 = step_of(walk, parts[parts.len - 1].node, parts[parts.len - 1].context)
                    route if parts.len == 1 else charged(walk, node, visit, ColumnSubject.Step(route))
                PartForm.Unknown: -2
                _: -1

        # A slot gives values to its expert too, and no certificate speaks of those.
        def expert_source(walk: mutable FlowWalk&, node: PlanPart&, visit: PartVisit, parts: view[PlacedPart]) -> i64 can[PlanTypes, Memory.Allocate, Abort.Panic]:
            if node.expert < 0 or (any part in parts where not is_typed(part_origin(walk, part))):
                -2
            else:
                charged(walk, node, visit, ColumnSubject.Expert(node.expert))

        def is_reached(walk: FlowWalk&, visit: PartVisit) -> bool can[Abort.Panic]:
            (get walk.places[NumberPair{first: visit.node, second: visit.context}] else -1) >= 0

        # Goes on with a part, and gives what is to be visited then, the last first.
        def followed(walk: mutable FlowWalk&, nodes: view[PlanPart], visit: PartVisit) -> darray[PartVisit] can[PlanTypes, Memory.Allocate, Abort.Panic]:
            if visit.stage == 2:
                add_step(walk, nodes, visit)
                []
            elif visit.stage == 1:
                with_later(visit, inner_parts(walk, nodes, visit))
            elif is_reached(walk, visit):
                []
            else:
                with_later(visit, [placed(input, visit.context) for input in nodes[visit.node].inputs])

        # A part again, with what it runs then, and before it these.
        def with_later(visit: PartVisit, parts: darray[PlacedPart]) -> darray[PartVisit] can[Memory.Allocate, Abort.Panic]:
            visits: mutable darray[PartVisit] = [PartVisit{node: visit.node, context: visit.context, stage: visit.stage + 1, runs: [part for part in parts]}]
            visits.extend([opened(part) for part in parts][:])
            visits

        def opened(part: PlacedPart) -> PartVisit can[Memory.Allocate]:
            PartVisit{node: part.node, context: part.context, stage: 0, runs: []}

        # The steps of a walk as a table.
        def table_of(steps: view[FlowStep], nodes: view[PlanPart], columns: i64) -> ChargeTable can[Memory.Allocate, Abort.Panic]:
            for step in steps |table: ChargeTable = StepRisks::nothing_charged(columns)| -> table:
                for filling in step.slots |table|:
                    table <- StepRisks::with_input(table, filling.node, filling.fixed, filling.per_element)
                table <- StepRisks::ended(table, step.inputs[:], step.source, nodes[step.node].form == PartForm.Map)

    public:
        # The charges of a plan whose last part gives its answer, with a column for every expert that is asked on values of one
        # kind.
        def followed_charges(nodes: view[PlanPart]) -> FlowCharges can[PlanTypes, Memory.Allocate, Abort.Panic]:
            requires nodes.len > 0
            walk: mutable FlowWalk = FlowWalk{steps: [], columns: [], places: {}, contexts: [], frames: [], lists: {}, context_numbers: {}, frame_numbers: {}}
            _ = |walk|
                first: PartVisit = opened(placed(nodes.len.i64() - 1, typed_context(&walk, -1)))
                while waiting.count > 0 |walk, waiting: mutable darray[PartVisit] = [first]|:
                    visit: PartVisit = waiting.pop()
                    waiting.extend(followed(&walk, nodes, visit)[:])
            FlowCharges{table: table_of(walk.steps[:], nodes, walk.columns.count.i64()), columns: walk.columns, nodes: [step.node for step in walk.steps]}

        # The charges where every rate is taken to hold for what its expert gets: a step for each part, and a column for each of
        # so many experts.
        def plain_charges(nodes: view[PlanPart], experts: i64) -> ChargeTable can[Memory.Allocate, Abort.Panic]:
            for node in nodes |table: ChargeTable = StepRisks::nothing_charged(experts)| -> table:
                if node.form == PartForm.Map:
                    table <- StepRisks::with_input(table, node.route, 0.0, 1.0)
                elif node.counted:
                    for filling in node.slots |table|:
                        table <- StepRisks::with_input(table, filling.node, filling.fixed, filling.per_element)
                table <- StepRisks::ended(table, node.inputs[:], plain_source(node), node.form == PartForm.Map)

        # The rate of each column from those of the experts, which are `Unknown` where none is known. None that is taken times
        # something is above 1.
        def column_rates(charges: FlowCharges&, rates: view[f64], length: i64) -> darray[f64] error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            found: mutable darray[f64] = [StepRisks::Unknown for _ in charges.columns]
            _ = |found|
                for place, column in charges.columns.enumerate() |found|:
                    rate: f64 =
                        match column.subject:
                            ColumnSubject.Expert(number): rates[number]
                            ColumnSubject.Step(step): get (try StepRisks::charged_at(&charges.table, step, found[:], length)) else StepRisks::Unknown
                    found[place] <- rate if rate < 0.0 or column.factor == 1.0 else fmin(1.0, column.factor * rate)
            found

    private:
        def plain_source(node: PlanPart&) -> i64:
            return -2 if not node.counted
            match node.form:
                PartForm.Expert: -2 if node.expert < 0 else -3 - node.expert
                PartForm.Package: node.route
                PartForm.Unknown: -2
                _: -1
