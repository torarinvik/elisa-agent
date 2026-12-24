"""
Plans that a caller of a `Kernel` spells out step by step, where the planner finds others (THEORY §20.2). Each step has to fit
the types of those that it reads.
"""
include "../searches/contracts.elisa.inc"

error StepError:
    # This step reads one that does not stand before it, or a place that is none, or its types do not fit.
    Unfit(step: usize)
    # A map.
    Mapped(step: usize)
    Refused(reason: KernelError)

extend KernelLibrary:
    private:
        const Between: u8 = 32
        const ToOutput: sview = "-> "

        # The number for the whole plan among the parts that fill slots, which have those of their rows in `SlotInputs`.
        const WholePlan: i64 = -1

        # The types that an expert calls its slots with when it is asked so, or null where its contract does not fit.
        def called_with(state: mutable KernelState&, expert: ExpertNumber, asked: ExpertApplication) -> NumberRows? can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            return null if expert.number < 0 or expert.number >= state.experts.count.i64()
            types: mutable TypeTable = TypeTerms::empty()
            called: mutable NumberRows = |types|
                found: NumberRows? =
                    declared: Declaration =
                        text: darray[u8] =
                            described: ExpertManifest = manifest(state, expert)
                            Rules::written(&described.contract)
                        try Rules::read(&types, text[:]) else return null
                    try SearchContracts::slots_called(&types, &declared, asked) else return null
                get found else return null
            for place in 0..<called.values.count |state, called| -> called:
                called.values[place] <-
                    name: darray[u8] = TypeTerms::spelling(&types, called.values[place], types.spans[0:0])
                    type_number(state, name[:]) can Global{Read,Write}

        # What each step calls the slots of its expert with, once every step reads others of the right types that stand before it.
        def slots_of(state: mutable KernelState&, steps: view[Kernels::PlanStep]) -> SlotInputs error[StepError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for place, step in steps.enumerate() |state, slots: SlotInputs = SlotInputs{types: Rows::empty(), first: []}| -> slots:
                raise StepError.Unfit(place) if (any part in step.inputs where part < 0 or part >= place.i64()) or (any part in step.slots where part < 0 or part >= place.i64())
                slots.first.push(slots.types.ends.count.i64())
                match step.kind:
                    Kernels::StepKind.Map: raise StepError.Mapped(place)
                    Kernels::StepKind.Expert(expert):
                        _ = |state, slots|
                            inputs: darray[sview] = [steps[input].output for input in step.inputs]
                            filled: darray[sview] = [steps[part].output for part in step.slots]
                            called: NumberRows = get (called_with(state, expert, ExpertApplication{inputs: inputs[:], filled: filled[:], output: step.output}) can Global{Read,Write}) else raise StepError.Unfit(place)
                            for row in 0..<called.ends.count |slots|:
                                Rows::add(&slots.types, Rows::row(&called, row.i64()))
                    _: raise StepError.Unfit(place) if step.inputs.len > 0 or step.slots.count > 0

        # Whether the value that a step reads, if it reads one, is there and of its type in a part that is given these.
        def reads_right(types: view[i64], kind: Kernels::StepKind, output: i64) -> bool can[Abort.Panic]:
            match kind:
                Kernels::StepKind.Input: any known in types where known == output
                Kernels::StepKind.Required(place): place >= 0 and place < types.len.i64() and types[place] == output
                _: true

        def with_parts(parts: mutable darray[i64], more: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for part in more |parts| -> parts:
                parts.push(part) if not (any known in parts where known == part)

        # The first step that reads a value which the part it stands in is not given. The last step ends the whole plan, and what
        # fills a slot reads what the slot is called with. A step that nothing reads belongs to the whole plan.
        def misread(state: KernelState&, given: view[i64], steps: view[Kernels::PlanStep], slots: SlotInputs&) -> usize? can[Memory.Allocate, Abort.Panic]:
            for back in 1..=steps.len |parts: darray[darray[i64]] = [[] for _ in steps], wrong: usize? = null| -> wrong:
                _ = |parts, wrong|
                    place: usize = steps.len - back
                    own: darray[i64] = parts[place].clone() if parts[place].count > 0 else [WholePlan]
                    wrong <-
                        output: i64 = Places::of(&state.types, steps[place].output[:])
                        wrong if (all part in own where reads_right(given if part == WholePlan else Rows::row(&slots.types, part), steps[place].kind, output)) else place
                    for slot, filling in steps[place].slots.enumerate() |parts|:
                        parts[filling] <- with_parts(parts[filling].clone(), [slots.first[place] + slot.i64()][:])
                    for input in steps[place].inputs |parts|:
                        parts[input] <- with_parts(parts[input].clone(), own[:])

        # The place of an expert among those that the program has, a new one where it is not there.
        def program_place(numbers: mutable darray[ExpertNumber]&, expert: ExpertNumber) -> i64 can[Memory.Allocate]:
            for place, known in numbers.enumerate():
                return place.i64() if known.number == expert.number
            numbers.push(expert)
            numbers.count.i64() - 1

        # The columns of the steps, whose types have the kernel's numbers already.
        def program_of(state: KernelState&, steps: view[Kernels::PlanStep], slots: SlotInputs, numbers: mutable darray[ExpertNumber]&) -> PlanProgram can[Memory.Allocate, Abort.Panic]:
            for step in steps |numbers, nodes: darray[i64] = [], links: darray[i64] = []| -> PlanProgram{nodes: nodes, links: links, slots: slots, rules: [], root: steps.len.i64() - 1}:
                kind, detail = match step.kind:
                    Kernels::StepKind.Expert(expert): (2, program_place(numbers, expert))
                    Kernels::StepKind.Input: (0, -1)
                    Kernels::StepKind.Required(place): (0, place)
                    _: panic("a step was checked before")
                nodes.extend([kind, Places::of(&state.types, step.output[:]), detail, links.count.i64(), step.inputs.len.i64(), step.slots.count.i64()][:])
                links.extend(step.inputs)
                links.extend(step.slots[:])

    public:
        # The contract of an expert, or of one application of it, as a line of text.
        def contract_line(inputs: view[sview], output: sview) -> darray[u8] can[Memory.Allocate]:
            line: mutable darray[u8] =
                for input in inputs |line: darray[u8] = []| -> line:
                    line.extend(input[:])
                    line.push(Between)
            line.extend(ToOutput[:])
            line.extend(output[:])
            line

        # The contract that an expert without slots declares.
        def contract_text(state: KernelState&, expert: ExpertNumber) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            contract: ManifestContract = manifest(state, expert).contract
            contract_line(contract.inputs[:], contract.output)

        # `identity@version`.
        def reference(state: KernelState&, expert: ExpertNumber) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            described: ExpertManifest = manifest(state, expert)
            reference_of(&described)

        # The path of an expert's library, ended by a zero byte.
        def library_path(state: KernelState&, expert: ExpertNumber) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for byte in state.ports.paths[state.ports.path_starts[expert.number]:] |path: darray[u8] = []| -> path:
                path.push(byte)
                break if byte == 0

        # Keeps the plan that these steps are, from values of the types `given`. Experts that ask others are answered as in a
        # plan of the scope.
        def composed(state: mutable KernelState&, scope: i64, given: view[sview], steps: view[Kernels::PlanStep]) -> Kernels::PlanNumber error[StepError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            requires has_scope(state, scope) and steps.len > 0
            _ = |state|
                types: darray[sview] = [given[place] if place < given.len else steps[place - given.len].output for place in 0..<given.len + steps.len]
                catch (terms_of(state, scope, types[:]) can Global{Read,Write}):
                    _: pass
                    error reason: raise StepError.Refused(reason)
                for name in types |state|:
                    _ = type_number(state, name[:]) can Global{Read,Write}
            _ = |state|
                slots: SlotInputs = try (slots_of(state, steps) can Global{Read,Write})
                _ =
                    kinds: darray[i64] = [Places::of(&state.types, name[:]) for name in given]
                    raise StepError.Unfit(place) if misread(state, kinds[:], steps, &slots) is place
                numbers: mutable darray[ExpertNumber] = []
                program: PlanProgram = program_of(state, steps, slots, &numbers)
                nobody: i64[1] = [0]
                answers: darray[i64] = |state|
                    catch (answers_of(state, scope, numbers[:], nobody[0:0]) can Global{Read,Write}):
                        answers: answers
                        error reason: raise StepError.Refused(reason)
                state.plans.push(plan_of(state, program, numbers, answers))
            Kernels::PlanNumber{number: state.plans.count.i64() - 1}
