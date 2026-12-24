"""
Plans that a caller of a `Kernel` spells out step by step, where the planner finds others (THEORY §20.2). Each step has to fit
the types of those that it reads.
"""
include "../searches/contracts.elisa.inc"

error StepError:
    # This step reads one that does not stand before it, or a place that is none, or its types do not fit.
    Unfit(step: usize)
    # A map, or a value that only the part within a map has.
    Mapped(step: usize)
    Refused(reason: KernelError)

extend KernelLibrary:
    private:
        const Between: u8 = 32
        const ToOutput: sview = "-> "

        # Whether the expert, applied to these types, may give this one.
        def applies(state: KernelState&, expert: ExpertNumber, inputs: view[sview], output: sview) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if expert.number < 0 or expert.number >= state.experts.count.i64()
            declared: darray[u8] =
                return false if manifest(state, expert).contract.slots.count > 0
                contract_text(state, expert)
            wanted: darray[u8] = contract_line(inputs, output)
            catch SearchContracts::is_instance(declared[:], wanted[:]):
                fits: fits
                error _: false

        def step_fits(state: KernelState&, given: view[sview], steps: view[Kernels::PlanStep], place: usize) -> void error[StepError] can[Memory.Allocate, Abort.Panic]:
            step: Kernels::PlanStep = steps[place]
            raise StepError.Unfit(place) if step.slots.count > 0 or (any input in step.inputs where input < 0 or input >= place.i64())
            match step.kind:
                Kernels::StepKind.Required(number):
                    raise StepError.Unfit(place) if step.inputs.len > 0 or number < 0 or number >= given.len.i64()
                    raise StepError.Unfit(place) if given[number] != step.output
                Kernels::StepKind.Expert(expert):
                    inputs: darray[sview] = [steps[input].output for input in step.inputs]
                    raise StepError.Unfit(place) if not applies(state, expert, inputs[:], step.output)
                _: raise StepError.Mapped(place)

        # The place of an expert among those that the program has, a new one where it is not there.
        def program_place(numbers: mutable darray[ExpertNumber]&, expert: ExpertNumber) -> i64 can[Memory.Allocate]:
            for place, known in numbers.enumerate():
                return place.i64() if known.number == expert.number
            numbers.push(expert)
            numbers.count.i64() - 1

        # The columns of the steps, whose types have the kernel's numbers already.
        def program_of(state: KernelState&, steps: view[Kernels::PlanStep], numbers: mutable darray[ExpertNumber]&) -> PlanProgram can[Memory.Allocate, Abort.Panic]:
            for step in steps |numbers, nodes: darray[i64] = [], links: darray[i64] = []| -> PlanProgram{nodes: nodes, links: links, slots: SlotInputs{types: Rows::empty(), first: [0 for _ in steps]}, rules: [], root: steps.len.i64() - 1}:
                kind, detail = match step.kind:
                    Kernels::StepKind.Expert(expert): (2, program_place(numbers, expert))
                    Kernels::StepKind.Required(place): (0, place)
                    _: panic("a step was checked before")
                nodes.extend([kind, Places::of(&state.types, step.output[:]), detail, links.count.i64(), step.inputs.len.i64(), 0][:])
                links.extend(step.inputs)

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
            for place in 0..<steps.len:
                try step_fits(state, given, steps, place)
            _ = |state|
                numbers: mutable darray[ExpertNumber] = []
                program: PlanProgram = program_of(state, steps, &numbers)
                nobody: i64[1] = [0]
                answers: darray[i64] = |state|
                    catch (answers_of(state, scope, numbers[:], nobody[0:0]) can Global{Read,Write}):
                        answers: answers
                        error reason: raise StepError.Refused(reason)
                state.plans.push(KernelPlans::of(program, numbers, answers, state.experts[:], state.plans[:]))
            Kernels::PlanNumber{number: state.plans.count.i64() - 1}
