"""
What Python holds of a kernel of experts in libraries, of learned programs and of learned models. Texts come one after another,
each ending at its number, and what may be missing comes back without bytes, which no value is.
"""
include "../public/learned/programs.elisa"
include "../public/learned/models.elisa"
include "../public/planning/composed_plans.elisa"

# Why nothing came of a call, as Python raises it.
error LearnedRefusal:
    # A library cannot be opened, does not describe itself as it has to, or broke its contract.
    Library
    # A type is not in canonical form.
    Type
    # No installed experts lead from what is given to what is wanted, or none has the name.
    Unreachable
    # The allowance ran out, or a limit is below what it may be.
    Allowance
    # An expert had no answer.
    Abstained
    # An expert failed or did what it had not declared.
    Failed
    # What is installed cannot be run so.
    Unsupported
    # Cases do not end one after another, or have other values than a learner reads.
    Cases
    # Works do not fit one another, or a program does not fit the kernel's experts.
    Unsound
    Certification
    # The bytes are not those that were saved.
    Damaged

struct ReadyModel:
    memory: owned region
    model: OpenModel @memory

struct LearningDecisions:
    memory: owned region
    acquirer: mutable CertifiedAcquirer @memory

# A learner of models by its place in `ModelLearner`, and its limits in the order in which that names them. A degree is the
# highest, and all below it are tried. They come as four numbers for each learner, and the tolerances beside them.
struct LearnerRow:
    kind: i64
    first: i64
    second: i64
    third: i64
    tolerance: f64

struct SearchRow:
    candidates: i64
    within: f64
    middle: bool

struct AllowedRow:
    # Below nought for no limit.
    calls: i64
    funds: f64

# An expert that was installed, and the plan that asks it and no other.
struct InstalledRow:
    expert: i64
    plan: i64

struct AnswerRow:
    bytes: darray[u8]
    confidence: f64
    calls: i64
    cost: f64

# What came of a decision. Without bytes it was refused, and `reason` is a `RefusalReason`.
struct DecisionRow:
    image: darray[u8]
    reason: i64
    # The first case that the decision did not draw.
    position: i64

struct ProgramRow:
    given: darray[darray[u8]]
    experts: darray[darray[u8]]
    output: darray[u8]

module LearnedRefusals:
    public:
        def of_kernel(reason: KernelError) -> LearnedRefusal:
            match reason:
                KernelError.Manifest(_): LearnedRefusal.Library
                KernelError.Release: LearnedRefusal.Library
                KernelError.Type(_): LearnedRefusal.Type
                KernelError.Unreachable(_): LearnedRefusal.Unreachable
                KernelError.Unknown: LearnedRefusal.Unreachable
                KernelError.Search: LearnedRefusal.Allowance
                KernelError.Allowance: LearnedRefusal.Allowance
                KernelError.Calls: LearnedRefusal.Allowance
                KernelError.Funds: LearnedRefusal.Allowance
                KernelError.Limited(_): LearnedRefusal.Allowance
                KernelError.Unavailable(_): LearnedRefusal.Library
                KernelError.Untried(_, _): LearnedRefusal.Library
                KernelError.Abstained(_): LearnedRefusal.Abstained
                KernelError.Failed(_): LearnedRefusal.Failed
                KernelError.Undeclared(_): LearnedRefusal.Failed
                _: LearnedRefusal.Unsupported

        def of_model(reason: ModelError) -> LearnedRefusal:
            match reason:
                ModelError.Cases: LearnedRefusal.Cases
                ModelError.Limits: LearnedRefusal.Allowance
                ModelError.Learner(_, _): LearnedRefusal.Cases
                ModelError.Unsound: LearnedRefusal.Unsound
                ModelError.Kernel(cause): of_kernel(cause)
                ModelError.Certification(_): LearnedRefusal.Certification
                ModelError.Damaged: LearnedRefusal.Damaged

        def of_program(reason: ProgramError) -> LearnedRefusal:
            match reason:
                ProgramError.Goal: LearnedRefusal.Type
                ProgramError.Cases: LearnedRefusal.Cases
                ProgramError.Limits: LearnedRefusal.Allowance
                ProgramError.Library: LearnedRefusal.Library
                ProgramError.Missing(_): LearnedRefusal.Unreachable
                ProgramError.Kernel(cause): of_kernel(cause)
                ProgramError.Unfit(_): LearnedRefusal.Unsound
                ProgramError.Certification(_): LearnedRefusal.Certification
                ProgramError.Damaged: LearnedRefusal.Damaged

module PythonTexts:
    public:
        # The texts that end at these places.
        def parted[@storage](texts: view[u8] @storage, ends: view[i64]) -> darray[view[u8]] @storage error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            for end in ends |parts: darray[view[u8]] = [], start: i64 = 0| -> parts:
                raise LearnedRefusal.Cases if end < start or end > texts.len.i64()
                parts.push(texts[start:end])
                start <- end

        def named[@storage](texts: view[u8] @storage, ends: view[i64]) -> darray[sview] @storage error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            [part.sview() for part in try parted(texts, ends)]

module PythonKernels:
    public:
        def opened(depth: i64, answer_bytes: i64) -> Kernel can[Memory.Allocate, Abort.Panic]:
            Kernels::opened(Kernels::KernelTerms{depth: depth, answer_bytes: answer_bytes})

        # Adds the expert of a library, whose path ends with a zero byte.
        def install(kernel: mutable Kernel&, path: view[u8]) -> i64 error[LearnedRefusal] can[Memory{Allocate,Release}, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            raise LearnedRefusal.Library if path.len == 0 or path[path.len - 1] != 0
            catch (Kernels::install_library(kernel, (&path[0]).cast[cstr]) can Global{Read,Write}):
                expert: expert.number
                error reason: raise LearnedRefusals::of_kernel(reason)

        # The answer to a goal on these values, with the plan that the kernel finds.
        def answer(kernel: mutable Kernel&, types: view[u8], type_ends: view[i64], values: view[u8], value_ends: view[i64], output: view[u8], allowed: AllowedRow) -> AnswerRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            names: darray[sview] = try PythonTexts::named(types, type_ends)
            _ = try PythonTexts::parted(values, value_ends)
            raise LearnedRefusal.Cases if names.count != value_ends.len
            plan: Kernels::PlanNumber = |kernel|
                nothing: i64[1] = [0]
                catch (Kernels::plan(kernel, Kernels::Goal{inputs: names[:], output: output.sview(), required: nothing[0:0]}) can Global{Read,Write}):
                    plan: get plan else raise LearnedRefusal.Unreachable
                    error reason: raise LearnedRefusals::of_kernel(reason)
            try (run(kernel, plan, names[:], values, value_ends, allowed) can Global{Read,Write})

        # The answer of a plan to values of the types that it takes.
        def ask(kernel: Kernel&, plan: i64, values: view[u8], value_ends: view[i64], allowed: AllowedRow) -> AnswerRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            _ = try PythonTexts::parted(values, value_ends)
            names: darray[sview] =
                catch Kernels::steps(kernel, Kernels::PlanNumber{number: plan}):
                    steps: [step.output for step in steps if step.kind is Kernels::StepKind.Required(_)]
                    error reason: raise LearnedRefusals::of_kernel(reason)
            raise LearnedRefusal.Cases if names.count != value_ends.len
            try (run(kernel, Kernels::PlanNumber{number: plan}, names[:], values, value_ends, allowed) can Global{Read,Write})

    private:
        def run(kernel: Kernel&, plan: Kernels::PlanNumber, names: view[sview], values: view[u8], value_ends: view[i64], allowed: AllowedRow) -> AnswerRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            given: darray[Kernels::Value] = [Kernels::Value{type_name: name, bytes: values[(value_ends[place - 1] if place > 0 else 0):value_ends[place]]} for place, name in names.enumerate()]
            allowance: Allowance = Allowance{calls: allowed.calls if allowed.calls >= 0 else null, funds: allowed.funds if allowed.funds >= 0.0 else null}
            match (Kernels::attempt(kernel, plan, given[:], allowance) can Global{Read,Write}):
                Kernels::Attempt.Answered(answer): AnswerRow{bytes: answer.bytes.clone(), confidence: answer.confidence, calls: answer.calls, cost: answer.cost}
                Kernels::Attempt.Stopped(reason, _, _): raise LearnedRefusals::of_kernel(reason)

module PythonPrograms:
    public:
        def learned(kernel: mutable Kernel&, decisions: mutable LearningDecisions&, types: view[u8], type_ends: view[i64], output: view[u8], values: view[u8], ends: view[i64], position: i64, search: view[i64]) -> DecisionRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            raise LearnedRefusal.Allowance if search.len != 5
            names: darray[sview] = try PythonTexts::named(types, type_ends)
            cases: mutable LearningCases = LearningCases{values: values, ends: ends, position: position}
            terms: ProgramSearch = ProgramSearch{largest: search[0], work: search[1], depth: search[2], expansions: search[3], value_bytes: search[4]}
            outcome: LearningOutcome = |kernel, decisions, cases|
                catch (LearnedPrograms::learned(kernel, ProgramGoal{inputs: names[:], output: output.sview()}, &cases, terms, &decisions.acquirer) can Global{Read,Write}):
                    outcome: outcome
                    error reason: raise LearnedRefusals::of_program(reason)
            match outcome:
                LearningOutcome.Certified(program): DecisionRow{image: ProgramImages::saved(&program), reason: 0, position: cases.position}
                LearningOutcome.Refused(reason): DecisionRow{image: [], reason: reason.i64(), position: cases.position}

        # What a program takes, gives and asks.
        def described(image: view[u8]) -> ProgramRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            program: LearnedProgram = try opened(image)
            ProgramRow{given: [name.clone() for name in program.given], experts: [reference.clone() for reference in program.experts], output: program.steps[program.steps.count - 1].output.clone()}

        def install(kernel: mutable Kernel&, image: view[u8], identity: view[u8], version: view[u8]) -> InstalledRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            program: LearnedProgram = try opened(image)
            expert: ExpertNumber = |kernel|
                catch (LearnedPrograms::install(kernel, &program, identity.sview(), version.sview()) can Global{Read,Write}):
                    expert: expert
                    error reason: raise LearnedRefusals::of_program(reason)
            catch (ComposedPlans::of_expert(kernel, expert) can Global{Read,Write}):
                plan: InstalledRow{expert: expert.number, plan: plan.number}
                error _: raise LearnedRefusal.Unsupported

    private:
        def opened(image: view[u8]) -> LearnedProgram error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            catch ProgramImages::opened(image):
                program: program
                error reason: raise LearnedRefusals::of_program(reason)

module PythonModels:
    public:
        # The models that learners offer for all of these cases, the best first, as bytes.
        def fitted(input: view[u8], output: view[u8], values: view[u8], ends: view[i64], learners: view[i64], tolerances: view[f64], search: SearchRow) -> darray[darray[u8]] error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            named: darray[ModelLearner] = try learners_of(learners, tolerances)
            catch LearnedModels::fitted(ModelGoal{input: input.sview(), output: output.sview()}, values, ends, search_of(named[:], search)):
                models: [ModelImages::saved(&model) for model in models]
                error reason: raise LearnedRefusals::of_model(reason)

        def learned(decisions: mutable LearningDecisions&, input: view[u8], output: view[u8], values: view[u8], ends: view[i64], position: i64, learners: view[i64], tolerances: view[f64], search: SearchRow) -> DecisionRow error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            named: darray[ModelLearner] = try learners_of(learners, tolerances)
            cases: mutable LearningCases = LearningCases{values: values, ends: ends, position: position}
            outcome: ModelOutcome = |decisions, cases|
                catch LearnedModels::learned(ModelGoal{input: input.sview(), output: output.sview()}, &cases, search_of(named[:], search), &decisions.acquirer):
                    outcome: outcome
                    error reason: raise LearnedRefusals::of_model(reason)
            match outcome:
                ModelOutcome.Certified(model): DecisionRow{image: ModelImages::saved(&model), reason: 0, position: cases.position}
                ModelOutcome.Refused(reason): DecisionRow{image: [], reason: reason.i64(), position: cases.position}

        def opened(image: view[u8]) -> ReadyModel error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            model: LearnedModel = try model_of(image)
            region memory(4096)
            ready: OpenModel =
                catch LearnedModels::opened(&model):
                    ready: ready
                    error reason: raise LearnedRefusals::of_model(reason)
            ReadyModel{memory: move memory, model: ready}

        def answer(ready: ReadyModel&, given: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            get LearnedModels::answer(&ready.model, given) else []

        def confidence(ready: ReadyModel&) -> f64:
            ready.model.confidence

    private:
        def model_of(image: view[u8]) -> LearnedModel error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            catch ModelImages::opened(image):
                model: model
                error reason: raise LearnedRefusals::of_model(reason)

        def search_of(learners: view[ModelLearner], search: SearchRow) -> ModelSearch:
            ModelSearch{learners: learners, candidates: max(search.candidates, 0).usize(), within: search.within, placing: CutPlacing.Middle if search.middle else CutPlacing.Upper}

        def learners_of(numbers: view[i64], tolerances: view[f64]) -> darray[ModelLearner] error[LearnedRefusal] can[Memory.Allocate, Abort.Panic]:
            raise LearnedRefusal.Allowance if numbers.len != 4 * tolerances.len
            for place, tolerance in tolerances.enumerate() |learners: darray[ModelLearner] = []| -> learners:
                row: LearnerRow = LearnerRow{kind: numbers[4 * place], first: numbers[4 * place + 1], second: numbers[4 * place + 2], third: numbers[4 * place + 3], tolerance: tolerance}
                raise LearnedRefusal.Allowance if row.first < 0 or row.second < 0 or row.third < 0
                learners.push(get learner_of(row, row.first.usize(), row.second.usize(), row.third.usize()) else raise LearnedRefusal.Allowance)

        def learner_of(row: LearnerRow, first: usize, second: usize, third: usize) -> ModelLearner? can[Memory.Allocate]:
            match row.kind:
                0: ModelLearner.Table
                1: ModelLearner.Intervals(first)
                2: ModelLearner.Directions(first)
                3:
                    degrees: darray[usize] = [degree for degree in 1..<first + 1]
                    ModelLearner.Products(degrees, second, third)
                4: ModelLearner.Prototypes(first, second, third)
                5: ModelLearner.Line
                6: ModelLearner.Map
                7: ModelLearner.Curve(ProductGrowth{degree: first, products: second, tolerance: row.tolerance})
                _: null

module PythonDecisions:
    public:
        def opened(terms: CertificationTerms, stages: view[i64]) -> LearningDecisions error[CertificationError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            LearningDecisions{memory: move memory, acquirer: try CertifiedAcquirers::opened(terms, stages)}

        def saved(decisions: LearningDecisions&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            AcquirerImages::saved(&decisions.acquirer)

        def restored(image: view[u8]) -> LearningDecisions error[CertificationError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            LearningDecisions{memory: move memory, acquirer: try AcquirerImages::restored(image)}

        # The decisions made and the cases drawn.
        def counts(decisions: LearningDecisions&) -> darray[i64] can[Memory.Allocate]:
            [decisions.acquirer.decisions, decisions.acquirer.labels]
