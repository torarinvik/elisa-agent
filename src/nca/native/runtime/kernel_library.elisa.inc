"""
What a `Kernel` holds (THEORY §20, §31.6; lean/NCA/Execution): its experts, and scopes to plan in. A scope has a planner of its
own and finds only the experts that were entered into it, in the order in which they were. The first is the shared one.
"""
include "./plan_grants.elisa.inc"
include "./conversations.elisa.inc"
include "../planner/gaps.elisa.inc"

struct KernelScope:
    planner: mutable PlannerState
    names: mutable ExpertNames
    # The expert that each of the planner's rules stands for.
    members: mutable darray[ExpertNumber]
    # The kernel's plans, by the planner's: 0 and its number, or, if experts in it ask others, 1, its number and the members
    # that are waiting already, since that decides who answers.
    kept: mutable WordTable
    plans: mutable darray[i64]

# What an expert may ask: texts and numbers of the types that it gives, and the text of the one that it wants.
struct KernelQuestion:
    names: darray[darray[u8]]
    inputs: darray[i64]
    output: darray[u8]

struct KernelState:
    scopes: mutable darray[KernelScope]
    experts: mutable darray[KernelExpert]
    plans: mutable darray[KernelPlan]
    questions: mutable darray[KernelQuestion]
    # The kernel's number of each type, which all scopes share.
    types: mutable NamedPlaces
    # The descriptions as the libraries gave them.
    manifests: mutable darray[u8]
    ports: mutable PortTable
    terms: Kernels::KernelTerms
    # Under which name the results of each expert may be kept, or none.
    identities: mutable darray[darray[u8]]

# What a run keeps for its host: where its messages came from, what was said in slots, and results of experts in an `AnswerStore`.
struct RunKeeping:
    trail: bool
    slots: mutable SlotRecord&?
    results: bool

# A run on bytes, how far it has come, and what it keeps.
struct RunWork:
    # The calls that it may make.
    most: i64
    asking: mutable ByteRun
    following: mutable Following
    store: mutable ByteMessages

module KernelLibrary:
    private:
        # As many steps as any request may take, and how deep they may nest.
        const MostSteps: i64 = 16777216
        const MostNested: i64 = 2000
        # The version of the step of a library that calls slots.
        const CallsSlots: i32 = 3
        # What stands between an identity and a version in a reference.
        const At: u8 = 64

        def empty_scope() -> KernelScope can[Memory.Allocate, Abort.Panic]:
            KernelScope{planner: RoutePlans::nothing_installed(MostSteps, MostNested), names: Resolving::unnamed(), members: [], kept: WordTables::empty(), plans: []}

        def asks(manifest: ExpertManifest&) -> bool:
            any entry in manifest.entries where entry == "nca_request_begin_v1"

        # The version of a library's step, or 0 for one that asks others in its course.
        def version_of(manifest: ExpertManifest&) -> i32 error[KernelError] can[Abort.Panic]:
            raise KernelError.Unsupported if manifest.contract.slots.count > 0 and asks(manifest)
            return 0 if asks(manifest)
            return CallsSlots if manifest.contract.slots.count > 0
            1 if (any entry in manifest.entries where entry == "nca_step_v1") else 2

        def library_version(encoded: view[u8]) -> i32 error[KernelError] can[Memory.Allocate, Abort.Panic]:
            described: ExpertManifest =
                catch Manifests::read(encoded):
                    manifest: manifest
                    error reason: raise KernelError.Manifest(reason)
            try version_of(&described)

        def refused(reason: PlannerError) -> KernelError:
            KernelError.Search if reason == PlannerError.Exceeded else KernelError.Input

        # The types of values, by the planner's numbers.
        def term(state: mutable KernelState&, scope: i64, name: sview, place: usize) -> i64 error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            texts: sview[1] = [name]
            catch (RoutePlans::terms(&state.scopes[scope].planner, texts[:]) can Global{Read,Write}):
                terms: terms[0]
                error _: raise KernelError.Type(place)

        # The kernel's number of a type that is given to a plan. No plan starts from one that no goal has named.
        def given_type(state: KernelState&, name: sview) -> i64 error[KernelError] can[Abort.Panic]:
            number: i64 = Places::of(&state.types, name[:])
            number if number >= 0 else raise KernelError.Input

        def type_number(state: mutable KernelState&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            number: i64 = Places::of(&state.types, name)
            number if number >= 0 else (Places::entered(&state.types, name) can Global{Read,Write})

        # The kernel's plan for one of a scope's planner that was found without the members `waiting`, or null if it is new.
        def kept_before(scope: KernelScope&, found: i64, waiting: view[i64]) -> Kernels::PlanNumber? can[Memory.Allocate, Abort.Panic]:
            plain: i64[2] = [0, found]
            place: i64 = max(WordTables::find(&scope.kept, plain[:]), WordTables::find(&scope.kept, waiting_key(found, waiting)[:]))
            Kernels::PlanNumber{number: scope.plans[place]} if place >= 0 else null

        def waiting_key(found: i64, waiting: view[i64]) -> darray[i64] can[Memory.Allocate]:
            for member in waiting |key: darray[i64] = [1, found]| -> key:
                key.push(member)

        # Keeps a plan of a scope's planner, once, ready to run, with the plans that answer what its experts ask.
        def kept(state: mutable KernelState&, scope: i64, found: i64, waiting: view[i64]) -> Kernels::PlanNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            if kept_before(&state.scopes[scope], found, waiting) is before:
                return before
            _ = |state|
                program: PlanProgram = with_kernel_types(state, scope, PlanPrograms::of(&state.scopes[scope].planner, found)) can Global{Read,Write}
                numbers: darray[ExpertNumber] = [state.scopes[scope].members[rule] for rule in program.rules]
                answers: darray[i64] = |state|
                    try (answers_of(state, scope, numbers[:], waiting) can Global{Read,Write})
                key: darray[i64] = waiting_key(found, waiting) if (any expert in numbers where state.experts[expert.number].kind is ExpertKind.Asker(_, _)) else [0, found]
                WordTables::append(&state.scopes[scope].kept, key[:])
                state.scopes[scope].plans.push(state.plans.count.i64())
                state.plans.push(plan_of(state, program, numbers, answers))
            Kernels::PlanNumber{number: state.plans.count.i64() - 1}

        # A plan of these experts, compared with those that work on their behalf.
        def plan_of(state: KernelState&, program: PlanProgram, numbers: darray[ExpertNumber], answers: darray[i64]) -> KernelPlan can[Memory.Allocate, Abort.Panic]:
            relied: Reliances = PassedEffects::of(&program, numbers[:], answers[:], state.experts[:], state.plans[:])
            exceeding: darray[Reliance] = PlanGrants::exceeding(described(state), relied.pairs[:])
            KernelPlans::of(program, numbers, answers, exceeding, relied.around, state.experts[:], state.plans[:])

        def described[@storage](state: KernelState& @storage) -> DescribedExperts @storage:
            DescribedExperts{experts: state.experts[:], manifests: state.manifests[:]}

        # The plan for each question of these experts, or -1. An expert is not asked while it waits, so that this ends.
        def answers_of(state: mutable KernelState&, scope: i64, numbers: view[ExpertNumber], waiting: view[i64]) -> darray[i64] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for expert in numbers |state, answers: darray[i64] = []| -> answers:
                if state.experts[expert.number].kind is ExpertKind.Asker(first, count):
                    more: darray[i64] = with_members(state, scope, expert, waiting)
                    for question in first..<first + count |state, answers|:
                        answers.push(try (answer_of(state, scope, question, more[:]) can Global{Read,Write}))

        def answer_of(state: mutable KernelState&, scope: i64, question: i64, waiting: view[i64]) -> i64 error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            found: Kernels::PlanNumber? = |state|
                output: darray[u8] = state.questions[question].output.clone()
                inputs: darray[sview] =
                    names: darray[darray[u8]] = [name.clone() for name in state.questions[question].names]
                    [name[:].sview() for name in names]
                nothing: i64[1] = [0]
                try (planned_without(state, scope, Kernels::Goal{inputs: inputs[:], output: output[:].sview(), required: nothing[0:0]}, waiting) can Global{Read,Write})
            (get found else return -1).number

        # The members of a scope that wait once this expert does too, rising.
        def with_members(state: KernelState&, scope: i64, expert: ExpertNumber, waiting: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            more: darray[i64] = Resolving::members(&state.scopes[scope].names, manifest(state, expert).identity[:])
            [member for member in 0..<state.scopes[scope].members.count.i64() if (any kept in waiting where kept == member) or (any kept in more where kept == member)]

        # The program with the kernel's numbers for its types in place of the planner's.
        def with_kernel_types(state: mutable KernelState&, scope: i64, program: mutable PlanProgram) -> PlanProgram can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for place in 0..<program.nodes.count / 6 |state, program|:
                program.nodes[6 * place + 1] <- kernel_type(state, scope, program.nodes[6 * place + 1]) can Global{Read,Write}
                # A map names the type of its elements too.
                if program.nodes[6 * place] == 1:
                    program.nodes[6 * place + 2] <- kernel_type(state, scope, program.nodes[6 * place + 2]) can Global{Read,Write}
            for place in 0..<program.slots.types.values.count |state, program| -> program:
                program.slots.types.values[place] <- kernel_type(state, scope, program.slots.types.values[place]) can Global{Read,Write}

        def kernel_type(state: mutable KernelState&, scope: i64, term: i64) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            nothing: i64[1] = [0]
            name: darray[u8] = TypeTerms::spelling(&state.scopes[scope].planner.search.tables.types, term, nothing[0:0])
            type_number(state, name[:]) can Global{Read,Write}

        def goal_of(state: mutable KernelState&, scope: i64, wanted: Kernels::Goal) -> Goal error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            _ = try (terms_of(state, scope, wanted.inputs) can Global{Read,Write})
            _ = try (term(state, scope, wanted.output, wanted.inputs.len) can Global{Read,Write})
            for input in wanted.inputs |state|:
                _ = type_number(state, input[:]) can Global{Read,Write}
            catch (RoutePlans::spelled(&state.scopes[scope].planner, wanted.inputs, wanted.output[:], state.terms.depth, wanted.required) can Global{Read,Write}):
                goal: goal
                error _: raise KernelError.Input

        # For plans that have none.
        handler static NoOwnExperts() for OwnExperts:
            def invoke(expert: ExpertNumber, inputs: view[view[u8]], authority: Authority) -> OwnAnswer:
                OwnAnswer.Failed

        # Refuses a plan with an expert that no library runs.
        def in_libraries(state: KernelState&, plan: Kernels::PlanNumber) -> void error[KernelError] can[Abort.Panic]:
            raise KernelError.Unknown if not has_plan(state, plan)
            for expert in state.plans[plan.number].table.experts:
                raise KernelError.Own(expert) if state.experts[expert.number].kind is ExpertKind.Own

        # A description that holds together, as bytes.
        def encoded(manifest: ExpertManifest) -> darray[u8] error[ManifestError] can[Memory.Allocate, Abort.Panic]:
            try Manifests::checked_terms(manifest)
            nothing: mutable u8[1] = [0]
            bytes: mutable darray[u8] = [0 for _ in 0..<Manifests::written(manifest, nothing[0:0])]
            _ = Manifests::written(manifest, bytes[:])
            bytes

        def failed_at(reason: HostedError, experts: view[ExpertNumber]) -> KernelError can[Abort.Panic]:
            match reason:
                HostedError.Shape: KernelError.Unknown
                HostedError.Calls: KernelError.Calls
                HostedError.Funds: KernelError.Funds
                HostedError.Limited(place): KernelError.Limited(experts[place])
                HostedError.Unbound: KernelError.Input
                HostedError.Abstained(expert): KernelError.Abstained(expert)
                HostedError.Failed(expert): KernelError.Failed(expert)
                HostedError.Untried(expert, shortage): KernelError.Untried(expert, shortage)
                HostedError.Undeclared(expert): KernelError.Undeclared(expert)
                HostedError.Unserved(expert): KernelError.Own(expert)
                HostedError.Sequence(_): KernelError.Sequence

        def store_refused(reason: PortError) -> KernelError:
            KernelError.Unavailable(expert) if reason is PortError.Unavailable(expert) else KernelError.Input

        def store_of(state: KernelState&, experts: view[ExpertNumber], given: view[Kernels::Value]) -> ByteMessages error[KernelError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            payload, ends =
                for value in given |payload: darray[u8] = [], ends: darray[i64] = []| -> (payload, ends):
                    payload.extend(value.bytes)
                    ends.push(payload.count.i64())
            catch (Native::byte_messages(&state.ports, experts, payload[:], ends[:]) can Global{Read,Write}):
                store: store
                error reason: raise store_refused(reason)

        # Who answers for each of a plan's experts, where the program answers for its own.
        def answering(state: KernelState&, experts: view[ExpertNumber], own: Answers) -> darray[Answers] can[Memory.Allocate, Abort.Panic]:
            [(Answers.Follower if calls_slots(state, expert) else answers(state.experts[expert.number].kind, own)) for expert in experts]

        # Whether the expert is a library that calls slots.
        def calls_slots(state: KernelState&, expert: ExpertNumber) -> bool can[Abort.Panic]:
            state.ports.versions[expert.number] == CallsSlots

        def answers(kind: ExpertKind, own: Answers) -> Answers:
            match kind:
                ExpertKind.Library: Answers.Host
                ExpertKind.Asker(_, _): Answers.Follower
                ExpertKind.Own: own
                ExpertKind.Refinement: Answers.Input
                # Its plan runs in its place, or what fills its slot does, so nobody is asked.
                ExpertKind.Plan(_, _): Answers.Host
                ExpertKind.Slot(_): Answers.Host

        def unopened(allowed: Allowance, cached: bool) -> PlanRun error[KernelError] can[Memory.Allocate]:
            catch PlanRuns::empty(allowed, cached):
                run: run
                error _: raise KernelError.Allowance

        # The run of a program of these experts, before anyone is asked.
        def run_of(state: KernelState&, plan: KernelPlan&, types: view[i64], allowed: Allowance, cached: bool) -> PlanRun error[KernelError] can[Memory.Allocate, Abort.Panic]:
            raise KernelError.Allowance if not Spending::sound(allowed)
            run: mutable PlanRun = try unopened(allowed, cached)
            # No expert says what it reads or weighs a question.
            columns: darray[i64] = [plan.table.inside[place / 2] if place % 2 == 1 else 0 for place in 0..<2 * plan.table.experts.count]
            costs: darray[f64] = [state.experts[expert.number].cost for expert in plan.table.experts]
            catch PlanRuns::opened(&run, PlanColumns{nodes: plan.table.nodes[:], links: plan.table.links[:], experts: columns[:], costs: costs[:]}, plan.root, types, false):
                _: try within_allowances(state, plan, run)
                error _: raise KernelError.Unknown

        # The run in which each expert that is a plan may spend no more than its allowance, and one that stands for a slot
        # runs its filling.
        def within_allowances(state: KernelState&, plan: KernelPlan&, run: mutable PlanRun) -> PlanRun error[KernelError] can[Abort.Panic]:
            for place, expert in plan.table.experts.enumerate() |run| -> run:
                if state.experts[expert.number].kind is ExpertKind.Plan(_, limit):
                    try PlanRuns::limited(&run, place.i64(), limit) else raise KernelError.Allowance
                if state.experts[expert.number].kind is ExpertKind.Slot(slot):
                    try PlanRuns::calling(&run, place.i64(), slot) else raise KernelError.Unknown

        # The run of a plan on what has these types.
        def run_begun(state: KernelState&, plan: KernelPlan&, names: view[sview], allowed: Allowance, cached: bool) -> PlanRun error[KernelError] can[Memory.Allocate, Abort.Panic]:
            types: darray[i64] = [try given_type(state, name) for name in names]
            try run_of(state, plan, types[:], allowed, cached)

        def reference_of(manifest: ExpertManifest&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for text in [manifest.identity, manifest.version] |reference: darray[u8] = []| -> reference:
                reference.push(At) if reference.count > 0
                reference.extend(text[:])

        def described_installed(state: mutable KernelState&, scope: i64, kind: ExpertKind, encoded: view[u8]) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            described: ExpertManifest =
                catch Manifests::read(encoded):
                    manifest: manifest
                    error reason: raise KernelError.Manifest(reason)
            expert: ExpertNumber = ExpertNumber{number: state.experts.count.i64()}
            _ = |state|
                try (entered(state, scope, &described, expert) can Global{Read,Write})
                first: i64 = state.manifests.count.i64()
                state.manifests.extend(encoded)
                state.experts.push(KernelExpert{kind: kind, cost: described.costs.cost, calls: (get described.costs.expected else described.costs.calls).clone(), first: first, stop: first + encoded.len.i64()})
            expert

        def manifest_of(identity: sview, version: sview, inputs: darray[sview], output: sview, cost: f64, effects: darray[sview]?, slots: darray[ManifestSlot] = [], calls: darray[ManifestCalls] = []) -> ExpertManifest can[Memory.Allocate]:
            ExpertManifest{identity: identity, version: version, contract: ManifestContract{inputs: inputs, output: output, slots: slots}, costs: ManifestCosts{cost: cost, calls: calls, expected: null}, effects: effects, entries: []}

        def without_library(state: mutable KernelState&, scope: i64, kind: ExpertKind, described: ExpertManifest) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            bytes: darray[u8] =
                catch encoded(described):
                    bytes: bytes
                    error reason: raise KernelError.Manifest(reason)
            expert: ExpertNumber = |state|
                try (described_installed(state, scope, kind, bytes[:]) can Global{Read,Write})
            Native::unlibraried(&state.ports, 0)
            expert

        # Keeps what a caller lets an expert ask, with the kernel's numbers for the types.
        def questions_kept(state: mutable KernelState&, scope: i64, questions: view[Kernels::Question]) -> void error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for question in questions |state|:
                _ = |state|
                    _ = try (terms_of(state, scope, question.inputs[:]) can Global{Read,Write})
                    _ = try (term(state, scope, question.output, question.inputs.count) can Global{Read,Write})
                for input in question.inputs |state|:
                    _ = type_number(state, input[:]) can Global{Read,Write}
                state.questions.push(KernelQuestion{names: [input[:].clone() for input in question.inputs], inputs: [Places::of(&state.types, input[:]) for input in question.inputs], output: question.output[:].clone()})

        # Has a scope plan with an expert.
        def entered(state: mutable KernelState&, scope: i64, described: ExpertManifest&, expert: ExpertNumber) -> void error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            reference: darray[u8] = reference_of(described)
            raise KernelError.Manifest(ManifestError.Duplicate) if Resolving::of(&state.scopes[scope].names, reference[:]).number >= 0
            experts: ExpertManifest[1] = [described[0]]
            _ = try RoutePlans::installed_as_described(&state.scopes[scope].planner, experts[:]) else raise KernelError.Manifest(ManifestError.NonCanonicalType)
            Resolving::named(&state.scopes[scope].names, described.identity[:], reference[:]) can Global{Read,Write}
            state.scopes[scope].members.push(expert)

        # A run that nobody was asked in yet. Its libraries stay open until `attempted` has them let go.
        def work_begun(state: KernelState&, plan: KernelPlan&, given: view[Kernels::Value], allowed: Allowance, keeping: RunKeeping) -> RunWork error[KernelError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            run: mutable PlanRun =
                names: darray[sview] = [value.type_name for value in given]
                try run_begun(state, plan, names[:], allowed, keeping.results)
            store: mutable ByteMessages = try (store_of(state, plan.table.experts[:], given) can Global{Read,Write})
            store.reporting <- keeping.trail
            # Beginning pays for the first expert.
            most: i64 = run.spending.calls
            following: Following = |run|
                catch Native::followed_from(&run, &store, keeping.trail):
                    following: following
                    error reason: raise failed_at(reason, plan.table.experts[:])
            stored: darray[bool] = [keeping.results and identity(state, expert).len > 0 for expert in plan.table.experts]
            questions: QuestionTable = try (question_table(state, plan) can Global{Read,Write})
            RunWork{most: most, asking: ByteRun{run: run, experts: plan.table.experts, by: asked_by(state, plan.table.experts[:], stored[:]), questions: questions, waiting: [], stored: stored, slots: plan.table.slots, filled: keeping.slots, level: 0}, following: following, store: store}

        # Who answers for each expert in a run on bytes. The results of those that are `stored` pass through whoever follows it.
        def asked_by(state: KernelState&, experts: view[ExpertNumber], stored: view[bool]) -> darray[Answers] can[Memory.Allocate, Abort.Panic]:
            [(Answers.Follower if stored[place] else each) for place, each in answering(state, experts, Answers.Follower).enumerate()]

        # Ends a run without kept results.
        def work_ended(work: mutable RunWork&, described: DescribedExperts, granted: Kernels::Granted) -> Kernels::Attempt can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            can AnswerStore with NothingStored():
                return work_ended_storing(work, described, granted) can Global{Read,Write}

        # Asks the program for its own experts, and says what each may do.
        handler static Authorized(described: DescribedExperts, granted: Kernels::Granted) for AskedExperts:
            def invoke(expert: ExpertNumber, inputs: view[view[u8]]) -> OwnAnswer can[OwnExperts]:
                OwnExperts.invoke(expert, inputs, PlanGrants::authority(described, expert, granted))

        def work_ended_storing(work: mutable RunWork&, described: DescribedExperts, granted: Kernels::Granted) -> Kernels::Attempt can[OwnExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            can AskedExperts with Authorized(described, granted):
                return attempt_of(work) can Global{Read,Write}

        def attempt_of(work: mutable RunWork&) -> Kernels::Attempt can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            catch (Native::ended_with(&work.asking, &work.following, &work.store) can Global{Read,Write}):
                bytes: Kernels::Attempt.Answered(Kernels::Answer{bytes: bytes, confidence: work.store.confidence, calls: calls_made(work), cost: work.asking.run.spending.paid})
                error reason: Kernels::Attempt.Stopped(failed_at(reason, work.asking.experts[:]), calls_made(work), work.asking.run.spending.paid)

        def calls_made(work: RunWork&) -> i64:
            work.most - work.asking.run.spending.calls

        # Runs a program. Raises only where nobody was asked.
        def answered(state: KernelState&, plan: KernelPlan&, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            work: mutable RunWork = try (work_begun(state, plan, given, allowed, RunKeeping{trail: false, slots: null, results: false}) can Global{Read,Write})
            work_ended(&work, described(state), granted) can Global{Read,Write}

        # The questions of a plan's experts, and the libraries that ask them.
        def question_table(state: KernelState&, plan: KernelPlan&) -> QuestionTable error[KernelError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            libraries, inputs =
                for expert in plan.table.experts |libraries: darray[RequestLibrary?] = [], inputs: NumberRows = Rows::empty()| -> (libraries, inputs):
                    if state.experts[expert.number].kind is ExpertKind.Asker(first, count):
                        libraries.push(get (Native::request_library(&state.ports, expert) can Global{Read,Write}) else raise KernelError.Unavailable(expert))
                        for question in state.questions[first:first + count] |inputs|:
                            Rows::add(&inputs, question.inputs[:])
                    else:
                        libraries.push(null)
            QuestionTable{libraries: libraries, first: [plan.table.questions[place] if place < plan.table.questions.count else plan.table.answers.count.i64() for place in 0..<plan.table.questions.count + 1], inputs: inputs, answers: plan.table.answers}

        # The same for a host that has these messages.
        def hosted(state: KernelState&, plan: KernelPlan&, given: view[Kernels::Message], allowed: Allowance) -> Kernels::HostedAttempt error[KernelError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            raise KernelError.Unsupported if any expert in plan.table.experts where calls_slots(state, expert) or state.experts[expert.number].kind is ExpertKind.Asker(_, _)
            run: mutable PlanRun =
                names: darray[sview] = [each.type_name for each in given]
                try run_begun(state, plan, names[:], allowed, false)
            most: i64 = run.spending.calls
            messages: darray[ValueNumber] = [each.message for each in given]
            by: darray[Answers] = answering(state, plan.table.experts[:], Answers.Host)
            catch HostedRuns::message(&run, plan.table.experts[:], by[:], messages[:]):
                message: Kernels::HostedAttempt.Answered(Kernels::HostedAnswer{message: message, calls: most - run.spending.calls, cost: run.spending.paid})
                error reason: Kernels::HostedAttempt.Stopped(failed_at(reason, plan.table.experts[:]), most - run.spending.calls, run.spending.paid)

        # The number of a plan that may run with these effects.
        def admitted(state: KernelState&, plan: Kernels::PlanNumber, granted: Kernels::Granted) -> i64 error[KernelError] can[Memory.Allocate, Abort.Panic]:
            raise KernelError.Unknown if not has_plan(state, plan)
            try PlanGrants::permitted(described(state), &state.plans[plan.number], state.plans[:], granted)
            plan.number

        def admitted_and_answered(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            number: i64 = try admitted(state, plan, granted)
            try (answered(state, &state.plans[number], given, allowed, granted) can Global{Read,Write})

        def admitted_and_hosted(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Message], allowed: Allowance, granted: Kernels::Granted) -> Kernels::HostedAttempt error[KernelError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            number: i64 = try admitted(state, plan, granted)
            try hosted(state, &state.plans[number], given, allowed)

        # An attempt after which a library did not let go.
        def unreleased(attempt: Kernels::Attempt) -> Kernels::Attempt:
            match attempt:
                Kernels::Attempt.Answered(answer): Kernels::Attempt.Stopped(KernelError.Release, answer.calls, answer.cost)
                Kernels::Attempt.Stopped(reason, calls, cost): Kernels::Attempt.Stopped(reason, calls, cost)

    public:
        def nothing(terms: Kernels::KernelTerms) -> KernelState can[Memory.Allocate, Abort.Panic]:
            KernelState{scopes: [empty_scope()], experts: [], plans: [], questions: [], types: Places::none(), manifests: [], ports: PortTable{paths: [], path_starts: [], versions: [], capacities: []}, terms: terms, identities: []}

        def has_scope(state: KernelState&, scope: i64) -> bool:
            scope >= 0 and scope < state.scopes.count.i64()

        # Adds a scope without experts.
        def scope_added(state: mutable KernelState&) -> i64 can[Memory.Allocate, Abort.Panic]:
            state.scopes.push(empty_scope())
            state.scopes.count.i64() - 1

        # Enters an expert of the kernel's into one more scope, unless it stands there.
        def scope_entered(state: mutable KernelState&, scope: i64, expert: ExpertNumber) -> void error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            requires has_scope(state, scope)
            raise KernelError.Unknown if expert.number < 0 or expert.number >= state.experts.count.i64()
            return if any member in state.scopes[scope].members where member.number == expert.number
            encoded: darray[u8] =
                entry: KernelExpert = state.experts[expert.number]
                state.manifests[entry.first:entry.stop].clone()
            described: ExpertManifest = try Manifests::read(encoded[:]) else panic("a description was read before it was installed")
            try (entered(state, scope, &described, expert) can Global{Read,Write})

        # Whether an expert has a library of its own, which others can be told from by its bytes.
        def has_library(state: KernelState&, expert: ExpertNumber) -> bool can[Abort.Panic]:
            requires expert.number >= 0 and expert.number < state.experts.count.i64()
            match state.experts[expert.number].kind:
                ExpertKind.Library: true
                ExpertKind.Asker(_, _): true
                _: false

        # How an expert describes itself. Its texts are views of the kernel's.
        def manifest[@storage](state: KernelState& @storage, expert: ExpertNumber) -> ExpertManifest @storage can[Memory.Allocate, Abort.Panic]:
            requires expert.number >= 0 and expert.number < state.experts.count.i64()
            entry: KernelExpert = state.experts[expert.number]
            try Manifests::read(state.manifests[entry.first:entry.stop]) else panic("a description was read before it was installed")

        def authority[@storage](state: KernelState& @storage, expert: ExpertNumber, granted: Kernels::Granted) -> Authority @storage can[Abort.Panic]:
            PlanGrants::authority(described(state), expert, granted)

        # The name of an expert's results, which is empty if they are not kept.
        def identity[@storage](state: KernelState& @storage, expert: ExpertNumber) -> view[u8] @storage can[Abort.Panic]:
            return state.manifests[0:0] if expert.number >= state.identities.count.i64()
            state.identities[expert.number][:]

        def is_refinement(state: KernelState&, expert: ExpertNumber) -> bool can[Abort.Panic]:
            requires expert.number >= 0 and expert.number < state.experts.count.i64()
            state.experts[expert.number].kind is ExpertKind.Refinement

        def of_reference(state: KernelState&, scope: i64, reference: sview) -> ExpertNumber? can[Abort.Panic]:
            rule: i64 = Resolving::of(&state.scopes[scope].names, reference[:]).number
            state.scopes[scope].members[rule] if rule >= 0 else null

        # Adds the expert of a library that describes itself, under the next number, and enters it into a scope. It may ask others
        # these questions in its course.
        def library_installed(state: mutable KernelState&, scope: i64, path: cstr, questions: view[Kernels::Question]) -> ExpertNumber error[KernelError] can[Memory{Allocate,Release}, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            encoded: darray[u8] =
                catch (ExpertRegistry::manifest(path) can Global{Read,Write}):
                    bytes: bytes
                    error reason: raise KernelError.Manifest(reason)
            expert, version = |state|
                version: i32 = try library_version(encoded[:])
                raise KernelError.Questions if version != 0 and questions.len > 0
                first: i64 = state.questions.count.i64()
                try (questions_kept(state, scope, questions) can Global{Read,Write})
                (try (described_installed(state, scope, ExpertKind.Library if version != 0 else ExpertKind.Asker(first, questions.len.i64()), encoded[:]) can Global{Read,Write}), version)
            Native::library_added(&state.ports, path[:][:], version, state.terms.answer_bytes)
            expert

        # Adds an expert that no library runs, under the next number, and enters it into a scope.
        def own_installed(state: mutable KernelState&, scope: i64, own: Kernels::OwnExpert) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            effects: darray[sview]? = own.effects
            try (without_library(state, scope, ExpertKind.Own, manifest_of(own.identity, own.version, own.inputs, own.output, own.cost, effects)) can Global{Read,Write})

        # Adds an expert that passes a value on under a wider type.
        def refinement_installed(state: mutable KernelState&, scope: i64, refinement: Kernels::Refinement) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            try (without_library(state, scope, ExpertKind.Refinement, manifest_of(refinement.identity, refinement.version, [refinement.input], refinement.output, 0.0, [])) can Global{Read,Write})

        # Adds an expert that stands for a slot of the plans that have it in them.
        def slot_installed(state: mutable KernelState&, scope: i64, required: Kernels::Required) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise KernelError.Input if required.place < 0
            try (without_library(state, scope, ExpertKind.Slot(required.place), manifest_of(required.identity, required.version, required.slot.inputs, required.slot.output, 0.0, [])) can Global{Read,Write})

        # Adds an expert that is a plan of the kernel.
        def plan_installed(state: mutable KernelState&, scope: i64, plan: Kernels::PlanNumber, expert: Kernels::PlanExpert) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise KernelError.Unknown if not has_plan(state, plan)
            raise KernelError.Allowance if not Spending::sound(expert.allowed)
            _ =
                inputs: darray[i64] = [try given_type(state, input) for input in expert.inputs]
                raise KernelError.Input if not KernelPlans::takes(&state.plans[plan.number], inputs[:], try given_type(state, expert.output)) or not fills(state, plan, expert.slots[:])
            described: ExpertManifest =
                slots: darray[ManifestSlot] = [ManifestSlot{inputs: slot.inputs, output: slot.output} for slot in expert.slots]
                calls: darray[ManifestCalls] = [try calls_of(state, plan, place) for place in 0..<expert.slots.count]
                manifest_of(expert.identity, expert.version, expert.inputs, expert.output, price(state, plan, expert.length), effects(state, plan), slots, calls)
            try (without_library(state, scope, ExpertKind.Plan(plan.number, expert.allowed), described) can Global{Read,Write})

        def has_plan(state: KernelState&, plan: Kernels::PlanNumber) -> bool:
            plan.number >= 0 and plan.number < state.plans.count.i64()

        def price(state: KernelState&, plan: Kernels::PlanNumber, length: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            costs: darray[f64] = [state.experts[expert.number].cost for expert in state.plans[plan.number].table.experts]
            KernelPlans::weight(&state.plans[plan.number], state.experts[:], costs[:], length)

        # What the experts of a plan do together, or null where one of them does not say.
        def effects[@storage](state: KernelState& @storage, plan: Kernels::PlanNumber) -> darray[sview]? @storage can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            for expert in state.plans[plan.number].open |united: darray[sview] = []| -> united:
                for effect in get manifest(state, expert).effects else return null |united|:
                    united.push(effect) if not (any kept in united where kept == effect)

        def steps[@storage](state: KernelState& @storage, plan: Kernels::PlanNumber) -> darray[Kernels::PlanStep] @storage can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            KernelPlans::steps(&state.plans[plan.number], &state.types)

        # The experts of a plan and of all that a run of it may come to, each once.
        def reach(state: KernelState&, plan: Kernels::PlanNumber) -> darray[ExpertNumber] can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            for expert in state.plans[plan.number].table.experts |found: mutable darray[ExpertNumber] = []| -> found:
                found.push(expert) if not (any known in found where known.number == expert.number)

        def expert_reach(state: KernelState&, expert: ExpertNumber) -> darray[ExpertNumber] can[Memory.Allocate, Abort.Panic]:
            found: mutable darray[ExpertNumber] = [expert]
            if state.experts[expert.number].kind is ExpertKind.Plan(plan, _):
                inside: darray[ExpertNumber] = reach(state, Kernels::PlanNumber{number: plan})
                found.extend(inside[:])
            found

        # The contracts of single experts that a scope lacks for a goal, found in a planner of their own.
        def missing(state: mutable KernelState&, scope: i64, wanted: Kernels::Goal, inputs: i64) -> darray[Kernels::Contract] error[KernelError] can[Memory{Allocate,Release}, Abort.Panic, Global{Read,Write}]:
            _ = |state|
                _ = try (goal_of(state, scope, wanted) can Global{Read,Write})
            try (missing_in(RoutePlans::twin(&state.scopes[scope].planner), wanted, state.terms.depth, inputs) can Global{Read,Write})

        # The plan for a goal, or null where the experts lead to none.
        def planned(state: mutable KernelState&, scope: i64, wanted: Kernels::Goal) -> Kernels::PlanNumber? error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            nobody: i64[1] = [0]
            try (planned_without(state, scope, wanted, nobody[0:0]) can Global{Read,Write})

        # Runs a plan for a host that has these messages.
        def hosted_attempt(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Message], allowed: Allowance, granted: Kernels::Granted) -> Kernels::HostedAttempt can[MessageHost, Memory.Allocate, Abort.Panic]:
            catch admitted_and_hosted(state, plan, given, allowed, granted):
                attempt: attempt
                error reason: Kernels::HostedAttempt.Stopped(reason, 0, 0.0)

        # Runs a plan on values, and has every library let go afterwards.
        def attempted(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            attempt: Kernels::Attempt =
                catch (admitted_and_answered(state, plan, given, allowed, granted) can Global{Read,Write}):
                    attempt: attempt
                    error reason: Kernels::Attempt.Stopped(reason, 0, 0.0)
            attempt if (Native::let_go() can Global{Read,Write}) else unreleased(attempt)

        # The same for a plan whose experts all stand in libraries.
        def attempted_in_libraries(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            catch in_libraries(state, plan):
                _:
                    can OwnExperts with NoOwnExperts():
                        return attempted(state, plan, given, allowed, granted) can Global{Read,Write}
                error reason: Kernels::Attempt.Stopped(reason, 0, 0.0)

    private:
        # Whether these slots are those that the experts of a plan stand for.
        def fills(state: KernelState&, plan: Kernels::PlanNumber, slots: view[Kernels::Slot]) -> bool can[Memory.Allocate, Abort.Panic]:
            for expert in state.plans[plan.number].open:
                if state.experts[expert.number].kind is ExpertKind.Slot(place):
                    return false if place >= slots.len.i64()
                    contract: ManifestContract = manifest(state, expert).contract
                    return false if not same_slot(contract, slots[place])
            true

        def same_slot(contract: ManifestContract, slot: Kernels::Slot) -> bool can[Abort.Panic]:
            return false if contract.output != slot.output or contract.inputs.count != slot.inputs.count
            all place, input in contract.inputs.enumerate() where input == slot.inputs[place]

        # How often a plan calls the slot at a place. A description has no words for a map within a map, whose calls grow with
        # the square of the length.
        def calls_of(state: KernelState&, plan: Kernels::PlanNumber, place: usize) -> ManifestCalls error[KernelError] can[Memory.Allocate, Abort.Panic]:
            none, one, two = (slot_calls(state, plan, place, 0.0), slot_calls(state, plan, place, 1.0), slot_calls(state, plan, place, 2.0))
            raise KernelError.Unsupported if two - one != one - none
            ManifestCalls{fixed: none, per_element: one - none}

        def slot_calls(state: KernelState&, plan: Kernels::PlanNumber, place: usize, length: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            called: darray[f64] = [1.0 if stands_for(state.experts[expert.number].kind, place.i64()) else 0.0 for expert in state.plans[plan.number].table.experts]
            KernelPlans::weight(&state.plans[plan.number], state.experts[:], called[:], length)

        def stands_for(kind: ExpertKind, place: i64) -> bool:
            match kind:
                ExpertKind.Slot(slot): slot == place
                _: false

        # The plan for a goal that uses none of the members `waiting`, which rise.
        def planned_without(state: mutable KernelState&, scope: i64, wanted: Kernels::Goal, waiting: view[i64]) -> Kernels::PlanNumber? error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            found: i64 = |state|
                goal: Goal = try (goal_of(state, scope, wanted) can Global{Read,Write})
                catch Resolving::resolved(&state.scopes[scope].planner, goal, Resolving::nobody(), waiting):
                    route: route.plan
                    error reason: raise refused(reason)
            return null if found < 0
            try (kept(state, scope, found, waiting) can Global{Read,Write})

        def missing_in(twin: mutable RoutePlanner, wanted: Kernels::Goal, depth: i64, inputs: i64) -> darray[Kernels::Contract] error[KernelError] can[Memory{Allocate,Release}, Abort.Panic, Global{Read,Write}]:
            nobody: i64[1] = [0]
            gaps: mutable RouteGaps = Gaps::none()
            catch (gaps_found(&twin.state, wanted, depth, inputs, &gaps) can Global{Read,Write}):
                _: [contract(&twin.state.search.tables.types, Rows::row(&gaps.inputs, place.i64()), output, nobody[0:0]) for place, output in gaps.outputs.enumerate()]
                error reason: raise refused(reason)

        def gaps_found(state: mutable PlannerState&, wanted: Kernels::Goal, depth: i64, inputs: i64, gaps: mutable RouteGaps&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            nobody: i64[1] = [0]
            goal: Goal = try (RoutePlans::spelled(state, wanted.inputs, wanted.output[:], depth, wanted.required) can Global{Read,Write})
            try Gaps::single(state, nobody[0:0], goal, inputs, gaps)

        def contract(types: TypeTable&, inputs: view[i64], output: i64, variables: view[i64]) -> Kernels::Contract can[Memory.Allocate, Abort.Panic]:
            Kernels::Contract{inputs: [TypeTerms::spelling(types, input, variables) for input in inputs], output: TypeTerms::spelling(types, output, variables)}

        def terms_of(state: mutable KernelState&, scope: i64, names: view[sview]) -> darray[i64] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for place, name in names.enumerate() |state, terms: darray[i64] = []| -> terms:
                terms.push(try (term(state, scope, name, place) can Global{Read,Write}))
