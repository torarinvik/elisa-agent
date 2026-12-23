"""
What a `Kernel` holds (THEORY §20, §31.6; lean/NCA/Execution): its experts, and scopes to plan in. A scope has a planner of its
own and finds only the experts that were entered into it, in the order in which they were. The first is the shared one.
"""
include "./kernel_plans.elisa.inc"
include "./byte_messages.elisa.inc"
include "../caching/named_places.elisa.inc"

struct KernelScope:
    planner: mutable PlannerState
    names: mutable ExpertNames
    # The expert that each of the planner's rules stands for.
    members: mutable darray[ExpertNumber]
    # Which of the kernel's plans each plan of the planner is.
    places: mutable NumberMap

struct KernelState:
    scopes: mutable darray[KernelScope]
    experts: mutable darray[KernelExpert]
    plans: mutable darray[KernelPlan]
    # The kernel's number of each type, which all scopes share.
    types: mutable NamedPlaces
    # The descriptions as the libraries gave them.
    manifests: mutable darray[u8]
    ports: mutable PortTable
    terms: Kernels::KernelTerms

module KernelLibrary:
    private:
        # As many steps as any request may take, and how deep they may nest.
        const MostSteps: i64 = 16777216
        const MostNested: i64 = 2000
        # What stands between an identity and a version in a reference.
        const At: u8 = 64

        def empty_scope() -> KernelScope can[Memory.Allocate, Abort.Panic]:
            KernelScope{planner: RoutePlans::nothing_installed(MostSteps, MostNested), names: Resolving::unnamed(), members: [], places: NumberMaps::empty()}

        # The version of a library's step.
        def version_of(manifest: ExpertManifest&) -> i32 error[KernelError] can[Abort.Panic]:
            raise KernelError.Unsupported if manifest.contract.slots.count > 0 or (any entry in manifest.entries where entry == "nca_request_begin_v1")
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

        # Keeps a plan of a scope's planner, once, ready to run.
        def kept(state: mutable KernelState&, scope: i64, found: i64) -> Kernels::PlanNumber can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            if not NumberMaps::holds(&state.scopes[scope].places, found):
                NumberMaps::put(&state.scopes[scope].places, found, state.plans.count.i64())
                program: PlanProgram = with_kernel_types(state, scope, PlanPrograms::of(&state.scopes[scope].planner, found)) can Global{Read,Write}
                numbers: darray[ExpertNumber] = [state.scopes[scope].members[rule] for rule in program.rules]
                state.plans.push(KernelPlans::of(program, numbers, state.experts[:], state.plans[:]))
            Kernels::PlanNumber{number: NumberMaps::found(&state.scopes[scope].places, found, -1)}

        # The program with the kernel's numbers for its types in place of the planner's.
        def with_kernel_types(state: mutable KernelState&, scope: i64, program: mutable PlanProgram) -> PlanProgram can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for place in 0..<program.nodes.count / 6 |state, program| -> program:
                program.nodes[6 * place + 1] <- kernel_type(state, scope, program.nodes[6 * place + 1]) can Global{Read,Write}
                # A map names the type of its elements too.
                if program.nodes[6 * place] == 1:
                    program.nodes[6 * place + 2] <- kernel_type(state, scope, program.nodes[6 * place + 2]) can Global{Read,Write}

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
            def invoke(expert: ExpertNumber, inputs: view[view[u8]]) -> OwnAnswer:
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

        # Refuses a plan with an expert that may do what is not granted.
        def permitted(state: KernelState&, experts: view[ExpertNumber], granted: Kernels::Granted) -> void error[KernelError] can[Memory.Allocate, Abort.Panic]:
            if granted is Kernels::Granted.Only(effects):
                for expert in experts:
                    needed: darray[sview] = get manifest(state, expert).effects else raise KernelError.Undescribed(expert)
                    raise KernelError.Denied(expert) if any effect in needed where not (any allowed in effects where allowed == effect)

        def failed_at(reason: HostedError) -> KernelError:
            match reason:
                HostedError.Shape: KernelError.Unknown
                HostedError.Calls: KernelError.Calls
                HostedError.Funds: KernelError.Funds
                HostedError.Unbound: KernelError.Input
                HostedError.Abstained(expert): KernelError.Abstained(expert)
                HostedError.Failed(expert): KernelError.Failed(expert)
                HostedError.Sequence(_): KernelError.Sequence

        def store_refused(reason: PortError) -> KernelError:
            KernelError.Failed(expert) if reason is PortError.Unavailable(expert) else KernelError.Input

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
            [answers(state.experts[expert.number].kind, own) for expert in experts]

        def answers(kind: ExpertKind, own: Answers) -> Answers:
            match kind:
                ExpertKind.Library: Answers.Host
                ExpertKind.Own: own
                ExpertKind.Refinement: Answers.Input
                # Its plan runs in its place, so nobody is asked.
                ExpertKind.Plan(_, _): Answers.Host

        def unopened(allowed: Allowance) -> PlanRun error[KernelError] can[Memory.Allocate]:
            catch PlanRuns::empty(allowed, false):
                run: run
                error _: raise KernelError.Allowance

        # The run of a program of these experts, before anyone is asked.
        def run_of(state: KernelState&, plan: KernelPlan&, types: view[i64], allowed: Allowance) -> PlanRun error[KernelError] can[Memory.Allocate, Abort.Panic]:
            raise KernelError.Allowance if not Spending::sound(allowed)
            run: mutable PlanRun = try unopened(allowed)
            # No expert says what it reads or weighs a question.
            columns: darray[i64] = [plan.table.inside[place / 2] if place % 2 == 1 else 0 for place in 0..<2 * plan.table.experts.count]
            costs: darray[f64] = [state.experts[expert.number].cost for expert in plan.table.experts]
            catch PlanRuns::opened(&run, PlanColumns{nodes: plan.table.nodes[:], links: plan.table.links[:], experts: columns[:], costs: costs[:]}, plan.root, types, false):
                _: try within_allowances(state, plan, run)
                error _: raise KernelError.Unknown

        # The run in which each expert that is a plan may spend no more than its allowance.
        def within_allowances(state: KernelState&, plan: KernelPlan&, run: mutable PlanRun) -> PlanRun error[KernelError] can[Abort.Panic]:
            for place, expert in plan.table.experts.enumerate() |run| -> run:
                if state.experts[expert.number].kind is ExpertKind.Plan(_, limit):
                    try PlanRuns::limited(&run, place.i64(), limit) else raise KernelError.Allowance

        # The run of a plan on what has these types.
        def run_begun(state: KernelState&, plan: KernelPlan&, names: view[sview], allowed: Allowance) -> PlanRun error[KernelError] can[Memory.Allocate, Abort.Panic]:
            types: darray[i64] = [try given_type(state, name) for name in names]
            try run_of(state, plan, types[:], allowed)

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
                state.experts.push(KernelExpert{kind: kind, cost: described.costs.cost, first: first, stop: first + encoded.len.i64()})
            expert

        def manifest_of(identity: sview, version: sview, inputs: darray[sview], output: sview, cost: f64, effects: darray[sview]?) -> ExpertManifest can[Memory.Allocate]:
            ExpertManifest{identity: identity, version: version, contract: ManifestContract{inputs: inputs, output: output, slots: []}, costs: ManifestCosts{cost: cost, calls: [], expected: null}, effects: effects, entries: []}

        def without_library(state: mutable KernelState&, scope: i64, kind: ExpertKind, described: ExpertManifest) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            bytes: darray[u8] =
                catch encoded(described):
                    bytes: bytes
                    error reason: raise KernelError.Manifest(reason)
            expert: ExpertNumber = |state|
                try (described_installed(state, scope, kind, bytes[:]) can Global{Read,Write})
            Native::unlibraried(&state.ports, 0)
            expert

        # Has a scope plan with an expert.
        def entered(state: mutable KernelState&, scope: i64, described: ExpertManifest&, expert: ExpertNumber) -> void error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            reference: darray[u8] = reference_of(described)
            raise KernelError.Manifest(ManifestError.Duplicate) if Resolving::of(&state.scopes[scope].names, reference[:]).number >= 0
            experts: ExpertManifest[1] = [described[0]]
            _ = try RoutePlans::installed_as_described(&state.scopes[scope].planner, experts[:]) else raise KernelError.Manifest(ManifestError.NonCanonicalType)
            Resolving::named(&state.scopes[scope].names, described.identity[:], reference[:]) can Global{Read,Write}
            state.scopes[scope].members.push(expert)

        # Runs a program, whose libraries stay open until `attempted` has them let go. Raises only where nobody was asked.
        def answered(state: KernelState&, plan: KernelPlan&, given: view[Kernels::Value], allowed: Allowance) -> Kernels::Attempt error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            run: mutable PlanRun =
                names: darray[sview] = [value.type_name for value in given]
                try run_begun(state, plan, names[:], allowed)
            store: mutable ByteMessages = try (store_of(state, plan.table.experts[:], given) can Global{Read,Write})
            most: i64 = run.spending.calls
            by: darray[Answers] = answering(state, plan.table.experts[:], Answers.Follower)
            catch Native::ended_with(&run, plan.table.experts[:], by[:], &store):
                bytes: Kernels::Attempt.Answered(Kernels::Answer{bytes: bytes, confidence: store.confidence, calls: most - run.spending.calls, cost: run.spending.paid})
                error reason: Kernels::Attempt.Stopped(failed_at(reason), most - run.spending.calls, run.spending.paid)

        # The same for a host that has these messages.
        def hosted(state: KernelState&, plan: KernelPlan&, given: view[Kernels::Message], allowed: Allowance) -> Kernels::HostedAttempt error[KernelError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            run: mutable PlanRun =
                names: darray[sview] = [each.type_name for each in given]
                try run_begun(state, plan, names[:], allowed)
            most: i64 = run.spending.calls
            messages: darray[ValueNumber] = [each.message for each in given]
            by: darray[Answers] = answering(state, plan.table.experts[:], Answers.Host)
            catch HostedRuns::message(&run, plan.table.experts[:], by[:], messages[:]):
                message: Kernels::HostedAttempt.Answered(Kernels::HostedAnswer{message: message, calls: most - run.spending.calls, cost: run.spending.paid})
                error reason: Kernels::HostedAttempt.Stopped(failed_at(reason), most - run.spending.calls, run.spending.paid)

        # The number of a plan that may run with these effects.
        def admitted(state: KernelState&, plan: Kernels::PlanNumber, granted: Kernels::Granted) -> i64 error[KernelError] can[Memory.Allocate, Abort.Panic]:
            raise KernelError.Unknown if not has_plan(state, plan)
            try permitted(state, KernelPlans::asked(&state.plans[plan.number]), granted)
            plan.number

        def admitted_and_answered(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Attempt error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            number: i64 = try admitted(state, plan, granted)
            try (answered(state, &state.plans[number], given, allowed) can Global{Read,Write})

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
            KernelState{scopes: [empty_scope()], experts: [], plans: [], types: Places::none(), manifests: [], ports: PortTable{paths: [], path_starts: [], versions: [], capacities: []}, terms: terms}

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

        # How an expert describes itself. Its texts are views of the kernel's.
        def manifest[@storage](state: KernelState& @storage, expert: ExpertNumber) -> ExpertManifest @storage can[Memory.Allocate, Abort.Panic]:
            requires expert.number >= 0 and expert.number < state.experts.count.i64()
            entry: KernelExpert = state.experts[expert.number]
            try Manifests::read(state.manifests[entry.first:entry.stop]) else panic("a description was read before it was installed")

        def of_reference(state: KernelState&, scope: i64, reference: sview) -> ExpertNumber? can[Abort.Panic]:
            rule: i64 = Resolving::of(&state.scopes[scope].names, reference[:]).number
            state.scopes[scope].members[rule] if rule >= 0 else null

        # Adds the expert of a library that describes itself, under the next number, and enters it into a scope.
        def library_installed(state: mutable KernelState&, scope: i64, path: cstr) -> ExpertNumber error[KernelError] can[Memory{Allocate,Release}, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            encoded: darray[u8] =
                catch (ExpertRegistry::manifest(path) can Global{Read,Write}):
                    bytes: bytes
                    error reason: raise KernelError.Manifest(reason)
            expert, version = |state|
                version: i32 = try library_version(encoded[:])
                (try (described_installed(state, scope, ExpertKind.Library, encoded[:]) can Global{Read,Write}), version)
            Native::library_added(&state.ports, path[:][:], version, state.terms.answer_bytes)
            expert

        # Adds an expert that no library runs, under the next number, and enters it into a scope.
        def own_installed(state: mutable KernelState&, scope: i64, own: Kernels::OwnExpert) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            effects: darray[sview]? = own.effects
            try (without_library(state, scope, ExpertKind.Own, manifest_of(own.identity, own.version, own.inputs, own.output, own.cost, effects)) can Global{Read,Write})

        # Adds an expert that passes a value on under a wider type.
        def refinement_installed(state: mutable KernelState&, scope: i64, refinement: Kernels::Refinement) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            try (without_library(state, scope, ExpertKind.Refinement, manifest_of(refinement.identity, refinement.version, [refinement.input], refinement.output, 0.0, [])) can Global{Read,Write})

        # Adds an expert that is a plan of the kernel.
        def plan_installed(state: mutable KernelState&, scope: i64, plan: Kernels::PlanNumber, expert: Kernels::PlanExpert) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            raise KernelError.Unknown if not has_plan(state, plan)
            raise KernelError.Allowance if not Spending::sound(expert.allowed)
            _ =
                inputs: darray[i64] = [try given_type(state, input) for input in expert.inputs]
                raise KernelError.Input if not KernelPlans::takes(&state.plans[plan.number], inputs[:], try given_type(state, expert.output))
            described: ExpertManifest = manifest_of(expert.identity, expert.version, expert.inputs, expert.output, price(state, plan, expert.length), effects(state, plan))
            try (without_library(state, scope, ExpertKind.Plan(plan.number, expert.allowed), described) can Global{Read,Write})

        def has_plan(state: KernelState&, plan: Kernels::PlanNumber) -> bool:
            plan.number >= 0 and plan.number < state.plans.count.i64()

        def price(state: KernelState&, plan: Kernels::PlanNumber, length: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            KernelPlans::price(&state.plans[plan.number], state.experts[:], length)

        # What the experts of a plan do together, or null where one of them does not say.
        def effects[@storage](state: KernelState& @storage, plan: Kernels::PlanNumber) -> darray[sview]? @storage can[Memory.Allocate, Abort.Panic]:
            requires has_plan(state, plan)
            for expert in KernelPlans::asked(&state.plans[plan.number]) |united: darray[sview] = []| -> united:
                for effect in get manifest(state, expert).effects else return null |united|:
                    united.push(effect) if not (any kept in united where kept == effect)

        # The plan for a goal, or null where the experts lead to none.
        def planned(state: mutable KernelState&, scope: i64, wanted: Kernels::Goal) -> Kernels::PlanNumber? error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            goal: Goal = try (goal_of(state, scope, wanted) can Global{Read,Write})
            nobody: i64[1] = [0]
            catch Resolving::resolved(&state.scopes[scope].planner, goal, Resolving::nobody(), nobody[0:0]):
                found: (kept(state, scope, found.plan) can Global{Read,Write}) if found.plan >= 0 else null
                error reason: raise refused(reason)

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
        def terms_of(state: mutable KernelState&, scope: i64, names: view[sview]) -> darray[i64] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for place, name in names.enumerate() |state, terms: darray[i64] = []| -> terms:
                terms.push(try (term(state, scope, name, place) can Global{Read,Write}))
