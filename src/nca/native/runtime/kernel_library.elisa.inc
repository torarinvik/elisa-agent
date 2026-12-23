"""
What a `Kernel` holds (THEORY §20, §31.6; lean/NCA/Execution): its experts, and scopes to plan in. A scope has a planner of its
own and finds only the experts that were entered into it, in the order in which they were.
"""
include "./plan_programs.elisa.inc"
include "./byte_messages.elisa.inc"

struct KernelExpert:
    cost: f64
    inputs: i64
    # Where its description begins and ends among all, and the version of its step: 0 where it is the program's own.
    first: i64
    stop: i64
    version: i32

struct KernelScope:
    planner: mutable PlannerState
    names: mutable ExpertNames
    # The expert that each of the planner's rules stands for.
    members: mutable darray[ExpertNumber]
    # Which of the kernel's plans each plan of the planner is.
    places: mutable NumberMap

# A plan that was found, ready to run, and the kernel's number of each of its experts.
struct KernelPlan:
    program: PlanProgram
    experts: darray[ExpertNumber]

struct KernelState:
    # The first is the one that everybody plans in.
    scopes: mutable darray[KernelScope]
    experts: mutable darray[KernelExpert]
    plans: mutable darray[KernelPlan]
    # The descriptions as the libraries gave them.
    manifests: mutable darray[u8]
    ports: mutable PortTable
    terms: Kernels::KernelTerms

module KernelLibrary:
    private:
        # As many steps as any request may take, and how deep they may nest.
        const MostSteps: i64 = 16777216
        const MostNested: i64 = 2000
        const Shared: usize = 0
        # What stands between an identity and a version in a reference.
        const At: u8 = 64

        def version_of(manifest: ExpertManifest&) -> i32 error[KernelError] can[Abort.Panic]:
            return 0 if manifest.entries.count == 0
            raise KernelError.Unsupported if manifest.contract.slots.count > 0 or (any entry in manifest.entries where entry == "nca_request_begin_v1")
            1 if (any entry in manifest.entries where entry == "nca_step_v1") else 2

        def refused(reason: PlannerError) -> KernelError:
            KernelError.Search if reason == PlannerError.Exceeded else KernelError.Input

        # The types of values, by the planner's numbers.
        def term(state: mutable KernelState&, name: sview, place: usize) -> i64 error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            texts: sview[1] = [name]
            catch (RoutePlans::terms(&state.scopes[Shared].planner, texts[:]) can Global{Read,Write}):
                terms: terms[0]
                error _: raise KernelError.Type(place)

        # The planner's number of a type that is given to a plan. No plan starts from one that no goal has named.
        def given_type(state: KernelState&, name: sview) -> i64 error[KernelError] can[Abort.Panic]:
            get RoutePlans::known(&state.scopes[Shared].planner, name) else raise KernelError.Input

        # Keeps a plan of the planner's, once, ready to run.
        def kept(state: mutable KernelState&, found: i64) -> Kernels::PlanNumber can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(&state.scopes[Shared].places, found):
                NumberMaps::put(&state.scopes[Shared].places, found, state.plans.count.i64())
                program: PlanProgram = PlanPrograms::of(&state.scopes[Shared].planner, found)
                state.plans.push(KernelPlan{program: program, experts: [state.scopes[Shared].members[rule] for rule in program.rules]})
            Kernels::PlanNumber{number: NumberMaps::found(&state.scopes[Shared].places, found, -1)}

        def goal_of(state: mutable KernelState&, wanted: Kernels::Goal) -> Goal error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            _ = try (terms_of(state, wanted.inputs) can Global{Read,Write})
            _ = try (term(state, wanted.output, wanted.inputs.len) can Global{Read,Write})
            catch (RoutePlans::spelled(&state.scopes[Shared].planner, wanted.inputs, wanted.output[:], state.terms.depth, wanted.required) can Global{Read,Write}):
                goal: goal
                error _: raise KernelError.Input

        # For plans that have none.
        handler static NoOwnExperts() for OwnExperts:
            def invoke(expert: ExpertNumber, inputs: view[view[u8]]) -> OwnAnswer:
                OwnAnswer.Failed

        # Refuses a plan with an expert that no library runs.
        def in_libraries(state: KernelState&, experts: view[ExpertNumber]) -> void error[KernelError] can[Abort.Panic]:
            for expert in experts:
                raise KernelError.Own(expert) if state.experts[expert.number].version == 0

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

        def unopened(allowed: Allowance) -> PlanRun error[KernelError] can[Memory.Allocate]:
            catch PlanRuns::empty(allowed, false):
                run: run
                error _: raise KernelError.Allowance

        # The run of a program of these experts, before anyone is asked.
        def run_of(state: KernelState&, plan: KernelPlan&, types: view[i64], allowed: Allowance) -> PlanRun error[KernelError] can[Memory.Allocate, Abort.Panic]:
            raise KernelError.Allowance if not Spending::sound(allowed)
            run: mutable PlanRun = try unopened(allowed)
            # No expert says what it reads, weighs a question or is a plan itself.
            columns: darray[i64] = [0 - (place % 2).i64() for place in 0..<2 * plan.experts.count]
            costs: darray[f64] = [state.experts[expert.number].cost for expert in plan.experts]
            catch PlanRuns::opened(&run, PlanColumns{nodes: plan.program.nodes[:], links: plan.program.links[:], experts: columns[:], costs: costs[:]}, plan.program.root, types, false):
                _: run
                error _: raise KernelError.Unknown

        # The run of a plan on what has these types.
        def run_begun(state: KernelState&, plan: KernelPlan&, names: view[sview], allowed: Allowance) -> PlanRun error[KernelError] can[Memory.Allocate, Abort.Panic]:
            types: darray[i64] = [try given_type(state, name) for name in names]
            try run_of(state, plan, types[:], allowed)

        def reference_of(manifest: ExpertManifest&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for text in [manifest.identity, manifest.version] |reference: darray[u8] = []| -> reference:
                reference.push(At) if reference.count > 0
                reference.extend(text[:])

        def described_installed(state: mutable KernelState&, encoded: view[u8]) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            described: ExpertManifest =
                catch Manifests::read(encoded):
                    manifest: manifest
                    error reason: raise KernelError.Manifest(reason)
            expert: ExpertNumber = ExpertNumber{number: state.experts.count.i64()}
            _ = |state|
                version: i32 = try version_of(&described)
                try (entered(state, &described, expert) can Global{Read,Write})
                first: i64 = state.manifests.count.i64()
                state.manifests.extend(encoded)
                state.experts.push(KernelExpert{cost: described.costs.cost, inputs: described.contract.inputs.count.i64(), first: first, stop: first + encoded.len.i64(), version: version})
            expert

        # Has the first scope plan with an expert.
        def entered(state: mutable KernelState&, described: ExpertManifest&, expert: ExpertNumber) -> void error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            reference: darray[u8] = reference_of(described)
            raise KernelError.Manifest(ManifestError.Duplicate) if Resolving::of(&state.scopes[Shared].names, reference[:]).number >= 0
            experts: ExpertManifest[1] = [described[0]]
            _ = try RoutePlans::installed_as_described(&state.scopes[Shared].planner, experts[:]) else raise KernelError.Manifest(ManifestError.NonCanonicalType)
            Resolving::named(&state.scopes[Shared].names, described.identity[:], reference[:]) can Global{Read,Write}
            state.scopes[Shared].members.push(expert)

        # Runs a program, whose libraries stay open until `ran` has them let go.
        def answered(state: KernelState&, plan: KernelPlan&, given: view[Kernels::Value], allowed: Allowance) -> Kernels::Answer error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            run: mutable PlanRun =
                names: darray[sview] = [value.type_name for value in given]
                try run_begun(state, plan, names[:], allowed)
            store: mutable ByteMessages = try (store_of(state, plan.experts[:], given) can Global{Read,Write})
            most: i64 = run.spending.calls
            bytes: darray[u8] = |run, store|
                catch Native::ended_with(&run, plan.experts[:], &store):
                    bytes: bytes
                    error reason: raise failed_at(reason)
            Kernels::Answer{bytes: bytes, confidence: store.confidence, calls: most - run.spending.calls, cost: run.spending.paid}

    public:
        def nothing(terms: Kernels::KernelTerms) -> KernelState can[Memory.Allocate, Abort.Panic]:
            KernelState{scopes: [KernelScope{planner: RoutePlans::nothing_installed(MostSteps, MostNested), names: Resolving::unnamed(), members: [], places: NumberMaps::empty()}], experts: [], plans: [], manifests: [], ports: PortTable{paths: [], path_starts: [], versions: [], capacities: []}, terms: terms}

        # How an expert describes itself. Its texts are views of the kernel's.
        def manifest[@storage](state: KernelState& @storage, expert: ExpertNumber) -> ExpertManifest @storage can[Memory.Allocate, Abort.Panic]:
            requires expert.number >= 0 and expert.number < state.experts.count.i64()
            entry: KernelExpert = state.experts[expert.number]
            try Manifests::read(state.manifests[entry.first:entry.stop]) else panic("a description was read before it was installed")

        def of_reference(state: KernelState&, reference: sview) -> ExpertNumber? can[Abort.Panic]:
            rule: i64 = Resolving::of(&state.scopes[Shared].names, reference[:]).number
            state.scopes[Shared].members[rule] if rule >= 0 else null

        # Adds the expert of a library that describes itself, under the next number, and enters it into the first scope.
        def library_installed(state: mutable KernelState&, path: cstr) -> ExpertNumber error[KernelError] can[Memory{Allocate,Release}, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            encoded: darray[u8] =
                catch (ExpertRegistry::manifest(path) can Global{Read,Write}):
                    bytes: bytes
                    error reason: raise KernelError.Manifest(reason)
            expert: ExpertNumber = |state|
                try (described_installed(state, encoded[:]) can Global{Read,Write})
            Native::library_added(&state.ports, path[:][:], state.experts[expert.number].version, state.terms.answer_bytes)
            expert

        # Adds an expert that no library runs, under the next number, and enters it into the first scope.
        def own_installed(state: mutable KernelState&, own: Kernels::OwnExpert) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            expert: ExpertNumber = |state|
                bytes: darray[u8] =
                    catch encoded(ExpertManifest{identity: own.identity, version: own.version, contract: ManifestContract{inputs: own.inputs, output: own.output, slots: []}, costs: ManifestCosts{cost: own.cost, calls: [], expected: null}, effects: own.effects, entries: []}):
                        bytes: bytes
                        error reason: raise KernelError.Manifest(reason)
                try (described_installed(state, bytes[:]) can Global{Read,Write})
            Native::unlibraried(&state.ports, 0)
            expert

        # The plan for a goal, or null where the experts lead to none.
        def planned(state: mutable KernelState&, wanted: Kernels::Goal) -> Kernels::PlanNumber? error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            goal: Goal = try (goal_of(state, wanted) can Global{Read,Write})
            nobody: i64[1] = [0]
            catch Resolving::resolved(&state.scopes[Shared].planner, goal, Resolving::nobody(), nobody[0:0]):
                found: kept(state, found.plan) if found.plan >= 0 else null
                error reason: raise refused(reason)

        # Runs a plan for a host that has these messages.
        def hosted(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Message], allowed: Allowance, granted: Kernels::Granted) -> Kernels::HostedAnswer error[KernelError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            raise KernelError.Unknown if plan.number < 0 or plan.number >= state.plans.count.i64()
            try permitted(state, state.plans[plan.number].experts[:], granted)
            run: mutable PlanRun =
                names: darray[sview] = [each.type_name for each in given]
                try run_begun(state, &state.plans[plan.number], names[:], allowed)
            most: i64 = run.spending.calls
            message: ValueNumber = |run|
                messages: darray[ValueNumber] = [each.message for each in given]
                catch HostedRuns::message(&run, state.plans[plan.number].experts[:], messages[:]):
                    message: message
                    error reason: raise failed_at(reason)
            Kernels::HostedAnswer{message: message, calls: most - run.spending.calls, cost: run.spending.paid}

        # Runs a plan on values, and has every library let go afterwards.
        def ran_with(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Answer error[KernelError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            raise KernelError.Unknown if plan.number < 0 or plan.number >= state.plans.count.i64()
            try permitted(state, state.plans[plan.number].experts[:], granted)
            catch (answered(state, &state.plans[plan.number], given, allowed) can Global{Read,Write}):
                answer:
                    raise KernelError.Release if not (Native::let_go() can Global{Read,Write})
                    answer
                error reason:
                    _ = Native::let_go() can Global{Read,Write}
                    raise reason

        # The same for a plan whose experts all stand in libraries.
        def ran(state: KernelState&, plan: Kernels::PlanNumber, given: view[Kernels::Value], allowed: Allowance, granted: Kernels::Granted) -> Kernels::Answer error[KernelError] can[Memory.Allocate, Abort.Panic, Unsafe{PointerCast,PointerArithmetic}, Global{Read,Write}]:
            raise KernelError.Unknown if plan.number < 0 or plan.number >= state.plans.count.i64()
            try in_libraries(state, state.plans[plan.number].experts[:])
            can OwnExperts with NoOwnExperts():
                return try (ran_with(state, plan, given, allowed, granted) can Global{Read,Write})

    private:
        def terms_of(state: mutable KernelState&, names: view[sview]) -> darray[i64] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for place, name in names.enumerate() |state, terms: darray[i64] = []| -> terms:
                terms.push(try (term(state, name, place) can Global{Read,Write}))
