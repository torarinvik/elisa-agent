"""
Repairs (`../planner/repairs.elisa.inc`) of a scope of a `Kernel`, whose types are texts and whose experts have numbers of the
kernel. `public/planning/kernel_repairs.elisa` asks the program for what they want.
"""
include "./kernel_library.elisa.inc"
include "../planner/repairs.elisa.inc"

# What a repair of a scope wants: an expert with a contract, the worth of each contract, a medium, or nothing any more, since
# there is a plan or none is to be had.
enum KernelRepairStep:
    Wanted(contract: Kernels::Contract)
    Ranking(contracts: darray[Kernels::Contract])
    Founding
    Ended

extend KernelLibrary:
    private:
        # What the identities of the experts begin with that join a medium to the type it was founded on.
        const MediumPrefix: sview = "medium/"

        # The planner's numbers of types, each of which the kernel knows as well.
        def known_terms(state: mutable KernelState&, scope: i64, names: view[sview]) -> darray[i64] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for name in names |state|:
                _ = type_number(state, name[:]) can Global{Read,Write}
            try (terms_of(state, scope, names) can Global{Read,Write})

        def joins_medium(state: KernelState&, expert: ExpertNumber) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if not (state.experts[expert.number].kind is ExpertKind.Refinement)
            identity: sview = manifest(state, expert).identity
            identity.len >= MediumPrefix.len and identity[0:MediumPrefix.len] == MediumPrefix

        # The media of a scope, each with the type that it was founded on: either leads to a goal exactly when the other does.
        def media_of(state: mutable KernelState&, scope: i64) -> darray[i64] error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            texts: darray[sview] =
                names: darray[darray[u8]] = [manifest(state, member).contract.output[:].clone() for member in state.scopes[scope].members if joins_medium(state, member)]
                [name[:].sview() for name in names]
            try (known_terms(state, scope, texts[:]) can Global{Read,Write})

        def contract_of(state: KernelState&, scope: i64, wanted: MissingExpert&) -> Kernels::Contract can[Memory.Allocate, Abort.Panic]:
            none: i64[1] = [0]
            contract(&state.scopes[scope].planner.search.tables.types, wanted.inputs[:], wanted.output, none[0:0])

    public:
        # A repair of a scope for a goal, which has to have only types that are in canonical form. `joined` are the types that a
        # medium is to be grown over, where one may be founded.
        def repair_begun(state: mutable KernelState&, scope: i64, wanted: Kernels::Goal, limits: RepairLimits, joined: view[sview]?) -> Repair error[KernelError, RepairError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            goal: Goal = |state|
                try (goal_of(state, scope, wanted) can Global{Read,Write})
            nothing: sview[1] = [""]
            types: darray[i64] = |state|
                try (known_terms(state, scope, get joined else nothing[0:0]) can Global{Read,Write})
            media: darray[i64] = |state|
                try (media_of(state, scope) can Global{Read,Write})
            try Repairs::begun(goal, limits, joined != null, types[:], media[:])

        def repair_next(state: mutable KernelState&, scope: i64, repair: mutable Repair&) -> KernelRepairStep error[KernelError] can[Memory{Allocate,Release}, Abort.Panic]:
            step: RepairStep = |state, repair|
                catch Repairs::next_in(&state.scopes[scope].planner, repair):
                    step: step
                    error reason: raise refused(reason)
            match step:
                RepairStep.Wanted(expert): KernelRepairStep.Wanted(contract_of(state, scope, &expert))
                RepairStep.Ranking: KernelRepairStep.Ranking([contract_of(state, scope, &expert) for expert in Repairs::candidates(repair)])
                RepairStep.Founding: KernelRepairStep.Founding
                _: KernelRepairStep.Ended

        # Says which expert is the one wanted. It has entered the scope since.
        def repair_supplied(state: KernelState&, scope: i64, repair: mutable Repair&, expert: ExpertNumber) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            for place, member in state.scopes[scope].members.enumerate() |repair|:
                return try Repairs::supplied_by(&state.scopes[scope].planner.rules, repair, place.i64()) if member.number == expert.number
            raise RepairError.Another

        # Joins a type to the goal both ways by experts that pass values on, and says so.
        def repair_founded(state: mutable KernelState&, scope: i64, repair: mutable Repair&, goal: sview, medium: sview) -> (into: ExpertNumber, back: ExpertNumber) error[KernelError, RepairError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            into: ExpertNumber = |state|
                try (joiner(state, scope, goal, medium) can Global{Read,Write})
            back: ExpertNumber = |state|
                try (joiner(state, scope, medium, goal) can Global{Read,Write})
            _ = |state, repair|
                hub: i64 = |state|
                    try (term(state, scope, medium, 0) can Global{Read,Write})
                try Repairs::founded_in(&state.scopes[scope].planner.rules, repair, hub)
            (into, back)

    private:
        def joiner(state: mutable KernelState&, scope: i64, source: sview, target: sview) -> ExpertNumber error[KernelError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            identity: darray[u8] =
                for part in [MediumPrefix, source, "->", target] |identity: darray[u8] = []| -> identity:
                    identity.extend(part[:])
            try (refinement_installed(state, scope, Kernels::Refinement{identity: identity[:].sview(), version: "1", input: source, output: target}) can Global{Read,Write})
