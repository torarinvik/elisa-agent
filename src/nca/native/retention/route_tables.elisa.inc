"""
A table of routes (THEORY §43.4, §43.5, §43.7) over plans that somebody else holds, for `public/routes/plan_routes.elisa` and for
Python. Whoever has the plans says by `RoutedPlans` which there are and by `ExpertContents` what experts are, brings what is attested
of the routes, and tries plans on that by `AttestedTrials` or on cases that a gate draws by `RouteTrials`.
"""
include "std:collections.elisa"
include "../memory/keys.elisa.inc"
include "./kept_evidence.elisa.inc"
include "../public/routes/route_types.elisa"
include "../public/evidence/sampled_gates.elisa"

struct KnownRoute:
    name: darray[u8]
    inputs: darray[darray[u8]]
    output: darray[u8]
    plan: mutable Kernels::PlanNumber
    # The experts that a run of the plan may ask.
    experts: mutable darray[ExpertNumber]

struct KnownContent:
    expert: ExpertNumber
    content: darray[u8]

struct PlanRouteTables:
    routes: mutable darray[KnownRoute]
    # The numbers of the routes, by their names.
    names: mutable KeyTable
    signatures: mutable RouteSignatures
    contents: mutable darray[KnownContent]

# Which route answers for a signature: the types that are taken, and the one that is given.
struct RouteSignatures:
    keys: mutable KeyTable
    # The route of each signature by its number.
    answering: mutable darray[i64]

# A change that may be judged: what differs from what the routes have, by their order, the experts of each new plan, and what
# experts are that the table didn't know.
struct PreparedChange:
    proposals: darray[RouteProposal]
    experts: darray[darray[ExpertNumber]]
    contents: darray[KnownContent]

# How the proposed plan does on the attested cases of a route, in their order.
struct JudgedProposal:
    right: darray[bool]
    retained: Compared
    present: Compared

struct JudgedChange:
    accepted: bool
    proposals: darray[JudgedProposal]

effect RoutedPlans:
    # Whether there is such a plan, and it takes values of these types and gives one of that.
    def fits(plan: Kernels::PlanNumber, inputs: view[sview], output: sview) -> bool
    # The experts that a run of the plan may ask, each once.
    def reach(plan: Kernels::PlanNumber) -> darray[ExpertNumber]

effect AttestedTrials:
    # Whether plans are right in each attested case of the route of a proposal, as `RouteTrials` says it of cases by their names.
    # `place` is that of the proposal in the change.
    def right(place: usize, route: RouteNumber, plans: view[Kernels::PlanNumber], types: view[sview], right: mutable view[bool]) -> void error[PlanRouteError]

module RouteTables:
    public:
        def kept(routes: view[PlanRoute]) -> PlanRouteTables error[PlanRouteError] can[RoutedPlans, ExpertContents, Memory.Allocate, Abort.Panic]:
            for place, route in routes.enumerate() |held: PlanRouteTables = PlanRouteTables{routes: [], names: KeyTables::empty(), signatures: no_signatures(), contents: []}| -> held:
                raise PlanRouteError.Route(place.i64()) if route.name.len == 0 or KeyTables::number(&held.names, 0, route.name[:]) >= 0
                raise PlanRouteError.Types(place.i64()) if not RoutedPlans.fits(route.plan, route.inputs, route.output)
                _ = KeyTables::added(&held.names, 0, route.name[:])
                kept_route(&held, route)
                raise PlanRouteError.Ambiguous(place.i64()) if route.answers and not answers_now(&held.signatures, route.inputs, route.output, RouteNumber{number: place.i64()})
                held.contents.extend([KnownContent{expert: known.expert, content: known.content.clone()}
                                      for known in try contents_of(&held, held.routes[place].experts[:])])

        # The same routes once more, so that one of the two can change.
        def copied(table: PlanRouteTables&) -> PlanRouteTables can[Memory.Allocate, Abort.Panic]:
            table.clone()

        # The route with a name, or null.
        def named(table: PlanRouteTables&, name: sview) -> RouteNumber? can[Abort.Panic]:
            number: i64 = KeyTables::number(&table.names, 0, name[:])
            RouteNumber{number: number} if number >= 0 else null

        # The routes whose plans may ask one of these experts, in their order.
        def asking(table: PlanRouteTables&, experts: view[ExpertNumber]) -> darray[RouteNumber] can[Memory.Allocate, Abort.Panic]:
            [RouteNumber{number: place.i64()} for place, route in table.routes.enumerate() if any asked in route.experts where (any expert in experts where expert.number == asked.number)]

        # The first of these routes whose plan doesn't ask an expert, or null.
        def not_asking(table: PlanRouteTables&, expert: ExpertNumber, routes: view[RouteNumber]) -> RouteNumber? can[Memory.Allocate, Abort.Panic]:
            for route in routes |asked: darray[RouteNumber] = asking_one(table, expert)|:
                return route if not (any other in asked where other.number == route.number)
            null

        def is_unasked(table: PlanRouteTables&, expert: ExpertNumber) -> bool can[Memory.Allocate, Abort.Panic]:
            asking_one(table, expert).count == 0

        # The place of the first of these cases that a gate may still draw for a route whose plan may ask an expert, or null.
        def undrawn(table: PlanRouteTables&, gate: SampledGate&, expert: ExpertNumber, cases: view[sview]) -> usize? can[Memory.Allocate, Abort.Panic]:
            waiting: dict[sview, bool] =
                for route in asking_one(table, expert) |waiting: dict[sview, bool] = {}| -> waiting:
                    for case in SampledGates::unused(gate, table.routes[route.number].name[:].sview()) |waiting|:
                        waiting.put(case, true)
            for place, case in cases.enumerate() |found: usize? = null| -> found:
                if get waiting[case] else false:
                    found <- place
                    break

        def no_signatures() -> RouteSignatures can[Memory.Allocate]:
            RouteSignatures{keys: KeyTables::empty(), answering: []}

        # Has a route answer for a signature. False where another one does.
        def answers_now(signatures: mutable RouteSignatures&, inputs: view[sview], output: sview, route: RouteNumber) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if KeyTables::entered(&signatures.keys, 0, signature_of(inputs, output)[:]) < signatures.answering.count.i64()
            signatures.answering.push(route.number)
            true

        # The route that answers for a signature, or null.
        def answering(signatures: RouteSignatures&, inputs: view[sview], output: sview) -> RouteNumber? can[Memory.Allocate, Abort.Panic]:
            number: i64 = KeyTables::number(&signatures.keys, 0, signature_of(inputs, output)[:])
            RouteNumber{number: signatures.answering[number]} if number >= 0 else null

        # Raises `Changed` for an expert of any route that isn't what it was.
        def unchanged(table: PlanRouteTables&) -> void error[PlanRouteError] can[ExpertContents, Memory.Allocate, Abort.Panic]:
            for known in table.contents:
                raise PlanRouteError.Changed(known.expert) if ExpertContents.content(known.expert)[:].sview() != known.content[:].sview()

        # Everything about a change that is known without evidence and without running a plan.
        def prepared(table: PlanRouteTables&, proposals: view[RouteProposal]) -> PreparedChange error[PlanRouteError] can[RoutedPlans, ExpertContents, Memory.Allocate, Abort.Panic]:
            changes: darray[RouteProposal] = try changing(table, proposals)
            experts: darray[darray[ExpertNumber]] = [RoutedPlans.reach(change.plan) for change in changes]
            contents: darray[KnownContent] =
                asked: mutable darray[ExpertNumber] = [expert for change in changes for expert in table.routes[change.route.number].experts]
                asked.extend([expert for later in experts for expert in later][:])
                try contents_of(table, asked[:])
            PreparedChange{proposals: changes, experts: experts, contents: contents}

        # Makes a change if that does no harm to any attested case. `once` says for each proposal in which cases its route was attested
        # right.
        def changed(table: mutable PlanRouteTables&, change: PreparedChange&, once: view[darray[bool]], limits: ReplayLimits) -> JudgedChange error[PlanRouteError] can[AttestedTrials, ExpertContents, Memory.Allocate, Abort.Panic]:
            requires once.len == change.proposals.count
            raise PlanRouteError.Limits if limits.cases < 0 or limits.losses < 0 or (sum + cases.count.i64() for cases in once with sum: i64 = 0) > limits.cases
            judged: darray[JudgedProposal] =
                [try judged_proposal(table, place, proposal, once[place][:]) for place, proposal in change.proposals.enumerate()]
            accepted: bool = all proposal in judged where proposal.retained.losses <= limits.losses and proposal.present.losses <= limits.losses
            if accepted:
                try adopted(table, change)
            JudgedChange{accepted: accepted, proposals: judged}

        # The same on cases that a gate draws.
        def sampled(table: mutable PlanRouteTables&, change: PreparedChange&, gate: mutable SampledGate&) -> SampledChange error[PlanRouteError] can[RouteTrials, ExpertContents, Memory.Allocate, Memory.Release, Abort.Panic]:
            made: SampledChange = |gate|
                try drawn(table, change.proposals[:], gate)
            if made.accepted:
                try adopted(table, change)
            made

    private:
        const Between: u8 = 0

        def asking_one(table: PlanRouteTables&, expert: ExpertNumber) -> darray[RouteNumber] can[Memory.Allocate, Abort.Panic]:
            experts: ExpertNumber[1] = [expert]
            asking(table, experts[:])

        # No name of a type has a nought in it.
        def signature_of(inputs: view[sview], output: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for input in inputs |signature: darray[u8] = output[:].clone()| -> signature:
                signature.push(Between)
                signature.extend(input[:])

        def fits_route(plan: Kernels::PlanNumber, route: KnownRoute&) -> bool can[RoutedPlans, Memory.Allocate, Abort.Panic]:
            inputs: darray[sview] = [input[:].sview() for input in route.inputs]
            RoutedPlans.fits(plan, inputs[:], route.output[:].sview())

        def kept_route(table: mutable PlanRouteTables&, route: PlanRoute) -> void can[RoutedPlans, Memory.Allocate, Abort.Panic]:
            table.routes.push(KnownRoute{name: route.name[:].clone(), inputs: [input[:].clone() for input in route.inputs], output: route.output[:].clone(), plan: route.plan, experts: RoutedPlans.reach(route.plan)})

        # What experts are, for those that the table doesn't know yet. The others have to be what they were.
        def contents_of(table: PlanRouteTables&, experts: view[ExpertNumber]) -> darray[KnownContent] error[PlanRouteError] can[ExpertContents, Memory.Allocate, Abort.Panic]:
            for place, expert in experts.enumerate() |fresh: darray[KnownContent] = []| -> fresh:
                continue if any earlier in experts[0:place] where earlier.number == expert.number
                now: darray[u8] = ExpertContents.content(expert)
                raise PlanRouteError.Changed(expert) if now.count == 0
                if content_before(table, expert) is before:
                    raise PlanRouteError.Changed(expert) if before.sview() != now[:].sview()
                else:
                    fresh.push(KnownContent{expert: expert, content: now})

        def content_before[@storage](table: PlanRouteTables& @storage, expert: ExpertNumber) -> view[u8]? @storage can[Abort.Panic]:
            for known in table.contents:
                return known.content[:] if known.expert.number == expert.number
            null

        # Has the routes go by the new plans, if their experts still are what was judged.
        def adopted(table: mutable PlanRouteTables&, change: PreparedChange&) -> void error[PlanRouteError] can[ExpertContents, Memory.Allocate, Abort.Panic]:
            for known in change.contents:
                raise PlanRouteError.Changed(known.expert) if ExpertContents.content(known.expert)[:].sview() != known.content[:].sview()
            for place, proposal in change.proposals.enumerate() |table|:
                table.routes[proposal.route.number].plan <- proposal.plan
                table.routes[proposal.route.number].experts <- change.experts[place].clone()
            table.contents.extend([KnownContent{expert: known.expert, content: known.content.clone()} for known in change.contents])
            table.contents <- still_asked(table)

        # What is known of the experts that any plan asks now.
        def still_asked(table: PlanRouteTables&) -> darray[KnownContent] can[Memory.Allocate, Abort.Panic]:
            asked: dict[i64, bool] =
                for route in table.routes |asked: dict[i64, bool] = {}| -> asked:
                    for expert in route.experts |asked|:
                        asked.put(expert.number, true)
            [KnownContent{expert: known.expert, content: known.content.clone()} for known in table.contents if get asked[known.expert.number] else false]

        # The proposals that change something, by their routes.
        def changing(table: PlanRouteTables&, proposals: view[RouteProposal]) -> darray[RouteProposal] error[PlanRouteError] can[RoutedPlans, Memory.Allocate, Abort.Panic]:
            proposed: darray[i64] =
                for proposal in proposals |plans: darray[i64] = [-1 for _ in table.routes]| -> plans:
                    route: i64 = proposal.route.number
                    raise PlanRouteError.Route(route) if route < 0 or route >= table.routes.count.i64() or plans[route] >= 0
                    raise PlanRouteError.Types(route) if not fits_route(proposal.plan, &table.routes[route])
                    plans[route] <- proposal.plan.number
            [RouteProposal{route: RouteNumber{number: route.i64()}, plan: Kernels::PlanNumber{number: plan}} for route, plan in proposed.enumerate() if plan >= 0 and plan != table.routes[route].plan.number]

        def judged_proposal(table: PlanRouteTables&, place: usize, proposal: RouteProposal, once: view[bool]) -> JudgedProposal error[PlanRouteError] can[AttestedTrials, Memory.Allocate, Abort.Panic]:
            right: mutable darray[bool] = [false for _ in 0..<2 * once.len]
            _ = |right|
                plans: Kernels::PlanNumber[2] = [table.routes[proposal.route.number].plan, proposal.plan]
                types: darray[sview] = [input[:].sview() for input in table.routes[proposal.route.number].inputs]
                try AttestedTrials.right(place, proposal.route, plans[:], types[:], right[:])
            later: darray[bool] = right[once.len:right.count].clone()
            JudgedProposal{retained: KeptEvidence::changed(once, later[:]), present: KeptEvidence::changed(right[0:once.len], later[:]), right: later}

        def tried(table: PlanRouteTables&, route: RouteNumber, plans: view[Kernels::PlanNumber], cases: view[sview]) -> darray[bool] error[PlanRouteError] can[RouteTrials, Memory.Allocate, Abort.Panic]:
            right: mutable darray[bool] = [false for _ in 0..<plans.len * cases.len]
            _ = |right|
                types: darray[sview] = [input[:].sview() for input in table.routes[route.number].inputs]
                try RouteTrials.right(route, plans, types[:], cases, right[:])
            right

        # Judges what a gate draws. What stopped the plans is kept, since the gate only says that something did.
        handler static DrawnTrials(table: PlanRouteTables&, proposals: view[RouteProposal], stopped: mutable PlanRouteError?&) for SampledCases:
            def loses(route: sview, case: sview, was_right: bool) -> bool error[SampledGateError] can[RouteTrials]:
                catch lost(table, proposals, route, case, was_right):
                    lost: lost
                    error reason:
                        stopped <- reason
                        raise SampledGateError.Stopped

        def lost(table: PlanRouteTables&, proposals: view[RouteProposal], route: sview, case: sview, was_right: bool) -> bool error[PlanRouteError] can[RouteTrials, Memory.Allocate, Abort.Panic]:
            proposal: RouteProposal =
                for proposal in proposals |found: RouteProposal = proposals[0]| -> found:
                    found <- proposal if table.routes[proposal.route.number].name[:].sview() == route else found
            return false if try is_right(table, proposal.route, proposal.plan, case)
            was_right or (try is_right(table, proposal.route, table.routes[proposal.route.number].plan, case))

        def is_right(table: PlanRouteTables&, route: RouteNumber, plan: Kernels::PlanNumber, case: sview) -> bool error[PlanRouteError] can[RouteTrials, Memory.Allocate, Abort.Panic]:
            plans: Kernels::PlanNumber[1] = [plan]
            cases: sview[1] = [case]
            (try tried(table, route, plans[:], cases[:]))[0]

        def drawn(table: PlanRouteTables&, proposals: view[RouteProposal], gate: mutable SampledGate&) -> SampledChange error[PlanRouteError] can[RouteTrials, Memory.Allocate, Abort.Panic]:
            stopped: mutable PlanRouteError? = null
            names: darray[sview] = [table.routes[proposal.route.number].name[:].sview() for proposal in proposals]
            can SampledCases with DrawnTrials(table, proposals, &stopped):
                catch SampledGates::decided(gate, names[:]):
                    verdict: return told(verdict, proposals, names[:])
                    error reason: raise (get stopped else PlanRouteError.Gate(reason))

        # The names stand by the proposals, in whose order the gate judges them.
        def told(verdict: SampledVerdict, proposals: view[RouteProposal], names: view[sview]) -> SampledChange can[Memory.Allocate, Abort.Panic]:
            accepted: bool = SampledGates::admits(verdict)
            match verdict:
                SampledVerdict.Unaffected: SampledChange{accepted: accepted, decision: null, cases: 0, losses: [], short: []}
                SampledVerdict.Short(cases, routes): SampledChange{accepted: accepted, decision: null, cases: cases, losses: [], short: [proposal.route for place, proposal in proposals.enumerate() if any route in routes where route == names[place]]}
                SampledVerdict.Judged(decision, cases, routes): SampledChange{accepted: accepted, decision: decision, cases: cases, losses: [RouteLosses{route: proposals[place].route, losses: route.losses} for place, route in routes.enumerate()], short: []}
