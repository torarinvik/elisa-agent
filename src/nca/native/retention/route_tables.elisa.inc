"""
A table of routes (THEORY §43.4, §43.5, §43.7) over plans that somebody else holds, for `public/routes/plan_routes.elisa` and for
Python. Whoever has the plans says by `RoutedPlans` which there are, by `RouteEvidence` what is attested, by `ExpertContents` what
experts are, and tries plans on cases by `RouteTrials`.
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
    # What was attested when the plan came in.
    cases: mutable darray[KeptCase]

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

module RouteTables:
    public:
        def kept(routes: view[PlanRoute]) -> PlanRouteTables error[PlanRouteError] can[RoutedPlans, RouteEvidence, ExpertContents, Memory.Allocate, Abort.Panic]:
            for place, route in routes.enumerate() |held: PlanRouteTables = PlanRouteTables{routes: [], names: KeyTables::empty(), signatures: no_signatures(), contents: []}| -> held:
                raise PlanRouteError.Route(place.i64()) if route.name.len == 0 or KeyTables::number(&held.names, 0, route.name[:]) >= 0
                raise PlanRouteError.Types(place.i64()) if not RoutedPlans.fits(route.plan, route.inputs, route.output)
                _ = KeyTables::added(&held.names, 0, route.name[:])
                kept_route(&held, route, try RouteEvidence.attested(RouteNumber{number: place.i64()}, route.name))
                raise PlanRouteError.Ambiguous(place.i64()) if route.answers and not answers_now(&held.signatures, route.inputs, route.output, RouteNumber{number: place.i64()})
                for known in try contents_of(&held, held.routes[place].experts[:]) |held|:
                    held.contents.push(KnownContent{expert: known.expert, content: known.content.clone()})

        # The same routes once more, so that one of the two can change.
        def copied(table: PlanRouteTables&) -> PlanRouteTables can[Memory.Allocate, Abort.Panic]:
            table.clone()

        # The route with a name, or null.
        def named(table: PlanRouteTables&, name: sview) -> RouteNumber? can[Abort.Panic]:
            number: i64 = KeyTables::number(&table.names, 0, name[:])
            RouteNumber{number: number} if number >= 0 else null

        # The routes whose plans may ask an expert, in their order.
        def asking(table: PlanRouteTables&, expert: ExpertNumber) -> darray[RouteNumber] can[Memory.Allocate, Abort.Panic]:
            [RouteNumber{number: place.i64()} for place, route in table.routes.enumerate() if any asked in route.experts where asked.number == expert.number]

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

        # Gives routes other plans if that does no harm to any attested case.
        def changed(table: mutable PlanRouteTables&, proposals: view[RouteProposal], limits: ReplayLimits) -> RouteChange error[PlanRouteError] can[RoutedPlans, RouteEvidence, RouteTrials, ExpertContents, Memory.Allocate, Abort.Panic]:
            raise PlanRouteError.Limits if limits.cases < 0 or limits.losses < 0
            change: PreparedChange = try prepared(table, proposals)
            raise PlanRouteError.Limits if (sum + cases.count.i64() for cases in change.cases with sum: i64 = 0) > limits.cases
            verdicts: darray[RouteVerdict] =
                for place, proposal in change.proposals.enumerate() |verdicts: darray[RouteVerdict] = []| -> verdicts:
                    verdicts.push(try judged(table, proposal, change.cases[place][:]))
            concluded(table, &change, verdicts, limits.losses)

        # The same on cases that a gate draws, which gets every attested case first.
        def sampled(table: mutable PlanRouteTables&, proposals: view[RouteProposal], gate: mutable SampledGate&) -> SampledChange error[PlanRouteError] can[RoutedPlans, RouteEvidence, RouteTrials, ExpertContents, Memory.Allocate, Memory.Release, Abort.Panic]:
            change: PreparedChange = try prepared(table, proposals)
            for place, proposal in change.proposals.enumerate() |gate|:
                try supplied(gate, table, proposal.route, change.cases[place][:])
            made: SampledChange = |gate|
                try drawn(table, change.proposals[:], gate)
            if made.accepted:
                adopted(table, &change)
            made

    private:
        const Between: u8 = 0

        # A change that may be judged: what differs from what the routes have, by their order, the experts of each new plan, the
        # attested cases of each, and what experts are that the table didn't know.
        struct PreparedChange:
            proposals: darray[RouteProposal]
            experts: darray[darray[ExpertNumber]]
            cases: darray[darray[KeptCase]]
            contents: darray[KnownContent]

        # No name of a type has a nought in it.
        def signature_of(inputs: view[sview], output: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for input in inputs |signature: darray[u8] = output[:].clone()| -> signature:
                signature.push(Between)
                signature.extend(input[:])

        def fits_route(plan: Kernels::PlanNumber, route: KnownRoute&) -> bool can[RoutedPlans, Memory.Allocate, Abort.Panic]:
            inputs: darray[sview] = [input[:].sview() for input in route.inputs]
            RoutedPlans.fits(plan, inputs[:], route.output[:].sview())

        def kept_route(table: mutable PlanRouteTables&, route: PlanRoute, cases: darray[KeptCase]) -> void can[RoutedPlans, Memory.Allocate, Abort.Panic]:
            table.routes.push(KnownRoute{name: route.name[:].clone(), inputs: [input[:].clone() for input in route.inputs], output: route.output[:].clone(), plan: route.plan, experts: RoutedPlans.reach(route.plan), cases: cases.clone()})

        # Whether all of `cases` are among the attested ones, as right or wrong as they were.
        def all_attested(cases: view[KeptCase], now: view[KeptCase]) -> bool can[Memory.Allocate, Abort.Panic]:
            known: dict[sview, bool] =
                for case in now |known: dict[sview, bool] = {}| -> known:
                    known.put(case.name[:].sview(), case.right)
            all case in cases where (get known[case.name[:].sview()] else not case.right) == case.right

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

        # The proposals that change something, by their routes.
        def changing(table: PlanRouteTables&, proposals: view[RouteProposal]) -> darray[RouteProposal] error[PlanRouteError] can[RoutedPlans, Memory.Allocate, Abort.Panic]:
            proposed: darray[i64] =
                for proposal in proposals |plans: darray[i64] = [-1 for _ in table.routes]| -> plans:
                    route: i64 = proposal.route.number
                    raise PlanRouteError.Route(route) if route < 0 or route >= table.routes.count.i64() or plans[route] >= 0
                    raise PlanRouteError.Types(route) if not fits_route(proposal.plan, &table.routes[route])
                    plans[route] <- proposal.plan.number
            [RouteProposal{route: RouteNumber{number: route.i64()}, plan: Kernels::PlanNumber{number: plan}} for route, plan in proposed.enumerate() if plan >= 0 and plan != table.routes[route].plan.number]

        # Everything about a change that is known without running a plan.
        def prepared(table: PlanRouteTables&, proposals: view[RouteProposal]) -> PreparedChange error[PlanRouteError] can[RoutedPlans, RouteEvidence, ExpertContents, Memory.Allocate, Abort.Panic]:
            changes: darray[RouteProposal] = try changing(table, proposals)
            cases: darray[darray[KeptCase]] =
                for change in changes |cases: darray[darray[KeptCase]] = []| -> cases:
                    now: darray[KeptCase] = try RouteEvidence.attested(change.route, table.routes[change.route.number].name[:].sview())
                    raise PlanRouteError.Untrusted(change.route.number) if not all_attested(table.routes[change.route.number].cases[:], now[:])
                    raise PlanRouteError.Unproven(change.route.number) if now.count == 0
                    cases.push(now)
            experts: darray[darray[ExpertNumber]] = [RoutedPlans.reach(change.plan) for change in changes]
            contents: darray[KnownContent] =
                asked: mutable darray[ExpertNumber] = [expert for change in changes for expert in table.routes[change.route.number].experts]
                asked.extend([expert for later in experts for expert in later][:])
                try contents_of(table, asked[:])
            PreparedChange{proposals: changes, experts: experts, cases: cases, contents: contents}

        def concluded(table: mutable PlanRouteTables&, change: PreparedChange&, verdicts: darray[RouteVerdict], losses: i64) -> RouteChange can[Memory.Allocate, Abort.Panic]:
            accepted: bool = all verdict in verdicts where verdict.retained.losses <= losses and verdict.present.losses <= losses
            if accepted:
                adopted(table, change)
            RouteChange{accepted: accepted, verdicts: verdicts}

        # Has the routes go by the new plans, and keeps what was attested for the next change.
        def adopted(table: mutable PlanRouteTables&, change: PreparedChange&) -> void can[Memory.Allocate, Abort.Panic]:
            for place, proposal in change.proposals.enumerate() |table|:
                table.routes[proposal.route.number].plan <- proposal.plan
                table.routes[proposal.route.number].experts <- change.experts[place].clone()
                table.routes[proposal.route.number].cases <- [KeptCase{name: case.name.clone(), right: case.right} for case in change.cases[place]]
            for known in change.contents |table|:
                table.contents.push(KnownContent{expert: known.expert, content: known.content.clone()})

        def judged(table: PlanRouteTables&, proposal: RouteProposal, cases: view[KeptCase]) -> RouteVerdict error[PlanRouteError] can[RouteTrials, Memory.Allocate, Abort.Panic]:
            plans: Kernels::PlanNumber[2] = [table.routes[proposal.route.number].plan, proposal.plan]
            once: darray[bool] = [case.right for case in cases]
            right: darray[bool] =
                names: darray[sview] = [case.name[:].sview() for case in cases]
                try tried(table, proposal.route, plans[:], names[:])
            RouteVerdict{
                route: proposal.route, earlier: plans[0], later: plans[1],
                cases: [KeptCase{name: case.name.clone(), right: right[cases.len + place]} for place, case in cases.enumerate()],
                retained: KeptEvidence::changed(once[:], right[cases.len:2 * cases.len]),
                present: KeptEvidence::changed(right[0:cases.len], right[cases.len:2 * cases.len])}

        def tried(table: PlanRouteTables&, route: RouteNumber, plans: view[Kernels::PlanNumber], cases: view[sview]) -> darray[bool] error[PlanRouteError] can[RouteTrials, Memory.Allocate, Abort.Panic]:
            right: mutable darray[bool] = [false for _ in 0..<plans.len * cases.len]
            _ = |right|
                types: darray[sview] = [input[:].sview() for input in table.routes[route.number].inputs]
                try RouteTrials.right(route, plans, types[:], cases, right[:])
            right

        # Gives a gate the attested cases of a route that it hasn't got. Those that it has unused must all be attested.
        def supplied(gate: mutable SampledGate&, table: PlanRouteTables&, route: RouteNumber, cases: view[KeptCase]) -> void error[PlanRouteError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            catch added_to(gate, table.routes[route.number].name[:].sview(), cases):
                _: return
                SampledGateError.Disagree: raise PlanRouteError.Untrusted(route.number)
                error reason: raise PlanRouteError.Gate(reason)

        def added_to(gate: mutable SampledGate&, route: sview, cases: view[KeptCase]) -> void error[SampledGateError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            names: darray[sview] = [case.name[:].sview() for case in cases]
            raise SampledGateError.Disagree if any unused in SampledGates::unused(gate, route) where not (any known in names where known == unused)
            right: darray[bool] = [case.right for case in cases]
            retained: RouteEvaluation[1] = [RouteEvaluation{route: route, cases: names[:], right: right[:]}]
            try SampledGates::add(gate, retained[:])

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
