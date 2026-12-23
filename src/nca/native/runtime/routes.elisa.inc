"""
Routes that are kept: which expert or composite answers for a signature, and changes of that which do no harm to what is
known to work (THEORY §43.4, §43.5).

A route has a signature, an expert of a catalog and retained cases, each with whether the route once got it right. A change
proposes other experts for some routes. The present and the proposed ones run on all retained cases of these routes, and the
change is made for all of them or for none: each route may lose only so many cases that it once got right, and so many that it
gets right now. An error changes nothing. A change is undone by proposing the earlier expert, which is judged like any other.

Signatures are words that the caller gives a meaning, such as the numbers of the types; whoever proposes an expert sees to it
that its types fit, for example with `RouteKernel`. The table checks the number of values.
"""
include "../public/dispatching.elisa"
include "../retention/kept_evidence.elisa.inc"

struct RouteNumber:
    number: i64

# A case that the host keeps.
struct RetainedCase:
    number: i64

# What a new table is told about a route.
struct RouteEntry:
    expert: ExpertNumber
    # The words of the signature.
    first: i64
    words: i64
    # Whether the route answers for its signature. Other routes are only kept from harm when their experts change.
    answers: bool

struct RouteTable:
    experts: mutable darray[ExpertNumber]
    arities: darray[i64]
    # The words of all signatures, and for each route where they begin and how many they are.
    words: darray[i64]
    entries: darray[RouteEntry]
    # Routes that answer for a signature, by a hash of it.
    known: dict[i64, i64]
    # The cases of each route end to end, and whether it once got them right.
    ends: darray[i64]
    cases: darray[RetainedCase]
    right: darray[bool]

struct RouteProposal:
    route: RouteNumber
    expert: ExpertNumber

# What the replay may use. The allowance is for each run of one case.
struct ReplayLimits:
    cases: i64
    # How many cases each route may lose.
    losses: i64
    allowed: Allowance

# How the proposed expert does on the cases that the route once got right, and on those that it gets right now.
struct RouteVerdict:
    route: RouteNumber
    earlier: ExpertNumber
    later: ExpertNumber
    cases: i64
    retained: Compared
    present: Compared

struct RouteChange:
    accepted: bool
    # One for each proposal that differs from what the route has, in the order of the routes.
    verdicts: darray[RouteVerdict]

error RouteError:
    # There is no such route, or two proposals are for one.
    Route(route: i64)
    # Two routes answer for the same signature.
    Ambiguous(first: i64, second: i64)
    # The expert takes another number of values than the route's.
    Arity(route: i64)
    # The route has no retained case, so that nothing tells whether a change does harm.
    Unproven(route: i64)
    # The retained cases do not belong to the routes, repeat or contradict one another.
    Evidence
    # There are more cases than the replay may use, or a limit is below nought.
    Limits
    # The host cannot give the values of the route's cases.
    Valueless(route: i64)
    # An expert did not answer a case.
    Unanswered(route: i64, case: i64)

effect ReplayHost:
    # Fills in the values of these cases, one case after another. False where one cannot be had.
    def values(route: RouteNumber, cases: view[RetainedCase], values: mutable view[ValueNumber]) -> bool
    # Whether the route's answer to each case is right.
    def judged(route: RouteNumber, cases: view[RetainedCase], answers: view[ValueNumber], right: mutable view[bool]) -> void

module Routes:
    private:
        # Small enough to count on from.
        def hashed(words: view[i64]) -> i64:
            ((ctx_hash_u64(hash ^ word.u64()) for word in words with hash: u64 = words.len.u64()) >> 2).i64()

        def same(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and (all place in 0..<left.len where left[place] == right[place])

        def signature_of(entry: RouteEntry, words: view[i64]) -> view[i64] can[Abort.Panic]:
            words[entry.first:entry.first + entry.words]

        def is_right(entry: RouteEntry, words: usize) -> bool:
            entry.first >= 0 and entry.words >= 0 and entry.first <= words.i64() - entry.words

        # The routes that answer for signatures. Where two hashes meet, the next free number is taken.
        def answering(entries: view[RouteEntry], words: view[i64]) -> dict[i64, i64] error[RouteError] can[Memory.Allocate, Abort.Panic]:
            for route, entry in entries.enumerate() |known: dict[i64, i64] = {}| -> known:
                if entry.answers:
                    place, holder = searched(known, entries, words, signature_of(entry, words))
                    raise RouteError.Ambiguous(holder, route.i64()) if holder >= 0
                    known.put(place, route.i64())

        # The route that answers for a signature, or -1, and where it stands or would.
        def searched(known: dict[i64, i64]&, entries: view[RouteEntry], words: view[i64], signature: view[i64]) -> (place: i64, route: i64) can[Abort.Panic]:
            while true |place: i64 = hashed(signature)|:
                _ =
                    route: i64 = get known[place] else return (place, -1)
                    return (place, route) if same(signature_of(entries[route], words), signature)
                place <- place + 1

        # Each route's distinct cases.
        def merged(given: Evaluations, routes: usize) -> RouteCases error[RouteError] can[Memory.Allocate, Abort.Panic]:
            catch KeptEvidence::merged(given, routes, given.records[0:0], given.records.len.i64()):
                cases: cases
                error _: raise RouteError.Evidence

        def cases_of(table: RouteTable&, route: i64) -> (first: i64, stop: i64) can[Abort.Panic]:
            (table.ends[route - 1] if route > 0 else 0, table.ends[route])

        # The proposals that change something, by their routes.
        def changing(table: RouteTable&, state: CatalogState&, proposals: view[RouteProposal]) -> darray[RouteProposal] error[RouteError, DispatchError] can[Memory.Allocate, Abort.Panic]:
            proposed: darray[i64] =
                for proposal in proposals |experts: darray[i64] = [-1 for _ in table.experts]| -> experts:
                    route: i64 = proposal.route.number
                    raise RouteError.Route(route) if route < 0 or route >= table.experts.count.i64() or experts[route] >= 0
                    raise DispatchError.Unknown(proposal.expert) if not Catalogs::has(state, proposal.expert)
                    raise RouteError.Arity(route) if state.experts[proposal.expert.number].arity != table.arities[route]
                    experts[route] <- proposal.expert.number
            [RouteProposal{route: RouteNumber{number: route.i64()}, expert: ExpertNumber{number: expert}} for route, expert in proposed.enumerate() if expert >= 0 and expert != table.experts[route].number]

        # That every proposal can be judged within the limits, before anything runs.
        def judgeable(table: RouteTable&, proposals: view[RouteProposal], limits: ReplayLimits) -> void error[RouteError] can[Abort.Panic]:
            raise RouteError.Limits if limits.cases < 0 or limits.losses < 0
            for proposal in proposals |taken: i64 = 0|:
                first, stop = cases_of(table, proposal.route.number)
                raise RouteError.Unproven(proposal.route.number) if first == stop
                taken <- taken + stop - first
                raise RouteError.Limits if taken > limits.cases

        # Whether the allowance of one case covers the dearest way through an expert, so that no case needs watching.
        def covers_dearest(allowed: Allowance, entry: InstalledExpert, count: i64) -> bool:
            entry.most_calls <= (get allowed.calls else 9223372036854775807 / max(count, 1)) and entry.most_calls <= 9223372036854775807 / max(count, 1) and entry.most_funds <= (get allowed.funds else entry.most_funds)

        # Runs an expert on cases that each have the allowance to themselves, and gives the first that it does not answer or -1.
        def unanswered(state: CatalogState&, revision: i64, expert: ExpertNumber, granted: DeclaredEffects, allowed: Allowance, cases: CaseTable, answers: mutable view[ValueNumber]) -> i64 error[DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            ends: mutable darray[CaseEnd] = [CaseEnd.Waiting for _ in answers]
            if covers_dearest(allowed, state.experts[expert.number], cases.count):
                _ = try Dispatch::run(state, revision, expert, granted, Allowance{calls: state.experts[expert.number].most_calls * cases.count}, cases, answers, ends[:])
            else:
                for case in 0..<cases.count |answers, ends|:
                    _ = try Dispatch::run(state, revision, expert, granted, allowed, CaseTable{values: cases.values[case * cases.arity:(case + 1) * cases.arity], arity: cases.arity, count: 1}, answers[case:case + 1], ends[case:case + 1])
                    break if ends[case] != CaseEnd.Answered
            for case, end in ends.enumerate():
                return case.i64() if end != CaseEnd.Answered
            -1

        def answers_of(table: RouteTable&, state: CatalogState&, revision: i64, proposal: RouteProposal, granted: DeclaredEffects, allowed: Allowance, values: view[ValueNumber]) -> darray[ValueNumber] error[RouteError, DispatchError] can[ExpertHost, Memory.Allocate, Abort.Panic]:
            first, stop = cases_of(table, proposal.route.number)
            answers: mutable darray[ValueNumber] = [ValueNumber{number: -1} for _ in first..<stop]
            _ = |answers|
                stopped: i64 = try unanswered(state, revision, proposal.expert, granted, allowed, CaseTable{values: values, arity: table.arities[proposal.route.number], count: stop - first}, answers[:])
                raise RouteError.Unanswered(proposal.route.number, table.cases[first + stopped].number) if stopped >= 0
            answers

        # Which of a route's cases an expert gets right.
        def outcomes(table: RouteTable&, state: CatalogState&, revision: i64, proposal: RouteProposal, granted: DeclaredEffects, allowed: Allowance, values: view[ValueNumber]) -> darray[u8] error[RouteError, DispatchError] can[ExpertHost, ReplayHost, Memory.Allocate, Abort.Panic]:
            first, stop = cases_of(table, proposal.route.number)
            right: mutable darray[bool] = [false for _ in first..<stop]
            _ = |right|
                answers: darray[ValueNumber] = try answers_of(table, state, revision, proposal, granted, allowed, values)
                ReplayHost.judged(proposal.route, table.cases[first:stop], answers[:], right[:])
            [1.u8() if is_right else 0.u8() for is_right in right]

        def values_of(table: RouteTable&, route: RouteNumber) -> darray[ValueNumber] error[RouteError] can[ReplayHost, Memory.Allocate, Abort.Panic]:
            first, stop = cases_of(table, route.number)
            values: mutable darray[ValueNumber] = [ValueNumber{number: -1} for _ in 0..<(stop - first) * table.arities[route.number]]
            raise RouteError.Valueless(route.number) if not ReplayHost.values(route, table.cases[first:stop], values[:])
            values

        def compared(earlier: view[u8], later: view[u8]) -> Compared error[RouteError] can[Abort.Panic]:
            catch KeptEvidence::compared(earlier, later):
                found: found
                error _: raise RouteError.Evidence

        def judged(table: RouteTable&, state: CatalogState&, revision: i64, proposal: RouteProposal, granted: DeclaredEffects, allowed: Allowance) -> RouteVerdict error[RouteError, DispatchError] can[ExpertHost, ReplayHost, Memory.Allocate, Abort.Panic]:
            first, stop = cases_of(table, proposal.route.number)
            earlier: ExpertNumber = table.experts[proposal.route.number]
            present, later =
                values: darray[ValueNumber] = try values_of(table, proposal.route)
                now: darray[u8] = try outcomes(table, state, revision, RouteProposal{route: proposal.route, expert: earlier}, granted, allowed, values[:])
                (now, try outcomes(table, state, revision, proposal, granted, allowed, values[:]))
            retained: darray[u8] = [1.u8() if once else 0.u8() for once in table.right[first:stop]]
            RouteVerdict{route: proposal.route, earlier: earlier, later: proposal.expert, cases: stop - first, retained: try compared(retained[:], later[:]), present: try compared(present[:], later[:])}

    public:
        # A table of routes with their retained cases. `given` names routes by their places among the entries.
        def opened(state: CatalogState&, entries: view[RouteEntry], words: view[i64], given: Evaluations) -> RouteTable error[RouteError] can[Memory.Allocate, Abort.Panic]:
            for route, entry in entries.enumerate():
                raise RouteError.Route(route.i64()) if not is_right(entry, words.len) or not Catalogs::has(state, entry.expert)
            merged_cases: RouteCases = try merged(given, entries.len)
            RouteTable{
                experts: [entry.expert for entry in entries],
                arities: [state.experts[entry.expert.number].arity for entry in entries],
                words: words.clone(),
                entries: entries.clone(),
                known: try answering(entries, words),
                ends: merged_cases.ends,
                cases: [RetainedCase{number: given.records[place]} for place in merged_cases.places],
                right: [given.right[place] != 0 for place in merged_cases.places]}

        # The route that answers for a signature, or null: nothing answers for one that nobody registered.
        def route(table: RouteTable&, signature: view[i64]) -> RouteNumber? can[Abort.Panic]:
            found: i64 = searched(table.known, table.entries[:], table.words[:], signature).route
            return null if found < 0
            RouteNumber{number: found}

        # The expert that a route has now.
        def expert(table: RouteTable&, route: RouteNumber) -> ExpertNumber can[Abort.Panic]:
            requires route.number >= 0 and route.number < table.experts.count.i64()
            table.experts[route.number]

        # Gives routes other experts if that does no harm. `revision` is that of the catalog when the caller got the numbers.
        def changed(table: mutable RouteTable&, state: CatalogState&, revision: i64, proposals: view[RouteProposal], granted: DeclaredEffects, limits: ReplayLimits) -> RouteChange error[RouteError, DispatchError] can[ExpertHost, ReplayHost, Memory.Allocate, Abort.Panic]:
            verdicts: darray[RouteVerdict] =
                changes: darray[RouteProposal] = try changing(table, state, proposals)
                try judgeable(table, changes[:], limits)
                for change in changes |verdicts: darray[RouteVerdict] = []| -> verdicts:
                    verdicts.push(try judged(table, state, revision, change, granted, limits.allowed))
            accepted: bool = all verdict in verdicts where verdict.retained.losses <= limits.losses and verdict.present.losses <= limits.losses
            if accepted:
                for verdict in verdicts |table|:
                    table.experts[verdict.route.number] <- verdict.later
            RouteChange{accepted: accepted, verdicts: verdicts}

        # Lets experts give way to others in every route that uses them, however deep in a composite, if that does no harm.
        # Otherwise the catalog is as it was.
        def replaced(table: mutable RouteTable&, state: mutable CatalogState&, revision: i64, changes: view[ExpertChange], granted: DeclaredEffects, limits: ReplayLimits) -> RouteChange error[RouteError, DispatchError, CatalogError] can[ExpertHost, ReplayHost, Memory.Allocate, Abort.Panic]:
            mark: CatalogMark = Catalogs::mark(state)
            catch substituted(table, state, revision, changes, granted, limits):
                change:
                    Catalogs::forgotten(state, &mark) if not change.accepted
                    change
                error reason:
                    Catalogs::forgotten(state, &mark)
                    raise reason

    private:
        def substituted(table: mutable RouteTable&, state: mutable CatalogState&, revision: i64, changes: view[ExpertChange], granted: DeclaredEffects, limits: ReplayLimits) -> RouteChange error[RouteError, DispatchError, CatalogError] can[ExpertHost, ReplayHost, Memory.Allocate, Abort.Panic]:
            proposals: darray[RouteProposal] = [RouteProposal{route: RouteNumber{number: route.i64()}, expert: expert} for route, expert in (try Catalogs::changed(state, table.experts[:], changes)).enumerate()]
            try changed(table, state, revision, proposals[:], granted, limits)
