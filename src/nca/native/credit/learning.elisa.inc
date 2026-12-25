"""
Learning how much each of the ways proposed for a case is believed (THEORY §82.9, §82.14).

The ways that wrote a case's right value share one unit of credit, each by its belief, at the case's place, at each wider
one and anywhere (NCA.shared_credit_is_one). The credit of all the cases held is shared anew a few times, each time by
the beliefs that the last gave. Of several trusts, that one is kept under which what was met elsewhere would best have
foretold each group of places.
"""
include "./writing.elisa.inc"
include "./sums.elisa.inc"

extern log(value: f64) -> f64

struct CreditLearner:
    memory: owned region
    rule: CreditRule
    names: mutable CreditNames @memory
    beliefs: mutable Beliefs @memory
    cases: mutable WrittenCases @memory
    # The trusts to choose from, and the groups met and the cases held when one was last chosen.
    trusts: darray[f64] @memory
    fitted_groups: mutable i64
    fitted_cases: mutable i64
    # The credit being shared, and the beliefs in the ways that wrote one case.
    shared: mutable CreditTable @memory
    held: mutable darray[f64] @memory

module CreditLearning:
    private:
        def give(learner: mutable CreditLearner&, place: i64, way: i64, share: f64) -> void can[Memory.Allocate, Abort.Panic]:
            Credits::add_share(&learner.shared, place, way, share)
            for wide in Rows::row(&learner.names.wider, place) |learner|:
                Credits::add_share(&learner.shared, wide, way, share)
            Credits::add_share(&learner.shared, 0, way, share)

        # Gives a case's unit of credit to the ways that wrote its value.
        def share_case(learner: mutable CreditLearner&, case: i64) -> void can[Memory.Allocate, Abort.Panic]:
            learner.held.resize(0)
            for proposal in 0..<Rows::size(&learner.cases.proposals, case) / 3 |learner|:
                way, value, fewer = Cases::proposal(&learner.cases, case, proposal)
                learner.held.push(Believing::believed(&learner.beliefs, &learner.names, &learner.rule, learner.cases.places[case], way, fewer)) if value == learner.cases.values[case]
            _ = |learner|
                every: f64 = Sums::compensated(learner.held[:])
                return if learner.held.count == 0 or every <= 0.0
                for proposal in 0..<Rows::size(&learner.cases.proposals, case) / 3 |learner, right: usize = 0|:
                    way, value, _ = Cases::proposal(&learner.cases, case, proposal)
                    continue if value != learner.cases.values[case]
                    give(learner, learner.cases.places[case], way, learner.held[right] / every)
                    right <- right + 1
            Credits::add_count(&learner.shared, learner.cases.places[case], 1.0)
            for wide in Rows::row(&learner.names.wider, learner.cases.places[case]) |learner|:
                Credits::add_count(&learner.shared, wide, 1.0)
            Credits::add_count(&learner.shared, 0, 1.0)

        # How likely the right values of all cases are under a trust, each judged without the votes of its own group.
        def likelihood(learner: CreditLearner&, trust: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            for case in 0..<Cases::count(&learner.cases) |likely: f64 = 0.0, good: darray[f64] = [], every: darray[f64] = []| -> likely:
                good.resize(0)
                every.resize(0)
                _ = |good, every|
                    group: i64 = TablePlaces::group(&learner.names, learner.cases.places[case])
                    for proposal in 0..<Rows::size(&learner.cases.proposals, case) / 3 |good, every|:
                        way, value, fewer = Cases::proposal(&learner.cases, case, proposal)
                        belief: f64 = Believing::anywhere(&learner.beliefs, &learner.names, &learner.rule, way, fewer, group, trust)
                        every.push(belief)
                        good.push(belief) if value == learner.cases.values[case]
                right, all = (Sums::compensated(good[:]), Sums::compensated(every[:]))
                likely <- likely + log(right / all) if right > 0.0 and all > 0.0 else likely

        # Keeps, of the trusts offered, the likeliest; anew when a group is new or the cases grew by three tenths. The one
        # held stays unless another is likelier.
        def choose_trust(learner: mutable CreditLearner&) -> void can[Memory.Allocate, Abort.Panic]:
            groups, cases = (learner.beliefs.votes.group_places.count.i64(), Cases::count(&learner.cases))
            return if learner.trusts.count < 2 or groups < 2 or groups == learner.fitted_groups and 10 * cases < 13 * learner.fitted_cases
            learner.fitted_groups <- groups
            learner.fitted_cases <- cases
            learner.beliefs.trust <-
                kept: f64 = learner.beliefs.trust
                least: f64 = likelihood(learner, kept)
                for trust in learner.trusts |chosen: f64 = kept, best: f64 = least| -> chosen:
                    continue if trust == kept
                    likely: f64 = likelihood(learner, trust)
                    if likely > best + 1.0e-9 * (best if best >= 0.0 else -best):
                        best <- likely
                        chosen <- trust

    public:
        def opened(rule: CreditRule, trusts: view[f64]) -> CreditLearner error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if rule.rounds < 0 or not (rule.weight > 0.0) or rule.parted and not (rule.hold > 0.0) or any trust in trusts where not (trust > 0.0)
            region memory(4096)
            # Place 0, which is anywhere, lies in no other.
            CreditLearner{memory: move memory, rule: rule, names: CreditNames{wider: NumberRows{values: [], ends: [0]}, parts: Rows::empty(), slots: [], first: []}, beliefs: Believing::unmet(trusts[0] if trusts.len > 0 else 0.0), cases: Cases::empty(), trusts: trusts.clone(), fitted_groups: 0, fitted_cases: 0, shared: Credits::empty(), held: []}

        # Names places, each by the places that it lies in, the nearest first, which may be among those named here.
        def add_places(learner: mutable CreditLearner&, wider: view[i64], ends: view[i64]) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if (ends[ends.len - 1] if ends.len > 0 else 0) != wider.len.i64()
            raise CreditError.Malformed if any wide in wider where wide < 0 or wide >= TablePlaces::count(&learner.names) + ends.len.i64()
            raise CreditError.Malformed if any place in 0..<ends.len where ends[place] < (ends[place - 1] if place > 0 else 0)
            for place, end in ends.enumerate() |learner|:
                Rows::add(&learner.names.wider, wider[(ends[place - 1] if place > 0 else 0):end])

        # Names a part of ways by its slot, which is an old one or the next, and what it is believed at first.
        def add_part(learner: mutable CreditLearner&, slot: i64, first: f64) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if not learner.rule.parted or slot < 0 or slot > learner.names.slots.count.i64()
            learner.names.slots.push(slot)
            learner.names.first.push(first)

        # Names a way by what it is believed at first, or by its parts.
        def add_way(learner: mutable CreditLearner&, first: f64, parts: view[i64]) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if not learner.rule.parted and parts.len > 0 or any part in parts where part < 0 or part >= learner.names.slots.count.i64()
            learner.names.first.push(first) if not learner.rule.parted
            Rows::add(&learner.names.parts, parts)

        # Forgets the names given after the first places, ways and parts, of which nothing was learned or taken.
        def forget(learner: mutable CreditLearner&, places: i64, ways: i64, parts: i64) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if places < 1 or places > TablePlaces::count(&learner.names) or ways < 0 or ways > learner.names.parts.ends.count.i64() or parts < 0 or parts > learner.names.slots.count.i64()
            cut(&learner.names.wider, places)
            cut(&learner.names.parts, ways)
            learner.names.slots.resize(parts.usize())
            learner.names.first.resize((parts if learner.rule.parted else ways).usize())

        def cut(rows: mutable NumberRows&, count: i64) -> void can[Memory.Allocate, Abort.Panic]:
            rows.values.resize((rows.ends[count - 1] if count > 0 else 0).usize())
            rows.ends.resize(count.usize())

        # Whether a place and a way were named.
        def named(learner: CreditLearner&, place: i64, way: i64) -> bool:
            place >= 0 and place < TablePlaces::count(&learner.names) and way >= 0 and way < learner.names.parts.ends.count.i64()

        # The first of the proposals that write the value believed most, or -1.
        def written(learner: CreditLearner&, place: i64, proposals: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            written: mutable Written = Writing::empty()
            _ = |written|
                Writing::gather(&written, &learner.beliefs, &learner.names, &learner.rule, place, proposals)
            _, proposal = Writing::best(&written)
            proposal

        # Adds cases and shares all credit anew.
        def learn(learner: mutable CreditLearner&, cases: WrittenCases&) -> void error[CreditError] can[Memory.Allocate, Abort.Panic]:
            raise CreditError.Malformed if not Cases::named(cases, &learner.names)
            for case, place in cases.places.enumerate() |learner|:
                learner.cases.places.push(place)
                learner.cases.values.push(cases.values[case])
                Rows::add(&learner.cases.proposals, Rows::row(&cases.proposals, case.i64()))
            for _ in 0..<learner.rule.rounds |learner|:
                Credits::clear(&learner.shared)
                for case in 0..<Cases::count(&learner.cases) |learner|:
                    share_case(learner, case)
                Credits::clear(&learner.beliefs.own)
                Credits::add_all(&learner.beliefs.own, &learner.shared)
                Votes::tally(&learner.beliefs, &learner.names, learner.rule.parted)
            choose_trust(learner)
