"""
Actions joined under turns (§54.8). Taken in turn, each action joins an earlier group under
the turn that explains the two most cheaply together, when that is cheaper than apart; a
group is explained by its one cheapest probe or none (ProbeCosts with one kind and sets of one).
With `weighted`, an offer is worth taking only when it gains more than the square root of the
judgements it joins, and a join held before stays while it gains within that of the best.
"""

module TurnAlignment:
    public:
        # Materialize one aligned row per judgement without expanding the turn table.
        def apply(raw: view[i64], probes: usize, turns: view[i64], chosen: view[i64], aligned: mutable view[i64]) -> void can[Abort.Panic]:
            for row, turn in chosen.enumerate() |aligned|:
                aligned[row * probes:(row + 1) * probes] <-
                    [raw[row * probes + turns[turn.usize() * probes + probe].usize()] for probe in 0..<probes]

        # The judgements: `raw` holds `probes` codes a row, `actions` each row's action, numbered
        # from 0 by first judgement, `good` each verdict; `turns` holds `probes` places a turn,
        # the first the identity.
        struct AlignedJudgements:
            raw: view[i64]
            probes: usize
            actions: view[i64]
            good: view[u8]
            turns: view[i64]
            values: usize

        # Writes each action's group (the action it joined, or itself) and turn into `frames`,
        # two entries an action; `held` gives the frames before in the same form, -1 for none.
        def aligned(judged: AlignedJudgements&, weighted: bool, price: f64, held: view[i64], frames: mutable view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            requires frames.len == held.len and frames.len % 2 == 0
            for action in 0..<frames.len / 2 |frames, members: mutable darray[i64] = [-1 for _ in judged.actions], turned: mutable darray[i64] = [0 for _ in judged.actions], costs: mutable darray[f64] = [0.0 for _ in 0..<frames.len / 2]|:
                costs[action] <- cost_of(judged, members[:], turned[:], Joining{group: -1, action: action.i64(), turn: 0}, price)
                chosen: Offer = joining(judged, members[:], turned[:], costs[:], action.i64(), Holding{group: held[2 * action], turn: held[2 * action + 1], weighted: weighted}, price)
                frames[2 * action] <- (chosen.group if chosen.group >= 0 else action.i64())
                frames[2 * action + 1] <- (chosen.turn if chosen.group >= 0 else 0)
                for row in 0..<judged.actions.len |members, turned|:
                    continue if judged.actions[row] != action.i64()
                    members[row] <- frames[2 * action]
                    turned[row] <- frames[2 * action + 1]
                if chosen.group >= 0:
                    costs[chosen.group.usize()] <- cost_of(judged, members[:], turned[:], Joining{group: chosen.group, action: -1, turn: 0}, price)

        # Marks in `alike`, a row of turns for each action, each turn past the first whose
        # turned copies, judged with the action's own judgements, cost less than twice the
        # judgements alone and the square root of their number (§54.10). Cells past the last
        # whole row are left as they were.
        def likenesses(judged: AlignedJudgements&, price: f64, alike: mutable view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            requires judged.probes > 0 and judged.turns.len >= judged.probes
            turns: usize = judged.turns.len / judged.probes
            for kind in 0..<alike.len / turns |alike|:
                likeness(judged, kind.i64(), price, alike[kind * turns:(kind + 1) * turns])

        # The same for one action, whose row of turns is `alike`.
        def likeness(judged: AlignedJudgements&, kind: i64, price: f64, alike: mutable view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            requires judged.probes > 0 and alike.len == judged.turns.len / judged.probes
            rows: darray[i64] = [row.i64() for row in 0..<judged.actions.len if judged.actions[row] == kind]
            twice: darray[i64] = [rows[index % rows.count] for index in 0..<(2 * rows.count)]
            most: f64 =
                still: darray[i64] = [0 for _ in rows]
                2.0 * cost_through(judged, rows[:], still[:], price) + sqrt(rows.count.f64())
            for place in 0..<alike.len |alike|:
                alike[place] <-
                    turns_of: darray[i64] = [(0 if index < rows.count else place.i64()) for index in 0..<twice.count]
                    (1 if place > 0 and cost_through(judged, twice[:], turns_of[:], price) < most else 0)

        # The alike images of one action's judgements: `codes` holds `probes` codes a judgement,
        # `images` holds `probes` places for each image, the first the identity, and `view` the
        # probes read after the pivot.
        struct Imaging:
            codes: view[i64]
            probes: usize
            good: view[u8]
            images: view[i64]
            view_probes: view[i64]
            values: usize

        # The probe among `candidates` that tells the images apart most cheaply (§54.10): each
        # judgement read in its image that reads first by the pivot as each image places it, then
        # by the view, explained
        # by one probe or none. `held` (or -1 for none) keeps its place unless a candidate is
        # strictly cheaper; the earliest of equals. Returns the pivot, or -1 for none.
        def pivot(imaging: Imaging&, candidates: view[i64], held: i64, price: f64) -> i64 can[Memory.Allocate, Abort.Panic]:
            least, best =
                for candidate in candidates |least: mutable f64 = imaged_cost(imaging, held, price), best: mutable i64 = held| -> (least, best):
                    least, best <-
                        cost: f64 = imaged_cost(imaging, candidate, price)
                        ((cost, candidate) if cost < least else (least, best))
            best

        # `row`, `probes` codes, in the image of `images` that reads first by `pivot` as each
        # image places it (none when negative) and then the view: what an alike action reads.
        def first_image(row: view[i64], probes: usize, images: view[i64], view_probes: view[i64], pivot: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            verdicts: darray[u8] = []
            imaging: Imaging = Imaging{codes: row, probes: probes, good: verdicts[:], images: images, view_probes: view_probes, values: 0}
            order, width = FirstImages::ordered(imaging.images, imaging.probes, imaging.view_probes, pivot)
            read_first(imaging, order[:], width)

        # The `count` probes, at most all, cheapest to explain `imaging`'s judgements by alone:
        # each probe's classes' minorities and `price` for each class judged, the earliest
        # among equals, in that order. The pivot search's shortlist.
        def ranked(imaging: Imaging&, price: f64, count: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            costs: darray[f64] = [alone_cost(imaging, probe, price) for probe in 0..<imaging.probes]
            for _ in 0..<(count if count < imaging.probes else imaging.probes) |listed: mutable darray[i64] = []| -> listed:
                listed.push((probe if not (any taken in listed where taken == probe.i64()) and (best >= costs.count or costs[probe] < costs[best]) else best for probe in 0..<costs.count with best: usize = costs.count).i64())

    # The rows read: those of `group` through their own turns, and those of `action` through `turn`.
    struct Joining:
        group: i64
        action: i64
        turn: i64

    # The join an action held before, and whether offers are weighed by the judgements they join.
    struct Holding:
        group: i64
        turn: i64
        weighted: bool

    # An offer to join `group`'s group (an action, or -1 for none) under `turn`.
    struct Offer:
        group: i64
        turn: i64
        gain: f64
        weight: f64

    # The offer kept: of the offers, the first with the greatest gain, or the held join while it
    # gains within its weight of that; none unless it gains more than minus its weight.
    def joining(judged: AlignedJudgements&, members: view[i64], turned: view[i64], costs: view[f64], action: i64, holding: Holding&, price: f64) -> Offer can[Memory.Allocate, Abort.Panic]:
        none: Offer = Offer{group: -1, turn: 0, gain: 0.0, weight: 0.0}
        taken: Offer =
            offers: darray[Offer] = [offer_of(judged, members, turned, costs[group.usize()] + costs[action.usize()], Joining{group: group, action: action, turn: turn.i64()}, holding.weighted, price) for group in 0..<action if any row in 0..<judged.actions.len where members[row] == group and judged.actions[row] == group for turn in 0..<(judged.turns.len / judged.probes)]
            best: Offer = none if offers.count == 0 else (offer if offer.gain > most.gain else most for offer in offers with most: Offer = offers[0])
            (offer if found.group < 0 and offer.group == holding.group and offer.turn == holding.turn and offer.gain >= best.gain - offer.weight else found for offer in offers with found: Offer = none) if (any offer in offers where offer.group == holding.group and offer.turn == holding.turn and offer.gain >= best.gain - offer.weight) else best
        taken if taken.gain > -taken.weight else none

    def offer_of(judged: AlignedJudgements&, members: view[i64], turned: view[i64], apart: f64, joining: Joining&, weighted: bool, price: f64) -> Offer can[Memory.Allocate, Abort.Panic]:
        weight: f64 = sqrt((count + (1 if members[row] == joining.group or judged.actions[row] == joining.action else 0) for row in 0..<members.len with count: usize = 0).f64()) if weighted else 0.0
        Offer{group: joining.group, turn: joining.turn, gain: apart - cost_of(judged, members, turned, joining, price), weight: weight}

    # The least cost of explaining the rows `joining` names, each through its turn, by one probe or none.
    def cost_of(judged: AlignedJudgements&, members: view[i64], turned: view[i64], joining: Joining&, price: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
        rows: darray[i64] = [row.i64() for row in 0..<members.len if (joining.group >= 0 and members[row] == joining.group) or judged.actions[row] == joining.action]
        turns_of: darray[i64] = [(turned[row.usize()] if joining.group >= 0 and members[row.usize()] == joining.group else joining.turn) for row in rows]
        cost_through(judged, rows[:], turns_of[:], price)

    # The least cost of explaining `rows[index]` read through `turns_of[index]`, by one probe or none.
    def cost_through(judged: AlignedJudgements&, rows: view[i64], turns_of: view[i64], price: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
        offers: mutable darray[f64] = [0.0 for _ in 0..<judged.probes]
        least: f64 =
            codes: darray[i64] = [judged.raw[rows[index].usize() * judged.probes + judged.turns[turns_of[index].usize() * judged.probes + probe].usize()] for index in 0..<rows.len for probe in 0..<judged.probes]
            kinds: darray[i64] = [0 for _ in rows]
            verdicts: darray[u8] = [judged.good[row.usize()] for row in rows]
            empty: darray[i64] = []
            ProbeCosts::costs(ProbeCosts::Judgements{codes: codes[:], actions: kinds[:], good: verdicts[:], probes: judged.probes, values: judged.values, kinds: 1}, empty[:], 1, price, offers[:])
        (offer if offer < low else low for offer in offers with low: f64 = least)

    # The cost of explaining the judgements, each in the image that reads first by `pivot` (none
    # when negative) and then the view, by one probe or none.
    def imaged_cost(imaging: Imaging&, pivot: i64, price: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
        offers: mutable darray[f64] = [0.0 for _ in 0..<imaging.probes]
        least: f64 =
            turned: darray[i64] =
                order, width = FirstImages::ordered(imaging.images, imaging.probes, imaging.view_probes, pivot)
                read_first(imaging, order[:], width)
            kinds: darray[i64] = [0 for _ in imaging.good]
            empty: darray[i64] = []
            ProbeCosts::costs(ProbeCosts::Judgements{codes: turned[:], actions: kinds[:], good: imaging.good, probes: imaging.probes, values: imaging.values, kinds: 1}, empty[:], 1, price, offers[:])
        (offer if offer < low else low for offer in offers with low: f64 = least)

    # Each judgement in the image that reads first by `order`, `width` places an image.
    def read_first(imaging: Imaging&, order: view[i64], width: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
        turned: mutable darray[i64] = [0 for _ in imaging.codes]
        FirstImages::first(imaging.codes, imaging.probes, imaging.images, order, width, turned[:])
        turned

    # The cost of explaining the judgements by `probe` alone: each value's minority verdict and
    # `price` for each value read.
    def alone_cost(imaging: Imaging&, probe: usize, price: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
        counts: darray[i64] =
            for row in 0..<imaging.good.len |counts: mutable darray[i64] = [0 for _ in 0..<2 * imaging.values]| -> counts:
                counts[2 * imaging.codes[row * imaging.probes + probe].usize() + imaging.good[row].usize()] <- counts[2 * imaging.codes[row * imaging.probes + probe].usize() + imaging.good[row].usize()] + 1
        (total + (counts[2 * value] if counts[2 * value] < counts[2 * value + 1] else counts[2 * value + 1]).f64() + (price if counts[2 * value] + counts[2 * value + 1] > 0 else 0.0) for value in 0..<imaging.values with total: f64 = 0.0)
