# What probes leave unexplained of judgements (§53.8, §54).
#
# Each judgement reads a value, a nonnegative code, at every probe, belongs to an action,
# and is good or bad. A set of probes splits an action's judgements into classes by what
# the set reads; it leaves unexplained, in each class, the judgements outside its
# majority, plus `price` a class. An action's cost through the view is its least over
# the view's sets of fewer than `largest` probes and over those sets with one probe
# added; a probe's offer is the cost the actions would have with that probe at hand.
#
# Sets are visited depth first, each refining its parent's classes by one more probe,
# so a set of k probes costs one pass over the judgements and not k.

module ProbeCosts:
    public:
        # The judgements: `codes` holds `probes` codes a judgement, row by row.
        struct Judgements:
            codes: view[i64]
            actions: view[i64]
            good: view[u8]
            probes: usize
            values: usize
            kinds: usize

        # Whether the judgements are rows of nonnegative codes, each with an action and a verdict.
        def well_formed(codes: view[i64], actions: view[i64], good: view[u8], probes: usize) -> bool can[Abort.Panic]:
            return false if probes == 0 or codes.len != actions.len * probes or good.len != actions.len
            not (any code in codes where code < 0) and not (any action in actions where action < 0)

        # Keeps only the probes of each action's cheapest set of at most `largest` of the first
        # `length` probes of `view`, sets taken by size and then in order, the earliest of equals
        # (§54.9). The kept probes stay in their order; returns how many.
        def shed(judged: Judgements&, view: mutable view[i64], length: usize, largest: usize, price: f64) -> usize can[Memory.Allocate, Abort.Panic]:
            members, ends = RelevanceState::family(length, largest)
            kept: darray[i64] =
                chosen: darray[i64] = explaining(judged, view[0..<length], members[:], ends[:], price)
                [view[place] for place in 0..<length if any set in chosen where set >= 0 and (any member in members[ends[set.usize()].usize()..<ends[set.usize() + 1].usize()] where member == place.i64())]
            for place, probe in kept.enumerate() |view|:
                view[place] <- probe
            kept.count

        # The set that explains each action most cheaply, the earliest of equals.
        def explaining(judged: Judgements&, view_probes: view[i64], members: view[i64], ends: view[i64], price: f64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for set in 0..<ends.len - 1 |least: darray[f64] = [-log(0.0) for _ in 0..<judged.kinds], picked: darray[i64] = [-1 for _ in 0..<judged.kinds]| -> picked:
                costs: darray[f64] = set_costs(judged, view_probes, members[ends[set].usize()..<ends[set + 1].usize()], price)
                for kind in 0..<judged.kinds |least, picked|:
                    continue if not (costs[kind] < least[kind])
                    least[kind] <- costs[kind]
                    picked[kind] <- set.i64()

        # The least summed cost through the view, and each probe's offer written to `offers`.
        def costs(judged: Judgements&, view_probes: view[i64], largest: i64, price: f64, offers: mutable view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            unasked: mutable darray[f64] = []
            bounded_costs(judged, view_probes, largest, price, offers, unasked[:])

        # The same, with each action's least cost through a probe outside the view written to `bounds`. No set
        # gets cheaper with further judgements, so a view that explains the action within it needs no other probe.
        def bounded_costs(judged: Judgements&, view_probes: view[i64], largest: i64, price: f64, offers: mutable view[f64], bounds: mutable view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            best: darray[f64] =
                start: darray[f64] = [-log(0.0) for _ in 0..<(judged.probes * judged.kinds)]
                deepest: i64 = (largest - 1) if largest - 1 < view_probes.len.i64() else view_probes.len.i64()
                classes: darray[i64] = [0 for _ in 0..<judged.actions.len]
                visit(judged, view_probes, classes, 1, 0, deepest, price, start)
            for kind in 0..<bounds.len |bounds|:
                bounds[kind] <- (best[probe * judged.kinds + kind] if best[probe * judged.kinds + kind] < low and not (any taken in view_probes where taken == probe.i64()) else low for probe in 0..<judged.probes with low: f64 = -log(0.0))
            least: darray[f64] =
                for kind in 0..<judged.kinds |least: darray[f64] = alone(judged, price)| -> least:
                    least[kind] <- (best[probe.usize() * judged.kinds + kind] if best[probe.usize() * judged.kinds + kind] < low else low for probe in view_probes with low: f64 = least[kind])
            for probe in 0..<judged.probes |offers, total: f64 = (sum + cost for cost in least with sum: f64 = 0.0)| -> total:
                offers[probe] <- (sum + (best[probe * judged.kinds + kind] if best[probe * judged.kinds + kind] < least[kind] else least[kind]) for kind in 0..<judged.kinds with sum: f64 = 0.0)

    # Each action's cost through the probes `view[member]` for each of `members`.
    def set_costs(judged: Judgements&, view_probes: view[i64], members: view[i64], price: f64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
        classes, count =
            for member in members |classes: mutable darray[i64] = [0 for _ in 0..<judged.actions.len], count: mutable usize = 1| -> (classes, count):
                classes, count <- refine(judged, classes[:], count, view_probes[member.usize()].usize())
        counts: darray[i64] =
            for row in 0..<classes.count |counts: mutable darray[i64] = [0 for _ in 0..<(2 * count * judged.kinds)]| -> counts:
                counts[2 * (classes[row].usize() * judged.kinds + judged.actions[row].usize()) + judged.good[row].usize()] <- counts[2 * (classes[row].usize() * judged.kinds + judged.actions[row].usize()) + judged.good[row].usize()] + 1
        [(total + class_cost(counts[2 * (class * judged.kinds + kind)], counts[2 * (class * judged.kinds + kind) + 1], price) for class in 0..<count with total: f64 = 0.0) for kind in 0..<judged.kinds]

    # Each action's cost through no probe: its minority, and `price` if it was judged at all.
    def alone(judged: Judgements&, price: f64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
        counts: darray[i64] =
            for row in 0..<judged.actions.len |counts: darray[i64] = [0 for _ in 0..<(2 * judged.kinds)]| -> counts:
                slot: usize = judged.actions[row].usize() * 2 + judged.good[row].usize()
                counts[slot] <- counts[slot] + 1
        [class_cost(counts[2 * kind], counts[2 * kind + 1], price) for kind in 0..<judged.kinds]

    def class_cost(bad: i64, good: i64, price: f64) -> f64:
        (bad if bad < good else good).f64() + (price if bad + good > 0 else 0.0)

    # Records the set whose classes are `classes` (`count` of them), then each set it grows into.
    def visit(judged: Judgements&, view_probes: view[i64], classes: darray[i64], count: usize, start: usize, remaining: i64, price: f64, best: mutable darray[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
        recorded: darray[f64] = with_each_probe(judged, classes[0..<classes.count], count, price, best)
        return recorded if remaining <= 0
        for next in start..<view_probes.len |recorded: mutable darray[f64] = recorded| -> recorded:
            recorded <-
                refined, refined_count = refine(judged, classes[0..<classes.count], count, view_probes[next].usize())
                visit(judged, view_probes, refined, refined_count, next + 1, remaining - 1, price, recorded)

    # The classes split further by what `probe` reads, renumbered densely.
    def refine(judged: Judgements&, classes: view[i64], count: usize, probe: usize) -> (classes: darray[i64], count: usize) can[Memory.Allocate, Abort.Panic]:
        for row in 0..<classes.len |numbers: darray[i64] = [-1 for _ in 0..<(count * judged.values)], refined: darray[i64] = [0 for _ in 0..<classes.len], used: usize = 0| -> (refined, used):
            key: usize = classes[row].usize() * judged.values + judged.codes[row * judged.probes + probe].usize()
            used <- used + (1 if numbers[key] < 0 else 0)
            numbers[key] <- (used - 1).i64() if numbers[key] < 0 else numbers[key]
            refined[row] <- numbers[key]

    # Lowers each probe's cost for each action to what this set leaves with that probe added.
    def with_each_probe(judged: Judgements&, classes: view[i64], count: usize, price: f64, best: mutable darray[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
        cells: usize = judged.values * count * judged.kinds
        for probe in 0..<judged.probes |best| -> best:
            region tallying:
                counts: darray[i64] =
                    for row in 0..<classes.len |counts: darray[i64] = [0 for _ in 0..<(2 * cells)]| -> counts:
                        cell: usize = (judged.codes[row * judged.probes + probe].usize() * count + classes[row].usize()) * judged.kinds + judged.actions[row].usize()
                        counts[2 * cell + judged.good[row].usize()] <- counts[2 * cell + judged.good[row].usize()] + 1
                for kind in 0..<judged.kinds |best|:
                    cost: f64 = (cell = 2 * (place * judged.kinds + kind), total + class_cost(counts[cell], counts[cell + 1], price) for place in 0..<(judged.values * count) with total: f64 = 0.0)
                    best[probe * judged.kinds + kind] <- cost if cost < best[probe * judged.kinds + kind] else best[probe * judged.kinds + kind]

# Each judgement in the image that reads first (§54.10): of the turns in `turns`, `images`
# rows of `probes` places, the one under which the judgement's codes at `order`'s places,
# `width` of them an image, are least in lexicographic order, the earliest among equals.
# `turned` receives each judgement's codes through that turn.
module FirstImages:
    public:
        # Compare the pivot in every image first, followed by the selected probes.
        def ordered(turns: view[i64], probes: usize, selected: view[i64], pivot: i64) -> (order: darray[i64], width: usize) can[Memory.Allocate, Abort.Panic]:
            images: usize = turns.len / probes
            told: usize = images if pivot >= 0 else 0
            width: usize = told + selected.len
            ([turns[image * probes + (turns[column * probes + pivot.usize()] if column < told else selected[column - told]).usize()] for image in 0..<images for column in 0..<width], width)

        # Each action group owns a slice of turns. Empty slices keep the original row.
        def project(codes: view[i64], probes: usize, actions: view[i64], turns: view[i64], offsets: view[i64], pivots: view[i64], selected: view[i64], result: mutable view[i64], full: bool) -> void can[Memory.Allocate, Abort.Panic]:
            width: usize = probes if full else selected.len
            orders = [ordered(turns[offsets[group].usize()..<offsets[group + 1].usize()], probes, selected, pivots[group]) for group in 0..<pivots.len]
            for row in 0..<actions.len |result|:
                reading: view[i64] = codes[row * probes..<(row + 1) * probes]
                base, images =
                    group: usize = actions[row].usize()
                    start: usize = offsets[group].usize()
                    images: usize = (offsets[group + 1].usize() - start) / probes
                    (start + probes * earliest(reading, orders[group].order[:], orders[group].width, images), images)
                for place in 0..<width |result|:
                    probe: usize = place if full else selected[place].usize()
                    result[row * width + place] <- reading[probe if images == 0 else turns[base + probe].usize()]

        # The image that reads first of a row, by its `width` places in `order`.
        def earliest(reading: view[i64], order: view[i64], width: usize, images: usize) -> usize can[Abort.Panic]:
            return 0 if images < 2
            (image if earlier(reading, order, width, image, held) else held for image in 1..<images with held: usize = 0)

        def first(codes: view[i64], probes: usize, turns: view[i64], order: view[i64], width: usize, turned: mutable view[i64]) -> void can[Abort.Panic]:
            images: usize = turns.len / probes
            for row in 0..<(codes.len / probes) |turned|:
                reading: view[i64] = codes[row * probes..<(row + 1) * probes]
                chosen: usize = earliest(reading, order, width, images)
                for place in 0..<probes |turned|:
                    turned[row * probes + place] <- reading[turns[chosen * probes + place].usize()]

        def well_formed(codes: view[i64], probes: usize, turns: view[i64], order: view[i64], width: usize, turned: view[i64]) -> bool can[Abort.Panic]:
            return false if:
                probes == 0 or codes.len % probes != 0 or turned.len != codes.len or turns.len == 0 or turns.len % probes != 0
                order.len != (turns.len / probes) * width
            not (any place in turns where place < 0 or place.usize() >= probes) and not (any place in order where place < 0 or place.usize() >= probes)

    # Whether `image` reads strictly before `held` at the ordered places.
    def earlier(reading: view[i64], order: view[i64], width: usize, image: usize, held: usize) -> bool can[Abort.Panic]:
        for place in 0..<width |decided: i64 = 0| -> decided < 0:
            mine: i64 = reading[order[image * width + place].usize()]
            theirs: i64 = reading[order[held * width + place].usize()]
            decided <- decided if decided != 0 else (-1 if mine < theirs else (1 if mine > theirs else 0))
