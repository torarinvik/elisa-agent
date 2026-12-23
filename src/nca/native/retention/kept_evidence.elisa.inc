# What retained evaluations say of routes, and how a proposal compares with it (§43.4, §43.9). Routes, records and keys
# are numbers of the caller's.

error GateError:
    Shape
    # An evaluation names a record twice.
    Repeated
    # Two evaluations differ about a record.
    Disagree
    # There are more cases than the caller allows.
    Budget
    # A reported risk is no probability.
    Report

# Evaluations: each one's route and where its cases end, and for each case its record and whether it was right.
struct Evaluations:
    routes: view[i64]
    ends: view[i64]
    records: view[i64]
    right: view[u8]

# Each route's cases, without repetition: where they end, and for each its place among the given ones.
struct RouteCases:
    ends: darray[i64]
    places: darray[i64]

struct Compared:
    losses: i64
    wins: i64

module KeptEvidence:
    public:
        # For each name the number of distinct names before its first appearance.
        def numbered(names: view[sview]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for name in names |numbers: darray[i64] = [], known: dict[sview, i64] = {}, count: i64 = 0| -> numbers:
                number: i64 = get known[name] else count
                known.put(name, number) if number == count
                count <- count + 1 if number == count
                numbers.push(number)

        # Every route's cases in the order they first appear. STANDING says of each case what is already known of it, 1
        # for right, 0 for wrong and -1 for nothing, or is empty; a known case is checked and left out.
        def merged(given: Evaluations, routes: usize, standing: view[i64], capacity: i64) -> RouteCases error[GateError] can[Memory.Allocate, Abort.Panic]:
            raise GateError.Shape if:
                given.ends.len != given.routes.len or given.right.len != given.records.len or (standing.len != 0 and standing.len != given.records.len)
                (given.ends[given.ends.len - 1] if given.ends.len != 0 else 0) != given.records.len.i64()
                any route in given.routes where route < 0 or route.usize() >= routes
                any record in given.records where record < 0 or record.usize() >= given.records.len
            try check_rows(given)
            kept: darray[i64] = try kept_places(given, standing, capacity)
            starts: darray[i64] = route_starts(kept[:], routes)
            taken: usize = starts[routes].usize()
            # Each route's start moves to its end as its cases are filled in.
            for place, route in kept.enumerate() |places: darray[i64] = [0 for _ in 0..<taken], ends: darray[i64] = starts[0:routes].clone()| -> RouteCases{ends: ends, places: places}:
                if route >= 0:
                    places[ends[route]] <- place.i64()
                    ends[route] <- ends[route] + 1

        # The cases that only the earlier outcomes have right, and those that only the later ones have.
        def compared(earlier: view[u8], later: view[u8]) -> Compared error[GateError] can[Abort.Panic]:
            raise GateError.Shape if earlier.len != later.len
            for case, old in earlier.enumerate() |losses: i64 = 0, wins: i64 = 0| -> Compared{losses: losses, wins: wins}:
                losses <- losses + 1 if old != 0 and later[case] == 0
                wins <- wins + 1 if old == 0 and later[case] != 0

        # Each key's mean report. A key without reports has 0, and one that an audit refuted has 1.
        def surprises(keys: view[i64], reports: view[f64], refuted: view[u8]) -> darray[f64] error[GateError] can[Memory.Allocate, Abort.Panic]:
            raise GateError.Shape if keys.len != reports.len or (any key in keys where key < 0 or key.usize() >= refuted.len)
            raise GateError.Report if any report in reports where not (report >= 0.0 and report <= 1.0)
            totals, counts =
                for place, key in keys.enumerate() |totals: darray[f64] = [0.0 for _ in refuted], counts: darray[f64] = [0.0 for _ in refuted]| -> (totals, counts):
                    totals[key] <- totals[key] + reports[place]
                    counts[key] <- counts[key] + 1.0
            [(1.0 if flag != 0 else totals[key] / counts[key] if counts[key] > 0.0 else 0.0) for key, flag in refuted.enumerate()]

        # The order in which records may be evicted: those of DRAWN, then those of STORED, each once and none of GUARD.
        # A record is its place among the drawn ones and then the stored ones.
        def eviction_order(drawn: view[sview], stored: view[sview], guard: view[sview]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            seen: mutable dict[sview, bool] =
                for name in guard |seen: dict[sview, bool] = {}| -> seen:
                    seen.put(name, true)
            for place in 0..<drawn.len + stored.len |order: darray[i64] = [], seen| -> order:
                name: sview = drawn[place] if place < drawn.len else stored[place - drawn.len]
                if not seen.contains(name):
                    order.push(place.i64())
                    seen.put(name, true)

    private:
        # Where each route's kept cases start, and after the last route how many there are.
        def route_starts(kept: view[i64], routes: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            counts: darray[i64] =
                for route in kept |counts: darray[i64] = [0 for _ in 0..<routes]| -> counts:
                    counts[route] <- counts[route] + 1 if route >= 0
            for count in counts |starts: darray[i64] = [0], sum: i64 = 0| -> starts:
                sum <- sum + count
                starts.push(sum)

        def check_rows(given: Evaluations) -> void error[GateError] can[Memory.Allocate, Abort.Panic]:
            for stop in given.ends |first: i64 = 0, row: i64 = 0, seen: darray[i64] = [-1 for _ in given.records]|:
                raise GateError.Shape if stop < first or stop > given.records.len.i64()
                for place in first..<stop |seen|:
                    raise GateError.Repeated if seen[given.records[place]] == row
                    seen[given.records[place]] <- row
                first <- stop
                row <- row + 1

        def key_of(given: Evaluations, route: i64, place: usize) -> i64 can[Abort.Panic]:
            route * given.records.len.i64() + given.records[place]

        # The route of each case that adds one, and -1 for the others.
        def kept_places(given: Evaluations, standing: view[i64], capacity: i64) -> darray[i64] error[GateError] can[Memory.Allocate, Abort.Panic]:
            for row, route in given.routes.enumerate() |kept: darray[i64] = [], known: dict[i64, i64] = {}, taken: i64 = 0| -> kept:
                for place in kept.count..<given.ends[row].usize() |kept, known, taken|:
                    earlier: i64 = standing[place] if standing.len != 0 and standing[place] >= 0 else (get known[key_of(given, route, place)] else -1)
                    raise GateError.Disagree if earlier >= 0 and (earlier != 0) != (given.right[place] != 0)
                    raise GateError.Budget if earlier < 0 and taken >= capacity
                    known.put(key_of(given, route, place), 1 if given.right[place] != 0 else 0) if earlier < 0
                    taken <- taken + 1 if earlier < 0
                    kept.push(route if earlier < 0 else -1)
