include "estimation/log_mixture.elisa"
include "std:collections.elisa"
include "./causal_graphs.elisa.inc"

# What the graphs share and no row changes. A family is a child and its ordered parents. Graphs refer to families and share
# their counts. The cells of a full table hold, family after family, for each choice of the parents' values one count for each
# value of the child and then their sum.
struct StructureModel:
    domains: darray[i64]
    table: CompiledStructures
    # The first cell of each family.
    offsets: darray[i64]
    # For each family what a value counts for before anything is seen, and what a choice of the parents' values does.
    concentrations: darray[f64]
    sample_size: f64

# The counts of the full table, or only those of the parents' values that occurred.
struct StructureCounts:
    whole: bool
    # The most counts that may be held.
    most: i64
    cells: mutable darray[i64]
    # Without a full table, the first cell of each choice that occurred, in the order in which their counts are held, and
    # where these begin.
    firsts: mutable darray[i64]
    places: mutable dict[i64, i64]

# Intervened values remain available as parents but contribute no likelihood or count for that child.
module StructureLearning:
    private:
        effect Interventions:
            def valid(index: usize, value: i64, size: i64) -> bool
            def fixed(index: usize, value: i64) -> bool

        handler static SignedValues() for Interventions:
            def valid(index: usize, value: i64, size: i64) -> bool:
                decoded(value) < size

            def fixed(index: usize, value: i64) -> bool:
                value < 0

        handler static SeparateFlags(flags: view[u8]) for Interventions:
            def valid(index: usize, value: i64, size: i64) -> bool:
                value >= 0 and value < size and flags[index] <= 1

            def fixed(index: usize, value: i64) -> bool:
                flags[index] == 1

        effect CountPlaces:
            # Where the counts are held that begin at a cell of the full table, or -1 where nothing was counted.
            def place(cell: i64) -> i64

        handler static FullTable() for CountPlaces:
            def place(cell: i64) -> i64:
                cell

        handler static Occurring(places: dict[i64, i64]&) for CountPlaces:
            def place(cell: i64) -> i64:
                get places[cell] else -1

        def parent_start(table: CompiledStructures&, family: i64) -> i64 can[Abort.Panic]:
            0 if family == 0 else table.ends[family - 1]

        # The first cell of every family, which has WIDTHS cells for each choice of its parents' values.
        def layout(domains: view[i64], table: CompiledStructures&) -> darray[i64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if table.ends.count != table.children.count
            offsets, used, consumed =
                for family, child in table.children.enumerate() |offsets: mutable darray[i64] = [], used: mutable i64 = 0, consumed: mutable i64 = 0| -> (offsets, used, consumed):
                    raise CausalError.InvalidGraph if child < 0 or child >= domains.len.i64()
                    used <- |offsets|
                        width: i64 =
                            finish: i64 = table.ends[family]
                            raise CausalError.InvalidGraph if finish < consumed or finish > table.parents.count.i64()
                            for parent in table.parents[consumed:finish] |width: mutable i64 = domains[child] + 1| -> width:
                                raise CausalError.InvalidGraph if parent < 0 or parent >= domains.len.i64() or parent == child
                                raise CausalError.ResourceLimit if width > (table.cells - used) / domains[parent]
                                width *= domains[parent]
                        raise CausalError.InvalidGraph if width > table.cells - used
                        offsets.push(used)
                        used + width
                    consumed <- table.ends[family]
            raise CausalError.InvalidGraph if consumed != table.parents.count.i64() or used != table.cells
            offsets

        def concentrations_of(domains: view[i64], table: CompiledStructures&, offsets: view[i64], sample_size: f64) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            for family, child in table.children.enumerate() |alpha: mutable darray[f64] = []| -> alpha:
                mass: f64 =
                    finish: i64 = table.cells if family + 1 == table.children.count else offsets[family + 1]
                    sample_size / ((finish - offsets[family]) / (domains[child] + 1)).f64()
                raise CausalError.InvalidCost if mass / domains[child].f64() <= 0.0
                alpha.push(mass / domains[child].f64())
                alpha.push(mass)

        def decoded(value: i64) -> i64:
            -1 - value if value < 0 else value

        # The first cell for the parents' values that a row shows.
        def first_cell(model: StructureModel&, family: i64, child: i64, row: view[i64]) -> i64 can[Abort.Panic]:
            context: i64 =
                for parent in model.table.parents[parent_start(&model.table, family):model.table.ends[family]] |index: mutable i64 = 0| -> index:
                    index <- index * model.domains[parent] + decoded(row[parent])
            model.offsets[family] + (model.domains[child] + 1) * context

        def log_predictive(model: StructureModel&, family: i64, count: i64, total: i64) -> f64 can[Abort.Panic]:
            log(count.f64() + model.concentrations[2 * family]) - log(total.f64() + model.concentrations[2 * family + 1])

        # The log of the chance that a family gives a child's value in a row, after what was counted.
        def expected(model: StructureModel&, cells: view[i64], family: i64, child: i64, row: view[i64]) -> f64 can[CountPlaces, Abort.Panic]:
            place: i64 = CountPlaces.place(first_cell(model, family, child, row))
            log_predictive(model, family, 0 if place < 0 else cells[place + decoded(row[child])], 0 if place < 0 else cells[place + model.domains[child]])

        def candidate_score(model: StructureModel&, candidate: i64, scores: view[f64]) -> f64 can[Abort.Panic]:
            width: i64 = model.domains.count.i64()
            for family in model.table.members[candidate * width:(candidate + 1) * width] |score: mutable f64 = 0.0| -> score:
                score += scores[family]

        # As `expected`, and count the row, for which there is room.
        def counted(model: StructureModel&, cells: mutable view[i64], family: i64, child: i64, row: view[i64]) -> f64 can[CountPlaces, Abort.Panic]:
            place: i64 = CountPlaces.place(first_cell(model, family, child, row))
            cells[place + row[child]] += 1
            cells[place + model.domains[child]] += 1
            log_predictive(model, family, cells[place + row[child]] - 1, cells[place + model.domains[child]] - 1)

        # Score a row by every family and count it, and then weigh the graphs.
        def advance(model: StructureModel&, start: usize, row: view[i64], cells: mutable view[i64], logs: mutable view[f64], scores: mutable view[f64]) -> void can[Interventions, CountPlaces, Abort.Panic]:
            for family, child in model.table.children.enumerate() |cells, scores|:
                scores[family] <- 0.0 if Interventions.fixed(start + child.usize(), row[child]) else counted(model, cells, family, child, row)
            peak: f64 = |logs|
                for candidate in 0..<logs.len.i64() |logs, peak: mutable f64 = log(0.0)| -> peak:
                    logs[candidate] += candidate_score(model, candidate, scores)
                    peak <- logs[candidate] if logs[candidate] > peak
            for candidate in 0..<logs.len.i64() |logs|:
                logs[candidate] -= peak

        # The choices of parents' values in these rows that nothing was counted for yet, by the first cell and the number of
        # their counts.
        def unmet(model: StructureModel&, counts: StructureCounts&, rows: view[i64]) -> darray[(cell: i64, width: i64)] can[Interventions, Memory.Allocate, Abort.Panic]:
            width: i64 = model.domains.count.i64()
            for start in 0..<(rows.len.i64() / width) |found: darray[(cell: i64, width: i64)] = [], seen: dict[i64, i64] = {}| -> found:
                for family, child in model.table.children.enumerate() |found, seen|:
                    if not Interventions.fixed((start * width + child).usize(), rows[start * width + child]):
                        cell: i64 = first_cell(model, family, child, rows[start * width:(start + 1) * width])
                        if not counts.places.contains(cell) and not seen.contains(cell):
                            seen.put(cell, 0)
                            found.push((cell, model.domains[child] + 1))

        # Make room for the counts of these choices, or for none where that would be too many.
        def met(counts: mutable StructureCounts&, found: view[(cell: i64, width: i64)]) -> void error[CausalError] can[Memory.Allocate, Abort.Panic]:
            for choice in found |room: i64 = counts.most - counts.cells.count.i64()|:
                raise CausalError.ResourceLimit if choice.width > room
                room <- room - choice.width
            for choice in found |counts|:
                counts.places.put(choice.cell, counts.cells.count.i64())
                counts.firsts.push(choice.cell)
                for _ in 0..<choice.width |counts|:
                    counts.cells.push(0)

        def advance_all(model: StructureModel&, rows: view[i64], cells: mutable view[i64], logs: mutable view[f64]) -> void can[Interventions, CountPlaces, Memory.Allocate, Abort.Panic]:
            width: i64 = model.domains.count.i64()
            for batch in 0..<(rows.len.i64() / width) |cells, logs, scores: mutable darray[f64] = [0.0 for _ in model.table.children]|:
                advance(model, (batch * width).usize(), rows[batch * width:(batch + 1) * width], cells, logs, scores[:])

        # All rows are checked, and room is made for their counts, before any of them counts.
        def assimilate(model: StructureModel&, counts: mutable StructureCounts&, logs: mutable view[f64], rows: view[i64]) -> void error[CausalError] can[Interventions, Memory.Allocate, Abort.Panic]:
            _ =
                width: i64 = model.domains.count.i64()
                raise CausalError.InvalidGraph if rows.len.i64() % width != 0
                for index, value in rows.enumerate():
                    raise CausalError.InvalidGraph if not Interventions.valid(index.usize(), value, model.domains[index % width])
                raise CausalError.ResourceLimit if any count in counts.cells where count > 9223372036854775807 - rows.len.i64() / width
            if counts.whole:
                can CountPlaces with FullTable():
                    advance_all(model, rows, counts.cells[:], logs)
            else:
                try met(counts, unmet(model, counts, rows)[:])
                can CountPlaces with Occurring(&counts.places):
                    advance_all(model, rows, counts.cells[:], logs)

        def information(model: StructureModel&, cells: view[i64], priors: view[f64], settings: view[i64], outcomes: i64) -> f64 can[CountPlaces, Memory.Allocate, Abort.Panic]:
            for outcome in 0..<outcomes |gain: mutable f64 = 0.0, row: mutable darray[i64] = [0 for _ in model.domains], scores: mutable darray[f64] = [0.0 for _ in model.table.children], chances: mutable darray[f64] = [0.0 for _ in priors]| -> gain:
                gain <- |row, scores, chances|
                    for variable, setting in settings.enumerate() |row, cursor: mutable i64 = outcome|:
                        if setting < 0:
                            row[variable] <- cursor % model.domains[variable]
                            cursor <- cursor / model.domains[variable]
                        else:
                            row[variable] <- -1 - setting
                    for family, child in model.table.children.enumerate() |scores|:
                        scores[family] <- 0.0 if settings[child] >= 0 else expected(model, cells, family, child, row[:])
                    peak =
                        for candidate, prior in priors.enumerate() |chances, peak: mutable f64 = log(0.0)| -> peak:
                            chances[candidate] <- candidate_score(model, candidate, scores[:])
                            joint: f64 = prior + chances[candidate]
                            peak <- joint if joint > peak
                    assert(priors.len == chances[:].len)
                    LogMixture::add_information(gain, priors, chances[:], peak) can Abort.Panic

        # How many rows a setting leaves open.
        def outcomes_of(model: StructureModel&, settings: view[i64], max_outcomes: i64) -> i64 error[CausalError] can[Abort.Panic]:
            for variable, value in settings.enumerate() |size: mutable i64 = 1| -> size:
                raise CausalError.InvalidGraph if value < -1 or value >= model.domains[variable]
                if value == -1:
                    raise CausalError.ResourceLimit if size > max_outcomes / model.domains[variable]
                    size *= model.domains[variable]

        def for_setting(model: StructureModel&, cells: view[i64], priors: view[f64], settings: view[i64], max_outcomes: i64) -> f64 error[CausalError] can[CountPlaces, Memory.Allocate, Abort.Panic]:
            gain: f64 =
                outcomes: i64 = try outcomes_of(model, settings, max_outcomes)
                0.0 if outcomes == 1 else information(model, cells, priors, settings, outcomes)
            raise CausalError.InvalidCost if gain - gain != 0.0
            gain if gain >= 0.0 else 0.0

        def for_settings(model: StructureModel&, cells: view[i64], priors: view[f64], settings: view[i64], max_outcomes: i64) -> darray[f64] error[CausalError] can[CountPlaces, Memory.Allocate, Abort.Panic]:
            width: i64 = model.domains.count.i64()
            for index in 0..<(settings.len.i64() / width) |result: mutable darray[f64] = []| -> result:
                result.push(try for_setting(model, cells, priors, settings[index * width:(index + 1) * width], max_outcomes))

        def graph_score(model: StructureModel&, cells: view[i64], graph: i64, row: view[i64]) -> f64 can[CountPlaces, Abort.Panic]:
            width: i64 = model.domains.count.i64()
            for family in model.table.members[graph * width:(graph + 1) * width] |score: f64 = 0.0| -> score:
                child: i64 = model.table.children[family]
                score <- score + (0.0 if row[child] < 0 else expected(model, cells, family, child, row))

        # The family that a cell of the full table belongs to.
        def family_of(model: StructureModel&, cell: i64) -> i64 can[Abort.Panic]:
            while high - low > 1 |low: i64 = 0, high: i64 = model.offsets.count.i64()| -> low:
                middle: i64 = low + (high - low) / 2
                low, high <- (middle, high) if model.offsets[middle] <= cell else (low, middle)

    public:
        # The tables of these graphs, once they fit each other.
        def modelled(domains: view[i64], table: CompiledStructures, sample_size: f64) -> StructureModel error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidCost if not (sample_size > 0.0 and sample_size - sample_size == 0.0)
            _ =
                width: i64 = domains.len.i64()
                raise CausalError.InvalidGraph if:
                    width <= 0 or table.graphs <= 0 or table.members.count.i64() % width != 0 or table.members.count.i64() / width != table.graphs
                    any size in domains where size < 1 or size == 9223372036854775807
                raise CausalError.InvalidGraph if any slot in 0..<table.members.count.i64() where table.members[slot] < 0 or table.members[slot] >= table.children.count.i64() or table.children[table.members[slot]] != slot % width
            offsets: darray[i64] = try layout(domains, &table)
            StructureModel{domains: domains.clone(), table: table, offsets: offsets, concentrations: try concentrations_of(domains, &table, offsets[:], sample_size), sample_size: sample_size}

        # That logs weigh so many graphs, some of them above nought.
        def checked_logs(logs: view[f64], graphs: i64) -> void error[CausalError]:
            raise CausalError.InvalidGraph if logs.len.i64() != graphs
            raise CausalError.InvalidCost if:
                any weight in logs where not (weight - weight == 0.0 or weight == log(0.0))
                not (any weight in logs where weight - weight == 0.0)

        # Room for the counts of the full table where it has no more cells than `whole`, and otherwise for those that occur.
        def uncounted(model: StructureModel&, most: i64, whole: i64) -> StructureCounts error[CausalError] can[Memory.Allocate, Abort.Panic]:
            is_whole: bool = model.table.cells <= whole
            raise CausalError.ResourceLimit if most < 1 or (is_whole and model.table.cells > most)
            StructureCounts{whole: is_whole, most: most, cells: [0 for _ in 0..<(model.table.cells if is_whole else 0)], firsts: [], places: {}}

        # Counts that were held before, those of the full table or those that begin at these cells of it.
        def held_counts(model: StructureModel&, whole: bool, most: i64, cells: darray[i64], firsts: darray[i64]) -> StructureCounts error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if (any count in cells where count < 0) or cells.count.i64() > most or (whole and (cells.count.i64() != model.table.cells or firsts.count > 0))
            places, used =
                for cell in firsts |places: dict[i64, i64] = {}, used: i64 = 0| -> (places, used):
                    raise CausalError.InvalidGraph if cell < 0 or cell >= model.table.cells or places.contains(cell)
                    used <- |places|
                        width: i64 =
                            started_at, size =
                                family: i64 = family_of(model, cell)
                                (model.offsets[family], model.domains[model.table.children[family]] + 1)
                            raise CausalError.InvalidGraph if (cell - started_at) % size != 0 or size > cells.count.i64() - used
                            size
                        places.put(cell, used)
                        used + width
            raise CausalError.InvalidGraph if not whole and used != cells.count.i64()
            StructureCounts{whole: whole, most: most, cells: cells, firsts: firsts, places: places}

        # A row contains a value code for each variable. A negative code -1 - value marks a setting.
        def observe(model: StructureModel&, counts: mutable StructureCounts&, logs: mutable view[f64], rows: view[i64]) -> void error[CausalError] can[Memory.Allocate, Abort.Panic]:
            can Interventions with SignedValues():
                try assimilate(model, counts, logs, rows)

        # Each nonnegative value has one parallel flag. A one marks a setting.
        def observe_flagged(model: StructureModel&, counts: mutable StructureCounts&, logs: mutable view[f64], rows: view[i64], flags: view[u8]) -> void error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if flags.len != rows.len
            can Interventions with SeparateFlags(flags):
                try assimilate(model, counts, logs, rows)

        def posterior(weights: view[f64]) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            probabilities: mutable darray[f64] = darray[f64](weights)
            total = |probabilities|
                get (Softmax::weights_in_place(probabilities[:]) can Abort.Panic) else raise CausalError.InvalidCost
            for index, value in probabilities.enumerate() |probabilities| -> probabilities:
                probabilities[index] <- value / total

        # The log of the chance that a graph gives the values of a row that were not set.
        def predictive(model: StructureModel&, counts: StructureCounts&, graph: i64, row: view[i64]) -> f64 error[CausalError] can[Abort.Panic]:
            raise CausalError.InvalidGraph if graph < 0 or graph >= model.table.graphs or row.len != model.domains.count or (any variable in 0..<row.len where decoded(row[variable]) >= model.domains[variable])
            if counts.whole:
                can CountPlaces with FullTable():
                    return graph_score(model, counts.cells[:], graph, row)
            can CountPlaces with Occurring(&counts.places):
                return graph_score(model, counts.cells[:], graph, row)

        # Settings are rows of domain values with -1 for free variables. Return expected information in nats for each row.
        def telling(model: StructureModel&, counts: StructureCounts&, logs: view[f64], settings: view[i64], max_outcomes: i64) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.ResourceLimit if max_outcomes < 1
            raise CausalError.InvalidGraph if settings.len % model.domains.count != 0
            priors: darray[f64] =
                normalized: mutable darray[f64] = darray[f64](logs)
                catch LogMixture::normalize(normalized[:]) can Abort.Panic:
                    _: normalized
                    error _: raise CausalError.InvalidCost
            if counts.whole:
                can CountPlaces with FullTable():
                    return try for_settings(model, counts.cells[:], priors[:], settings, max_outcomes)
            can CountPlaces with Occurring(&counts.places):
                return try for_settings(model, counts.cells[:], priors[:], settings, max_outcomes)
