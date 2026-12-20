struct StructureLayout:
    offsets: darray[i64]
    concentrations: darray[f64]

# A family is a child and its ordered parents. Structures refer to family
# IDs and share their sufficient statistics. Intervened values remain
# available as parents but contribute no likelihood or count for that child.
module StructureLearning:
    private:
        def parent_start(ends: view[i64], family: i64) -> i64 can[Abort.Panic]:
            0 if family == 0 else ends[family - 1]

        def layout(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], cells: i64) -> darray[i64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if ends.len != children.len
            offsets, used, consumed =
                for family, child in children.enumerate() |offsets: mutable darray[i64] = [], used: mutable i64 = 0, consumed: mutable i64 = 0| -> (offsets, used, consumed):
                    raise CausalError.InvalidGraph if child < 0 or child >= domains.len.i64()
                    used <- |offsets|
                        width: i64 =
                            finish: i64 = ends[family]
                            raise CausalError.InvalidGraph if finish < consumed or finish > parents.len.i64()
                            for parent in parents[consumed:finish] |width: mutable i64 = domains[child] + 1| -> width:
                                raise CausalError.InvalidGraph if parent < 0 or parent >= domains.len.i64() or parent == child
                                raise CausalError.ResourceLimit if width > (cells - used) / domains[parent]
                                width *= domains[parent]
                        raise CausalError.InvalidGraph if width > cells - used
                        offsets.push(used)
                        used + width
                    consumed <- ends[family]
            if consumed != parents.len.i64() or used != cells:
                raise CausalError.InvalidGraph
            else:
                offsets

        def decoded(value: i64) -> i64:
            -1 - value if value < 0 else value

        def context(family: i64, domains: view[i64], ends: view[i64], parents: view[i64], row: view[i64]) -> i64 can[Abort.Panic]:
            for parent in parents[parent_start(ends, family):ends[family]] |index: mutable i64 = 0| -> index:
                index <- index * domains[parent] + decoded(row[parent])

        def family_base(family: i64, child: i64, domains: view[i64], ends: view[i64], parents: view[i64], offsets: view[i64], row: view[i64]) -> i64 can[Abort.Panic]:
            offsets[family] + (domains[child] + 1) * context(family, domains, ends, parents, row)

        def log_predictive(count: i64, total: i64, concentrations: view[f64], family: i64) -> f64 can[Abort.Panic]:
            log(count.f64() + concentrations[2 * family]) - log(total.f64() + concentrations[2 * family + 1])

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

        def observe_family(fixed: bool, family: i64, child: i64, domains: view[i64], ends: view[i64], parents: view[i64], offsets: view[i64], concentrations: view[f64], row: view[i64], counts: mutable view[i64]) -> f64 can[Abort.Panic]:
            if fixed:
                0.0
            else:
                observed, total =
                    base: i64 = family_base(family, child, domains, ends, parents, offsets, row)
                    (base + row[child], base + domains[child])
                counts[observed] += 1
                counts[total] += 1
                log_predictive(counts[observed] - 1, counts[total] - 1, concentrations, family)

        def candidate_score(candidate: i64, width: i64, members: view[i64], scores: view[f64]) -> f64 can[Abort.Panic]:
            start: i64 = candidate * width
            for family in members[start:start + width] |score: mutable f64 = 0.0| -> score:
                score += scores[family]

        def top(weights: view[f64]) -> f64:
            for weight in weights |peak: mutable f64 = log(0.0)| -> peak:
                peak <- weight if weight > peak

        def advance(start: usize, domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], offsets: view[i64], concentrations: view[f64], members: view[i64], row: view[i64], counts: mutable view[i64], weights: mutable view[f64], scores: mutable view[f64]) -> void can[Interventions, Abort.Panic]:
            for family, child in children.enumerate() |counts, scores|:
                fixed = Interventions.fixed(start + child.usize(), row[child])
                scores[family] <- observe_family(fixed, family, child, domains, ends, parents, offsets, concentrations, row, counts)
            peak: f64 = |weights|
                for candidate in 0..<weights.len.i64() |weights, peak: mutable f64 = log(0.0)| -> peak:
                    weights[candidate] += candidate_score(candidate, domains.len.i64(), members, scores)
                    peak <- weights[candidate] if weights[candidate] > peak
            for candidate in 0..<weights.len.i64() |weights|:
                weights[candidate] -= peak

        def setup(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], sample_size: f64, cells: i64, weights: view[f64]) -> StructureLayout error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidCost if not (sample_size > 0.0 and sample_size - sample_size == 0.0)
            offsets: darray[i64] =
                width: i64 = domains.len.i64()
                raise CausalError.InvalidGraph if:
                    width <= 0 or weights.len == 0 or members.len.i64() % width != 0 or members.len.i64() / width != weights.len.i64()
                    any size in domains where size < 1 or size == 9223372036854775807
                raise CausalError.InvalidCost if:
                    any weight in weights where not (weight - weight == 0.0 or weight == log(0.0))
                    not (any weight in weights where weight - weight == 0.0)
                if any slot in 0..<members.len.i64() where members[slot] < 0 or members[slot] >= children.len.i64() or children[members[slot]] != slot % width:
                    raise CausalError.InvalidGraph
                else:
                    try layout(domains, children, ends, parents, cells)
            alpha: darray[f64] =
                for family, child in children.enumerate() |alpha: mutable darray[f64] = []| -> alpha:
                    mass, concentration =
                        mass: f64 =
                            contexts: i64 =
                                finish: i64 = cells if family + 1 == children.len.i64() else offsets[family + 1]
                                (finish - offsets[family]) / (domains[child] + 1)
                            sample_size / contexts.f64()
                        (mass, mass / domains[child].f64())
                    raise CausalError.InvalidCost if concentration <= 0.0
                    alpha.push(concentration)
                    alpha.push(mass)
            StructureLayout{offsets: offsets, concentrations: alpha}

        def information(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], counts: view[i64], offsets: view[i64], concentrations: view[f64], priors: view[f64], settings: view[i64], outcomes: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            for outcome in 0..<outcomes |gain: mutable f64 = 0.0, row: mutable darray[i64] = [0 for _ in domains], scores: mutable darray[f64] = [0.0 for _ in children], chances: mutable darray[f64] = [0.0 for _ in priors]| -> gain:
                gain <- |row, scores, chances|
                    for variable, setting in settings.enumerate() |row, cursor: mutable i64 = outcome|:
                        if setting < 0:
                            row[variable] <- cursor % domains[variable]
                            cursor <- cursor / domains[variable]
                        else:
                            row[variable] <- -1 - setting
                    for family, child in children.enumerate() |scores|:
                        scores[family] <-
                            if settings[child] >= 0:
                                0.0
                            else:
                                base: i64 = family_base(family, child, domains, ends, parents, offsets, row[0:row.count])
                                log_predictive(counts[base + row[child]], counts[base + domains[child]], concentrations, family)
                    log_mixture: f64 = |chances|
                        peak: f64 =
                            for candidate, prior in priors.enumerate() |chances, peak: mutable f64 = log(0.0)| -> peak:
                                chances[candidate] <- candidate_score(candidate, domains.len.i64(), members, scores[0:scores.count])
                                joint: f64 = prior + chances[candidate]
                                peak <- joint if joint > peak
                        mass: f64 =
                            for candidate, chance in chances.enumerate() |mass: mutable f64 = 0.0| -> mass:
                                mass += Softmax::weight(priors[candidate] + chance, peak, 1.0)
                        peak + log(mass)
                    for candidate, chance in chances.enumerate() |total: mutable f64 = gain| -> total:
                        total += exp(priors[candidate] + chance) * (chance - log_mixture)

        def for_setting(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], settings: view[i64], counts: view[i64], offsets: view[i64], concentrations: view[f64], priors: view[f64], max_outcomes: i64) -> f64 error[CausalError] can[Memory.Allocate, Abort.Panic]:
            outcomes: i64 =
                for variable, value in settings.enumerate() |size: mutable i64 = 1| -> size:
                    raise CausalError.InvalidGraph if value < -1 or value >= domains[variable]
                    if value == -1:
                        raise CausalError.ResourceLimit if size > max_outcomes / domains[variable]
                        size *= domains[variable]
            if outcomes == 1:
                0.0
            else:
                gain: f64 = information(domains, children, ends, parents, members, counts, offsets, concentrations, priors, settings, outcomes)
                raise CausalError.InvalidCost if gain - gain != 0.0
                gain if gain >= 0.0 else 0.0

        def assimilate(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], rows: view[i64], sample_size: f64, counts: mutable view[i64], weights: mutable view[f64]) -> void error[CausalError] can[Interventions, Memory.Allocate, Abort.Panic]:
            width: i64 = domains.len.i64()
            raise CausalError.InvalidGraph if width <= 0 or rows.len.i64() % width != 0
            installed: StructureLayout = try setup(domains, children, ends, parents, members, sample_size, counts.len.i64(), weights)
            for index, value in rows.enumerate():
                raise CausalError.InvalidGraph if not Interventions.valid(index.usize(), value, domains[index % width])
            batches: i64 = rows.len.i64() / width
            raise CausalError.ResourceLimit if any count in counts where count < 0 or count > 9223372036854775807 - batches
            for batch in 0..<batches |counts, weights, scores: mutable darray[f64] = [0.0 for _ in children]|:
                advance((batch * width).usize(), domains, children, ends, parents, installed.offsets[0:installed.offsets.count], installed.concentrations[0:installed.concentrations.count], members, rows[batch * width:(batch + 1) * width], counts, weights, scores[0:scores.count])

    public:
        permission ObservationInput:
            includes Interventions

        # A row contains a value code for each variable. A negative code
        # -1-value marks a setting. Cells for a family are grouped by
        # parent context, with one extra total cell per context.
        def observe(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], rows: view[i64], sample_size: f64, counts: mutable view[i64], weights: mutable view[f64]) -> void error[CausalError] can[ObservationInput, Memory.Allocate, Abort.Panic]:
            can Interventions as ObservationInput:
                can Interventions with SignedValues():
                    try assimilate(domains, children, ends, parents, members, rows, sample_size, counts, weights)

        # Each nonnegative value has one parallel flag. A one marks a setting.
        def observe_flagged(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], rows: view[i64], flags: view[u8], sample_size: f64, counts: mutable view[i64], weights: mutable view[f64]) -> void error[CausalError] can[ObservationInput, Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if flags.len != rows.len
            can Interventions as ObservationInput:
                can Interventions with SeparateFlags(flags):
                    try assimilate(domains, children, ends, parents, members, rows, sample_size, counts, weights)

        def posterior(weights: view[f64]) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            probabilities: mutable darray[f64] = darray[f64](weights)
            total = |probabilities|
                get (Softmax::weights_in_place(probabilities[:]) can Abort.Panic) else raise CausalError.InvalidCost
            for index, value in probabilities.enumerate() |probabilities| -> probabilities:
                probabilities[index] <- value / total

        def learn(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], rows: view[i64], sample_size: f64, counts: mutable view[i64], weights: mutable view[f64]) -> darray[f64] error[CausalError] can[ObservationInput, Memory.Allocate, Abort.Panic]:
            try observe(domains, children, ends, parents, members, rows, sample_size, counts, weights)
            posterior(weights)

        # Settings are rows of domain values with -1 for free variables.
        # Return expected information in nats for each row of settings.
        def telling(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], settings: view[i64], sample_size: f64, counts: view[i64], weights: view[f64], max_outcomes: i64) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            installed: StructureLayout = try setup(domains, children, ends, parents, members, sample_size, counts.len.i64(), weights)
            raise CausalError.ResourceLimit if max_outcomes < 1
            raise CausalError.InvalidGraph if any count in counts where count < 0
            priors: darray[f64] =
                peak: f64 = top(weights)
                assert(weights.len > 0)
                log_total = Softmax::log_normalizer(weights, peak, 1.0) can Abort.Panic
                [(weight - peak) - log_total for weight in weights]
            width: i64 = domains.len.i64()
            raise CausalError.InvalidGraph if settings.len.i64() % width != 0
            for index in 0..<(settings.len.i64() / width) |result: mutable darray[f64] = []| -> result:
                result.push(
                    (try for_setting(domains, children, ends, parents, members, settings[index * width:(index + 1) * width], counts, installed.offsets[0:installed.offsets.count], installed.concentrations[0:installed.concentrations.count], priors[0:priors.count], max_outcomes)))
