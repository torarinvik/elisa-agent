include "estimation/softmax.elisa"
include "estimation/log_weights.elisa"

include "./public/beliefs/causal_errors.elisa"

struct Enumeration:
    cases: i64
    ends: darray[i64]

# Each local response table is indexed by its parents, in declaration
# order, followed by its independent noise. Queries share each noise
# assignment across their observed and counterfactual worlds (§91).
module Causal:
    private:
        def begin_at(ends: view[i64], variable: i64) -> i64 can[Abort.Panic]:
            0 if variable == 0 else ends[variable - 1]

        def tables(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], noise: view[f64], responses: view[i64], max_cases: i64) -> Enumeration error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if domains.len == 0 or parent_ends.len != domains.len or noise_ends.len != domains.len
            raise CausalError.ResourceLimit if max_cases < 1
            cases, ends =
                for variable, domain in domains.enumerate() |cases: mutable i64 = 1, ends: mutable darray[i64] = [], response_end: mutable i64 = 0| -> (cases, ends):
                    raise CausalError.InvalidGraph if domain <= 0
                    cases <- |ends, response_end|
                        local_noise: i64 =
                            start: i64 = begin_at(noise_ends, variable) can Abort.Panic
                            finish: i64 = noise_ends[variable]
                            raise CausalError.InvalidGraph if finish <= start or finish > noise.len.i64()
                            mass: f64 =
                                for probability in noise[start:finish] |total: mutable f64 = 0.0| -> total:
                                    raise CausalError.InvalidCost if not (probability > 0.0 and probability <= 1.0)
                                    total += probability
                            if mass < 0.999999999 or mass > 1.000000001:
                                raise CausalError.InvalidCost
                            else:
                                finish - start
                        raise CausalError.ResourceLimit if cases > max_cases / local_noise
                        response_end <-
                            size: i64 =
                                finish: i64 = parent_ends[variable]
                                start: i64 = begin_at(parent_ends, variable) can Abort.Panic
                                raise CausalError.InvalidGraph if finish < start or finish > parents.len.i64()
                                for parent in parents[start:finish] |rows: mutable i64 = local_noise| -> rows:
                                    raise CausalError.InvalidGraph if:
                                        parent < 0 or parent >= variable
                                        rows > (responses.len.i64() - response_end) / domains[parent]
                                    rows *= domains[parent]
                            raise CausalError.InvalidGraph if size > responses.len.i64() - response_end
                            for value in responses[response_end:response_end + size]:
                                raise CausalError.InvalidGraph if value < 0 or value >= domain
                            response_end + size
                        ends.push(response_end)
                        cases * local_noise
            last: i64 = domains.len.i64() - 1
            if parent_ends[last] != parents.len.i64() or noise_ends[last] != noise.len.i64() or ends[last] != responses.len.i64():
                raise CausalError.InvalidGraph
            else:
                Enumeration{cases: cases, ends: ends}

        def world(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], response_ends: view[i64], responses: view[i64], assignment: view[i64], settings: view[i64], row: mutable view[i64]) -> void can[Abort.Panic]:
            requires domains.len == row.len and settings.len == row.len
            for variable, setting in settings.enumerate() |row|:
                row[variable] <-
                    if setting >= 0:
                        setting
                    else:
                        parent_row: i64 =
                            for parent in parents[(begin_at(parent_ends, variable) can Abort.Panic):parent_ends[variable]] |index: mutable i64 = 0| -> index:
                                index <- index * domains[parent] + row[parent]
                        noise_count: i64 = noise_ends[variable] - (begin_at(noise_ends, variable) can Abort.Panic)
                        responses[(begin_at(response_ends, variable) can Abort.Panic) + parent_row * noise_count + assignment[variable]]

        def agrees(row: view[i64], evidence: view[i64]) -> bool can[Abort.Panic]:
            not (any variable in 0..<evidence.len.i64() where evidence[variable] >= 0 and row[variable] != evidence[variable])

        def conditional(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], logs: view[f64], response_ends: view[i64], responses: view[i64], cases: i64, query: view[i64]) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            scaled: mutable darray[f64] =
                weights: darray[f64] =
                    target: i64 = query[0]
                    observed, evidence, hypothetical =
                        width: i64 = domains.len.i64()
                        raise CausalError.InvalidGraph if target < 0 or target >= width
                        for index in 1..<query.len.i64():
                            raise CausalError.InvalidGraph if query[index] < -1 or query[index] >= domains[(index - 1) % width]
                        (query[1:width + 1], query[width + 1:2 * width + 1], query[2 * width + 1:3 * width + 1])
                    assert(observed.len == domains.len and hypothetical.len == domains.len and evidence.len == domains.len)
                    paired: bool = any variable in 0..<observed.len.i64() where observed[variable] != hypothetical[variable]
                    for sample in 0..<cases |assignment: mutable darray[i64] = [0 for _ in domains], row: mutable darray[i64] = [0 for _ in domains], weights: mutable darray[f64] = [log(0.0) for _ in 0..<domains[target]]| -> weights:
                        log_mass: f64 = |assignment|
                            for variable, end in noise_ends.enumerate() |assignment, cursor: mutable i64 = sample, mass: mutable f64 = 0.0| -> mass:
                                cursor <- |assignment, mass|
                                    count: i64 = end - (begin_at(noise_ends, variable) can Abort.Panic)
                                    assignment[variable] <- cursor % count
                                    mass += logs[end - count + assignment[variable]]
                                    cursor / count
                        world(domains, parent_ends, parents, noise_ends, response_ends, responses, assignment[:], observed, row[:]) can Abort.Panic
                        if agrees(row[:], evidence) can Abort.Panic:
                            if paired:
                                world(domains, parent_ends, parents, noise_ends, response_ends, responses, assignment[:], hypothetical, row[:]) can Abort.Panic
                            weights[row[target]] <- LogWeights::add(weights[row[target]], log_mass)
                peak: f64 =
                    for weight in weights |best: mutable f64 = log(0.0)| -> best:
                        best <- weight if weight > best
                raise CausalError.Unavailable if peak - peak != 0.0
                # Preserve structural absence even when a supported weight underflows.
                [Softmax::weight(weight, peak, 1.0) if weight - weight == 0.0 else -1.0 for weight in weights]
            total: f64 =
                for weight in scaled |mass: mutable f64 = 0.0| -> mass:
                    mass += weight if weight >= 0.0
            for index, weight in scaled.enumerate() |scaled| -> scaled:
                scaled[index] <- weight / total if weight >= 0.0

    public:
        # How many choices of the noises there are, once all tables fit each other.
        def count_cases(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], noise: view[f64], responses: view[i64], max_cases: i64) -> i64 error[CausalError] can[Memory.Allocate, Abort.Panic]:
            enumeration: Enumeration = try tables(domains, parent_ends, parents, noise_ends, noise, responses, max_cases)
            enumeration.cases

        # Each query is target, factual settings, evidence, hypothetical
        # settings. A negative-one slot means no observation or setting.
        def infer(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], noise: view[f64], responses: view[i64], requests: view[i64], max_cases: i64) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.ResourceLimit if domains.len.i64() >= 576460752303423487 / 3
            stride: i64 = 1 + 3 * domains.len.i64()
            raise CausalError.InvalidGraph if requests.len.i64() % stride != 0
            enumeration: Enumeration = try tables(domains, parent_ends, parents, noise_ends, noise, responses, max_cases) can[Memory.Allocate, Abort.Panic]
            logs: darray[f64] = [log(probability) for probability in noise]
            for query in 0..<(requests.len.i64() / stride) |results: mutable darray[f64] = []| -> results:
                distribution: darray[f64] =
                    start: i64 = query * stride
                    try conditional(domains, parent_ends, parents, noise_ends, logs[:], enumeration.ends[:], responses, enumeration.cases, requests[start:start + stride]) can[Memory.Allocate, Abort.Panic]
                for weight in distribution |results|:
                    results.push(weight)
