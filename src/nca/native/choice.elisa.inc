# The three transition tables share state and action identifiers. The
# world banks are ordered alone, among, and held (§90.1).
module AgencyChoice:
    private:
        def start_of(ends: view[i64], row: i64) -> i64 can[Abort.Panic]:
            0 if row == 0 else ends[row - 1]

        def expected(ends: view[i64], targets: view[i64], chances: view[f64], row: i64, values: view[f64], base: i64) -> f64 error[PlanningError] can[Abort.Panic]:
            sum, correction =
                for edge in start_of(ends, row)..<ends[row] |sum: mutable f64 = 0.0, carry: mutable f64 = 0.0| -> (sum, carry):
                    term: f64 = chances[edge] * values[base + targets[edge]]
                    carry += Stochastic::residual(sum, term, sum + term)
                    sum += term
            total: f64 = sum + correction
            raise PlanningError.InvalidCost if not Stochastic::finite(total)
            total

        def outcomes(start: i64, steps: i64, states: i64, actions: i64, width: i64, ends: view[i64], targets: view[i64], chances: view[f64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            marks: mutable darray[i64] = [-1 for _ in 0..<states]
            for depth in 0..<steps |marks, frontier: mutable darray[i64] = [start]| -> frontier:
                frontier <- |marks|
                    for state in frontier |marks, next: mutable darray[i64] = []| -> next:
                        first: i64 = state * width
                        for edge in start_of(ends, first)..<ends[first + actions - 1] |marks, next|:
                            target: i64 = targets[edge]
                            if chances[edge] > 0.0 and marks[target] != depth:
                                marks[target] <- depth
                                next.push(target)

        # Fields in the two rolling layers: optimal alone, optimal held,
        # believed policy in alone and among, and default policy in among.
        def advance(actions: i64, width: i64, states: i64, default_action: i64, ends: view[i64], targets: view[i64], chances: view[f64], layers: mutable view[f64], prior: i64, output: i64) -> void error[PlanningError] can[Abort.Panic]:
            bank: i64 = width * states
            for state in 0..<states |layers|:
                first: i64 = state * width
                layers[output + 3 * states + state] <- |layers|
                    chosen: i64 = |layers|
                        best_alone, best_held, best_action =
                            for action in 0..<actions |alone: mutable f64 = 0.0, held: mutable f64 = 0.0, chosen: mutable i64 = 0| -> (alone, held, chosen):
                                alone <-
                                    known: f64 = try expected(ends, targets, chances, first + action, layers, prior)
                                    known if action == 0 or known > alone else alone
                                believed: f64 = try expected(ends, targets, chances, 2 * bank + first + action, layers, prior + states)
                                if action == 0 or believed > held:
                                    held <- believed
                                    chosen <- action
                        layers[output + state] <- best_alone
                        layers[output + states + state] <- best_held
                        best_action
                    layers[output + 2 * states + state] <- try expected(ends, targets, chances, first + chosen, layers, prior + 2 * states)
                    try expected(ends, targets, chances, bank + first + chosen, layers, prior + 3 * states)
                layers[output + 4 * states + state] <- try expected(ends, targets, chances, bank + first + default_action, layers, prior + 4 * states)

    public:
        def evaluate(actions: i64, width: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], weights: view[f64], start: i64, steps: i64, default_action: i64) -> darray[f64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if width <= 0 or width > ends.len.i64() / 3 or actions <= 0 or actions > width or ends.len.i64() % (3 * width) != 0 or default_action < 0 or default_action >= width or steps <= 0
            result: mutable darray[f64] =
                states: i64 = ends.len.i64() / (3 * width)
                goals: i64 = weights.len.i64()
                raise PlanningError.ResourceLimit if states >= 576460752303423487 / 10 or goals >= 576460752303423487 / states
                raise PlanningError.InvalidGraph if start < 0 or start >= states or values.len.i64() != states * goals
                raise PlanningError.InvalidCost if (any value in values where not Stochastic::finite(value)) or (any weight in weights where weight < 0.0 or not Stochastic::finite(weight))
                try Stochastic::validate_rows(states, ends, targets, chances, false)
                mass: f64 =
                    for weight in weights |mass: mutable f64 = 0.0| -> mass:
                        mass += weight
                raise PlanningError.InvalidCost if not (mass > 0.0 and Stochastic::finite(mass))
                reachable: darray[i64] = outcomes(start, steps, states, actions, width, ends, targets, chances)
                slots: i64 = 5 * states
                for goal, weight in weights.enumerate() |result: mutable darray[f64] = [log(reachable.count.f64()), 0.0, 0.0, 0.0, 0.0, 0.0], layers: mutable darray[f64] = [0.0 for _ in 0..<(2 * slots)]| -> result:
                    if weight > 0.0:
                        share: f64 = weight / mass
                        result[1] <-
                            bound: f64 =
                                for state in reachable |best: mutable f64 = values[reachable[0] * goals + goal]| -> best:
                                    value: f64 = values[state * goals + goal]
                                    best <- value if value > best
                            result[1] + share * bound
                        for index in 0..<slots |layers|:
                            layers[index] <- values[(index % states) * goals + goal]
                        for depth in 0..<steps |layers|:
                            prior: i64 = (depth % 2) * slots
                            try advance(actions, width, states, default_action, ends, targets, chances, layers[0:layers.count], prior, slots - prior)
                        base: i64 = (steps % 2) * slots + start
                        result[2] += share * layers[base]
                        for column in 2..<5 |result|:
                            result[column + 1] += share * layers[base + column * states]
            raise PlanningError.InvalidCost if any value in result where not Stochastic::finite(value)
            result
