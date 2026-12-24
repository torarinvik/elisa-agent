"""
A learner whose judgements carry across observations that agree on the components that matter (THEORY §53).

It keeps every judgement as it was given, and the counts of RelevanceState for the sets of its free components. A
context is what the `always` components read, and with `apart` the action too. Each set keeps one record per context.
Components that are `ordered` are left out of the sets: each has two hypotheses, that larger values are preferred
and that smaller ones are, and what was chosen before others counts against either (§53.7).

A reading is a code and an action a number, both the caller's and none negative; in a question -1 stands for one
that was never met. Codes tell no order, so whoever asks gives the order of the values of ordered components.
"""
include "./store.elisa.inc"
include "./choice.elisa.inc"
include "../../planning_parts/word_table.elisa.inc"

struct RelevanceComponents:
    count: usize
    always: darray[i64]
    ordered: darray[i64]
    apart: bool

struct RelevanceHistory:
    # A row of codes for each judgement, and the number of its pair of a context and an action.
    codes: mutable darray[i64]
    pairs: mutable darray[i64]
    good: mutable darray[u8]

struct RelevanceNames:
    # What the components that make a context read, then the action if it does.
    contexts: mutable WordTable
    # A context and an action, and for each such pair its context.
    pairs: mutable WordTable
    places: mutable darray[i64]

struct RelevanceKnown:
    components: RelevanceComponents
    # The width and largest set are those of the free components.
    rules: RelevanceState::Settings
    history: mutable RelevanceHistory
    names: mutable RelevanceNames
    counted: mutable RelevanceCounts
    # What counts against larger and against smaller values being preferred, two to an ordered component.
    against: mutable darray[f64]
    preferences: mutable i64
    random: mutable u64

struct RelevanceLearner:
    memory: owned region
    state: mutable RelevanceKnown @memory

module RelevanceParts:
    public:
        def judgements(state: RelevanceKnown&) -> usize:
            state.history.good.count

        def context_words(components: RelevanceComponents&, row: view[i64], action: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            read: darray[i64] = [row[component.usize()] for component in components.always]
            [...read, action] if components.apart else read

        # The number of the pair, or -1 where it was never judged.
        def pair_of(state: RelevanceKnown&, row: view[i64], action: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if action < 0
            pair: i64[2] = [context_of(state, row, action), action]
            WordTables::find(state.names.pairs, pair[:]) if pair[0] >= 0 else -1

        def context_of(state: RelevanceKnown&, row: view[i64], action: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: darray[i64] = context_words(state.components, row, action)
            WordTables::find(state.names.contexts, words[:])

        # The number of the pair, given one if it is new.
        def paired(state: mutable RelevanceKnown&, row: view[i64], action: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            context, number = |state|
                pair: i64[2] =
                    words: darray[i64] = context_words(state.components, row, action)
                    [WordTables::intern(&state.names.contexts, words[:]), action]
                (pair[0], WordTables::intern(&state.names.pairs, pair[:]))
            if number.usize() == state.names.places.count:
                state.names.places.push(context)
            number

        # The action of a judgement.
        def action_of(state: RelevanceKnown&, pair: i64) -> i64 can[Abort.Panic]:
            WordTables::entry(state.names.pairs, pair)[1]

        # The value of each ordered component counts from zero among those of the places kept.
        def dense(ranks: view[i64], kept: view[i64], component: usize, width: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            before: darray[i64] =
                present: darray[i64] =
                    highest: i64 = (max(high, ranks[place.usize() * width + component]) for place in kept with high: i64 = 0)
                    for place in kept |present: darray[i64] = [0 for _ in 0..<highest.usize() + 1]| -> present:
                        present[ranks[place.usize() * width + component].usize()] <- 1
                for held in present |before: darray[i64] = [], count: i64 = 0| -> before:
                    before.push(count)
                    count <- count + held
            [before[ranks[place.usize() * width + component].usize()] for place in kept]

module Relevances:
    private:
        def well_set(components: RelevanceComponents&, rules: RelevanceState::Settings&) -> bool can[Abort.Panic]:
            distinct(components.always[:], components.count) and distinct(components.ordered[:], components.count) and rules.keep >= 0.0 and rules.keep < 1.0 and rules.negligible > 0.0 and rules.negligible < 1.0

        def distinct(places: view[i64], count: usize) -> bool can[Abort.Panic]:
            all index in 0..<places.len where places[index] >= 0 and places[index].usize() < count and not (any earlier in places[0:index] where earlier == places[index])

        def row_of(state: RelevanceKnown&, codes: view[i64], row: usize) -> view[i64] can[Abort.Panic]:
            codes[row * state.components.count:(row + 1) * state.components.count]

        def margin(tallies: view[f64], place: usize) -> f64 can[Abort.Panic]:
            tallies[2 * place] - tallies[2 * place + 1]

        # The places believed good, if any are, or those no majority believes bad, or all.
        def considered(tallies: view[f64], believed: bool) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            open: bool = believed or (any place in 0..<tallies.len / 2 where tallies[2 * place + 1] <= tallies[2 * place])
            [place.i64() for place in 0..<tallies.len / 2 if (tallies[2 * place] > tallies[2 * place + 1] if believed else (not open or tallies[2 * place + 1] <= tallies[2 * place]))]

        # Where among `kept` the actions lie along the ordered components, each weighed by its direction.
        def along(state: RelevanceKnown&, kept: view[i64], ranks: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            ordered: usize = state.components.ordered.count
            for component in 0..<ordered |reached: darray[f64] = [0.0 for _ in kept]| -> reached:
                towards: f64 = direction(state, component)
                continue if towards == 0.0 or ranks.len == 0
                values: darray[i64] = RelevanceParts::dense(ranks, kept, component, ordered)
                reached[0:values.len] <- [reached_value + towards * value.f64()
                                          for value, reached_value in values.zip(reached[0:values.len])]

        # For each action and ordered component how many of the actions read a smaller value.
        def ranked(state: RelevanceKnown&, codes: view[i64], count: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for row in 0..<count |ranks: darray[i64] = []| -> ranks:
                ranks.extend([(below + (1 if codes[other * state.components.count + place.usize()] < codes[row * state.components.count + place.usize()] else 0) for other in 0..<count with below: i64 = 0) for place in state.components.ordered])

    public:
        def opened(components: RelevanceComponents, largest: usize, keep: f64, negligible: f64, odds: bool, seed: u64) -> RelevanceLearner error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            free: darray[i64] = [component.i64() for component in 0..<components.count if not (any fixed in components.always where fixed == component.i64()) and not (any fixed in components.ordered where fixed == component.i64())]
            rules: RelevanceState::Settings = RelevanceState::Settings{width: free.count, largest: min(free.count, largest), keep: keep, negligible: negligible, odds: odds}
            raise EpisodeError.InvalidContract if not well_set(components, rules)
            region memory(65536)
            RelevanceLearner{
                memory: move memory,
                state: RelevanceKnown{
                    components: RelevanceComponents{count: components.count, always: components.always.clone(), ordered: components.ordered.clone(), apart: components.apart},
                    rules: rules,
                    history: RelevanceHistory{codes: [], pairs: [], good: []},
                    names: RelevanceNames{contexts: WordTables::empty(), pairs: WordTables::empty(), places: []},
                    counted: RelevanceStore::empty(rules, free[:]),
                    against: [0.0 for _ in 0..<2 * components.ordered.count],
                    preferences: 0,
                    random: seed
                }
            }

        # Learn from judgements in order, a row of codes, an action and a verdict each. An error teaches nothing.
        def judge(state: mutable RelevanceKnown&, codes: view[i64], actions: view[i64], good: view[u8]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                codes.len != actions.len * state.components.count or good.len != actions.len
                any code in codes where code < 0
                any action in actions where action < 0
            _ = |state|
                pairs: darray[i64] = [RelevanceParts::paired(state, row_of(state, codes, row), action) for row, action in actions.enumerate()]
                try RelevanceStore::add(state.rules, &state.counted, RelevanceRows{codes: codes, actions: pairs[:], good: good, kinds: WordTables::count(state.names.contexts).usize(), width: state.components.count, contexts: state.names.places[:]})
                state.history.pairs.extend(pairs[:])
            state.history.codes.extend(codes)
            state.history.good.extend([1.u8() if verdict != 0 else 0.u8() for verdict in good])

        # The weights that judge each action good and bad, two to an action with a row of codes each.
        def votes(state: mutable RelevanceKnown&, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if codes.len != actions.len * state.components.count or tallies.len != 2 * actions.len
            asked: darray[i64] = [RelevanceParts::pair_of(state, row_of(state, codes, row), action) for row, action in actions.enumerate()]
            RelevanceStore::votes(state.rules, &state.counted, state.names.places[:], state.components.count, codes, asked[:], tallies)

        # The places of the actions that no majority believes bad.
        def rivals(state: mutable RelevanceKnown&, codes: view[i64], actions: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            tallies: mutable darray[f64] = [0.0 for _ in 0..<2 * actions.len]
            try votes(state, codes, actions, tallies[:])
            [place.i64() for place in 0..<actions.len if tallies[2 * place + 1] <= tallies[2 * place]]

        # An action was chosen before its rivals. `signs` tells for each rival and ordered component whether the
        # rival's value is the larger (1), the smaller (-1) or neither (0). Each hypothesis loses the share of the
        # rivals that differ which it would have put first.
        def prefer(state: mutable RelevanceKnown&, signs: view[i64]) -> void error[EpisodeError] can[Abort.Panic]:
            ordered: usize = state.components.ordered.count
            raise EpisodeError.InvalidContract if signs.len % max(ordered, 1) != 0 or (ordered == 0 and signs.len > 0)
            state.preferences <- state.preferences + 1
            for component in 0..<ordered |state|:
                beyond: i64 = (total + (1 if signs[row * ordered + component] > 0 else 0) for row in 0..<signs.len / ordered with total: i64 = 0)
                short: i64 = (total + (1 if signs[row * ordered + component] < 0 else 0) for row in 0..<signs.len / ordered with total: i64 = 0)
                continue if beyond + short == 0
                state.against[2 * component] <- state.against[2 * component] + beyond.f64() / (beyond + short).f64()
                state.against[2 * component + 1] <- state.against[2 * component + 1] + short.f64() / (beyond + short).f64()

        # The weight that larger values of an ordered component are preferred, less the weight that smaller are.
        def direction(state: RelevanceKnown&, component: usize) -> f64 can[Abort.Panic]:
            requires component < state.components.ordered.count
            least: f64 = min(state.against[2 * component], state.against[2 * component + 1])
            pow(state.rules.keep, state.against[2 * component] - least) - pow(state.rules.keep, state.against[2 * component + 1] - least)

        # Which of several actions to take: 0 and the place of the one a majority believes good, or 1 and the places
        # to guess among. Of those kept, the furthest along the ordered components goes first. `ranks` has for each
        # action and ordered component a number no smaller than the values below it, or is empty where none has a
        # direction.
        def choices(state: mutable RelevanceKnown&, codes: view[i64], actions: view[i64], ranks: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if actions.len == 0 or (ranks.len != 0 and ranks.len != actions.len * state.components.ordered.count) or any rank in ranks where rank < 0 or rank >= actions.len.i64()
            tallies: mutable darray[f64] = [0.0 for _ in 0..<2 * actions.len]
            try votes(state, codes, actions, tallies[:])
            believed: bool = any place in 0..<actions.len where margin(tallies[:], place) > 0.0
            furthest: darray[i64] =
                kept: darray[i64] = considered(tallies[:], believed)
                reached: darray[f64] = along(state, kept[:], ranks)
                most: f64 = (max(high, distance) for distance in reached with high: f64 = reached[0])
                [place for index, place in kept.enumerate() if reached[index] == most]
            [0, (place if margin(tallies[:], place.usize()) > margin(tallies[:], best.usize()) else best for place in furthest with best: i64 = furthest[0])] if believed else [1, ...furthest]

        # Whether each rival's reading of each ordered component is larger or smaller than that of the chosen one, for
        # callers whose codes are the values themselves.
        def signs(state: RelevanceKnown&, better: view[i64], rivals: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires better.len == state.components.count and (rivals.len == 0 or rivals.len % better.len == 0)
            for row in 0..<(rivals.len / better.len if better.len > 0 else 0) |signs: darray[i64] = []| -> signs:
                signs.extend([(1 if rivals[row * better.len + place.usize()] > better[place.usize()] else 0) - (1 if rivals[row * better.len + place.usize()] < better[place.usize()] else 0) for place in state.components.ordered])

        # An action was chosen in one observation before each of the others, for such callers. Those in which a majority believes
        # it bad were no rivals.
        def preferred(state: mutable RelevanceKnown&, better: view[i64], others: view[i64], action: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if better.len == 0 or better.len != state.components.count or others.len % better.len != 0
            signs: darray[i64] = |state|
                read: darray[i64] = |state|
                    believed: darray[i64] =
                        asked: darray[i64] = [action for _ in 0..<others.len / better.len]
                        try rivals(state, others, asked[:])
                    for place in believed |read: darray[i64] = []| -> read:
                        read.extend(row_of(state, others, place.usize()))
                signs(state, better, read[:])
            try prefer(state, signs[:])

        # Take one of several actions, for such callers. Where none is believed good the guess is the learner's own.
        def decide(state: mutable RelevanceKnown&, codes: view[i64], actions: view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if codes.len != actions.len * state.components.count
            places: darray[i64] = |state|
                ranks: darray[i64] = ranked(state, codes, actions.len)
                try choices(state, codes, actions, ranks[:])
            return places[1] if places[0] == 0
            state.random <- RelevanceChoice::mixed(state.random)
            places[1 + (state.random % (places.count - 1).u64()).usize()]

        # How many sets still vote where the action stands in this situation.
        def surviving(state: RelevanceKnown&, codes: view[i64], action: i64) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if codes.len != state.components.count
            context: i64 = RelevanceParts::context_of(state, codes, action)
            state.counted.ends.count - 1 if context < 0 else RelevanceStore::surviving(state.counted, context.usize())
