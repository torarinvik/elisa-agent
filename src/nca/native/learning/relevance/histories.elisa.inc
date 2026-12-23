"""
Many learners at once: independent histories of judgements, each counted alone, and what is asked after each
(THEORY §53.8). Every action is a context of its own. The room for the counts is kept from one history and one call
to the next, so that a caller with many batches allocates it once.
"""
include "./store.elisa.inc"
include "./choice.elisa.inc"

# Histories laid end to end, each with as many judgements and as many questions as the others. A judged action is a
# number below `kinds`; a question may name one that was never judged. The questions of a history read a row of codes
# each, or all of them the same row.
struct RelevanceHistories:
    count: usize
    kinds: usize
    codes: view[i64]
    actions: view[i64]
    good: view[u8]
    queries: view[i64]
    asked: view[i64]

struct RelevanceReplayed:
    rules: RelevanceState::Settings
    counted: mutable RelevanceCounts

struct RelevanceReplay:
    memory: owned region
    state: mutable RelevanceReplayed @memory

module RelevanceReplays:
    public:
        # Room for learners that weigh every set of at most `largest` of the components.
        def opened(components: usize, largest: usize, keep: f64, negligible: f64, odds: bool) -> RelevanceReplay error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if not (keep >= 0.0 and keep < 1.0) or not (negligible > 0.0 and negligible < 1.0)
            rules: RelevanceState::Settings = RelevanceState::Settings{width: components, largest: min(components, largest), keep: keep, negligible: negligible, odds: odds}
            every: darray[i64] = [component.i64() for component in 0..<components]
            region memory(65536)
            RelevanceReplay{memory: move memory, state: RelevanceReplayed{rules: rules, counted: RelevanceStore::empty(rules, every[:])}}

        # The weights for and against the action of each question, two to a question. A refusal writes none.
        def votes(state: mutable RelevanceReplayed&, histories: RelevanceHistories&, tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if not valid(state.rules, histories) or tallies.len % 2 != 0 or tallies.len / 2 != histories.asked.len
            questions: usize = histories.asked.len / histories.count
            for history in 0..<histories.count |state, tallies|:
                try replayed(state, histories, history, tallies[2 * history * questions:2 * (history + 1) * questions])

        # Which question's action each history takes, by the majority or by a guess from its seed, in the seed's place.
        def choices(state: mutable RelevanceReplayed&, histories: RelevanceHistories&, seeds: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if not valid(state.rules, histories) or histories.asked.len == 0 or seeds.len != histories.count
            tallies: mutable darray[f64] = [0.0 for _ in 0..<2 * (histories.asked.len / histories.count)]
            for history in 0..<histories.count |state, tallies, seeds|:
                try replayed(state, histories, history, tallies[:])
                seeds[history] <- (try RelevanceChoice::seeded_choice(tallies[:], seeds[history].u64())).i64()

    private:
        # Whether `codes` holds one row of non-negative readings for each of `rows`, by division since a product could
        # leave the range of numbers.
        def filled(codes: view[i64], width: usize, rows: usize) -> bool can[Abort.Panic]:
            return codes.len == 0 if width == 0
            codes.len % width == 0 and codes.len / width == rows and (all code in codes where code >= 0)

        def valid(rules: RelevanceState::Settings&, histories: RelevanceHistories&) -> bool can[Abort.Panic]:
            return false if histories.count == 0 or histories.actions.len % histories.count != 0 or histories.asked.len % histories.count != 0 or histories.good.len != histories.actions.len
            return false if any action in histories.actions where action < 0 or action.usize() >= histories.kinds
            filled(histories.codes, rules.width, histories.actions.len) and (filled(histories.queries, rules.width, histories.asked.len) or filled(histories.queries, rules.width, histories.count))

        # The part of a column that belongs to one history.
        def part[T](column: view[T], histories: RelevanceHistories&, history: usize) -> view[T] can[Abort.Panic]:
            requires histories.count > 0 and history < histories.count and column.len % histories.count == 0
            size: usize = column.len / histories.count
            column[history * size:(history + 1) * size]

        def replayed(state: mutable RelevanceReplayed&, histories: RelevanceHistories&, history: usize, tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            actions: view[i64] = part(histories.actions, histories, history)
            _ = |state|
                try RelevanceStore::restarted(state.rules, &state.counted, actions.len)
                try RelevanceStore::add(state.rules, &state.counted, RelevanceRows{codes: part(histories.codes, histories, history), actions: actions, good: part(histories.good, histories, history), kinds: histories.kinds, width: state.rules.width, contexts: actions[:0]})
            RelevanceStore::votes(state.rules, &state.counted, actions[:0], state.rules.width, part(histories.queries, histories, history), part(histories.asked, histories, history), tallies)
