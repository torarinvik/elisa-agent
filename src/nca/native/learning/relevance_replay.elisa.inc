# Judgements counted by the components that matter (RelevanceState): `judge` returns 1 when
# the class table must grow and 2 when an action needs records, changing nothing then.
def relevance_judge(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    empty: mutable darray[f64] = []
    try relevance_replay(alive, predicted, contradicted, right, weight, keys, counts, used, width, largest, keep, negligible, odds, codes, actions, good, codes[:0], actions[:0], empty[:])

# Enumerate once for both the ordered judgements and all following queries.
def relevance_replay(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], fresh: bool = false, shared: bool = false, histories: usize = 1) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    empty: mutable darray[i64] = []
    try replay_into(alive, predicted, contradicted, right, weight, keys, counts, used, width, largest, keep, negligible, odds, codes, actions, good, queries, asked, tallies, fresh, shared, histories, empty[:], -1, actions[:0])

# Each seed is replaced by the chosen question index. Reuse one tally row.
def relevance_choices(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], choices: mutable view[i64], shared: bool) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if choices.len == 0
    try replay_into(alive, predicted, contradicted, right, weight, keys, counts, used, width, largest, keep, negligible, odds, codes, actions, good, queries, asked, tallies, true, shared, choices.len, choices, -1, actions[:0])

# Check dimensions by division so a product cannot wrap before validation.
def valid_replay_readings(readings: view[i64], width: usize, rows: usize) -> bool can[Abort.Panic]:
    return readings.len == 0 if width == 0
    readings.len % width == 0 and readings.len / width == rows and (all reading in readings where reading >= 0)

def valid_projected_readings(readings: view[i64], source_width: usize, rows: usize, selected: view[i64]) -> bool can[Abort.Panic]:
    return selected.len == 0 and readings.len == 0 if source_width == 0
    return false if:
        readings.len % source_width != 0 or readings.len / source_width != rows
        any probe in selected where probe < 0 or probe.usize() >= source_width
    return true if selected.len == 0
    all row in 0..<rows where all probe in selected where readings[row * source_width + probe.usize()] >= 0

def replay_into(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], fresh: bool, shared: bool, histories: usize, choices: mutable view[i64], source_width: i64, selected: view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if width < 0 or largest < 0 or not (keep >= 0.0 and keep < 1.0) or not (negligible > 0.0 and negligible < 1.0)
    # Only fresh histories may share a workspace. Check all shapes and
    # action IDs before the first history can publish a tally.
    raise EpisodeError.InvalidContract if:
        histories == 0 or (histories > 1 and not fresh)
        choices.len > 0 and (choices.len != histories or asked.len == 0 or not fresh)
        actions.len % histories != 0 or asked.len % histories != 0
        good.len != actions.len
        source_width < 0 and not valid_replay_readings(codes, width.usize(), actions.len)
        source_width >= 0 and (selected.len != width.usize() or not valid_projected_readings(codes, source_width.usize(), actions.len, selected))
        any action in actions where action < 0
        tallies.len % 2 != 0 or tallies.len / 2 != (asked.len if choices.len == 0 else asked.len / histories)
        not valid_replay_readings(queries, width.usize(), histories if shared else asked.len)
    _ = |tallies, choices|
        settings: RelevanceState::Settings = RelevanceState::Settings{width: width.usize(), largest: largest.usize(), keep: keep, negligible: negligible, odds: odds}
        records: mutable RelevanceState::Records = RelevanceState::Records{alive: alive, predicted: predicted, contradicted: contradicted, right: right, weight: weight}
        classes: mutable RelevanceState::Classes = RelevanceState::Classes{keys: keys, counts: counts, used: used}
        raise EpisodeError.InvalidContract if not RelevanceState::well_formed(settings, records, classes)
        members, ends = RelevanceState::family(settings.width, settings.largest)
        # Keep class keys in view order while reading directly from the raw history.
        mapped: darray[i64] = [] if source_width < 0 else [selected[member.usize()] for member in members[:]]
        judged_members = members[:] if source_width < 0 else mapped[:]
        rows = actions.len / histories
        questions = asked.len / histories
        readings = codes.len / histories
        query_size = queries.len / histories
        if histories > 1:
            return RelevanceState::RecordsFull if any action in actions where action.usize() >= alive.len / (ends.count - 1)
        for history in 0..<histories |records, classes, tallies, choices|:
            _ = |records, classes, tallies|
                next_history = history + 1
                _ = |records, classes|
                    status = RelevanceState::judge_family(settings, records, classes, judged_members, ends[:], codes[history * readings:next_history * readings], actions[history * rows:next_history * rows], good[history * rows:next_history * rows], fresh, source_width)
                    return status if status != RelevanceState::Judged
                start = 2 * history * questions if choices.len == 0 else 0.usize()
                RelevanceState::votes_family(settings, records, classes, members[:], ends[:], queries[history * query_size:next_history * query_size], asked[history * questions:next_history * questions], tallies[start:start + 2 * questions])
            if choices.len > 0:
                choices[history] <- (try InquiryLoop::seeded_choice(tallies, choices[history].u64())).i64()
    RelevanceState::Judged

# Consume the action column only after replay succeeds. The caller gets the
# winner in slot zero or the eligible prefix for its own random draw.
def relevance_replay_choice(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: mutable view[i64], tallies: mutable view[f64], fresh: bool = false, shared: bool = false) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if asked.len == 0
    raise EpisodeError.ResourceLimit if (try relevance_replay(alive, predicted, contradicted, right, weight, keys, counts, used, width, largest, keep, negligible, odds, codes, actions, good, queries, asked, tallies, fresh, shared)) != RelevanceState::Judged
    try InquiryLoop::relevance_options(tallies, asked)

def relevance_votes(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, queries: view[i64], asked: view[i64], tallies: mutable view[f64], shared: bool = false) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if:
        width < 0 or largest < 0 or tallies.len % 2 != 0 or tallies.len / 2 != asked.len
        not valid_replay_readings(queries, width.usize(), 1.usize() if shared else asked.len)
    settings: RelevanceState::Settings = RelevanceState::Settings{width: width.usize(), largest: largest.usize(), keep: keep, negligible: negligible, odds: odds}
    records: mutable RelevanceState::Records = RelevanceState::Records{alive: alive, predicted: predicted, contradicted: contradicted, right: right, weight: weight}
    classes: mutable RelevanceState::Classes = RelevanceState::Classes{keys: keys, counts: counts, used: used}
    raise EpisodeError.InvalidContract if not RelevanceState::well_formed(settings, records, classes)
    RelevanceState::votes(settings, records, classes, queries, asked, tallies)

# The destination is private scratch until replay succeeds.
def relevance_grow_replay(old_keys: mutable view[i64], old_counts: mutable view[i64], old_used: mutable view[i64], alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], shared: bool = false) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    try expand_replay_classes(old_keys, old_counts, old_used, alive, predicted, contradicted, right, weight, keys, counts, used, largest, keep, negligible, odds)
    try relevance_replay(alive, predicted, contradicted, right, weight, keys, counts, used, width, largest, keep, negligible, odds, codes, actions, good, queries, asked, tallies, false, shared)

def expand_replay_classes(old_keys: mutable view[i64], old_counts: mutable view[i64], old_used: mutable view[i64], alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], largest: i64, keep: f64, negligible: f64, odds: bool) -> void error[EpisodeError] can[Abort.Panic]:
    raise EpisodeError.InvalidContract if largest < 0 or keys.len <= old_keys.len
    _ = |keys, counts, used|
        settings: RelevanceState::Settings = RelevanceState::Settings{width: 0, largest: largest.usize(), keep: keep, negligible: negligible, odds: odds}
        old: RelevanceState::Classes = RelevanceState::Classes{keys: old_keys, counts: old_counts, used: old_used}
        expanded: mutable RelevanceState::Classes = RelevanceState::Classes{keys: keys, counts: counts, used: used}
        _ =
            records: RelevanceState::Records = RelevanceState::Records{alive: alive, predicted: predicted, contradicted: contradicted, right: right, weight: weight}
            raise EpisodeError.InvalidContract if not RelevanceState::well_formed(settings, records, old) or not RelevanceState::well_formed(settings, records, expanded)
        RelevanceState::expand(settings, old, expanded)

def relevance_projected_replay(old_keys: mutable view[i64], old_counts: mutable view[i64], old_used: mutable view[i64], alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], width: i64, largest: i64, keep: f64, negligible: f64, odds: bool, codes: view[i64], actions: view[i64], good: view[u8], source_width: i64, selected: view[i64], queries: view[i64], asked: view[i64], tallies: mutable view[f64], fresh: bool, shared: bool) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if source_width < 0
    if old_keys.len > 0:
        try expand_replay_classes(old_keys, old_counts, old_used, alive, predicted, contradicted, right, weight, keys, counts, used, largest, keep, negligible, odds)
    empty: mutable darray[i64] = []
    try replay_into(alive, predicted, contradicted, right, weight, keys, counts, used, width, largest, keep, negligible, odds, codes, actions, good, queries, asked, tallies, fresh, shared, 1, empty[:], source_width, selected)

# Validate both column groups before touching the replacement storage.
def relevance_expand_records(alive: mutable view[u8], predicted: mutable view[u8], contradicted: mutable view[i64], right: mutable view[i64], weight: mutable view[f64], odds: bool, old_alive: view[u8], old_predicted: view[u8], old_contradicted: view[i64], old_right: view[i64], old_weight: view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
    records: mutable RelevanceState::Records = RelevanceState::Records{alive: alive, predicted: predicted, contradicted: contradicted, right: right, weight: weight}
    raise EpisodeError.InvalidContract if not RelevanceState::expand_records(records, odds, old_alive, old_predicted, old_contradicted, old_right, old_weight)

# Moves a full class table into an empty larger one.
def relevance_regrow(largest: i64, keys: mutable view[i64], counts: mutable view[i64], used: mutable view[i64], fresh_keys: mutable view[i64], fresh_counts: mutable view[i64], fresh_used: mutable view[i64]) -> void error[EpisodeError] can[Abort.Panic]:
    raise EpisodeError.InvalidContract if largest < 0
    settings: RelevanceState::Settings = RelevanceState::Settings{width: 0, largest: largest.usize(), keep: 0.0, negligible: 0.5, odds: false}
    old: RelevanceState::Classes = RelevanceState::Classes{keys: keys, counts: counts, used: used}
    fresh: mutable RelevanceState::Classes = RelevanceState::Classes{keys: fresh_keys, counts: fresh_counts, used: fresh_used}
    raise EpisodeError.InvalidContract if fresh_keys.len <= keys.len or fresh_keys.len % (2 + largest.usize()) != 0 or fresh_counts.len * (2 + largest.usize()) != 2 * fresh_keys.len
    RelevanceState::regrow(settings, old, fresh)
