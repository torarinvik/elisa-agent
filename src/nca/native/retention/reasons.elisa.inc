"""
Why a key surprises, and when a new expert is due for it (THEORY §86.3, §86.4), from a record of its cases: the latest
one by one, and counts of those before.
"""
include "std:elisacore_math.elisa"

const enum SurpriseReason of u8:
    Nothing = 0
    Noise = 1
    Wrong = 2
    KnownContext = 3
    Unfamiliar = 4
    UnknownContext = 5
    LastingChange = 6

# Failures up to LOW are few and from NEARLY on nearly all, HALF divides familiar from unfamiliar, and DELTA bounds the
# chance of a false alarm of one comparison.
struct ReasonLevels:
    low: f64
    nearly: f64
    half: f64
    delta: f64

# How many earlier and latest cases there are and the share of each that failed, the share of the latest failures that
# are familiar, and the least share of them that another expert fails, or -1 where none was tried.
struct ShownCases:
    earlier: i64
    before: f64
    latest: i64
    recent: f64
    familiar: f64
    elsewhere: f64

struct KeyCases:
    # The latest cases in a ring: 1 for a failure and 2 for a familiar situation, added.
    latest: mutable darray[u8]
    first: mutable usize
    failures: mutable i64
    familiar: mutable i64
    earlier: mutable i64
    earlier_failures: mutable i64

struct ReasonCases:
    # How many cases of a key are told one by one.
    latest: usize
    levels: ReasonLevels
    keys: mutable darray[KeyCases]

# For how many windows running a reason that calls for a new expert has held for each key.
struct DueTable:
    windows: i64
    held: mutable darray[i64]

module SurpriseReasons:
    public:
        def levels_fit(levels: ReasonLevels) -> bool:
            levels.low >= 0.0 and levels.low < levels.nearly and levels.nearly <= 1.0 and levels.half >= 0.0 and levels.half <= 1.0 and levels.delta > 0.0 and levels.delta < 1.0

        # How far the latest share may lie above the earlier by chance alone.
        def allowance(earlier: i64, latest: i64, delta: f64) -> f64:
            requires earlier >= 0 and latest >= 0
            return 1.7976931348623157e308 * 10.0 if earlier == 0 or latest == 0
            sqrt((1.0 / earlier.f64() + 1.0 / latest.f64()) * (-log(delta)) / 2.0)

        # Whether the latest cases fail more than chance allows.
        def risen(shown: ShownCases, delta: f64) -> bool:
            shown.recent - shown.before > allowance(shown.earlier, shown.latest, delta)

        def reason(shown: ShownCases, levels: ReasonLevels) -> SurpriseReason:
            return SurpriseReason.Nothing if shown.latest == 0 or shown.recent <= levels.low
            return SurpriseReason.Wrong if shown.earlier == 0
            return (SurpriseReason.Noise if shown.before <= levels.low else SurpriseReason.Wrong) if not risen(shown, levels.delta)
            return SurpriseReason.KnownContext if shown.elsewhere >= 0.0 and shown.elsewhere <= levels.low
            return SurpriseReason.Unfamiliar if shown.familiar < levels.half
            SurpriseReason.UnknownContext if shown.recent < levels.nearly else SurpriseReason.LastingChange

module ReasonTables:
    private:
        const Failed: u8 = 1
        const Familiar: u8 = 2

        def nothing() -> KeyCases can[Memory.Allocate]:
            KeyCases{latest: [], first: 0, failures: 0, familiar: 0, earlier: 0, earlier_failures: 0}

        def counted(row: mutable KeyCases&, case: u8, sign: i64) -> void:
            row.failures <- row.failures + (sign if case & Failed != 0 else 0)
            row.familiar <- row.familiar + (sign if case == Failed | Familiar else 0)

        def shown_by(row: KeyCases&, latest: i64, elsewhere: f64) -> ShownCases:
            ShownCases{earlier: row.earlier, before: row.earlier_failures.f64() / row.earlier.f64() if row.earlier > 0 else 0.0, latest: latest, recent: row.failures.f64() / latest.f64() if latest > 0 else 0.0, familiar: row.familiar.f64() / row.failures.f64() if row.failures > 0 else 1.0, elsewhere: elsewhere}

        # Put a case in the place of the oldest of the latest, which joins the earlier ones only while the latest do not
        # fail more than chance allows, so that a change is not taken into the record it is measured against.
        def passed_on(table: mutable ReasonCases&, key: i64, case: u8) -> void can[Abort.Panic]:
            gone: u8 = table.keys[key].latest[table.keys[key].first]
            table.keys[key].latest[table.keys[key].first] <- case
            table.keys[key].first <- (table.keys[key].first + 1) % table.latest
            counted(&table.keys[key], gone, -1)
            if not SurpriseReasons::risen(shown_by(&table.keys[key], table.latest.i64(), -1.0), table.levels.delta):
                table.keys[key].earlier <- table.keys[key].earlier + 1
                table.keys[key].earlier_failures <- table.keys[key].earlier_failures + (1 if gone & Failed != 0 else 0)

    public:
        def empty(latest: usize, levels: ReasonLevels) -> ReasonCases can[Memory.Allocate]:
            requires latest > 0 and SurpriseReasons::levels_fit(levels)
            ReasonCases{latest: latest, levels: levels, keys: []}

        def noted(table: mutable ReasonCases&, key: i64, failed: bool, familiar: bool) -> void can[Memory.Allocate, Abort.Panic]:
            requires key >= 0
            while table.keys.count.i64() <= key |table|:
                table.keys.push(nothing())
            case: u8 = (Failed if failed else 0) | (Familiar if familiar else 0)
            counted(&table.keys[key], case, 1)
            if table.keys[key].latest.count < table.latest:
                table.keys[key].latest.push(case)
            else:
                passed_on(table, key, case)

        # What the record shows of a key, with the least share of its latest failures that another expert fails, or -1.
        def shown(table: ReasonCases&, key: i64, elsewhere: f64) -> ShownCases can[Abort.Panic]:
            return ShownCases{earlier: 0, before: 0.0, latest: 0, recent: 0.0, familiar: 1.0, elsewhere: elsewhere} if key < 0 or key >= table.keys.count.i64()
            shown_by(&table.keys[key], table.keys[key].latest.count.i64(), elsewhere)

        # Start a key's record again, after something was admitted for it.
        def settled(table: mutable ReasonCases&, key: i64) -> void can[Memory.Allocate, Abort.Panic]:
            if key >= 0 and key < table.keys.count.i64():
                table.keys[key] <- nothing()

module DueTables:
    public:
        def empty(windows: i64) -> DueTable can[Memory.Allocate]:
            requires windows > 0
            DueTable{windows: windows, held: []}

        # Take in a window's reason for a key. Gives whether a new expert is now due for it.
        def noted(table: mutable DueTable&, key: i64, reason: SurpriseReason) -> bool can[Memory.Allocate, Abort.Panic]:
            requires key >= 0
            while table.held.count.i64() <= key |table|:
                table.held.push(0)
            table.held[key] <- 0 if reason != SurpriseReason.UnknownContext and reason != SurpriseReason.LastingChange else (table.held[key] + 1 if table.held[key] < table.windows else table.windows)
            table.held[key] >= table.windows

        # Start the count again, after a new expert was made.
        def settled(table: mutable DueTable&, key: i64) -> void can[Abort.Panic]:
            if key >= 0 and key < table.held.count.i64():
                table.held[key] <- 0
