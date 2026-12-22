# Askings, chances and sources as Python calls them.
include "./sources.elisa.inc"
include "./sureness.elisa.inc"
include "./worth.elisa.inc"

struct AskingTables:
    bands: i64
    places: i64
    options: view[i64]
    ways: view[i64]
    counts: view[f64]
    answers: view[f64]

struct ValuedTables:
    bands: i64
    places: i64
    options: i64
    pull: f64
    cells: view[f64]
    answers: view[f64]

struct SurenessDrift:
    mean: f64
    deviation: f64

def recorded(tables: AskingTables) -> AskingRecord error[AskingError]:
    raise AskingError.Shape if tables.bands < 1 or tables.places < 0
    AskingRecord{bands: tables.bands.usize(), places: tables.places.usize(), options: tables.options, ways: tables.ways, counts: tables.counts, answers: tables.answers}

def valued(tables: ValuedTables) -> ValuedRecord error[AskingError]:
    raise AskingError.Shape if tables.bands < 1 or tables.places < 0 or tables.options < 0
    ValuedRecord{bands: tables.bands.usize(), places: tables.places.usize(), options: tables.options.usize(), pull: tables.pull, cells: tables.cells, answers: tables.answers}

def asking_note(table: mutable view[f64], bands: i64, before: view[f64], after: view[f64]) -> void error[AskingError] can[Abort.Panic]:
    raise AskingError.Shape if bands < 1
    try AskingWorth::note(table, bands.usize(), before, after)

def asking_judge(table: mutable view[f64], bands: i64, chance: f64, paid: f64) -> void error[AskingError] can[Abort.Panic]:
    raise AskingError.Shape if bands < 1
    try AskingWorth::judge(table, bands.usize(), chance, paid)

def asking_times(tables: AskingTables, option: i64, chance: f64) -> f64 error[AskingError] can[Abort.Panic]:
    try AskingWorth::times(try recorded(tables), option, chance)

def asking_visits(tables: AskingTables, place: i64, chance: f64) -> f64 error[AskingError] can[Abort.Panic]:
    raise AskingError.Setting if place < 0
    try AskingWorth::visits(try recorded(tables), place.usize(), chance)

def asking_value(tables: AskingTables, charges: view[f64], prices: view[f64], middles: view[f64], pull: f64, sweeps: i64, cells: mutable view[f64]) -> void error[AskingError] can[Abort.Panic, Memory.Allocate]:
    raise AskingError.Setting if sweeps < 1
    try AskingWorth::value(try recorded(tables), AskingRule{charges: charges, prices: prices, middles: middles, pull: pull, sweeps: sweeps.usize()}, cells)

def asking_offer(tables: ValuedTables, place: i64, chance: f64, stated: f64, open: view[i64], told: f64) -> AskingTaken error[AskingError] can[Abort.Panic]:
    raise AskingError.Setting if place < 0
    try AskingWorth::offer(try valued(tables), place.usize(), chance, stated, open, told)

def asking_answer(tables: ValuedTables, place: i64, chance: f64, stated: f64) -> f64 error[AskingError] can[Abort.Panic]:
    raise AskingError.Setting if place < 0
    try AskingWorth::answer(try valued(tables), place.usize(), chance, stated)

def asking_had(tables: ValuedTables, place: i64, chance: f64, stated: f64, open: view[i64], told: f64) -> f64 error[AskingError] can[Abort.Panic]:
    raise AskingError.Setting if place < 0
    try AskingWorth::had(try valued(tables), place.usize(), chance, stated, open, told)

def sureness_read(stated: view[f64], power: f64, output: mutable view[f64]) -> void error[AskingError] can[Abort.Panic]:
    try Sureness::read_all(stated, power, output)

def sureness_drift(before: view[f64], after: view[f64], power: f64) -> SurenessDrift error[AskingError] can[Abort.Panic]:
    found = try Sureness::drifted(before, after, power)
    SurenessDrift{mean: found.mean, deviation: found.deviation}

def sureness_power(before: view[f64], after: view[f64], errors: f64) -> f64 error[AskingError] can[Abort.Panic]:
    try Sureness::fitted_power(before, after, errors)

def sources_chances(weights: view[f64], words: view[f64], output: mutable view[f64]) -> void error[TrustError] can[Abort.Panic, Memory.Allocate]:
    try Sources::chances(weights, words, output)
