# The log weight of one chosen sequence, and that of all others together.
struct PartitionWeights:
    chosen: f64
    others: f64

# Finds the first class that stands for a symbol, in the cheapest way the alphabet allows.
struct SymbolColumns:
    alphabet: view[i64]
    way: ColumnSearch
    # The first class of each symbol from 0 up to the alphabet's size, or -1.
    table: darray[i64]

const enum ColumnSearch of u8:
    # Each class stands for its own number.
    Same
    # The symbols never decrease.
    Halving
    Table
    Scan

module SelectionColumns:
    private:
        # Below this many classes, or lookups, preparing costs more than it saves.
        const Worthwhile: usize = 16

        def indexed(alphabet: view[i64]) -> bool can[Abort.Panic]:
            all column in 0..<alphabet.len where alphabet[column] == column.i64()

        def ordered(alphabet: view[i64]) -> bool can[Abort.Panic]:
            all column in 1..<alphabet.len where alphabet[column - 1] <= alphabet[column]

        def tabulated(alphabet: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for column, symbol in alphabet.enumerate() |table: darray[i64] = [-1 for _ in alphabet]| -> table:
                if symbol >= 0 and symbol < alphabet.len.i64() and table[symbol] < 0:
                    table[symbol] <- column.i64()

        def halved(alphabet: view[i64], symbol: i64) -> i64 can[Abort.Panic]:
            place: i64 =
                for _ in 0..<64 |low: i64 = 0, high: i64 = alphabet.len.i64()| -> low:
                    break if low >= high
                    middle: i64 = low + (high - low) / 2
                    low, high <- (middle + 1, high) if alphabet[middle] < symbol else (low, middle)
            place if place < alphabet.len.i64() and alphabet[place] == symbol else -1

    public:
        def prepared(alphabet: view[i64], lookups: usize) -> SymbolColumns can[Memory.Allocate, Abort.Panic]:
            way: ColumnSearch =
                if indexed(alphabet):
                    ColumnSearch.Same
                elif lookups < Worthwhile or alphabet.len < Worthwhile:
                    ColumnSearch.Scan
                elif ordered(alphabet):
                    ColumnSearch.Halving
                else:
                    ColumnSearch.Table
            SymbolColumns{alphabet: alphabet, way: way, table: tabulated(alphabet) if way == ColumnSearch.Table else []}

        # Whether no two classes stand for the same symbol.
        def distinct(alphabet: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            columns: SymbolColumns = prepared(alphabet, alphabet.len)
            columns.way == ColumnSearch.Same or all place, symbol in alphabet.enumerate() where column(&columns, symbol) == place.i64()

        # The first class that stands for SYMBOL, or -1.
        @inline(always)
        def column(columns: SymbolColumns&, symbol: i64) -> i64 can[Abort.Panic]:
            small: bool = symbol >= 0 and symbol < columns.alphabet.len.i64()
            match columns.way:
                ColumnSearch.Same: symbol if small else -1
                ColumnSearch.Halving: halved(columns.alphabet, symbol)
                ColumnSearch.Table: columns.table[symbol] if small else SequenceRows::column_of(columns.alphabet, symbol)
                ColumnSearch.Scan: SequenceRows::column_of(columns.alphabet, symbol)

# The weight of one chosen sequence (THEORY §21.5).
module SelectedSequence:
    public:
        # Test support without imposing a fixed range on alphabet symbols.
        def in_alphabet(alphabet: view[i64], selected: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            columns: SymbolColumns = SelectionColumns::prepared(alphabet, selected.len)
            all symbol in selected where SelectionColumns::column(&columns, symbol) >= 0

        # Log product of the selected sequence, preserving position order. Not a number where a sum loses precision.
        def log_weight(log_probs: view[f64], alphabet: view[i64], selected: view[i64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            total, failed =
                columns: SymbolColumns = SelectionColumns::prepared(alphabet, selected.len)
                for k, symbol in selected.enumerate() |total: f64 = 0.0, failed: bool = false| -> (total, failed):
                    reading: f64 =
                        column: i64 = SelectionColumns::column(&columns, symbol)
                        return UNREACHABLE if column < 0
                        log_probs[(k * alphabet.len).i64() + column]
                    return UNREACHABLE if reading == UNREACHABLE
                    if not failed:
                        failed <- not LogWeights::product_accurate(total, reading, PARTITION_TOLERANCE)
                        total += reading
            log(-1.0) if failed else total

        # Validate a complete prefix term and sum its selected log weights. Null denotes invalid shape or syntax,
        # minus infinity zero mass, and what is not a number arithmetic failure.
        def accepted(log_probs: view[f64], alphabet: view[i64], selected: view[i64]) -> f64? can[Memory.Allocate, Abort.Panic]:
            return null if not matrix_shape(log_probs.len.i64(), selected.len.i64(), alphabet.len.i64())
            pending, total, zero, failed =
                columns: SymbolColumns = SelectionColumns::prepared(alphabet, selected.len)
                for k, arity in selected.enumerate() |pending: i64 = 1, total: f64 = 0.0, zero: bool = false, failed: bool = false| -> (pending, total, zero, failed):
                    # Bound pending by the remaining symbols before adding this arity.
                    return null if pending == 0 or arity < 0 or arity > selected.len.i64() - k.i64() - pending
                    pending <- pending - 1 + arity
                    reading: f64 =
                        column: i64 = SelectionColumns::column(&columns, arity)
                        return null if column < 0
                        log_probs[(k * alphabet.len).i64() + column]
                    if reading == UNREACHABLE:
                        zero <- true
                    elif not zero and not failed:
                        failed <- not LogWeights::product_accurate(total, reading, PARTITION_TOLERANCE)
                        total += reading
            return null if pending != 0
            return UNREACHABLE if zero
            log(-1.0) if failed else total

        # As `accepted`, but packed: empty for null.
        def accepted_packed(log_probs: view[f64], alphabet: view[i64], selected: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            weight: f64 = get accepted(log_probs, alphabet, selected) else return []
            [weight]
