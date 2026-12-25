"""
The numbers of tests, outcomes and names by the canonical JSON that each is written as (THEORY §87.4). Values of different kinds
are written otherwise and have different numbers: `1`, `1.0` and `true` are three outcomes.
"""
include "./entries.elisa.inc"
include "./keeping.elisa.inc"
include "../planning_parts/word_table.elisa.inc"

error WrittenError:
    # The bytes are not canonical JSON, or an entry is that of no hypothesis.
    Malformed
    # A name has another rule, or a test showed another outcome, which is kept.
    Another

const enum WrittenKind of i64:
    Test = 0
    Outcome = 1
    Name = 2

struct WrittenValues:
    memory: owned region
    tests: mutable WordTable @memory
    outcomes: mutable WordTable @memory
    names: mutable WordTable @memory

module WrittenHypotheses:
    private:
        # The count of some bytes and the bytes, eight to a word.
        def words_of(bytes: view[u8]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = [bytes.len.i64()]
            words.extend([((word << 8) | byte.u64() for byte in bytes[8 * first:(8 * first + 8 if 8 * first + 8 < bytes.len else bytes.len)] with word: u64 = 0).i64()
                          for first in 0..<(bytes.len + 7) / 8])
            words

        def interned(values: mutable WrittenValues&, kind: WrittenKind, words: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            match kind:
                WrittenKind.Test: WordTables::intern(&values.tests, words)
                WrittenKind.Outcome: WordTables::intern(&values.outcomes, words)
                WrittenKind.Name: WordTables::intern(&values.names, words)

        def part(entry: HypothesisEntry&, place: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            words_of(entry.document.bytes[entry.document.nodes[place].start:entry.document.nodes[place].end])

        # The numbers of the tests of an entry, or of its outcomes.
        def column(values: mutable WrittenValues&, entry: HypothesisEntry&, kind: WrittenKind) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for pair in 0..<entry.pairs.count / 2 |values, numbers: darray[i64] = []| -> numbers:
                numbers.push(interned(values, kind, part(entry, entry.pairs[2 * pair + kind.i64().usize()])[:]))

        def take_rule(book: mutable HypothesisBook&, rule: i64, tests: view[i64], outcomes: view[i64]) -> i64 error[WrittenError] can[Memory.Allocate, Abort.Panic]:
            if rule < book.refuting.count.i64():
                catch KeptHypotheses::same(book, rule, tests, outcomes):
                    same:
                        raise WrittenError.Another if not same
                        return rule
                    error _: raise WrittenError.Malformed
            catch KeptHypotheses::propose(book, tests, outcomes):
                number: number
                error _: raise WrittenError.Malformed

    public:
        def opened() -> WrittenValues can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            WrittenValues{memory: move memory, tests: WordTables::empty(), outcomes: WordTables::empty(), names: WordTables::empty()}

        # The number of a value of a kind, which is the next one where it was not met before.
        def number(values: mutable WrittenValues&, kind: WrittenKind, text: view[u8]) -> i64 error[WrittenError] can[Memory.Allocate, Abort.Panic]:
            _ =
                catch CanonicalJson::read(text):
                    document: document.nodes.count
                    error _: raise WrittenError.Malformed
            interned(values, kind, words_of(text)[:])

        # Takes in what an entry says. The number of the hypothesis, or -1 where the entry has what a test showed. Every rule of
        # the book must have come so, for a rule has the number of its name.
        def take(values: mutable WrittenValues&, book: mutable HypothesisBook&, bytes: view[u8]) -> i64 error[WrittenError] can[Memory.Allocate, Abort.Panic]:
            entry: HypothesisEntry =
                catch HypothesisEntries::read(bytes):
                    entry: entry
                    error _: raise WrittenError.Malformed
            tests: darray[i64] = column(values, &entry, WrittenKind.Test)
            outcomes: darray[i64] = column(values, &entry, WrittenKind.Outcome)
            if entry.name >= 0:
                raise WrittenError.Malformed if WordTables::count(&values.names) != book.refuting.count.i64()
                return try take_rule(book, interned(values, WrittenKind.Name, part(&entry, entry.name.usize())[:]), tests[:], outcomes[:])
            catch KeptHypotheses::show(book, tests[0], outcomes[0]):
                kept:
                    raise WrittenError.Another if kept != outcomes[0]
                    -1
                error _: raise WrittenError.Malformed
