"""
How far each source's word is believed, learned from one source that is taken as naming what was right (THEORY §76.17).

Sources have numbers from 0 that the caller gives. What sources said at a standing is one row of numbers a source, a number for
each answer. The namer's word has the weight of the share that it is believed to, which is not learned.
"""
include "./sources.elisa.inc"
include "std:elisacore_rng.elisa"

# What sources said: the number of each, and their words one row after another.
struct SourceWords:
    sources: view[i64]
    words: view[f64]
    answers: usize

# How the weights are learned.
struct TrustRule:
    namer: i64
    # The share that the namer's word is believed to.
    believed: f64
    # Where weights start, how many names pull them there, and after how many further names they are fitted again.
    start: f64
    pull: f64
    every: i64
    # The share of inquiries that are named whatever their chances.
    coin: f64
    # A fit ends after so many steps, or at one that moves no weight by so much.
    steps: i64
    tolerance: f64

struct TrustBook:
    memory: owned region
    rule: TrustRule
    # Whether names are kept and the coin is tossed.
    learns: mutable bool
    # The column of each source that was noted, else -1, and the source of each column.
    columns: mutable darray[i64] @memory
    sources: mutable darray[i64] @memory
    # What `KeptNames` reads.
    entries: mutable darray[i64] @memory
    words: mutable darray[f64] @memory
    ends: mutable darray[i64] @memory
    named: mutable darray[i64] @memory
    # The weights of the columns as they were fitted, and those by source that were given since, where some were: not a number
    # for a source that was given none.
    weights: mutable darray[f64] @memory
    given: mutable darray[f64] @memory
    has_given: mutable bool
    answers: mutable usize
    # How many names there were at the last fit.
    fitted: mutable i64
    tosses: mutable Xoshiro256

module TrustBooks:
    private:
        def shaped(said: SourceWords) -> bool can[Abort.Panic]:
            said.answers > 0 and said.words.len == said.sources.len * said.answers and not (any source in said.sources where source < 0)

        def column(book: mutable TrustBook&, source: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            for _ in book.columns.count.i64()..<(source + 1) |book|:
                book.columns.push(-1)
            if book.columns[source] < 0:
                book.columns[source] <- book.sources.count.i64()
                book.sources.push(source)
            book.columns[source]

        # The weights to fit from: those given, or the last ones, and the start for sources noted since.
        def before(book: TrustBook&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [weight(book, source) for source in book.sources]

        # The count of answers that all names have, once this one is kept. The namer's own word alone says nothing of it.
        def answers_with(book: TrustBook&, said: SourceWords, named: i64) -> usize error[TrustError] can[Abort.Panic]:
            count: usize = said.answers if any source in said.sources where source != book.rule.namer else book.answers
            raise TrustError.Shape if:
                named < 0 or not shaped(said)
                count != book.answers and book.answers > 0
                count > 0 and named >= count.i64()
            count

    public:
        def opened(rule: TrustRule, seed: u64) -> TrustBook error[TrustError] can[Memory.Allocate, Abort.Panic]:
            raise TrustError.Shape if:
                not (rule.believed > 0.0 and rule.believed < 1.0) or not (rule.pull > 0.0) or rule.every < 1
                not (rule.coin >= 0.0 and rule.coin <= 1.0)
            region memory(4096)
            TrustBook{memory: move memory, rule: rule, learns: true, columns: [], sources: [], entries: [], words: [], ends: [], named: [], weights: [], given: [], has_given: false, answers: 0, fitted: 0, tosses: xoshiro256_new(seed)}

        # The weight that a source was given or that was fitted to it, or not a number where it has none.
        def own_weight(book: TrustBook&, source: i64) -> f64 can[Abort.Panic]:
            return (book.given[source] if source >= 0 and source < book.given.count.i64() else 0.0 / 0.0) if book.has_given
            column: i64 = book.columns[source] if source >= 0 and source < book.columns.count.i64() else -1
            book.weights[column] if column >= 0 and column < book.weights.count.i64() else 0.0 / 0.0

        # The weight that a source is believed with.
        def weight(book: TrustBook&, source: i64) -> f64 can[Abort.Panic]:
            own: f64 = own_weight(book, source)
            own if own == own else book.rule.start

        # Has sources believed with these weights, one by the number of each and not a number for none, until the next fit.
        def give(book: mutable TrustBook&, weights: view[f64]) -> void can[Memory.Allocate]:
            book.given.clear()
            book.given.extend(weights)
            book.has_given <- true

        # Whether the inquiry that begins is one that the coin has named.
        def tossed(book: mutable TrustBook&) -> bool:
            book.learns and xoshiro256_next_f64(&book.tosses) < book.rule.coin

        # The chance of each answer. Where scores are not finite no chance is a number.
        def chances(book: TrustBook&, said: SourceWords) -> darray[f64] error[TrustError] can[Memory.Allocate, Abort.Panic]:
            raise TrustError.Shape if not shaped(said) or said.sources.len == 0
            weights: darray[f64] = [Sources::weight_of(book.rule.believed, said.answers) if source == book.rule.namer else weight(book, source) for source in said.sources]
            output: mutable darray[f64] = [0.0 for _ in 0..<said.answers]
            catch Sources::chances(weights[:], said.words, output[:]):
                _: output
                error _: [0.0 / 0.0 for _ in 0..<said.answers]

        # Keeps that an answer was named where the sources had said this. Fits the weights when enough names have come.
        def note(book: mutable TrustBook&, said: SourceWords, named: i64) -> void error[TrustError] can[Memory.Allocate, Abort.Panic]:
            if try keep(book, said, named):
                try fit(book)

        # Keeps it alone, and says whether the weights are now to be fitted.
        def keep(book: mutable TrustBook&, said: SourceWords, named: i64) -> bool error[TrustError] can[Memory.Allocate, Abort.Panic]:
            return false if not book.learns
            book.answers <- try answers_with(book, said, named)
            for at, source in said.sources.enumerate() |book|:
                if source != book.rule.namer:
                    book.entries.push(column(book, source))
                    book.words.extend(said.words[at * said.answers:(at + 1) * said.answers])
            book.ends.push(book.entries.count.i64())
            book.named.push(named)
            book.named.count.i64() - book.fitted >= book.rule.every

        # Fits the weights to the names kept. A fit that fails leaves them as they were.
        def fit(book: mutable TrustBook&) -> void error[TrustError] can[Memory.Allocate, Abort.Panic]:
            book.fitted <- book.named.count.i64()
            return if book.sources.count == 0
            fitted: mutable darray[f64] = before(book)
            _ = try Sources::fit(KeptNames{columns: book.entries[:], words: book.words[:], ends: book.ends[:], named: book.named[:]}, book.answers, TrustPull{start: book.rule.start, pull: book.rule.pull, steps: book.rule.steps, tolerance: book.rule.tolerance}, fitted[:])
            book.weights.clear()
            book.weights.extend(fitted[:])
            book.has_given <- false
