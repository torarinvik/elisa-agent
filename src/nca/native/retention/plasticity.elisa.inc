"""
How ready each key is to change, regulated by itself (THEORY §43.8, §86.1). Surprise raises a key's plasticity and
stability damps it; its need is the same with the stability left out. Both open at one level and close at a lower one, so
that a key cannot flip to and fro.
"""
include "std:collections.elisa"
include "../evidence/dyadics.elisa.inc"

struct PlasticityTerms:
    open_at: f64
    close_at: f64
    initial: f64
    # How much of the way to surprise x (1 - stability) an observation goes.
    rate: f64

struct KeyPlasticity:
    plasticity: f64
    need: f64
    open: bool
    needed: bool

struct PlasticityTable:
    terms: PlasticityTerms
    keys: mutable darray[KeyPlasticity]

# What a key calls for.
const enum KeyCall of u8:
    Nothing = 0
    Change = 1
    Beside = 2

# A key's share of a budget: a whole number and what is left over it.
struct KeyShare:
    key: usize
    granted: i64
    rest: BigInt

module PlasticityTables:
    private:
        def share(value: f64) -> bool:
            value >= 0.0 and value <= 1.0

        def smoothed(terms: PlasticityTerms, before: f64, target: f64) -> f64:
            value: f64 = (1.0 - terms.rate) * before + terms.rate * target
            value if value <= 1.0 else 1.0

        def unseen(terms: PlasticityTerms) -> KeyPlasticity:
            KeyPlasticity{plasticity: terms.initial, need: terms.initial, open: false, needed: false}

        def stands(terms: PlasticityTerms, value: f64, open: bool) -> bool:
            value > terms.close_at if open else value >= terms.open_at

        def reached(table: mutable PlasticityTable&, key: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires key >= 0
            while table.keys.count.i64() <= key |table|:
                table.keys.push(unseen(table.terms))

    public:
        def terms_fit(terms: PlasticityTerms) -> bool:
            terms.close_at >= 0.0 and terms.close_at < terms.open_at and terms.open_at <= 1.0 and share(terms.initial) and terms.initial <= terms.close_at and share(terms.rate)

        def empty(terms: PlasticityTerms) -> PlasticityTable can[Memory.Allocate]:
            requires terms_fit(terms)
            PlasticityTable{terms: terms, keys: []}

        def of(table: PlasticityTable&, key: i64) -> KeyPlasticity can[Abort.Panic]:
            table.keys[key] if key >= 0 and key < table.keys.count.i64() else unseen(table.terms)

        # Set what a key's plasticity and need have come to, by whatever regulates them.
        def regulated(table: mutable PlasticityTable&, key: i64, plasticity: f64, need: f64) -> void can[Memory.Allocate, Abort.Panic]:
            requires share(plasticity) and share(need)
            reached(table, key)
            table.keys[key] <- KeyPlasticity{plasticity: plasticity, need: need, open: stands(table.terms, plasticity, table.keys[key].open), needed: stands(table.terms, need, table.keys[key].needed)}

        # Take in one window's surprise and stability.
        def observed(table: mutable PlasticityTable&, key: i64, surprise: f64, stability: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires share(surprise) and share(stability)
            reached(table, key)
            regulated(table, key, smoothed(table.terms, table.keys[key].plasticity, surprise * (1.0 - stability)), smoothed(table.terms, table.keys[key].need, surprise))
            table.keys[key].plasticity

        # Close a key, after a change was admitted for it.
        def settled(table: mutable PlasticityTable&, key: i64) -> void can[Memory.Allocate, Abort.Panic]:
            reached(table, key)
            table.keys[key] <- unseen(table.terms)

        def asked(table: PlasticityTable&, key: i64) -> KeyCall can[Abort.Panic]:
            return KeyCall.Nothing if not of(table, key).needed
            KeyCall.Change if of(table, key).open else KeyCall.Beside

        # Split a budget among the open keys in proportion to their plasticity, by largest remainder, the first of equals,
        # and exactly: -1 for a key that is not open, or for all where the open ones have none.
        def allocated(table: PlasticityTable&, budget: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires budget >= 0
            lowest: i64 = (exponent(key) if exponent(key) < least else least for key in table.keys with least: i64 = 0)
            allotted(table, budget, lowest, (sum + weight(key, lowest) for key in table.keys with sum: BigInt = BigInt(0)))

    private:
        # The same, where all plasticities are whole numbers of 2^LOWEST, which come to WHOLE.
        def allotted(table: PlasticityTable&, budget: i64, lowest: i64, whole: BigInt) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [-1 for _ in table.keys] if whole == BigInt(0)
            shares: darray[KeyShare] = by_rest([KeyShare{key: place, granted: ((weight(key, lowest) * budget.u64()) / whole).i64(), rest: (weight(key, lowest) * budget.u64()) % whole} for place, key in table.keys.enumerate() if key.open])
            left: i64 = (rest - share.granted for share in shares with rest: i64 = budget)
            for place, share in shares.enumerate() |granted: darray[i64] = [-1 for _ in table.keys]| -> granted:
                granted[share.key] <- share.granted + (1 if place.i64() < left else 0)

        def by_rest(shares: mutable darray[KeyShare]) -> darray[KeyShare] can[Memory.Allocate, Abort.Panic]:
            sort[KeyShare](shares, before)
            shares

        def exponent(key: KeyPlasticity) -> i64:
            Dyadics::taken_apart(key.plasticity).exponent if key.open and key.plasticity > 0.0 else 0

        # A key's plasticity times 2^-LOWEST, exactly. One that is not open has none.
        def weight(key: KeyPlasticity, lowest: i64) -> BigInt can[Memory.Allocate, Abort.Panic]:
            return BigInt(0) if not key.open or key.plasticity <= 0.0
            BigInt(Dyadics::taken_apart(key.plasticity).digits) << (Dyadics::taken_apart(key.plasticity).exponent - lowest).u64()

        def before(left: KeyShare, right: KeyShare) -> bool:
            right.rest < left.rest or (left.rest == right.rest and left.key < right.key)
