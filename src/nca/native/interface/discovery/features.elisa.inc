"""
The C interface of composing features from seeds by the rules of a library (THEORY §36.59 to §36.67, `features/`).

Seed n gives something of the type `seeds[n]`, and types have numbers from 0. The library has `rules` rules, which the caller
describes as they are reached, unless `targets` are given or rules are scored: then each is described first. It answers

    int64_t ask(uintptr_t context, int64_t question, int64_t rule, int64_t place, double *score)

    0   How many inputs does the rule have? 0 if it cannot be applied here.
    1   Which type does the input `place` of the rule take, or for -1, what does the rule make?
    2   How promising is the rule? `score[0]` gets it, and the highest come first. Asked only with `scored`.

An answer below 0 ends the call with status 202, and a score that is not finite with status 218.

`features_compose` applies rules breadth first, up to `depth` upon each other, until there are `features` features, seeds
included. With `targets` only what leads to a feature of one of these types is composed. `entries` says how many inputs of
rules are kept by their types before these are asked for.

`features_read` gives for each feature its rule, or -1 - n for seed n, its type, and where the features that it is applied to
end in `parts`. `sizes` gets how many numbers there are for `features` and `parts`; status 87 says that they do not fit.
"""
include "../handles.elisa.inc"
include "../../features/composing.elisa.inc"

struct ElisaAgentComposingLimits layout(c):
    depth: i64
    features: i64
    entries: i64
    scored: u32

# The composed features that a host holds: three numbers for each, and what each is applied to.
struct HeldFeatures:
    memory: owned region
    features: darray[i64] @memory
    parts: darray[i64] @memory

module FeatureInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Unscored: i32 = 218

        def status(reason: ComposingError) -> i32:
            match reason:
                ComposingError.Malformed: Malformed
                ComposingError.Stopped: Stopped
                ComposingError.Unscored: Unscored

        def asked(entry: void&, context: uintptr, question: i64, rule: i64, place: i64) -> i64 can[Abort.Panic, Unsafe.PointerCast]:
            nothing: mutable f64 = 0.0
            entry.call_as[fn(uintptr, i64, i64, i64, mutable f64&) -> i64](context, question, rule, place, &nothing) can[Unsafe.PointerCast]

        handler static CalledLibrary(entry: void&, context: uintptr) for LibraryCaller:
            def arity(rule: i64) -> i64:
                asked(entry, context, 0, rule, -1)

            def type_at(rule: i64, place: i64) -> i64:
                asked(entry, context, 1, rule, place)

            def score(rule: i64, score: mutable f64&) -> i64:
                entry.call_as[fn(uintptr, i64, i64, i64, mutable f64&) -> i64](context, 2, rule, -1, score) can[Unsafe.PointerCast]

        def held(made: ComposedFeatures&) -> HeldFeatures can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            HeldFeatures{
                memory: move memory, features: [number for feature in 0..<made.rules.count for number in [made.rules[feature], made.types[feature], made.parts.ends[feature]]],
                parts: made.parts.values[:].clone()
            }

        def composed(seeds: view[i64], rules: i64, targets: view[i64], limits: ComposingLimits&, ask: void&, context: uintptr) -> HeldFeatures error[ComposingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can LibraryCaller with CalledLibrary(ask, context):
                made: ComposedFeatures = try Composing::composed(seeds, rules, targets, limits)
                return held(&made)

        def write(numbers: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for place, number in numbers.enumerate() |output|:
                output[place] <- number

    public:
        def compose(seeds: view[i64], rules: i64, targets: view[i64], limits: ElisaAgentComposingLimits&, ask: uintptr, context: uintptr, features: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or features.len != 1
            wanted: ComposingLimits = ComposingLimits{depth: limits.depth, features: limits.features, entries: limits.entries, scored: limits.scored != 0}
            catch composed(seeds, rules, targets, &wanted, (ask.cast[void&] can Unsafe.PointerCast), context):
                made: Handles::settled[HeldFeatures](move made, features)
                error reason: status(reason)

        def read(composed: uintptr, features: mutable view[i64], parts: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if composed == 0 or sizes.len != 2
            sizes[0] <- Handles::at[HeldFeatures](composed).features.count.i64()
            sizes[1] <- Handles::at[HeldFeatures](composed).parts.count.i64()
            return Small if features.len.i64() < sizes[0] or parts.len.i64() < sizes[1]
            write(Handles::at[HeldFeatures](composed).features[:], features)
            write(Handles::at[HeldFeatures](composed).parts[:], parts)
            Success

        def close(composed: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HeldFeatures](composed)

export fn elisa_agent_features_compose(seeds: view[i64], rules: i64, targets: view[i64], limits: ElisaAgentComposingLimits&, ask: uintptr, context: uintptr, features: mutable view[uintptr]) -> i32 = FeatureInterface::compose
export fn elisa_agent_features_read(composed: uintptr, features: mutable view[i64], parts: mutable view[i64], sizes: mutable view[i64]) -> i32 = FeatureInterface::read
export fn elisa_agent_features_close(composed: uintptr) -> void = FeatureInterface::close
