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
include "../../public/learned/feature_composing.elisa"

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

        # An answer below 0 stops.
        def told(answer: i64) -> usize error[ComposingError]:
            raise ComposingError.Stopped if answer < 0
            answer.usize()

        def asked(entry: void&, context: uintptr, question: i64, rule: usize, place: i64) -> usize error[ComposingError] can[Abort.Panic, Unsafe.PointerCast]:
            nothing: mutable f64 = 0.0
            try told(entry.call_as[fn(uintptr, i64, i64, i64, mutable f64&) -> i64](context, question, rule.i64(), place, &nothing) can[Unsafe.PointerCast])

        def scored(entry: void&, context: uintptr, rule: usize) -> f64 error[ComposingError] can[Abort.Panic, Unsafe.PointerCast]:
            score: mutable f64 = 0.0
            _: usize = try told(entry.call_as[fn(uintptr, i64, i64, i64, mutable f64&) -> i64](context, 2, rule.i64(), -1, &score) can[Unsafe.PointerCast])
            score

        handler static CalledLibrary(entry: void&, context: uintptr) for FeatureLibrary:
            def arity(rule: usize) -> usize error[ComposingError]:
                try asked(entry, context, 0, rule, -1)

            def taken(rule: usize, input: usize) -> usize error[ComposingError]:
                try asked(entry, context, 1, rule, input.i64())

            def given(rule: usize) -> usize error[ComposingError]:
                try asked(entry, context, 1, rule, -1)

            def score(rule: usize) -> f64 error[ComposingError]:
                try scored(entry, context, rule)

        def held(made: view[ComposedFeature]) -> HeldFeatures can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            features, parts =
                for feature in made |features: darray[i64] = [], parts: darray[i64] = []| -> (features, parts):
                    match feature.origin:
                        FeatureOrigin.Seed(number): features.extend([-1 - number.i64(), feature.given.i64(), parts.count.i64()])
                        FeatureOrigin.Applied(rule, applied):
                            parts.extend([part.i64() for part in applied])
                            features.extend([rule.i64(), feature.given.i64(), parts.count.i64()])
            HeldFeatures{memory: move memory, features: features.clone(), parts: parts.clone()}

        def composed(seeds: view[usize], rules: usize, targets: view[usize], limits: ComposingLimits, ask: void&, context: uintptr) -> HeldFeatures error[ComposingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can FeatureLibrary with CalledLibrary(ask, context):
                made: darray[ComposedFeature] = try FeatureComposing::composed(seeds, rules, targets, limits)
                return held(made[:])

        def write(numbers: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            output[0:numbers.len] <- numbers

    public:
        def compose(seeds: view[i64], rules: i64, targets: view[i64], limits: ElisaAgentComposingLimits&, ask: uintptr, context: uintptr, features: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or features.len != 1
            return Malformed if rules < 0 or limits.depth < 0 or limits.features < 1 or limits.entries < 0 or (any seed in seeds where seed < 0) or (any target in targets where target < 0)
            wanted: ComposingLimits = ComposingLimits{depth: limits.depth.usize(), features: limits.features.usize(), entries: limits.entries.usize(), scored: limits.scored != 0}
            given: darray[usize] = [seed.usize() for seed in seeds]
            aims: darray[usize] = [target.usize() for target in targets]
            catch composed(given[:], rules.usize(), aims[:], wanted, (ask.cast[void&] can Unsafe.PointerCast), context):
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
