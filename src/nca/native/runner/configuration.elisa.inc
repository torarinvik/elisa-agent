"""
What the runner is configured with, and the batches it runs. A host writes both into the store
once; the runner reads them there.

The configuration (magic `NCAR`) holds the folder of expert libraries, the describer's library,
the width of a description, the sharpness of keys, the signals of doubt and how long a look
lasts; then each expert by the reference its manifest claims, with its group, the group it leads
to or -1, its values for the `given` signals and its keys; then each exploring's groups and
terms; then the run's terms. A batch (magic `NCAB`) holds its observations packed end to end,
where each ends, and the feedback for each.
"""

# An expert as configured: the library that claims `identity@version`, asked in `group`.
struct ConfiguredExpert:
    identity: view[u8]
    version: view[u8]
    group: i64
    # The group a router leads to, or -1 for an expert that answers.
    leads_to: i64
    # Its value for each `given` signal, in order.
    doubts: darray[f64]
    # Its keys, `width` numbers each.
    keys: darray[f64]

# Groups exploring on one allowance, with the terms of `NativeChooser.explore`.
struct ConfiguredExploring:
    groups: darray[i64]
    rate: f64
    cap: f64
    start: f64
    trust: f64
    floor: f64
    pace: f64
    opportunities: f64

# What every batch is run with.
struct RunTerms:
    input_type: view[u8]
    output_type: view[u8]
    budget: i64
    # A cap on what one observation may spend, or -1 for none.
    step_budget: i64
    confidence: f64
    capacity: i64
    # The most bytes a router may write, or -1 for the capacity.
    situation_capacity: i64
    # The most experts of one group offered in a situation, or -1 for all.
    offered: i64

struct RunnerConfiguration:
    folder: view[u8]
    describer: view[u8]
    width: i64
    sharpness: f64
    # What each signal reads of an expert.
    kinds: darray[Native::SignalKind]
    lasting: f64
    experts: darray[ConfiguredExpert]
    explorings: darray[ConfiguredExploring]
    terms: RunTerms

struct Batch:
    payload: view[u8]
    ends: darray[i64]
    feedback: darray[f64]

module Configurations:
    public:
        # `NCAR` and `NCAB` read as little-endian numbers.
        const Magic: u32 = 0x5241434E
        const BatchMagic: u32 = 0x4241434E
        # The configuration whose record is the whole of `bytes`; its texts are views of `bytes`.
        def read(bytes: view[u8]) -> RunnerConfiguration error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            folder: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, try Unpacking::header_from(bytes, Magic))
            describer: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, folder.next)
            width: Unpacking::Read[i64] = try Unpacking::integer_from(bytes, describer.next)
            sharpness: Unpacking::Read[f64] = try Unpacking::number_from(bytes, width.next)
            kinds: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, sharpness.next)
            lasting: Unpacking::Read[f64] = try Unpacking::number_from(bytes, kinds.next)
            experts: Unpacking::Read[darray[ConfiguredExpert]] = try experts_from(bytes, lasting.next)
            explorings: Unpacking::Read[darray[ConfiguredExploring]] = try explorings_from(bytes, experts.next)
            terms: Unpacking::Read[RunTerms] = try terms_from(bytes, explorings.next)
            try Unpacking::ended(bytes, terms.next)
            named: darray[Native::SignalKind] =
                for number in kinds.value |named: mutable darray[Native::SignalKind] = []| -> named:
                    named.push(get signal_kind(number) else raise RunnerError.Configuration)
            configuration: RunnerConfiguration = RunnerConfiguration{folder: folder.value, describer: describer.value, width: width.value, sharpness: sharpness.value, kinds: named, lasting: lasting.value, experts: experts.value, explorings: explorings.value, terms: terms.value}
            try checked(configuration)
            configuration

        # The batch whose record is the whole of `bytes`; its observations are a view of `bytes`.
        def batch(bytes: view[u8]) -> Batch error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            payload: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, try Unpacking::header_from(bytes, BatchMagic))
            ends: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, payload.next)
            feedback: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, ends.next)
            try Unpacking::ended(bytes, feedback.next)
            raise RunnerError.Malformed if feedback.value.count != ends.value.count
            Batch{payload: payload.value, ends: ends.value, feedback: feedback.value}

        # How many of the signals read a value given with each expert.
        def given_signals(configuration: RunnerConfiguration&) -> usize can[Abort.Panic]:
            (count + (1 if kind == Native::SignalKind.Given else 0) for kind in configuration.kinds with count: usize = 0)

    private:
        # The signal kind a configuration's number names, or none for a number no kind has.
        def signal_kind(number: i64) -> Native::SignalKind?:
            return Native::SignalKind.Given if number == Native::SignalKind.Given.i64()
            return Native::SignalKind.Seldom if number == Native::SignalKind.Seldom.i64()
            return Native::SignalKind.Stale if number == Native::SignalKind.Stale.i64()
            null

        def experts_from(bytes: view[u8], at: usize) -> Unpacking::Read[darray[ConfiguredExpert]] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            count: Unpacking::Read[usize] = try Unpacking::count_from(bytes, at)
            raise RunnerError.Malformed if count.value > bytes.len
            for _ in 0..<count.value |experts: mutable darray[ConfiguredExpert] = [], position: mutable usize = count.next| -> Unpacking::Read[darray[ConfiguredExpert]]{value: experts, next: position}:
                identity: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, position)
                version: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, identity.next)
                group: Unpacking::Read[i64] = try Unpacking::integer_from(bytes, version.next)
                leads_to: Unpacking::Read[i64] = try Unpacking::integer_from(bytes, group.next)
                doubts: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, leads_to.next)
                keys: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, doubts.next)
                experts.push(ConfiguredExpert{identity: identity.value, version: version.value, group: group.value, leads_to: leads_to.value, doubts: doubts.value, keys: keys.value})
                position <- keys.next

        def explorings_from(bytes: view[u8], at: usize) -> Unpacking::Read[darray[ConfiguredExploring]] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            count: Unpacking::Read[usize] = try Unpacking::count_from(bytes, at)
            raise RunnerError.Malformed if count.value > bytes.len
            for _ in 0..<count.value |explorings: mutable darray[ConfiguredExploring] = [], position: mutable usize = count.next| -> Unpacking::Read[darray[ConfiguredExploring]]{value: explorings, next: position}:
                explorings, position <-
                    groups: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, position)
                    terms: Unpacking::Read[darray[f64]] = try Unpacking::numbers_from(bytes, groups.next)
                    raise RunnerError.Malformed if terms.value.count != 7
                    (explorings.push(ConfiguredExploring{groups: groups.value, rate: terms.value[0], cap: terms.value[1], start: terms.value[2], trust: terms.value[3], floor: terms.value[4], pace: terms.value[5], opportunities: terms.value[6]}), terms.next)

        def terms_from(bytes: view[u8], at: usize) -> Unpacking::Read[RunTerms] error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            input_type: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, at)
            output_type: Unpacking::Read[view[u8]] = try Unpacking::text_from(bytes, input_type.next)
            counts: Unpacking::Read[darray[i64]] = try Unpacking::integers_from(bytes, output_type.next)
            confidence: Unpacking::Read[f64] = try Unpacking::number_from(bytes, counts.next)
            raise RunnerError.Malformed if counts.value.count != 5
            Unpacking::Read[RunTerms]{value: RunTerms{input_type: input_type.value, output_type: output_type.value, budget: counts.value[0], step_budget: counts.value[1], confidence: confidence.value, capacity: counts.value[2], situation_capacity: counts.value[3], offered: counts.value[4]}, next: confidence.next}

        def finite(value: f64) -> bool:
            value - value == 0.0

        def finite_and_not_negative(value: f64) -> bool:
            finite(value) and value >= 0.0

        # What `NativeChooser` refuses when it is configured; routing checks the rest of a batch.
        def checked(configuration: RunnerConfiguration) -> void error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            raise RunnerError.Configuration if:
                configuration.width <= 0 or not (finite(configuration.sharpness) and configuration.sharpness > 0.0)
                not (finite(configuration.lasting) and configuration.lasting > 0.0)
                configuration.folder.len == 0 or configuration.describer.len == 0
                any byte in configuration.folder where byte == 0
                any byte in configuration.describer where byte == 0
                configuration.terms.capacity <= 0 or configuration.terms.capacity > 4294967295
            _ =
                given: usize = given_signals(&configuration)
                for expert in configuration.experts:
                    raise RunnerError.Configuration if:
                        expert.group < 0 or expert.leads_to < -1 or expert.doubts.count != given
                        expert.keys.count % configuration.width.usize() != 0
                        any value in expert.doubts where not finite(value)
                        any value in expert.keys where not finite(value)
                for exploring in configuration.explorings |claimed: mutable set[i64] = {}| -> claimed:
                    raise RunnerError.Configuration if:
                        not (finite_and_not_negative(exploring.rate) and finite_and_not_negative(exploring.cap) and finite_and_not_negative(exploring.start) and finite_and_not_negative(exploring.trust) and finite_and_not_negative(exploring.floor) and finite_and_not_negative(exploring.opportunities))
                        not (exploring.pace > 0.0 and exploring.pace <= 1.0)
                    for group in exploring.groups |claimed|:
                        raise RunnerError.Configuration if group < 0 or group in claimed
                        claimed <- claimed.add(group)
