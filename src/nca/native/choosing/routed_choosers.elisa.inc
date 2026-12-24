"""
The chooser of `public/routed_choosing.elisa`, without a table of open libraries: whoever includes this file includes
`library_experts.elisa.inc` before it, and a module `ResidentLibraries`.
"""
include "../public/routed_choosing_types.elisa"
include "../public/expert_steps.elisa"
include "../memory/keys.elisa.inc"
include "../learning/learner_bytes.elisa.inc"
include "./exploring.elisa.inc"
include "./routing.elisa.inc"

struct ChooserExploring:
    kinds: darray[Native::SignalKind]
    lasting: darray[f64]
    # Five numbers for each exploring, and the exploring of each group or -1.
    parameters: mutable darray[f64]
    groups: mutable darray[i64]
    # The given numbers, a row of signals for each expert.
    given: mutable darray[f64]

struct ChooserExperts:
    types: mutable KeyTable
    describer: darray[u8]
    paths: mutable darray[u8]
    columns: mutable darray[i64]
    keys: mutable darray[f64]
    owners: mutable darray[i64]
    # The digests of the describer and of each expert's library or name, one after another.
    digests: mutable darray[u8]

struct RoutedChooser:
    setting: ChooserSetting
    experts: mutable ChooserExperts
    exploring: mutable ChooserExploring
    learned: mutable ChooserLearned
    # The digest of the configuration, or nothing until it is asked for.
    configuration: mutable darray[u8]

module RoutedChoosers:
    public:
        def opened(describer: ChooserLibrary, setting: ChooserSetting, signals: view[DoubtSignal]) -> RoutedChooser error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            raise ChooserError.Setting if setting.width < 1 or not (setting.sharpness > 0.0 and finite(setting.sharpness)) or not (setting.lasting > 0.0 and finite(setting.lasting))
            raise ChooserError.Expert if not is_library(describer)
            RoutedChooser{
                setting: setting,
                experts: ChooserExperts{types: KeyTables::empty(), describer: describer.path.clone(), paths: [], columns: [], keys: [], owners: [], digests: counted(describer.digest)},
                exploring: ChooserExploring{kinds: [kind_of(signal) for signal in signals], lasting: [setting.lasting for _ in signals], parameters: [], groups: [], given: []},
                learned: ChooserLearned{confirmed: [], paid: [], taken: [], last: [], allowances: [], given_up: [], trust: [], tally: [0, 0], usual: [0.0]},
                configuration: []}

        # Add an expert, with a key unless that is empty, and give its number. `doubts` has its number for each signal that is
        # `Given`, in their order. Nothing is added where it is refused.
        def installed(chooser: mutable RoutedChooser&, expert: ChooserExpert, key: view[f64], doubts: view[f64]) -> i64 error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            raise ChooserError.Expert if not is_expert(expert)
            raise ChooserError.Key if key.len != 0 and not is_key(chooser, key)
            chooser.exploring.given.extend(try given_row(chooser, doubts))
            number: i64 = count(chooser)
            supplied(&chooser.experts, expert.step)
            _ = |chooser|
                input: i64 = type_number(&chooser.experts.types, expert.input_type)
                output: i64 = type_number(&chooser.experts.types, expert.output_type)
                chooser.experts.columns.extend([chooser.experts.paths.count.i64(), input, output, expert.cost, expert.group, get expert.leads_to else -1])
            chooser.learned.confirmed.push(0)
            chooser.learned.paid.push(0.0)
            chooser.learned.taken.push(0)
            chooser.learned.last.push(-1)
            keyed(chooser, number, key)
            number

        # Give an expert one more key, for situations unlike those of its others.
        def key_added(chooser: mutable RoutedChooser&, expert: i64, key: view[f64]) -> void error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            raise ChooserError.Unknown if expert < 0 or expert >= count(chooser)
            raise ChooserError.Key if not is_key(chooser, key)
            keyed(chooser, expert, key)

        # Let groups explore on one shared allowance, and give the exploring's number.
        def explored(chooser: mutable RoutedChooser&, groups: view[i64], terms: ExploringTerms) -> i64 error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            raise ChooserError.Allowance if any amount in [terms.rate, terms.cap, terms.start, terms.trust, terms.floor, terms.opportunities] where not (amount >= 0.0 and finite(amount))
            raise ChooserError.Pace if not (terms.pace > 0.0 and terms.pace <= 1.0)
            for place, group in groups.enumerate():
                raise ChooserError.Group if group < 0 or group > MostGroup or (any earlier in groups[0:place] where earlier == group)
                raise ChooserError.Exploring if group < chooser.exploring.groups.count.i64() and chooser.exploring.groups[group] >= 0
            number: i64 = chooser.learned.allowances.count.i64()
            for group in groups |chooser|:
                while chooser.exploring.groups.count.i64() <= group |chooser|:
                    chooser.exploring.groups.push(-1)
                chooser.exploring.groups[group] <- number
            chooser.exploring.parameters.extend([terms.rate, terms.cap, terms.floor, terms.pace, terms.opportunities])
            chooser.learned.allowances.push(terms.start if terms.start < terms.cap else terms.cap)
            chooser.learned.given_up.push(0.0)
            for _ in chooser.exploring.kinds |chooser|:
                chooser.learned.trust.push(terms.trust if terms.trust > terms.floor else terms.floor)
            chooser.configuration.clear()
            number

        # Choose and ask experts for each observation. Types that no expert has lead to no asking.
        def chosen(chooser: mutable RoutedChooser&, batch: ObservationBatch, terms: ChoosingTerms, room: AnswerRoom) -> ChoosingOutcome error[ChoosingFailure] can[ExpertSteps, Global.Read, Global.Write, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            unpaid: darray[f64] = [-1.0 for _ in 0..<(batch.ends.len if batch.feedback.len == 0 else 0)]
            catch (Native::run_routed_controlled(chooser.experts.paths[:], chooser.experts.columns[:], chooser.experts.describer[:], chooser.experts.keys[:], chooser.experts.owners[:], chooser.learned.confirmed[:], chooser.learned.paid[:], routing_of(chooser, terms), exploration_of(&chooser.exploring, &chooser.learned), batch.payload, batch.ends, unpaid[:] if batch.feedback.len == 0 else batch.feedback, room.output, room.lengths, room.choices) can Global{Read,Write}):
                outcome: ChoosingOutcome{spent: outcome.spent, attempts: outcome.attempts, accepted: outcome.accepted}
                error reason: raise failure_of(reason)

        def count(chooser: RoutedChooser&) -> i64:
            chooser.learned.confirmed.count.i64()

        # How far an expert is believed that answers: one until an answer was paid less.
        def belief(chooser: RoutedChooser&, expert: i64) -> f64 can[Abort.Panic]:
            requires expert >= 0 and expert < count(chooser)
            (chooser.learned.paid[expert] + 1.0) / (chooser.learned.confirmed[expert].f64() + 1.0)

        # What the chooser has learned.
        def state(chooser: mutable RoutedChooser&) -> ChooserState can[Memory.Allocate, Abort.Panic]:
            configuration: darray[u8] = configuration_of(chooser)
            ChooserState{learned: copied(&chooser.learned), configuration: configuration}

        # Go back, or on, to a state of a chooser with the same configuration.
        def restored(chooser: mutable RoutedChooser&, state: ChooserState&) -> void error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            _ = |chooser|
                configuration: darray[u8] = configuration_of(chooser)
                raise ChooserError.OtherConfiguration if configuration[:].sview() != state.configuration[:].sview() or not same_shape(&chooser.learned, &state.learned)
            taken_over(&chooser.learned, &state.learned)

    private:
        const MostGroup: i64 = 1048575

        def finite(value: f64) -> bool:
            value - value == 0.0

        def kind_of(signal: DoubtSignal) -> Native::SignalKind:
            match signal:
                DoubtSignal.Given: Native::SignalKind.Given
                DoubtSignal.Seldom: Native::SignalKind.Seldom
                DoubtSignal.Stale: Native::SignalKind.Stale

        def failure_of(reason: EpisodeError) -> ChoosingFailure:
            match reason:
                EpisodeError.InvalidObservation: ChoosingFailure.InvalidObservation
                EpisodeError.Unavailable: ChoosingFailure.Unavailable
                EpisodeError.InvalidResponse: ChoosingFailure.InvalidResponse
                EpisodeError.ReleaseFailed: ChoosingFailure.ReleaseFailed
                _: ChoosingFailure.InvalidContract

        # Bytes behind their number, so that no two rows of them read alike.
        def counted(bytes: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            LearnerBytes::with_flags([], bytes)

        def is_library(library: ChooserLibrary) -> bool can[Abort.Panic]:
            library.path.len > 1 and library.path[library.path.len - 1] == 0 and not (any byte in library.path[0:library.path.len - 1] where byte == 0) and library.digest.len > 0

        def is_expert(expert: ChooserExpert) -> bool can[Abort.Panic]:
            supplied: bool =
                match expert.step:
                    ChooserStep.Library(library): is_library(library)
                    ChooserStep.Program(name): name.len > 0
            supplied and expert.input_type.len > 0 and expert.output_type.len > 0 and expert.cost > 0 and expert.group >= 0 and (get expert.leads_to else 0) >= 0

        def is_key(chooser: RoutedChooser&, key: view[f64]) -> bool:
            key.len.i64() == chooser.setting.width and not (any value in key where not finite(value))

        def given_row(chooser: RoutedChooser&, doubts: view[f64]) -> darray[f64] error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            row, used =
                for kind in chooser.exploring.kinds |row: darray[f64] = [], used: usize = 0| -> (row, used):
                    raise ChooserError.Doubts if kind == Native::SignalKind.Given and (used >= doubts.len or not finite(doubts[used]))
                    row.push(doubts[used] if kind == Native::SignalKind.Given else 0.0)
                    used <- used + (1 if kind == Native::SignalKind.Given else 0)
            raise ChooserError.Doubts if used != doubts.len
            row

        # The empty path of an expert that the program steps ends with a zero byte as well.
        def supplied(experts: mutable ChooserExperts&, step: ChooserStep) -> void can[Memory.Allocate, Abort.Panic]:
            match step:
                ChooserStep.Library(library):
                    experts.paths.extend(library.path)
                    experts.digests.extend(counted(library.digest)[:])
                ChooserStep.Program(name):
                    experts.paths.push(0)
                    experts.digests.extend(counted(name)[:])

        def type_number(types: mutable KeyTable&, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            known: i64 = KeyTables::number(types, 0, name)
            known if known >= 0 else KeyTables::added(types, 0, name)

        def keyed(chooser: mutable RoutedChooser&, expert: i64, key: view[f64]) -> void can[Memory.Allocate]:
            chooser.configuration.clear()
            if key.len > 0:
                chooser.experts.keys.extend(key)
                chooser.experts.owners.push(expert)

        def routing_of(chooser: RoutedChooser&, terms: ChoosingTerms) -> Routing can[Abort.Panic]:
            Routing{input_type: KeyTables::number(&chooser.experts.types, 0, terms.input_type), output_type: KeyTables::number(&chooser.experts.types, 0, terms.output_type), budget: terms.budget, step_budget: get terms.step_budget else -1, confidence: terms.confidence, capacity: terms.capacity, situation_capacity: terms.situation_capacity, sharpness: chooser.setting.sharpness, width: chooser.setting.width, offered: get terms.offered else -1}

        def exploration_of(exploring: ChooserExploring&, learned: mutable ChooserLearned&) -> Exploration:
            Exploration{parameters: exploring.parameters[:], allowances: learned.allowances[:], given_up: learned.given_up[:], trust: learned.trust[:], groups: exploring.groups[:], kinds: exploring.kinds[:], lasting: exploring.lasting[:], given: exploring.given[:], taken: learned.taken[:], last: learned.last[:], tally: learned.tally[:], usual: learned.usual[:]}

        def copied(learned: ChooserLearned&) -> ChooserLearned can[Memory.Allocate]:
            ChooserLearned{confirmed: learned.confirmed.clone(), paid: learned.paid.clone(), taken: learned.taken.clone(), last: learned.last.clone(), allowances: learned.allowances.clone(), given_up: learned.given_up.clone(), trust: learned.trust.clone(), tally: learned.tally.clone(), usual: learned.usual.clone()}

        def same_shape(learned: ChooserLearned&, other: ChooserLearned&) -> bool:
            return false if learned.confirmed.count != other.confirmed.count or learned.paid.count != other.paid.count or learned.taken.count != other.taken.count or learned.last.count != other.last.count
            return false if learned.allowances.count != other.allowances.count or learned.given_up.count != other.given_up.count or learned.trust.count != other.trust.count
            learned.tally.count == other.tally.count and learned.usual.count == other.usual.count

        # In place, since a chooser's memory gives nothing back while it lasts.
        def taken_over(learned: mutable ChooserLearned&, other: ChooserLearned&) -> void can[Abort.Panic]:
            requires same_shape(learned, other)
            for place in 0..<learned.confirmed.count |learned|:
                learned.confirmed[place] <- other.confirmed[place]
                learned.paid[place] <- other.paid[place]
                learned.taken[place] <- other.taken[place]
                learned.last[place] <- other.last[place]
            for place in 0..<learned.allowances.count |learned|:
                learned.allowances[place] <- other.allowances[place]
                learned.given_up[place] <- other.given_up[place]
            learned.trust[:] <- other.trust[0:learned.trust.count]
            learned.tally[:] <- other.tally[0:learned.tally.count]
            learned.usual[0] <- other.usual[0]

        # The digest of all that gives the learned numbers their meaning.
        def configuration_of(chooser: mutable RoutedChooser&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            if chooser.configuration.count == 0:
                chooser.configuration.extend(configuration_digest(chooser)[:])
            chooser.configuration.clone()

        def configuration_digest(chooser: RoutedChooser&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            named: mutable darray[u8] =
                for row in 0..<chooser.experts.types.rows.count.i64() |named: darray[u8] = configured_numbers(chooser)| -> named:
                    named <- LearnerBytes::with_flags(named, KeyTables::key(&chooser.experts.types, row))
            [byte for byte in Sha256::digest(LearnerBytes::with_flags(LearnerBytes::with_flags(LearnerBytes::with_flags(named, chooser.experts.describer[:]), chooser.experts.paths[:]), chooser.experts.digests[:])[:])]

        def configured_numbers(chooser: RoutedChooser&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            whole: mutable darray[u8] =
                setting: i64[3] = [chooser.setting.width, learner_number_bits(chooser.setting.sharpness).i64(), learner_number_bits(chooser.setting.lasting).i64()]
                kinds: darray[i64] = [kind.i64() for kind in chooser.exploring.kinds]
                LearnerBytes::with_numbers(LearnerBytes::with_numbers(LearnerBytes::with_numbers(LearnerBytes::with_numbers(LearnerBytes::with_numbers([], setting[:]), kinds[:]), chooser.experts.columns[:]), chooser.experts.owners[:]), chooser.exploring.groups[:])
            KeptNumbers::written(KeptNumbers::written(KeptNumbers::written(whole, chooser.experts.keys[:]), chooser.exploring.parameters[:]), chooser.exploring.given[:])

"""
A state as bytes. Several may be kept, and any of them be taken up again.
"""
module ChooserStates:
    public:
        def saved(state: ChooserState&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            start: mutable darray[u8] =
                head: i64[1] = [Format]
                LearnerBytes::with_flags(LearnerBytes::with_numbers([], head[:]), state.configuration[:])
            LearnerBytes::sealed(with_learned(start, &state.learned))

        def opened(image: view[u8]) -> ChooserState error[ChooserError] can[Memory.Allocate, Abort.Panic]:
            catch state_of(image):
                state: state
                error _: raise ChooserError.Damaged

        # Whether two states hold the same numbers, whatever they belong to.
        def alike(left: ChooserState&, right: ChooserState&) -> bool can[Memory.Allocate, Abort.Panic]:
            with_learned([], &left.learned)[:].sview() == with_learned([], &right.learned)[:].sview()

    private:
        # "CHOOSER" with the format's number.
        const Format: i64 = 0x015245534F4F4843

        def with_learned(output: mutable darray[u8], learned: ChooserLearned&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            explored: mutable darray[u8] =
                counts: mutable darray[u8] = LearnerBytes::with_numbers(LearnerBytes::with_numbers(LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, learned.confirmed[:]), learned.taken[:]), learned.last[:]), learned.tally[:])
                KeptNumbers::written(KeptNumbers::written(KeptNumbers::written(counts, learned.paid[:]), learned.allowances[:]), learned.given_up[:])
            KeptNumbers::written(KeptNumbers::written(explored, learned.trust[:]), learned.usual[:])

        def state_of(image: view[u8]) -> ChooserState error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            state, stop =
                place: mutable usize = 0
                _ = |place|
                    head: darray[i64] = try LearnerBytes::numbers_at(LearnerBytes::body(image), &place)
                    raise SavedLearnerError.Damaged if head.count != 1 or head[0] != Format
                configuration: darray[u8] = try LearnerBytes::flags_at(LearnerBytes::body(image), &place)
                learned: ChooserLearned = try learned_at(LearnerBytes::body(image), &place)
                (ChooserState{learned: learned, configuration: configuration}, place)
            raise SavedLearnerError.Damaged if stop != LearnerBytes::body(image).len
            state

        def learned_at(body: view[u8], place: mutable usize&) -> ChooserLearned error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            confirmed: darray[i64] = try LearnerBytes::numbers_at(body, place)
            taken: darray[i64] = try LearnerBytes::numbers_at(body, place)
            last: darray[i64] = try LearnerBytes::numbers_at(body, place)
            tally: darray[i64] = try LearnerBytes::numbers_at(body, place)
            paid: darray[f64] = try KeptNumbers::at(body, place)
            allowances: darray[f64] = try KeptNumbers::at(body, place)
            given_up: darray[f64] = try KeptNumbers::at(body, place)
            trust: darray[f64] = try KeptNumbers::at(body, place)
            ChooserLearned{confirmed: confirmed, paid: paid, taken: taken, last: last, allowances: allowances, given_up: given_up, trust: trust, tally: tally, usual: try KeptNumbers::at(body, place)}
