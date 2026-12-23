"""
A learner of relevance as bytes, to be kept in a file and opened again (THEORY §53). Eight bytes name the format and
its version. Then come the settings, the judgements in order and what counts against each direction, as LearnerBytes
writes them. The counts and the sets dropped follow from the judgements and are worked out again.
"""
include "./learner.elisa.inc"
include "../learner_bytes.elisa.inc"

module RelevanceImage:
    private:
        # "ERELEVA" and the format's number.
        const Format: i64 = 0x0141_5645_4C45_5245
        const SettingCount: usize = 9
        # How many judgements are counted at a time.
        const Block: usize = 256

        def headed(state: RelevanceKnown&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[SettingCount] = [Format, state.components.count.i64(), state.rules.largest.i64(), learner_number_bits(state.rules.keep).i64(), learner_number_bits(state.rules.negligible).i64(), LearnerBytes::flag(state.rules.odds), LearnerBytes::flag(state.components.apart), state.preferences, state.random.i64()]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def flagged(value: i64) -> bool:
            value == 0 or value == 1

        # Judge again what the learner had judged. Whether all of it could be judged.
        def recorded(state: mutable RelevanceKnown&, codes: view[i64], actions: view[i64], good: view[u8]) -> bool can[Memory.Allocate, Abort.Panic]:
            width: usize = state.components.count
            return false if codes.len != actions.len * width or good.len != actions.len
            for block in 0..<(actions.len + Block - 1) / Block |state, whole: bool = true| -> whole:
                start: usize = block * Block
                stop: usize = min(start + Block, actions.len)
                whole <- catch Relevances::judge(state, codes[start * width:stop * width], actions[start:stop], good[start:stop]):
                    _: whole
                    error _: false

    public:
        def saved(state: RelevanceKnown&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            numbered: darray[u8] =
                actions: darray[i64] = [RelevanceParts::action_of(state, pair) for pair in state.history.pairs]
                against: darray[i64] = [learner_number_bits(share).i64() for share in state.against]
                tables: view[i64][5] = [state.components.always[:], state.components.ordered[:], against[:], state.history.codes[:], actions[:]]
                for table in tables |output: darray[u8] = headed(state)| -> output:
                    output <- LearnerBytes::with_numbers(output, table)
            LearnerBytes::sealed(LearnerBytes::with_flags(numbered, state.history.good[:]))

        # The learner an image holds, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8]) -> RelevanceLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            header: darray[i64] =
                for _ in 0..<SettingCount |place, header: darray[i64] = []| -> header:
                    header.push(try LearnerBytes::number_at(body, &place))
            raise SavedLearnerError.Damaged if header[0] != Format or header[1] < 0 or header[2] < 0 or not flagged(header[5]) or not flagged(header[6]) or header[7] < 0
            learner: mutable RelevanceLearner = |place|
                components: RelevanceComponents = RelevanceComponents{count: header[1].usize(), always: try LearnerBytes::numbers_at(body, &place), ordered: try LearnerBytes::numbers_at(body, &place), apart: header[6] != 0}
                catch Relevances::opened(components, header[2].usize(), learner_number(header[3].u64()), learner_number(header[4].u64()), header[5] != 0, header[8].u64()):
                    learner: learner
                    error _: raise SavedLearnerError.Damaged
            _ = |learner, place|
                against: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                raise SavedLearnerError.Damaged if against.count != learner.state.against.count
                for index, share in against.enumerate() |learner|:
                    learner.state.against[index] <- learner_number(share.u64())
                learner.state.preferences <- header[7]
                codes: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                actions: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                good: darray[u8] = try LearnerBytes::flags_at(body, &place)
                raise SavedLearnerError.Damaged if not recorded(&learner.state, codes[:], actions[:], good[:])
            raise SavedLearnerError.Damaged if place != body.len
            move learner
