"""
An inquiring learner as bytes, to be kept in a file and opened again (THEORY §54). Eight bytes name
the format and its version. Then come the settings, and every table as its length and its values,
all little-endian, and last the SHA-256 digest of what precedes it. What follows from these, the
counts and the joined readings, is worked out again.
"""
include "./inquiry_learner.elisa.inc"
include "./learner_bytes.elisa.inc"

module InquiryImage:
    private:
        # "EINQUIR" and the format's number.
        const Format: i64 = 0x0152_4955_514E_4945
        const SettingCount: usize = 15

        def headed(state: InquiryState&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[SettingCount] =
                settings: InquirySettings = state.settings
                [Format, settings.probes.i64(), settings.largest.i64(), learner_number_bits(settings.keep).i64(), learner_number_bits(settings.price).i64(), settings.limit, settings.shortlist, settings.actions, LearnerBytes::flag(settings.ways.odds), LearnerBytes::flag(settings.ways.pairs), LearnerBytes::flag(settings.ways.coarsest), LearnerBytes::flag(settings.ways.sheds), LearnerBytes::flag(settings.ways.alike), LearnerBytes::flag(settings.ways.steady), state.random.i64()]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def settings_of(header: view[i64]) -> InquirySettings error[SavedLearnerError] can[Abort.Panic]:
            raise SavedLearnerError.Damaged if header[0] != Format or header[1] < 0 or header[2] < 0 or any held in header[8:14] where held != 0 and held != 1
            ways: InquiryWays = InquiryWays{odds: header[8] != 0, pairs: header[9] != 0, coarsest: header[10] != 0, sheds: header[11] != 0, alike: header[12] != 0, steady: header[13] != 0}
            InquirySettings{probes: header[1].usize(), largest: header[2].usize(), keep: learner_number(header[3].u64()), price: learner_number(header[4].u64()), limit: header[5], shortlist: header[6], actions: header[7], ways: ways}

        def whole(state: InquiryState&, kept: InquiryKept&) -> bool can[Abort.Panic]:
            return false if not Inquiries::placed(state.settings, state.view[:])
            return false if not Inquiries::valid(state, kept.codes[:], kept.actions[:], kept.good[:]) or any name in kept.names where name < 0
            return false if any action in kept.actions where action.usize() >= kept.names.count
            return false if kept.frames.count != 2 * kept.names.count or kept.pivots.count != kept.names.count or kept.same.count != kept.names.count * InquiryParts::turn_count(state)
            return false if any number in 0..<kept.names.count where kept.frames[2 * number] < 0 or kept.frames[2 * number] > number.i64() or kept.frames[2 * kept.frames[2 * number].usize()] != kept.frames[2 * number]
            return false if any number in 0..<kept.names.count where kept.frames[2 * number + 1] < 0 or kept.frames[2 * number + 1].usize() >= InquiryParts::turn_count(state)
            (all pivot in kept.pivots where pivot >= -1 and pivot < state.settings.probes.i64()) and (all alike in kept.same where alike <= 1)

    public:
        # What a learner is made again from.
        struct InquiryKept:
            codes: darray[i64]
            actions: darray[i64]
            names: darray[i64]
            frames: darray[i64]
            pivots: darray[i64]
            good: darray[u8]
            same: darray[u8]

        def saved(state: InquiryState&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            numbered: mutable darray[u8] =
                tables: view[i64][7] = [state.turns[:], state.view[:], state.rows.codes[:], state.rows.actions[:], state.actions.names[:], state.actions.frames[:], state.actions.pivots[:]]
                for table in tables |output: darray[u8] = headed(state)| -> output:
                    output <- LearnerBytes::with_numbers(output, table)
            LearnerBytes::sealed(LearnerBytes::with_flags(LearnerBytes::with_flags(numbered, state.rows.good[:]), state.actions.same[:]))

        # Give a learner without judgements those of another, with how it joined its actions.
        def restored(state: mutable InquiryState&, kept: InquiryKept&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not whole(state, kept)
            for number, name in kept.names.enumerate() |state|:
                raise SavedLearnerError.Damaged if NumberMaps::holds(&state.actions.numbers, name)
                NumberMaps::put(&state.actions.numbers, name, number.i64())
            InquiryParts::refill(&state.actions.names, kept.names[:])
            InquiryParts::refill(&state.actions.frames, kept.frames[:])
            InquiryParts::refill(&state.actions.same, kept.same[:])
            InquiryParts::refill(&state.actions.pivots, kept.pivots[:])
            InquiryParts::refill(&state.rows.codes, kept.codes[:])
            InquiryParts::refill(&state.rows.actions, kept.actions[:])
            InquiryParts::refill(&state.rows.good, kept.good[:])
            state.rows.highest <- (max(high, code) for code in kept.codes with high: i64 = 0)
            InquiryTurns::sighted(state)
            catch Inquiries::recounted(state):
                _: return
                error _: raise SavedLearnerError.Damaged

        # The learner an image holds, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8]) -> InquiryLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            learner: mutable InquiryLearner = |place|
                header: darray[i64] =
                    for _ in 0..<SettingCount |place, header: darray[i64] = []| -> header:
                        header.push(try LearnerBytes::number_at(body, &place))
                settings: InquirySettings = try settings_of(header[:])
                turns: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                view: darray[i64] = try LearnerBytes::numbers_at(body, &place)
                catch Inquiries::opened(settings, turns[:], view[:], header[14].u64()):
                    learner: learner
                    error _: raise SavedLearnerError.Damaged
            _ = |learner, place|
                kept: InquiryKept = InquiryKept{codes: try LearnerBytes::numbers_at(body, &place), actions: try LearnerBytes::numbers_at(body, &place), names: try LearnerBytes::numbers_at(body, &place), frames: try LearnerBytes::numbers_at(body, &place), pivots: try LearnerBytes::numbers_at(body, &place), good: try LearnerBytes::flags_at(body, &place), same: try LearnerBytes::flags_at(body, &place)}
                try restored(&learner.state, kept)
            raise SavedLearnerError.Damaged if place != body.len
            move learner
