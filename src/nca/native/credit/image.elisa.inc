"""
A learner of credit as bytes, to be kept in a file and opened again (THEORY §82.9). Eight bytes name the format and its
version. Then come the settings, what the places and the ways are, the cases, and what the learner believes of its own and
was given, every table as its length and its values, all little-endian, and last the SHA-256 digest of what precedes it.

Votes and the credit of parts follow from the tables and are counted again, so a learner that is opened writes and learns
on as the one that was saved.
"""
include "./learning.elisa.inc"
include "../learning/learner_rows.elisa.inc"

module CreditImage:
    private:
        # "ECREDIT" and the format's number.
        const Format: i64 = 0x0154_4944_4552_4345
        const SettingCount: usize = 10

        def headed(learner: CreditLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[SettingCount] =
                rule: CreditRule = learner.rule
                [
                    Format, learner_number_bits(rule.weight).i64(), rule.rounds, learner_number_bits(rule.chance).i64(), LearnerBytes::flag(rule.parted), learner_number_bits(rule.hold).i64(),
                    learner_number_bits(learner.beliefs.trust).i64(), learner.fitted_groups, learner.fitted_cases, LearnerBytes::flag(learner.beliefs.voting)
                ]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def with_names(output: mutable darray[u8], names: CreditNames&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerRows::with_rows(LearnerRows::with_rows(output, &names.wider), &names.parts)
            LearnerRows::with_reals(LearnerBytes::with_numbers(told, names.slots[:]), names.first[:])

        def with_table(output: mutable darray[u8], table: CreditTable&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, table.places[:]), table.ways[:])
            LearnerRows::with_reals(LearnerBytes::with_numbers(LearnerRows::with_reals(told, table.shares[:]), table.seen_places[:]), table.counts[:])

        def header_at(body: view[u8], place: mutable usize&) -> darray[i64] error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            header: darray[i64] =
                for _ in 0..<SettingCount |place, header: darray[i64] = []| -> header:
                    header.push(try LearnerBytes::number_at(body, place))
            raise SavedLearnerError.Damaged if header[0] != Format or header[4] < 0 or header[4] > 1 or header[9] < 0 or header[9] > 1
            header

        # A learner with the settings, which knows nothing yet.
        def opened(header: view[i64], trusts: view[f64]) -> CreditLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            rule: CreditRule = CreditRule{weight: learner_number(header[1].u64()), rounds: header[2], chance: learner_number(header[3].u64()), parted: header[4] != 0, hold: learner_number(header[5].u64())}
            learner: mutable CreditLearner = try CreditLearning::opened(rule, trusts) else raise SavedLearnerError.Damaged
            raise SavedLearnerError.Damaged if learner.beliefs.voting != (header[9] != 0)
            learner.beliefs.trust <-
                trust: f64 = learner_number(header[6].u64())
                raise SavedLearnerError.Damaged if trust != learner.beliefs.trust and not any offered in trusts where offered == trust
                trust
            learner.fitted_groups <- header[7]
            learner.fitted_cases <- header[8]
            move learner

        def fill_names(names: mutable CreditNames&, body: view[u8], place: mutable usize&, parted: bool) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_rows(&names.wider, body, place)
            raise SavedLearnerError.Damaged if names.wider.ends.count == 0 or names.wider.ends[0] != 0 or (any wide in names.wider.values where wide < 0 or wide >= TablePlaces::count(names))
            try LearnerRows::fill_rows(&names.parts, body, place)
            try LearnerRows::fill_numbers(&names.slots, body, place)
            raise SavedLearnerError.Damaged if any part in names.parts.values where part < 0 or part >= names.slots.count.i64()
            raise SavedLearnerError.Damaged if any slot in names.slots where slot < 0 or slot >= names.slots.count.i64()
            try LearnerRows::fill_reals(&names.first, body, place)
            raise SavedLearnerError.Damaged if names.first.count != (names.slots.count if parted else names.parts.ends.count) or not parted and names.slots.count > 0

        def fill_cases(cases: mutable WrittenCases&, body: view[u8], place: mutable usize&, names: CreditNames&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_numbers(&cases.places, body, place)
            try LearnerRows::fill_numbers(&cases.values, body, place)
            try LearnerRows::fill_rows(&cases.proposals, body, place)
            raise SavedLearnerError.Damaged if cases.values.count != cases.places.count or cases.proposals.ends.count != cases.places.count
            raise SavedLearnerError.Damaged if (any end in cases.proposals.ends where end % 3 != 0) or not Cases::named(cases, names)

        # Enters the rows of a table one by one, which no table has twice.
        def fill_table(table: mutable CreditTable&, body: view[u8], place: mutable usize&, names: CreditNames&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            _ = |table, place|
                places: darray[i64] = try LearnerBytes::numbers_at(body, place)
                ways: darray[i64] = try LearnerBytes::numbers_at(body, place)
                shares: darray[i64] = try LearnerBytes::numbers_at(body, place)
                raise SavedLearnerError.Damaged if ways.count != places.count or shares.count != places.count
                for at, share in shares.enumerate() |table|:
                    raise SavedLearnerError.Damaged if places[at] < 0 or places[at] >= TablePlaces::count(names) or ways[at] < 0 or ways[at] >= names.parts.ends.count.i64()
                    raise SavedLearnerError.Damaged if Credits::entry(table, places[at], ways[at]) >= 0
                    Credits::add_share(table, places[at], ways[at], learner_number(share.u64()))
            seen: darray[i64] = try LearnerBytes::numbers_at(body, place)
            counts: darray[i64] = try LearnerBytes::numbers_at(body, place)
            raise SavedLearnerError.Damaged if counts.count != seen.count
            for at, count in counts.enumerate() |table|:
                raise SavedLearnerError.Damaged if seen[at] < 0 or seen[at] >= TablePlaces::count(names) or Credits::seen_entry(table, seen[at]) >= 0
                Credits::add_count(table, seen[at], learner_number(count.u64()))

    public:
        def saved(learner: CreditLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] =
                named: mutable darray[u8] = with_names(LearnerRows::with_reals(headed(learner), learner.trusts[:]), &learner.names)
                LearnerRows::with_rows(LearnerBytes::with_numbers(LearnerBytes::with_numbers(named, learner.cases.places[:]), learner.cases.values[:]), &learner.cases.proposals)
            LearnerBytes::sealed(with_table(with_table(told, &learner.beliefs.own), &learner.beliefs.given))

        # The learner that an image holds, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8]) -> CreditLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            learner: mutable CreditLearner = |place|
                header: darray[i64] = try header_at(body, &place)
                trusts: mutable darray[f64] = []
                try LearnerRows::fill_reals(&trusts, body, &place)
                try opened(header[:], trusts[:])
            try fill_names(&learner.names, body, &place, learner.rule.parted)
            try fill_cases(&learner.cases, body, &place, &learner.names)
            try fill_table(&learner.beliefs.own, body, &place, &learner.names)
            try fill_table(&learner.beliefs.given, body, &place, &learner.names)
            raise SavedLearnerError.Damaged if place != body.len
            Votes::tally(&learner.beliefs, &learner.names, learner.rule.parted)
            move learner
