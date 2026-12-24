"""
A learner of signs as bytes, to be kept in a file and opened again (THEORY §82.16). Eight bytes name the format and its
version. Then come the settings, what the parts are, the cases, and the credit that the last round left, every table as its
length and its values, all little-endian, and last the SHA-256 digest of what precedes it.

The cases are counted again and what follows from the credit is found again, so a learner that is opened answers and learns
on as the one that was saved. Credit is kept, since each round builds on the one before.
"""
include "./learner.elisa.inc"
include "../learning/learner_rows.elisa.inc"

module SignImage:
    private:
        # "ESIGNED" and the format's number.
        const Format: i64 = 0x0144_454E_4749_5345
        const SettingCount: usize = 18
        # More parts or signs than this have no key.
        const Most: i64 = 2147483648

        def headed(learner: SignLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[SettingCount] =
                rule: SignRule = learner.rule
                [
                    Format, rule.rounds, rule.most, learner_number_bits(rule.settled).i64(), learner_number_bits(rule.unseen).i64(), learner_number_bits(rule.prior).i64(),
                    LearnerBytes::flag(rule.fitted), rule.sample, LearnerBytes::flag(learner.mind.ledger.contexts), learner_number_bits(learner.mind.hold).i64(), learner.chosen,
                    learner.names.slot_count, learner.names.context_count, learner.mind.ledger.kinds.places.count.i64(), learner.mind.ledger.kinds.counts.count.i64(),
                    learner_number_bits(Rounds::state(&learner.mind).credit.every_piece).i64(), learner_number_bits(Rounds::state(&learner.mind).credit.prior).i64(),
                    LearnerBytes::flag(Rounds::state(&learner.mind).factors.shares.count > 0)
                ]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def with_names(output: mutable darray[u8], names: SignNames&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerRows::with_truths(LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, names.slots[:]), names.contexts[:]), names.leads[:])
            LearnerRows::with_reals(LearnerRows::with_rows(told, &names.pieces), names.firsts[:])

        # The cases as the boards that they came from. Of one that no way reached only the signs are known.
        def with_cases(output: mutable darray[u8], cases: SignCases&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerRows::with_rows(LearnerRows::with_rows(output, &cases.signs), &cases.ways)
            right: darray[i64] = [right_value(cases, case) for case in 0..<SignCase::count(cases)]
            LearnerBytes::with_numbers(LearnerBytes::with_numbers(LearnerBytes::with_numbers(told, cases.values[:]), cases.ends[:]), right[:])

        def right_value(cases: SignCases&, case: i64) -> i64 can[Abort.Panic]:
            for way in SignCase::start(cases, case)..<cases.ends[case]:
                return cases.values[way] if cases.right[way]
            SignCase::Silent

        # A table with one number for each name that there is now: none for those forgotten since the last round, and nought
        # for those that came after it.
        def with_each(output: mutable darray[u8], values: view[f64], count: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            table: darray[f64] = [(values[place] if place < values.len else 0.0) for place in 0..<count]
            LearnerRows::with_reals(output, table[:])

        def with_credit(output: mutable darray[u8], credit: SignCredit&, names: SignNames&, pairs: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            by_pair: mutable darray[u8] =
                by_name: mutable darray[u8] =
                    by_slot: mutable darray[u8] =
                        by_part: mutable darray[u8] = with_each(with_each(output, credit.parts[:], names.slots.count), credit.counted[:], names.slots.count)
                        with_each(with_each(by_part, credit.slots[:], names.slot_count.usize()), credit.contexts[:], names.context_count.usize())
                    LearnerBytes::with_numbers(with_each(by_slot, credit.pieces[:], names.firsts.count), credit.order[:])
                logged: darray[i64] = pairs_logged(&credit.logs)
                LearnerBytes::with_numbers(with_each(with_each(by_name, credit.pairs[:], pairs), credit.logs.values[:], pairs), logged[:])
            with_said(with_said(by_pair, &credit.own), &credit.within)

        def with_said(output: mutable darray[u8], rows: SaidRows&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            LearnerRows::with_reals(LearnerRows::with_rows(output, &rows.parts), rows.values[:])

        # The pairs that have a log, key after key in the order in which these got one.
        def pairs_logged(logs: SignLogs&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for key in logs.keys |pairs: darray[i64] = []| -> pairs:
                while pair >= 0 |pairs, pair: i64 = logs.first[key]|:
                    pairs.push(pair)
                    pair <- logs.next[pair]

        def fill_names(names: mutable SignNames&, body: view[u8], place: mutable usize&, slot_count: i64, context_count: i64) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_numbers(&names.slots, body, place)
            try LearnerRows::fill_numbers(&names.contexts, body, place)
            try LearnerRows::fill_truths(&names.leads, body, place)
            try LearnerRows::fill_rows(&names.pieces, body, place)
            try LearnerRows::fill_reals(&names.firsts, body, place)
            names.slot_count <- slot_count
            names.context_count <- context_count
            raise SavedLearnerError.Damaged if names.contexts.count != names.slots.count or names.leads.count != names.slots.count or names.pieces.ends.count != names.slots.count
            raise SavedLearnerError.Damaged if any slot in names.slots where slot < 0 or slot >= slot_count
            raise SavedLearnerError.Damaged if any context in names.contexts where context < -1 or context >= context_count
            raise SavedLearnerError.Damaged if any piece in names.pieces.values where piece < 0 or piece >= names.firsts.count.i64()

        def boards_at(body: view[u8], place: mutable usize&, names: SignNames&) -> SignBoards error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            boards: mutable SignBoards = SignCase::no_boards()
            try LearnerRows::fill_rows(&boards.signs, body, place)
            try LearnerRows::fill_rows(&boards.ways, body, place)
            try LearnerRows::fill_numbers(&boards.values, body, place)
            try LearnerRows::fill_numbers(&boards.ends, body, place)
            try LearnerRows::fill_numbers(&boards.right, body, place)
            for _ in boards.ends |boards|:
                boards.nothing.push(0)
            raise SavedLearnerError.Damaged if not SignCase::fits(&boards, names) or (any sign in boards.signs.values where sign < 0 or sign >= Most)
            boards

        def fill_said(said: mutable SaidRows&, body: view[u8], place: mutable usize&, parts: i64, cases: usize) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_rows(&said.parts, body, place)
            try LearnerRows::fill_reals(&said.values, body, place)
            raise SavedLearnerError.Damaged if said.parts.ends.count > cases or said.values.count != said.parts.values.count or (any part in said.parts.values where part < 0 or part >= parts)

        # Marks which of the numbers from 0 on are listed, where none may be twice.
        def mark(marks: mutable darray[bool]&, listed: view[i64], count: usize) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            Dense::fill(marks, count, false)
            for number in listed |marks|:
                raise SavedLearnerError.Damaged if number < 0 or number >= count.i64() or marks[number]
                marks[number] <- true

        # The logs of pairs, linked under their keys in the order in which `pairs_logged` tells them.
        def fill_logs(logs: mutable SignLogs&, body: view[u8], place: mutable usize&, ledger: SignLedger&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_reals(&logs.values, body, place)
            raise SavedLearnerError.Damaged if logs.values.count != ledger.pairs.parts.count
            Dense::fill(&logs.first, ledger.keys.slots.count, -1)
            Dense::fill(&logs.last, ledger.keys.slots.count, -1)
            Dense::fill(&logs.next, logs.values.count, -1)
            pairs: darray[i64] = try LearnerBytes::numbers_at(body, place)
            try mark(&logs.held, pairs[:], logs.values.count)
            for pair in pairs |logs|:
                Rounds::link(logs, ledger, pair)

        def fill_credit(credit: mutable SignCredit&, body: view[u8], place: mutable usize&, names: SignNames&, ledger: SignLedger&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_reals(&credit.parts, body, place)
            try LearnerRows::fill_reals(&credit.counted, body, place)
            try LearnerRows::fill_reals(&credit.slots, body, place)
            try LearnerRows::fill_reals(&credit.contexts, body, place)
            try LearnerRows::fill_reals(&credit.pieces, body, place)
            raise SavedLearnerError.Damaged if credit.parts.count != names.slots.count or credit.counted.count != names.slots.count or credit.slots.count.i64() != names.slot_count
            raise SavedLearnerError.Damaged if credit.contexts.count.i64() != names.context_count or credit.pieces.count != names.firsts.count
            try LearnerRows::fill_numbers(&credit.order, body, place)
            try mark(&credit.credited, credit.order[:], credit.parts.count)
            try LearnerRows::fill_reals(&credit.pairs, body, place)
            raise SavedLearnerError.Damaged if credit.pairs.count != ledger.pairs.parts.count
            try fill_logs(&credit.logs, body, place, ledger)
            try fill_said(&credit.own, body, place, names.slots.count.i64(), ledger.cases.count)
            try fill_said(&credit.within, body, place, names.slots.count.i64(), ledger.cases.count)

        # Counts the cases again. The names that came after the last case have no room in the ledger, so that they can still
        # be forgotten.
        def count_again(learner: mutable SignLearner&, boards: SignBoards&, parts: usize, slots: usize) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            for board in 0..<boards.ends.count.i64() |learner|:
                _: bool = SignLearning::add_board(learner, boards, board)
            raise SavedLearnerError.Damaged if parts > learner.mind.ledger.kinds.places.count or slots > learner.mind.ledger.kinds.counts.count
            raise SavedLearnerError.Damaged if any place in learner.mind.ledger.kinds.places[parts:] where place >= 0
            raise SavedLearnerError.Damaged if any pair in learner.mind.ledger.pairs.first[parts:] where pair >= 0
            raise SavedLearnerError.Damaged if any count in learner.mind.ledger.kinds.counts[slots:] where count > 0
            learner.mind.ledger.kinds.places.resize(parts)
            learner.mind.ledger.pairs.first.resize(parts)
            learner.mind.ledger.kinds.counts.resize(slots)

        def header_at(body: view[u8], place: mutable usize&) -> darray[i64] error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            header: darray[i64] =
                for _ in 0..<SettingCount |place, header: darray[i64] = []| -> header:
                    header.push(try LearnerBytes::number_at(body, place))
            raise SavedLearnerError.Damaged if header[0] != Format or (any number in header[10:15] where number < 0 or number >= Most)
            raise SavedLearnerError.Damaged if any flag in [header[6], header[8], header[17]] where flag != 0 and flag != 1
            header

        # A learner with the settings and no cases yet.
        def opened(header: view[i64], holds: view[f64]) -> SignLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not any hold in holds where hold == learner_number(header[9].u64())
            rule: SignRule = SignRule{rounds: header[1], most: header[2], settled: learner_number(header[3].u64()), unseen: learner_number(header[4].u64()), prior: learner_number(header[5].u64()), fitted: header[6] != 0, sample: header[7]}
            learner: mutable SignLearner = try SignLearning::opened(rule, header[8] != 0, holds) else raise SavedLearnerError.Damaged
            learner.mind.hold <- learner_number(header[9].u64())
            learner.chosen <- header[10]
            move learner

    public:
        def saved(learner: SignLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = with_names(LearnerRows::with_reals(headed(learner), learner.holds[:]), &learner.names)
            LearnerBytes::sealed(with_credit(with_cases(told, &learner.cases), &Rounds::state(&learner.mind).credit, &learner.names, learner.mind.ledger.pairs.parts.count))

        # The learner that an image holds, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8]) -> SignLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            header: darray[i64] = try header_at(body, &place)
            learner: mutable SignLearner = |place|
                holds: mutable darray[f64] = []
                try LearnerRows::fill_reals(&holds, body, &place)
                try opened(header[:], holds[:])
            try fill_names(&learner.names, body, &place, header[11], header[12])
            _ = |learner, place|
                boards: SignBoards = try boards_at(body, &place, &learner.names)
                try count_again(&learner, &boards, header[13].usize(), header[14].usize())
            try fill_credit(&learner.mind.even.credit, body, &place, &learner.names, &learner.mind.ledger)
            learner.mind.even.credit.every_piece <- learner_number(header[15].u64())
            learner.mind.even.credit.prior <- learner_number(header[16].u64())
            raise SavedLearnerError.Damaged if place != body.len
            Rounds::refresh(&learner.mind, &learner.scratch, &learner.names, &learner.rule) if header[17] != 0
            move learner
