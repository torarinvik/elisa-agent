"""
A learner by parts, and the rules that it tries, as bytes to be kept in a file and opened again (THEORY §82).

Eight bytes name the format and its version. Then come single numbers and tables, each as its length and its values, all
little-endian, and last the SHA-256 digest of what precedes it. Rules, places and cases stay with the caller, who keeps
them under the same numbers. The cases that a part was last found wrong on are not kept.
"""
include "./learner.elisa.inc"
include "../learning/learner_rows.elisa.inc"

module PartsImage:
    private:
        # "EPARTSL" and "EPARTSK" with the format's number.
        const LearnerFormat: i64 = 0x014C_5354_5241_5045
        const KeptFormat: i64 = 0x014B_5354_5241_5045
        const SettingCount: usize = 6

        def headed(learner: PartLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[SettingCount] = [LearnerFormat, learner.name, learner.answers, learner.compared, LearnerBytes::flag(learner.plainer), LearnerBytes::flag(learner.recalled)]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def with_cases(output: mutable darray[u8], rows: PlacedCases&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, rows.places[:]), rows.cases[:])

        def with_rules(output: mutable darray[u8], rules: PlacedRules&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, rules.cases[:]), rules.asked[:])

        def flag_at(body: view[u8], place: mutable usize&) -> bool error[SavedLearnerError] can[Abort.Panic]:
            number: i64 = try LearnerBytes::number_at(body, place)
            raise SavedLearnerError.Damaged if number < 0 or number > 1
            number == 1

        def count_at(body: view[u8], place: mutable usize&) -> i64 error[SavedLearnerError] can[Abort.Panic]:
            number: i64 = try LearnerBytes::number_at(body, place)
            raise SavedLearnerError.Damaged if number < 0
            number

        # Whether every number names one of `count` places, and none is named twice.
        def places_once(places: view[i64], count: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            for place in places |met: mutable darray[bool] = [false for _ in 0..<count]| -> true:
                return false if place < 0 or place >= count.i64() or met[place]
                met[place] <- true

        def fill_cases(rows: mutable PlacedCases&, body: view[u8], place: mutable usize&, places: usize) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_numbers(&rows.places, body, place)
            try LearnerRows::fill_numbers(&rows.cases, body, place)
            raise SavedLearnerError.Damaged if rows.places.count != rows.cases.count
            raise SavedLearnerError.Damaged if (any at in rows.places where at < 0 or at >= places.i64()) or (any case in rows.cases where case < 0)

        def fill_rules(rules: mutable PlacedRules&, body: view[u8], place: mutable usize&, places: usize) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_numbers(&rules.cases, body, place)
            try LearnerRows::fill_numbers(&rules.asked, body, place)
            raise SavedLearnerError.Damaged if rules.cases.count != places or rules.asked.count != places or any count in rules.cases where count < -1

        # The parts taken are those at the places in the order of taking.
        def fill_taken(taken: mutable PlacedRules&, order: mutable darray[i64]&, body: view[u8], place: mutable usize&, places: usize) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try fill_rules(taken, body, place, places)
            try LearnerRows::fill_numbers(order, body, place)
            raise SavedLearnerError.Damaged if not places_once(order[:], places)
            raise SavedLearnerError.Damaged if (any at in order where taken.cases[at] < 0) or (count one in taken.cases where one >= 0) != order.count.i64()

    public:
        def saved(learner: PartLearner&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            taken: mutable darray[u8] =
                fitted: mutable darray[u8] =
                    ordered: mutable darray[u8] = LearnerBytes::with_numbers(LearnerBytes::with_numbers(headed(learner), learner.order[:]), learner.sent_order[:])
                    with_rules(with_cases(with_cases(ordered, &learner.given), &learner.sent), &learner.own)
                LearnerBytes::with_numbers(with_rules(fitted, &learner.taken), learner.taken_order[:])
            LearnerBytes::sealed(LearnerBytes::with_numbers(LearnerBytes::with_numbers(with_cases(taken, &learner.amended.rows), learner.amended.met[:]), learner.records[:]))

        # The learner that an image holds, refused as damaged unless every part of it is whole.
        def resumed(image: view[u8]) -> PartLearner error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            raise SavedLearnerError.Damaged if (try LearnerBytes::number_at(body, &place)) != LearnerFormat
            learner: mutable PartLearner = PartLearning::opened(try LearnerBytes::number_at(body, &place))
            learner.answers <- try count_at(body, &place)
            learner.compared <- try count_at(body, &place)
            learner.plainer <- try flag_at(body, &place)
            learner.recalled <- try flag_at(body, &place)
            try LearnerRows::fill_numbers(&learner.order, body, &place)
            raise SavedLearnerError.Damaged if not places_once(learner.order[:], learner.order.count)
            try LearnerRows::fill_numbers(&learner.sent_order, body, &place)
            raise SavedLearnerError.Damaged if not places_once(learner.sent_order[:], learner.order.count)
            try fill_cases(&learner.given, body, &place, learner.order.count)
            try fill_cases(&learner.sent, body, &place, learner.order.count)
            raise SavedLearnerError.Damaged if any at in learner.sent.places where not (any one in learner.sent_order where one == at)
            try fill_rules(&learner.own, body, &place, learner.order.count)
            try fill_taken(&learner.taken, &learner.taken_order, body, &place, learner.order.count)
            try fill_cases(&learner.amended.rows, body, &place, learner.order.count)
            try LearnerRows::fill_numbers(&learner.amended.met, body, &place)
            try LearnerRows::fill_numbers(&learner.records, body, &place)
            raise SavedLearnerError.Damaged if learner.records.count % 2 != 0 or (any one in learner.records where one < 0) or place != body.len
            try PartLearning::regroup(&learner) else raise SavedLearnerError.Damaged
            move learner

        def saved_rules(kept: KeptRules&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] =
                empty: mutable darray[u8] = []
                LearnerBytes::with_numbers(LearnerBytes::with_number(empty, KeptFormat), kept.times[:])
            LearnerBytes::sealed(LearnerBytes::with_numbers(LearnerBytes::with_numbers(told, kept.asked[:]), kept.order[:]))

        def resumed_rules(image: view[u8]) -> KeptRules error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            raise SavedLearnerError.Damaged if (try LearnerBytes::number_at(body, &place)) != KeptFormat
            kept: mutable KeptRules = KeptParts::opened()
            try LearnerRows::fill_numbers(&kept.times, body, &place)
            try LearnerRows::fill_numbers(&kept.asked, body, &place)
            try LearnerRows::fill_numbers(&kept.order, body, &place)
            raise SavedLearnerError.Damaged if place != body.len or kept.asked.count != kept.times.count or (any times in kept.times where times < 1) or (any asked in kept.asked where asked < 0)
            raise SavedLearnerError.Damaged if not KeptParts::ordered(&kept)
            move kept
