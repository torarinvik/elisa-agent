# Finite realizable learning over native hypotheses: a version space.
#
# Each hypothesis is a native expert. Fitting keeps those that answer every observed
# case with exactly its label; an abstention, an empty answer or one less sure than the
# confidence asked for, agrees with nothing. The kept hypotheses answer a new case only
# when every one of them answers it and with the same bytes, which is right whenever a
# true hypothesis is among them (`NCA.unanimous_answer_correct`); otherwise the case is
# refused. Choosing a question finds the case whose commonest answer the fewest kept
# hypotheses give, so that whatever its label is removes the most.

# A family of hypotheses: their libraries' paths, each ended by a zero byte, the most
# bytes of one answer and the least chance an answer needs to stand.
struct Hypotheses:
    paths: view[u8]
    ends: view[i64]
    capacity: i64
    confidence: f64

module VersionSpaces:
    public:
        # The hypothesis calls made, and the hypotheses kept or the cases answered.
        const Counters: usize = 2
        # No case splits the kept hypotheses further.
        const NoQuestion: i64 = -1
        # A kept hypothesis abstained on a candidate question.
        const Refused: i64 = -2

extend Native:
    private:
        # One hypothesis tried on the observations: the calls made, whether it agreed with all
        # of them and whether its answers kept their contract.
        struct Consistency:
            asked: i64
            agreed: bool
            sound: bool

        # The kept hypotheses asked one case: the length of their common answer, nought where
        # they do not all give one, the calls made and whether the answers kept their contract.
        struct Unanimity:
            length: i64
            asked: i64
            sound: bool

        # The kept hypotheses' answers to one case grouped by equal bytes: the size of the
        # largest group, the calls made, and whether one abstained or broke its contract.
        struct Grouping:
            largest: i64
            asked: i64
            refused: bool
            sound: bool

        # The length of a hypothesis's answer to a case: nought where it abstains, -1 where
        # the answer breaks its contract.
        def answer_length(expert: Loaded, input: view[u8], answer: mutable view[u8], confidence: f64) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires input.len > 0 and answer.len > 0
            reply: Reply = invoke(expert, input[0:0], input, answer, 0, answer.len, 0, 0)
            if reply.length < 0 or reply.length.usize() > answer.len:
                -1
            elif reply.confidence >= confidence:
                reply.length
            else:
                0

        def check_hypotheses(hypotheses: Hypotheses, kept: view[u8], counters: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if hypotheses.capacity <= 0 or not (hypotheses.confidence >= 0.0 and hypotheses.confidence <= 1.0)
            raise EpisodeError.InvalidContract if hypotheses.ends.len == 0 or kept.len != hypotheses.ends.len or counters != VersionSpaces::Counters
            raise EpisodeError.InvalidContract if any mark in kept where mark > 1

        # The libraries of the kept hypotheses, opened; Unavailable where one does not open.
        def kept_libraries(names: darray[cstr], kept: view[u8]) -> Libraries error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            libraries: Libraries =
                for index in 0..<kept.len |libraries: mutable Libraries = Libraries{names: names, steps: [null for _ in kept], judges: [null for _ in kept]}| -> libraries:
                    continue if kept[index] == 0
                    can Global{Read,Write}:
                        libraries <- with_step(libraries, index.i64())
            raise EpisodeError.Unavailable if any index in 0..<kept.len where kept[index] == 1 and libraries.steps[index] == null
            libraries

        def consistent(expert: Loaded, cases: LabelledCases, answer: mutable view[u8], confidence: f64) -> Consistency can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for case in 0..<cases.input_ends.len |answer, tried: mutable Consistency = Consistency{asked: 0, agreed: true, sound: true}| -> tried:
                tried <-
                    length: i64 = answer_length(expert, packed_piece(cases.inputs, cases.input_ends, case), answer, confidence)
                    Consistency{asked: tried.asked + 1, agreed: length > 0 and same_bytes(answer[0:length.usize()], packed_piece(cases.labels, cases.label_ends, case)), sound: length >= 0}
                break if not tried.agreed

        # Ask the kept hypotheses in order, the first into `common`, and stop at the first that
        # abstains or answers otherwise.
        def unanimous(libraries: Libraries&, kept: view[u8], input: view[u8], common: mutable view[u8], other: mutable view[u8], confidence: f64) -> Unanimity can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for index in 0..<kept.len |common, other, agreed: mutable Unanimity = Unanimity{length: -1, asked: 0, sound: true}| -> agreed:
                continue if kept[index] == 0
                if libraries.steps[index] is expert:
                    agreed <-
                        if agreed.length < 0:
                            length: i64 = answer_length(expert, input, common, confidence)
                            Unanimity{length: length if length > 0 else 0, asked: 1, sound: length >= 0}
                        else:
                            length: i64 = answer_length(expert, input, other, confidence)
                            Unanimity{length: agreed.length if length == agreed.length and same_bytes(other[0:agreed.length.usize()], common[0:agreed.length.usize()]) else 0, asked: agreed.asked + 1, sound: length >= 0}
                break if agreed.length == 0

        # The group of `answer` among the `groups` distinct answers held in `seen`, or `groups` for none.
        def group_of(answer: view[u8], seen: darray[u8]&, lengths: darray[i64]&, groups: usize, capacity: usize) -> usize can[Abort.Panic]:
            for group in 0..<groups |found: mutable usize = groups| -> found:
                found <- group if lengths[group] == answer.len.i64() and same_bytes(seen[group * capacity:group * capacity + answer.len], answer) else found
                break if found < groups

        def grouped(libraries: Libraries&, kept: view[u8], input: view[u8], capacity: usize, confidence: f64) -> Grouping can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for index in 0..<kept.len |seen: mutable darray[u8] = [0 for _ in 0..<kept.len * capacity], lengths: mutable darray[i64] = [0 for _ in kept], sizes: mutable darray[i64] = [0 for _ in kept], answer: mutable darray[u8] = [0 for _ in 0..<capacity], groups: mutable usize = 0, grouping: mutable Grouping = Grouping{largest: 0, asked: 0, refused: false, sound: true}| -> grouping:
                continue if kept[index] == 0
                if libraries.steps[index] is expert:
                    grouping <-
                        length: i64 = answer_length(expert, input, answer[0:capacity], confidence)
                        if length <= 0:
                            Grouping{largest: grouping.largest, asked: grouping.asked + 1, refused: length == 0, sound: length == 0}
                        else:
                            group: usize = group_of(answer[0:length.usize()], seen, lengths, groups, capacity)
                            if group == groups:
                                for place in 0..<length.usize() |seen|:
                                    seen[group * capacity + place] <- answer[place]
                                lengths[group] <- length
                                groups <- groups + 1
                            sizes[group] <- sizes[group] + 1
                            Grouping{largest: sizes[group] if sizes[group] > grouping.largest else grouping.largest, asked: grouping.asked + 1, refused: false, sound: true}
                break if grouping.refused or not grouping.sound

    public:
        # Keep, of the hypotheses marked in `kept`, those that agree with every observed case, and
        # return how many stay. `counters` receives the hypothesis calls made and that number.
        # `kept` changes only when the whole fit succeeds.
        def version_fit(hypotheses: Hypotheses, cases: LabelledCases, kept: mutable view[u8], counters: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try check_hypotheses(hypotheses, kept, counters.len)
            try check_packed(cases.inputs, cases.input_ends)
            try check_packed(cases.labels, cases.label_ends)
            raise EpisodeError.InvalidObservation if cases.label_ends.len != cases.input_ends.len or cases.input_ends.len == 0
            staying, asked, sound =
                libraries: Libraries = try kept_libraries(try library_names(hypotheses.paths, hypotheses.ends), kept) can Global{Read,Write}
                for index in 0..<kept.len |answer: mutable darray[u8] = [0 for _ in 0..<hypotheses.capacity], staying: mutable darray[u8] = [0 for _ in kept], asked: mutable i64 = 0, sound: mutable bool = true| -> (staying, asked, sound):
                    continue if kept[index] == 0
                    if libraries.steps[index] is expert:
                        tried: Consistency = consistent(expert, cases, answer[0:answer.count], hypotheses.confidence)
                        staying[index] <- 1 if tried.agreed else 0
                        asked, sound <- (asked + tried.asked, sound and tried.sound)
            try concluded(sound) can Global{Read,Write}
            for index in 0..<kept.len |kept|:
                kept[index] <- staying[index]
            row: i64[2] = [asked, (count + mark.i64() for mark in staying with count: i64 = 0)]
            counted(counters, row[0:2])
            row[1]

        # Answer each case with what all kept hypotheses say, written at `capacity` bytes a case in
        # `outputs` with its length in `lengths`, nought where they do not all say the same. Returns
        # the cases answered; `counters` receives the hypothesis calls made and that number.
        def version_predict(hypotheses: Hypotheses, kept: view[u8], inputs: view[u8], input_ends: view[i64], outputs: mutable view[u8], lengths: mutable view[i64], counters: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try check_hypotheses(hypotheses, kept, counters.len)
            try check_packed(inputs, input_ends)
            raise EpisodeError.InvalidContract if lengths.len != input_ends.len or outputs.len != input_ends.len * hypotheses.capacity.usize() or not (any mark in kept where mark == 1)
            answered, asked, sound =
                libraries: Libraries = try kept_libraries(try library_names(hypotheses.paths, hypotheses.ends), kept) can Global{Read,Write}
                for case in 0..<input_ends.len |outputs, lengths, other: mutable darray[u8] = [0 for _ in 0..<hypotheses.capacity], answered: mutable i64 = 0, asked: mutable i64 = 0, sound: mutable bool = true| -> (answered, asked, sound):
                    agreed: Unanimity = unanimous(libraries, kept, packed_piece(inputs, input_ends, case), outputs[case * hypotheses.capacity.usize():(case + 1) * hypotheses.capacity.usize()], other[0:other.count], hypotheses.confidence)
                    lengths[case] <- agreed.length
                    answered, asked, sound <- (answered + (1 if agreed.length > 0 else 0), asked + agreed.asked, sound and agreed.sound)
                    break if not sound
            try concluded(sound) can Global{Read,Write}
            row: i64[2] = [asked, answered]
            counted(counters, row[0:2])
            answered

        # The first case whose commonest answer the fewest kept hypotheses give, if fewer than all of
        # them; NoQuestion where none is, Refused where a kept hypothesis abstains on a case.
        # `counters` receives the hypothesis calls made and the size of that commonest group.
        def version_question(hypotheses: Hypotheses, kept: view[u8], inputs: view[u8], input_ends: view[i64], counters: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try check_hypotheses(hypotheses, kept, counters.len)
            try check_packed(inputs, input_ends)
            chosen, smallest, asked, refused, sound =
                libraries: Libraries = try kept_libraries(try library_names(hypotheses.paths, hypotheses.ends), kept) can Global{Read,Write}
                for case in 0..<input_ends.len |chosen: mutable i64 = VersionSpaces::NoQuestion, smallest: mutable i64 = (count + mark.i64() for mark in kept with count: i64 = 0), asked: mutable i64 = 0, refused: mutable bool = false, sound: mutable bool = true| -> (chosen, smallest, asked, refused, sound):
                    grouping: Grouping = grouped(libraries, kept, packed_piece(inputs, input_ends, case), hypotheses.capacity.usize(), hypotheses.confidence)
                    asked, refused, sound <- (asked + grouping.asked, grouping.refused, grouping.sound)
                    break if refused or not sound
                    chosen, smallest <- (case.i64(), grouping.largest) if grouping.largest < smallest else (chosen, smallest)
            try concluded(sound) can Global{Read,Write}
            row: i64[2] = [asked, smallest]
            counted(counters, row[0:2])
            VersionSpaces::Refused if refused else chosen
