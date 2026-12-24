"""
What a gaze remembers as bytes, to be kept in a file and opened again (THEORY §54.7).

Eight bytes name the format and its version. Then come the number of axes, the counts and one table for each thing that is
remembered of the values, as its length and its values, all little-endian, and last the SHA-256 digest of what precedes it.
The scene stays with the caller, who opens it anew, and what the last frame showed is not kept.
"""
include "./gazing.elisa.inc"
include "../learning/learner_rows.elisa.inc"

module GazeImage:
    private:
        # "EGAZING" and the format's number.
        const Format: i64 = 0x0147_4E49_5A41_4745
        const SettingCount: usize = 7
        # No coordinate lies further from the scene's first position, and no block moved further.
        const Furthest: i64 = 1152921504606846976

        def headed(memory: GazeMemory&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            header: i64[SettingCount] = [Format, memory.axes.i64(), memory.counts.cursor, memory.counts.scattered, memory.counts.swept, memory.counts.frames, memory.counts.looks]
            for value in header |output: darray[u8] = []| -> output:
                output <- LearnerBytes::with_number(output, value)

        def with_marks(output: mutable darray[u8], marks: GazeMarks&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerRows::with_truths(LearnerRows::with_truths(LearnerRows::with_truths(output, marks.anchored[:]), marks.ignored[:]), marks.known[:])
            LearnerRows::with_truths(LearnerRows::with_truths(LearnerRows::with_truths(told, marks.doubted[:]), marks.strode[:]), marks.moving[:])

        def with_places(output: mutable darray[u8], places: GazePlaces&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            told: mutable darray[u8] = LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, places.corners[:]), places.origins[:])
            LearnerBytes::with_numbers(LearnerBytes::with_numbers(told, places.moves[:]), places.strides[:])

        def count_at(body: view[u8], place: mutable usize&) -> i64 error[SavedLearnerError] can[Abort.Panic]:
            number: i64 = try LearnerBytes::number_at(body, place)
            raise SavedLearnerError.Damaged if number < 0
            number

        def fill_marks(marks: mutable GazeMarks&, body: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_truths(&marks.anchored, body, place)
            try LearnerRows::fill_truths(&marks.ignored, body, place)
            try LearnerRows::fill_truths(&marks.known, body, place)
            try LearnerRows::fill_truths(&marks.doubted, body, place)
            try LearnerRows::fill_truths(&marks.strode, body, place)
            try LearnerRows::fill_truths(&marks.moving, body, place)

        # Fills a table with coordinates, none less than `least`.
        def fill_coordinates(table: mutable darray[i64]&, body: view[u8], place: mutable usize&, least: i64) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try LearnerRows::fill_numbers(table, body, place)
            raise SavedLearnerError.Damaged if any one in table where one < least or one > Furthest

        def fill_places(places: mutable GazePlaces&, body: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try fill_coordinates(&places.corners, body, place, -Furthest)
            try fill_coordinates(&places.origins, body, place, -Furthest)
            try fill_coordinates(&places.moves, body, place, -Furthest)
            try fill_coordinates(&places.strides, body, place, 0)

        # Whether every table has an entry for each value, or for each value and axis.
        def even(memory: GazeMemory&) -> bool:
            values, cells = (memory.sides.count, memory.places.corners.count)
            return false if memory.passed.count != values or memory.marks.anchored.count != values or memory.marks.ignored.count != values or memory.marks.known.count != values
            return false if memory.marks.doubted.count != values or memory.marks.strode.count != values or memory.marks.moving.count != values
            return false if memory.places.origins.count != cells or memory.places.moves.count != cells or memory.places.strides.count != cells
            cells == 0 if values == 0 else cells % values == 0 and cells / values == memory.axes

        # Whether a list has every value marked and no other, each once.
        def lists(values: view[i64], marked: view[bool]) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if values.len.i64() != (count one in marked where one)
            for value in values |met: mutable darray[bool] = [false for _ in marked]| -> true:
                return false if value < 0 or value >= marked.len.i64() or not marked[value] or met[value]
                met[value] <- true

        # Whether the lists name what the tables say, and only blocks that are looked for are known.
        def agrees(memory: GazeMemory&) -> bool can[Memory.Allocate, Abort.Panic]:
            _ =
                measured: darray[bool] = [side > 0 for side in memory.sides]
                return false if not lists(memory.sided[:], measured[:]) or not lists(memory.found[:], memory.marks.known[:])
            not any value in 0..<memory.sides.count where memory.marks.known[value] and (memory.marks.ignored[value] or not memory.marks.anchored[value])

        def fill(memory: mutable GazeMemory&, body: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            memory.counts.cursor <- try count_at(body, place)
            memory.counts.scattered <- try count_at(body, place)
            memory.counts.swept <- try count_at(body, place)
            memory.counts.frames <- try count_at(body, place)
            memory.counts.looks <- try count_at(body, place)
            try fill_marks(&memory.marks, body, place)
            try fill_places(&memory.places, body, place)
            try fill_coordinates(&memory.sides, body, place, 0)
            try fill_coordinates(&memory.passed, body, place, 0)
            try LearnerRows::fill_numbers(&memory.sided, body, place)
            try LearnerRows::fill_numbers(&memory.found, body, place)

    public:
        def saved(last: Gazed&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            measured: mutable darray[u8] =
                told: mutable darray[u8] = with_places(with_marks(headed(&last.kept), &last.kept.marks), &last.kept.places)
                LearnerBytes::with_numbers(LearnerBytes::with_numbers(told, last.kept.sides[:]), last.kept.passed[:])
            LearnerBytes::sealed(LearnerBytes::with_numbers(LearnerBytes::with_numbers(measured, last.kept.sided[:]), last.kept.found[:]))

        # What the gaze remembered whose image this is, with a frame that showed nothing. Refused as damaged unless every part
        # of it is whole.
        def resumed(image: view[u8]) -> Gazed error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            body: view[u8] = LearnerBytes::body(image)
            place: mutable usize = 0
            raise SavedLearnerError.Damaged if (try LearnerBytes::number_at(body, &place)) != Format
            last: mutable Gazed = GazeMemories::finished(&GazeMemories::empty((try count_at(body, &place)).usize()), &GazeMemories::no_frame())
            try fill(&last.kept, body, &place)
            raise SavedLearnerError.Damaged if place != body.len or not even(&last.kept) or not agrees(&last.kept)
            move last
