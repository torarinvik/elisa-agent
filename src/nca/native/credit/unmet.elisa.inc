"""
Which inputs to ask of the world: each time the one in which most is read that was never met (THEORY §82.6).

Readings are numbered from 0 on. A row of `readings` has those of an input, each once. `things` tells what each reading is
a reading of; where it is given, an input whose unmet readings are all of one thing is chosen before any other, so that
what the answer changes can be laid to that thing.
"""

struct InputReadings:
    readings: view[i64]
    ends: view[i64]
    things: view[i64]

module UnmetReadings:
    private:
        # Puts every input that is asked about one thing before all others.
        const OfOne: i64 = 1 << 40

        def row(inputs: InputReadings, input: i64) -> view[i64] can[Abort.Panic]:
            inputs.readings[(inputs.ends[input - 1] if input > 0 else 0):inputs.ends[input]]

        # Whether the unmet readings of an input are all of one thing.
        def of_one(inputs: InputReadings, met: view[bool], input: i64) -> bool can[Abort.Panic]:
            for reading in row(inputs, input) |thing: i64 = -1| -> true:
                continue if met[reading]
                return false if thing >= 0 and inputs.things[reading] != thing
                thing <- inputs.things[reading]

        # How much is unmet in an input, with those of one thing before the others; 0 where all is met.
        def worth(inputs: InputReadings, met: view[bool], input: i64) -> i64 can[Abort.Panic]:
            unmet: i64 = (count reading in row(inputs, input) where not met[reading]).i64()
            if unmet == 0:
                0
            else:
                unmet + (OfOne if inputs.things.len == 0 or of_one(inputs, met, input) else 0)

        # The first input of those worth most, or -1 where nothing is unmet. What was chosen has nothing unmet left.
        def best(inputs: InputReadings, met: view[bool]) -> i64 can[Abort.Panic]:
            for input in 0..<inputs.ends.len.i64() |best: i64 = -1, most: i64 = 0| -> best:
                value: i64 = worth(inputs, met, input)
                best <- input if value > most else best
                most <- value if value > most else most

    public:
        # Whether the numbers fit together, `met` having one entry for each reading.
        def fits(inputs: InputReadings, met: usize) -> bool can[Abort.Panic]:
            return false if inputs.things.len != 0 and inputs.things.len != met
            return false if (inputs.ends[inputs.ends.len - 1] if inputs.ends.len > 0 else 0) != inputs.readings.len.i64()
            return false if any input in 0..<inputs.ends.len where inputs.ends[input] < (inputs.ends[input - 1] if input > 0 else 0)
            return false if any thing in inputs.things where thing < 0
            not any reading in inputs.readings where reading < 0 or reading >= met.i64()

        # Chooses up to `most` inputs, and notes their readings as met.
        def chosen(inputs: InputReadings, met: mutable view[bool], most: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<most |met, chosen: darray[i64] = []| -> chosen:
                input: i64 = best(inputs, met)
                return chosen if input < 0
                chosen.push(input)
                for reading in row(inputs, input) |met|:
                    met[reading] <- true
