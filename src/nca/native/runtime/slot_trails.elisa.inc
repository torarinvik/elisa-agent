"""
What was said on the way to a message, in a run that keeps a trail: also what filled the slots that its libraries called, which
runs of their own answered (`slot_calls.elisa.inc`).
"""
include "./hosted_runs.elisa.inc"

# Whoever keeps what was said gives each message a number, by which later ones name it as one that they came from.
effect SaidMessages:
    # The number of an input of the run, by its place.
    def given(place: i64, type_name: i64, bytes: view[u8]) -> i64
    # Keeps a message with the kernel's number of its type.
    def said(type_name: i64, origin: TrailOrigin, confidence: f64?, bytes: view[u8], parents: view[i64]) -> i64

struct FilledMessage:
    type_name: i64
    origin: TrailOrigin
    confidence: f64?
    # The message of the run around it that comes next.
    before: i64

# That an answer from a slot led to a message of the run around it, whose expert heard it behind its inputs.
struct FilledAnswer:
    message: i64
    answer: i64

# What was said in the slots that a run called, each message after those that it came from.
struct FilledSlots:
    messages: mutable darray[FilledMessage]
    # The messages that each came from: those here by their numbers, and message n of the run around them as -1 - n.
    parents: mutable NumberRows
    bytes: mutable darray[u8]
    ends: mutable darray[i64]
    answers: mutable darray[FilledAnswer]
    # What the library that is asked now was given and then told by its slots.
    heard: mutable darray[i64]

# The same for a run and for those that run now in slots within it, each in the one before. The memory is its own, since it grows
# while a library calls a slot. A run that comes later uses it again.
struct SlotRecord:
    memory: owned region
    levels: mutable darray[FilledSlots] @memory

module SlotTrails:
    public:
        def opened() -> SlotRecord can[Memory.Allocate]:
            region memory(4096)
            SlotRecord{memory: move memory, levels: []}

        def nothing() -> FilledSlots can[Memory.Allocate]:
            FilledSlots{messages: [], parents: Rows::empty(), bytes: [], ends: [], answers: [], heard: []}

        # Begins with a run that is within so many others.
        def entered(record: mutable SlotRecord&, level: usize) -> void can[Memory.Allocate, Abort.Panic]:
            requires level <= record.levels.count
            if level == record.levels.count:
                record.levels.push(nothing())
            else:
                cleared(record, level)

        # Begins with a library that is given these messages of its run.
        def asked(record: mutable SlotRecord&, level: usize, given: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            record.levels[level].heard.clear()
            record.levels[level].heard.extend([around(message) for message in given])

        # Notes that the library, which was given so many messages, answered with this message of its run.
        def answered(record: mutable SlotRecord&, level: usize, given: usize, message: i64) -> void can[Memory.Allocate, Abort.Panic]:
            record.levels[level].answers.extend([FilledAnswer{message: message, answer: answer} for answer in record.levels[level].heard[given:]])

        # The number here of a message of the run around the slots.
        def around(message: i64) -> i64:
            requires message >= 0
            -1 - message

        def kept(record: mutable SlotRecord&, level: usize, message: FilledMessage, bytes: view[u8], parents: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            record.levels[level].messages.push(message)
            record.levels[level].bytes.extend(bytes)
            record.levels[level].ends.push(record.levels[level].bytes.count.i64())
            Rows::add(&record.levels[level].parents, parents)
            record.levels[level].messages.count.i64() - 1

        # Notes what the library is told by a slot.
        def told_library(record: mutable SlotRecord&, level: usize, answer: i64) -> void can[Memory.Allocate]:
            record.levels[level].heard.push(answer)

        # Has every message that is new in a run kept, and gives the number of each. `bounds` says where the host's messages end
        # among `bytes`, and `confidences` how sure each message's expert was.
        def told(run: PlanRun&, following: Following&, filled: FilledSlots&, bytes: view[u8], bounds: view[i64], confidences: view[f64?]) -> darray[i64] can[SaidMessages, Memory.Allocate, Abort.Panic]:
            numbers, inner =
                for place, origin in following.trail.origins.enumerate() |numbers: darray[i64] = [], inner: darray[i64] = [], answer: usize = 0| -> (numbers, inner):
                    inner <- with_filled(filled, inner, numbers[:], place.i64())
                    number: i64 =
                        value: view[u8] =
                            message: i64 = following.numbers[place].number
                            bytes[bounds[message]:bounds[message + 1]]
                        match origin:
                            TrailOrigin.Given: SaidMessages.given(place.i64(), run.messages[place].kind, value)
                            TrailOrigin.Same(earlier): numbers[earlier]
                            _:
                                parents: mutable darray[i64] = [numbers[parent] for parent in Rows::row(&following.trail.parents, place.i64())]
                                while answer < filled.answers.count and filled.answers[answer].message == place.i64() |answer, parents|:
                                    parents.push(inner[filled.answers[answer].answer])
                                    answer <- answer + 1
                                SaidMessages.said(run.messages[place].kind, origin, confidences[place], value, parents[:])
                    numbers.push(number)
            # What was said in slots before the run stopped.
            _ = with_filled(filled, inner, numbers[:], numbers.count.i64())
            numbers

    private:
        def cleared(record: mutable SlotRecord&, level: usize) -> void can[Memory.Allocate, Abort.Panic]:
            record.levels[level].messages.clear()
            Rows::clear(&record.levels[level].parents)
            record.levels[level].bytes.clear()
            record.levels[level].ends.clear()
            record.levels[level].answers.clear()
            record.levels[level].heard.clear()

        # Has what was said in slots before a message kept, behind what `inner` numbers already.
        def with_filled(filled: FilledSlots&, inner: mutable darray[i64], numbers: view[i64], message: i64) -> darray[i64] can[SaidMessages, Memory.Allocate, Abort.Panic]:
            while inner.count < filled.messages.count and filled.messages[inner.count].before <= message |inner| -> inner:
                place: usize = inner.count
                said: FilledMessage = filled.messages[place]
                parents: darray[i64] = [(inner[parent] if parent >= 0 else numbers[-1 - parent]) for parent in Rows::row(&filled.parents, place.i64())]
                first: i64 = 0 if place == 0 else filled.ends[place - 1]
                inner.push(SaidMessages.said(said.type_name, said.origin, said.confidence, filled.bytes[first:filled.ends[place]], parents[:]))
