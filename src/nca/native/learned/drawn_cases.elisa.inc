"""
The cases that a decision about something learned draws from a stream, by the numbers that it gives them.
"""
include "../public/learned/learning_cases.elisa"

struct DrawnCases:
    values: view[u8]
    ends: view[i64]
    # How many values a case has, its answer included.
    arity: usize
    # The next case of the stream.
    next: mutable i64
    # The place in the stream of each case that was drawn.
    places: mutable darray[i64]

module CaseDraws:
    public:
        # Whether the values of these cases end one after another within their bytes and make whole cases.
        def sound(cases: LearningCases&, arity: usize) -> bool can[Abort.Panic]:
            return false if cases.ends.len % arity != 0 or cases.position < 0 or cases.position > (cases.ends.len / arity).i64()
            last: i64 =
                for end in cases.ends |before: i64 = 0| -> before:
                    return false if end < before
                    before <- end
            last == cases.values.len.i64()

        def begun(cases: LearningCases&, arity: usize) -> DrawnCases can[Memory.Allocate]:
            DrawnCases{values: cases.values, ends: cases.ends, arity: arity, next: cases.position, places: []}

        # Draws so many cases, or as many as there are, and says how many.
        def draw(drawn: mutable DrawnCases&, count: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            came: i64 = min(count, (drawn.ends.len / drawn.arity).i64() - drawn.next)
            for case in drawn.next..<drawn.next + came |drawn|:
                drawn.places.push(case)
            drawn.next <- drawn.next + came
            came

        # Lets go of all cases but the first so many.
        def keep(drawn: mutable DrawnCases&, count: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires count >= 0
            drawn.places.resize(count.usize())

        # The bytes of a drawn case's value, of which the last is the answer.
        def value[@storage](drawn: DrawnCases& @storage, case: i64, value: usize) -> view[u8] @storage can[Abort.Panic]:
            requires value < drawn.arity
            place: usize = drawn.places[case].usize() * drawn.arity + value
            drawn.values[(drawn.ends[place - 1] if place > 0 else 0):drawn.ends[place]]

        def same_bytes(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            left.len == right.len and all place in 0..<left.len where left[place] == right[place]
