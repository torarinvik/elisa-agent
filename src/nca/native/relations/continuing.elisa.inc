"""
What follows a line of values, from the line alone (THEORY §60.7, §60.8).

The steps between neighbours are a line one shorter, and the steps between those another, each taken in one of the
caller's ways. A line of steps is alike at a stride when each step is the same as the one that many before it, and is then
continued by the step a stride back, and each line above by the step so found. Values are the caller's and have numbers.
"""
include "./joining.elisa.inc"

effect LineCaller:
    # The step of a way from one value to the next, the place of the step in its line counted from 1: the number of a value,
    # -1 for none, or less to stop.
    def step(way: i64, first: i64, second: i64, place: i64) -> i64

    # The value that a step leads to from a value.
    def lead(way: i64, last: i64, by: i64, place: i64) -> i64

    # Whether two values are the same, 1 or 0, or less to stop.
    def alike(first: i64, second: i64) -> i64

# Lines of steps: their values, the line that each was stepped from or -1 and the way.
struct SteppedLines:
    values: mutable NumberRows
    above: mutable darray[i64]
    ways: mutable darray[i64]

# What was found to follow, by how many terms show it and at which stride.
struct FoundNext:
    terms: i64
    stride: i64
    value: i64

module Continuing:
    private:
        def told(answer: i64) -> i64 error[RelationError]:
            raise RelationError.Stopped if answer < 0
            answer

        # What follows the first line if a step follows this one.
        def unwound(lines: SteppedLines&, line: i64, step: i64) -> i64 error[RelationError] can[LineCaller, Abort.Panic]:
            while lines.above[at] >= 0 |at: i64 = line, by: i64 = step| -> by:
                above: i64 = lines.above[at]
                by <-
                    size: i64 = Rows::size(&lines.values, above)
                    try told(LineCaller.lead(lines.ways[at], Rows::at(&lines.values, above, size - 1), by, size))
                at <- above

        # Adds the steps of a line in one way. False where there is none, or some step is missing.
        def add_steps(lines: mutable SteppedLines&, above: i64, way: i64) -> bool error[RelationError] can[LineCaller, Memory.Allocate, Abort.Panic]:
            for place in 1..<Rows::size(&lines.values, above) |lines, whole: bool = true, first: usize = lines.values.values.count| -> (whole and lines.values.values.count > first):
                step: i64 = LineCaller.step(way, Rows::at(&lines.values, above, place - 1), Rows::at(&lines.values, above, place), place)
                raise RelationError.Stopped if step < -1
                whole <- whole and step >= 0
                lines.values.values.push(step)

        def settled(lines: mutable SteppedLines&, above: i64, way: i64) -> bool error[RelationError] can[LineCaller, Memory.Allocate, Abort.Panic]:
            first: usize = lines.values.values.count
            whole: bool = try add_steps(lines, above, way)
            settle(lines, above, way, first, whole)

        # Keeps the steps added from `first` on as a line, or takes them away again.
        def settle(lines: mutable SteppedLines&, above: i64, way: i64, first: usize, whole: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            if not whole:
                lines.values.values.resize(first)
                return false
            lines.values.ends.push(lines.values.values.count.i64())
            lines.above.push(above)
            lines.ways.push(way)
            true

        # Whether a line is alike at a stride.
        def repeats(lines: SteppedLines&, line: i64, stride: i64) -> bool error[RelationError] can[LineCaller, Abort.Panic]:
            for place in stride..<Rows::size(&lines.values, line):
                return false if (try told(LineCaller.alike(Rows::at(&lines.values, line, place), Rows::at(&lines.values, line, place - stride)))) == 0
            true

        # The best of what was found and what the last line shows, `depth` steppings from the first.
        def shown(lines: SteppedLines&, depth: i64, strides: i64, before: FoundNext) -> FoundNext error[RelationError] can[LineCaller, Abort.Panic]:
            line: i64 = lines.above.count.i64() - 1
            size: i64 = Rows::size(&lines.values, line)
            for stride in 1..<(strides if strides < size - 1 else size - 1) + 1 |found: FoundNext = before| -> found:
                alike: bool = try repeats(lines, line, stride)
                if alike and (found.value < 0 or depth + stride < found.terms or (depth + stride == found.terms and stride < found.stride)):
                    found <- FoundNext{terms: depth + stride, stride: stride, value: try unwound(lines, line, Rows::at(&lines.values, line, size - stride))}

        # Whether deeper lines may still show something by fewer terms.
        def open(found: FoundNext, depth: i64) -> bool:
            found.value < 0 or found.terms > depth + 2 or (found.terms == depth + 2 and found.stride > 1)

    public:
        # The number of the value that follows those from 0 to `count` - 1, or -1 where there is none.
        def continued(count: i64, ways: i64, strides: i64) -> i64 error[RelationError] can[LineCaller, Memory.Allocate, Abort.Panic]:
            raise RelationError.Malformed if count < 0 or ways < 0
            return -1 if count == 0
            lines: mutable SteppedLines = SteppedLines{values: NumberRows{values: [value for value in 0..<count], ends: [count]}, above: [-1], ways: [-1]}
            nothing: FoundNext = FoundNext{terms: 0, stride: 0, value: -1}
            while line < lines.above.count.i64() |lines, line: i64 = 0, depth: i64 = 0, level: i64 = 0, found: FoundNext = nothing, bottom: i64 = -1| -> (found.value if found.value >= 0 else bottom if bottom >= 0 else 0):
                if line == level:
                    break if not open(found, depth)
                    depth <- depth + 1
                    level <- lines.above.count.i64()
                for way in 0..<ways |lines, found, bottom|:
                    continue if not (try settled(&lines, line, way))
                    found <- try shown(&lines, depth, strides, found)
                    if bottom < 0 and Rows::size(&lines.values, lines.above.count.i64() - 1) == 1:
                        bottom <- try unwound(&lines, lines.above.count.i64() - 1, Rows::at(&lines.values, lines.above.count.i64() - 1, 0))
                line <- line + 1
