"""
Which argument of a rule uses which of the inputs a plan must use (THEORY §2.11, §20.8). The most
even assignments come first, those whose busiest argument uses the fewest, and among them the first
in the order of the arguments that inputs 0, 1, ... go to.
"""
include "std:collections.elisa"

# Input k goes to argument `choice[k]`, and no argument has more than `peak`.
struct AssignmentWalk:
    arguments: i64
    peak: mutable i64
    started: mutable bool
    choice: mutable darray[i64]

module Sharing:
    private:
        # How many of the inputs before `place` the argument has.
        def load(walk: AssignmentWalk&, place: usize, argument: i64) -> i64 can[Abort.Panic]:
            (count + 1 for other in walk.choice[0:place] if other == argument with count: i64 = 0)

        # The first argument from `least` on with room for input `place`, or -1.
        def with_room(walk: AssignmentWalk&, place: usize, least: i64) -> i64 can[Abort.Panic]:
            (argument if found < 0 and load(walk, place, argument) < walk.peak else found for argument in least..<walk.arguments with found: i64 = -1)

        # Gives the inputs from `first` on to the first arguments with room.
        def refilled(walk: mutable AssignmentWalk&, first: usize) -> void can[Abort.Panic]:
            for place in first..<walk.choice.count |walk|:
                walk.choice[place] <- with_room(walk, place, 0)

        # The last input that can go to a later argument with room, or -1.
        def last_movable(walk: AssignmentWalk&) -> i64 can[Abort.Panic]:
            (place if with_room(walk, place.usize(), walk.choice[place] + 1) >= 0 else last for place in 0..<walk.choice.count.i64() with last: i64 = -1)

        # Moves an input on to the next argument with room, and those after it back to the first.
        def moved(walk: mutable AssignmentWalk&, place: i64) -> bool can[Abort.Panic]:
            return false if place < 0
            walk.choice[place] <- with_room(walk, place.usize(), walk.choice[place] + 1)
            refilled(walk, place.usize() + 1)
            true

        def peaks(walk: AssignmentWalk&) -> bool can[Abort.Panic]:
            any argument in 0..<walk.arguments where load(walk, walk.choice.count, argument) == walk.peak

    public:
        def begun(inputs: usize, arguments: i64) -> AssignmentWalk can[Memory.Allocate, Abort.Panic]:
            AssignmentWalk{arguments: arguments, peak: (inputs.i64() + arguments - 1) / arguments if arguments > 0 else 0, started: false, choice: [0 for _ in 0..<inputs]}

        # Goes to the next assignment, at first to the first. False after the last.
        def advances(walk: mutable AssignmentWalk&) -> bool can[Abort.Panic]:
            if not walk.started:
                walk.started <- true
                refilled(walk, 0) if walk.arguments > 0
                return walk.choice.count == 0 or walk.arguments > 0
            while walk.peak <= walk.choice.count.i64() and walk.choice.count > 0 |walk| -> false:
                if not moved(walk, last_movable(walk)):
                    walk.peak <- walk.peak + 1
                    break if walk.peak > walk.choice.count.i64()
                    refilled(walk, 0)
                return true if peaks(walk)

        # Those of the ascending `inputs` that go to the argument.
        def share(walk: AssignmentWalk&, inputs: view[i64], argument: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires inputs.len == walk.choice.count
            [input for place, input in inputs.enumerate() if walk.choice[place] == argument]
