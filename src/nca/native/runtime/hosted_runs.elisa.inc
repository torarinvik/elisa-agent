"""
Running a plan for a host that keeps the messages (`message_host.elisa`).
"""
include "./executing.elisa.inc"
include "../public/message_host.elisa"
include "./run_trails.elisa.inc"

# Why a plan gave no message.
error HostedError:
    # The numbers of the plan do not belong together.
    Shape
    Calls
    Funds
    # An expert that is a plan used up its own allowance, where the run's would have done: its place among the plan's.
    Limited(place: i64)
    Unbound
    Abstained(expert: ExpertNumber)
    Failed(expert: ExpertNumber)
    # An expert lacks what it needs to work out an answer.
    Untried(expert: ExpertNumber, shortage: Shortage)
    # An expert asked what it was not installed to ask.
    Undeclared(expert: ExpertNumber)
    # A library's call of a slot led to an expert of the program's own, whom nobody can ask there.
    Unserved(expert: ExpertNumber)
    # A message that the plan maps over is no sequence.
    Sequence(message: ValueNumber)

# Who answers for an expert of a plan.
const enum Answers of u8:
    # The host, through `MessageHost`.
    Host
    # Whoever follows the run, between two calls of `followed`.
    Follower
    # Nobody: it gives back the message that it is given, which then counts as one of its output's type.
    Input

# What a run wants of an expert that asks others in its course.
const enum HostedTurn of u8:
    None
    # Its question is to be answered.
    Question
    # The answer is there and is to be counted.
    Delivery
    # It is to go on with the answer.
    Resumption
    # The host may have a result of it.
    Lookup

# How far a run has come: what it wants next, the host's number of each message that it has counted, and where each came from.
struct Following:
    action: mutable i64
    numbers: mutable darray[ValueNumber]
    trail: mutable RunTrail

module HostedRuns:
    private:
        def refused(run: PlanRun&, reason: RunError) -> HostedError can[Abort.Panic]:
            match reason:
                RunError.Limited: HostedError.Limited(get PlanRuns::outermost(run) else panic("only an expert's own allowance is told apart"))
                RunError.Shape: HostedError.Shape
                RunError.Calls: HostedError.Calls
                RunError.Cost: HostedError.Funds
                RunError.Unbound: HostedError.Unbound

        # Has the run say what is next, now that it is told what came of the last.
        def told(run: mutable PlanRun&, first: i64, second: i64) -> i64 error[HostedError] can[Memory.Allocate, Abort.Panic]:
            catch PlanRuns::continued(run, first, second):
                _: run.told[0]
                error reason: raise refused(run, reason)

        # The host's numbers of the messages that the run names from `first` on.
        def messages(run: PlanRun&, first: usize, numbers: view[ValueNumber]) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            [numbers[number] for number in run.told[first:]]

        def invoked(run: PlanRun&, experts: view[ExpertNumber], numbers: view[ValueNumber]) -> ValueNumber error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            expert: ExpertNumber = experts[run.told[1]]
            inputs: darray[ValueNumber] = messages(run, 6, numbers)
            match MessageHost.invoke(expert, inputs[:]):
                Asked.Answered(message): message
                Asked.Abstained: raise HostedError.Abstained(responsible(run, experts, expert))
                Asked.Failed: raise HostedError.Failed(responsible(run, experts, expert))
                Asked.Untried(shortage): raise HostedError.Untried(responsible(run, experts, expert), shortage)

        # The next element, or null where there is none.
        def next_element(run: PlanRun&, numbers: view[ValueNumber]) -> ValueNumber? error[HostedError] can[MessageHost, Abort.Panic]:
            sequence: ValueNumber = numbers[run.told[2]]
            match MessageHost.element(sequence, run.told[3]):
                Element.Found(message): message
                Element.End: null
                Element.Malformed: raise HostedError.Sequence(sequence)

        def collected(run: PlanRun&, numbers: view[ValueNumber]) -> ValueNumber can[MessageHost, Memory.Allocate, Abort.Panic]:
            elements: darray[ValueNumber] = messages(run, 3, numbers)
            MessageHost.joined(elements[:])

        # Does what the run says, which is not that it is done, and gives the message that came of it, if one did.
        def done(run: PlanRun&, experts: view[ExpertNumber], numbers: view[ValueNumber], action: i64) -> ValueNumber? error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            if action == PlanRuns::Invoke:
                try invoked(run, experts, numbers)
            elif action == PlanRuns::Next:
                try next_element(run, numbers)
            elif action == PlanRuns::Collect:
                collected(run, numbers)
            elif action == PlanRuns::Shown:
                numbers[run.told[2]]
            else:
                raise HostedError.Shape

        # What the run is told of a step: what is read of an element, or below nought where there was none.
        def outcome(run: PlanRun&, action: i64, message: ValueNumber?) -> i64 can[Abort.Panic]:
            return -1 if message == null
            run.told[4] if action == PlanRuns::Next else 0

        # Tells the run what came of a step. An expert that asked others went by `heard`.
        def went_on(run: mutable PlanRun&, following: mutable Following&, message: ValueNumber?, heard: view[i64]) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            came: i64 = outcome(run, following.action, message)
            if message is new:
                following.numbers.push(new)
                if following.trail.kept:
                    noted(run, following, heard)
            following.action <- try told(run, came, 0)

        # Notes where the message of a step came from, for a run that keeps a trail.
        def noted(run: PlanRun&, following: mutable Following&, heard: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            if following.action == PlanRuns::Invoke:
                Trails::noted(&following.trail, TrailOrigin.Expert(run.told[1]), run.told[6:])
            elif following.action == PlanRuns::Look:
                Trails::noted(&following.trail, TrailOrigin.Expert(run.told[1]), run.told[4:])
            elif following.action == PlanRuns::Shown:
                Trails::noted(&following.trail, TrailOrigin.Expert(run.told[1]), run.bound[run.told[3]:run.told[3] + run.told[4]])
            elif following.action == PlanRuns::Next:
                Trails::noted(&following.trail, TrailOrigin.Element(run.told[3]), run.told[2:3])
            elif following.action == PlanRuns::Collect:
                # The sequence that was mapped over, and then what came of its elements.
                Trails::noted(&following.trail, TrailOrigin.Collected, run.told[2:])
            else:
                Trails::noted(&following.trail, TrailOrigin.Expert(run.told[1]), heard)

    public:
        # The expert of the plan itself that stands for this one, which may be asked within the plan that another expert is.
        def responsible(run: PlanRun&, experts: view[ExpertNumber], expert: ExpertNumber) -> ExpertNumber can[Abort.Panic]:
            experts[place] if PlanRuns::outermost(run) is place else expert

        # Begins to follow a run opened with `PlanRuns`, for whose inputs the host has these messages, and keeps a trail of where
        # messages come from if it is asked to. An error comes before any expert is asked.
        def begun(run: mutable PlanRun&, given: view[ValueNumber], trailed: bool = false) -> Following error[HostedError] can[Memory.Allocate, Abort.Panic]:
            action: i64 = try told(run, 0, 0)
            trail: RunTrail =
                started: mutable RunTrail = Trails::none(trailed)
                _ = |started|
                    nothing: i64[1] = [0]
                    Trails::all_noted(&started, given.len, TrailOrigin.Given, nothing[0:0])
                started
            Following{action: action, numbers: given.clone(), trail: trail}

        def has_ended(following: Following&) -> bool:
            following.action == PlanRuns::Done

        # The message that a run has ended with.
        def last(run: PlanRun&, following: Following&) -> ValueNumber can[Abort.Panic]:
            following.numbers[run.told[1]]

        # The run's own number of that message.
        def last_number(run: PlanRun&) -> i64 can[Abort.Panic]:
            run.told[1]

        # The place among the plan's experts of the one that the run wants asked, or null where it wants something else.
        def wanted(run: PlanRun&, following: Following&) -> i64? can[Abort.Panic]:
            run.told[1] if following.action == PlanRuns::Invoke else null

        # What the expert that the run wants asked is given.
        def inputs(run: PlanRun&, following: Following&) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            messages(run, 6, following.numbers[:])

        # The run's own numbers of the messages that the expert is given which the run wants asked, if a trail is kept.
        def trailed_inputs(run: PlanRun&, following: Following&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            run.told[6:].clone() if following.trail.kept else []

        # Goes on with what an expert answered that was asked outside of `followed`. If it asked others in its course, it went by
        # the messages `heard`.
        def answered(run: mutable PlanRun&, following: mutable Following&, message: ValueNumber, heard: view[i64]) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            try went_on(run, following, message, heard)

        # The place among the plan's experts of the one whose result the run looks for, and what it is given.
        def looked_for(run: PlanRun&) -> i64 can[Abort.Panic]:
            run.told[1]

        def looked_inputs(run: PlanRun&, following: Following&) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            messages(run, 4, following.numbers[:])

        # Goes on with a result that the host had, which costs nothing.
        def found(run: mutable PlanRun&, following: mutable Following&, message: ValueNumber) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            nothing: i64[1] = [0]
            following.numbers.push(message)
            if following.trail.kept:
                noted(run, following, nothing[0:0])
            following.action <- try told(run, 1, 0)

        def not_found(run: mutable PlanRun&, following: mutable Following&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            following.action <- try told(run, 0, 0)

        # What the run wants of an expert that asks in its course, or whose result it looks for.
        def turn(following: Following&) -> HostedTurn:
            if following.action == PlanRuns::Resolve:
                HostedTurn.Question
            elif following.action == PlanRuns::Deliver:
                HostedTurn.Delivery
            elif following.action == PlanRuns::Resume:
                HostedTurn.Resumption
            elif following.action == PlanRuns::Look:
                HostedTurn.Lookup
            else:
                HostedTurn.None

        # What an expert has heard, now that it is to go on: also the answer to its question, if there is one and a trail is kept.
        def with_answer(run: PlanRun&, following: Following&, heard: mutable darray[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            if following.trail.kept and run.told[4] >= 0:
                heard.push(run.told[4])
            heard

        # Goes on with a question that an expert asked instead of answering.
        def asked(run: mutable PlanRun&, following: mutable Following&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            following.action <- try told(run, 2, 0)

        # Has the question of the expert at a place answered by the plan that ends at a node, on these messages, which came from
        # what the expert had `heard`.
        def supplied(run: mutable PlanRun&, following: mutable Following&, node: i64, types: view[i64], given: view[ValueNumber], asker: i64, heard: view[i64]) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            catch PlanRuns::supplied_at(run, node, types):
                _: following.numbers.extend(given)
                error reason: raise refused(run, reason)
            Trails::all_noted(&following.trail, given.len, TrailOrigin.Question(asker), heard)
            following.action <- try told(run, 0, 0)

        # The answer to a question counts as a message of its own.
        def delivered(run: mutable PlanRun&, following: mutable Following&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            _ = |following|
                answer: ValueNumber = following.numbers[run.told[2]]
                following.numbers.push(answer)
            Trails::noted(&following.trail, TrailOrigin.Same(run.told[2]), run.told[2:3])
            following.action <- try told(run, 0, 0)

        # Lets the expert that asked last go on without an answer.
        def unanswered(run: mutable PlanRun&, following: mutable Following&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            following.action <- |run|
                catch PlanRuns::unanswered(run):
                    _: run.told[0]
                    error reason: raise refused(run, reason)

        # What answers the question of the expert that is to go on, or null where nobody did.
        def answer(run: PlanRun&, following: Following&) -> ValueNumber? can[Abort.Panic]:
            following.numbers[run.told[4]] if run.told[4] >= 0 else null

        # Follows a run to its end, or until it wants something of an expert that the follower answers for. `by` has a row for each of
        # the plan's experts.
        def followed(run: mutable PlanRun&, experts: view[ExpertNumber], by: view[Answers], following: mutable Following&) -> void error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            while not has_ended(following) and turn(following) == HostedTurn.None |run, following|:
                message: ValueNumber? =
                    asked: Answers = by[place] if wanted(run, following) is place else Answers.Host
                    return if asked == Answers.Follower
                    messages(run, 6, following.numbers[:])[0] if asked == Answers.Input else try done(run, experts, following.numbers[:], following.action)
                nothing: i64[1] = [0]
                try went_on(run, following, message, nothing[0:0])

        # The message that a run ends with, for which the follower has nothing to do.
        def message(run: mutable PlanRun&, experts: view[ExpertNumber], by: view[Answers], given: view[ValueNumber]) -> ValueNumber error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            following: mutable Following = try begun(run, given)
            _ = |run, following|
                try followed(run, experts, by, &following)
            last(run, &following)
