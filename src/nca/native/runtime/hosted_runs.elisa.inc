"""
Running a plan for a host that keeps the messages itself: values of its own types, bytes, or objects of another language. The
kernel knows a message by its number, in the order in which the host got them, those that the plan is given first. The host
keeps each new message under the next number.
"""
include "./executing.elisa.inc"
include "../public/dispatching.elisa"

# What came of asking an expert.
enum Asked:
    # The host kept its answer.
    Answered
    # The expert has no answer.
    Abstained
    Failed

# What came of asking for an element of a sequence.
enum Element:
    Kept
    # The sequence has no more.
    End
    # The message is no sequence.
    Malformed

effect MessageHost:
    # Runs the expert at this place among the plan's experts on these messages, and keeps the answer.
    def invoke(expert: i64, inputs: view[ValueNumber]) -> Asked
    # Keeps an element of a sequence, counted from nought, as a message of its own.
    def element(sequence: ValueNumber, place: i64) -> Element
    # Keeps the sequence that these messages make.
    def joined(elements: view[ValueNumber]) -> void

# Why a plan gave no message. An expert is the place among the plan's.
error HostedError:
    # The numbers of the plan do not belong together.
    Shape
    Calls
    Funds
    Unbound
    Abstained(expert: i64)
    Failed(expert: i64)
    # A message that the plan maps over is no sequence.
    Sequence(message: i64)

module HostedRuns:
    private:
        def refused(reason: RunError) -> HostedError:
            match reason:
                RunError.Shape: HostedError.Shape
                RunError.Calls: HostedError.Calls
                RunError.Cost: HostedError.Funds
                RunError.Unbound: HostedError.Unbound

        # Has the run say what is next, now that it is told what came of the last.
        def told(run: mutable PlanRun&, first: i64, second: i64) -> i64 error[HostedError] can[Memory.Allocate, Abort.Panic]:
            catch PlanRuns::continued(run, first, second):
                _: run.told[0]
                error reason: raise refused(reason)

        def messages(run: PlanRun&, first: usize) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            [ValueNumber{number: number} for number in run.told[first:]]

        def invoked(run: PlanRun&) -> i64 error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            expert: i64 = run.told[1]
            inputs: darray[ValueNumber] = messages(run, 6)
            match MessageHost.invoke(expert, inputs[:]):
                Asked.Answered: 0
                Asked.Abstained: raise HostedError.Abstained(expert)
                Asked.Failed: raise HostedError.Failed(expert)

        # What is read of the next element, or below nought where there is none.
        def next_element(run: PlanRun&) -> i64 error[HostedError] can[MessageHost, Abort.Panic]:
            sequence: i64 = run.told[2]
            match MessageHost.element(ValueNumber{number: sequence}, run.told[3]):
                Element.Kept: run.told[4]
                Element.End: -1
                Element.Malformed: raise HostedError.Sequence(sequence)

        def collected(run: PlanRun&) -> i64 can[MessageHost, Memory.Allocate, Abort.Panic]:
            _ =
                elements: darray[ValueNumber] = messages(run, 3)
                MessageHost.joined(elements[:])
            0

        # Does what the run says, which is not that it is done, and gives what came of it.
        def done(run: PlanRun&, action: i64) -> i64 error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            if action == PlanRuns::Invoke:
                try invoked(run)
            elif action == PlanRuns::Next:
                try next_element(run)
            elif action == PlanRuns::Collect:
                collected(run)
            else:
                raise HostedError.Shape

    public:
        # The message that a run opened with `PlanRuns` ends with.
        def followed(run: mutable PlanRun&) -> ValueNumber error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            while action != PlanRuns::Done |run, action: i64 = try told(run, 0, 0)| -> ValueNumber{number: run.told[1]}:
                action <- |run|
                    answer: i64 = try done(run, action)
                    try told(run, answer, 0)
