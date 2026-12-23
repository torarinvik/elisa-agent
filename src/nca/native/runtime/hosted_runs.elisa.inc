"""
Running a plan for a host that keeps the messages (`message_host.elisa`).
"""
include "./executing.elisa.inc"
include "../public/message_host.elisa"

# Why a plan gave no message.
error HostedError:
    # The numbers of the plan do not belong together.
    Shape
    Calls
    Funds
    Unbound
    Abstained(expert: ExpertNumber)
    Failed(expert: ExpertNumber)
    # A message that the plan maps over is no sequence.
    Sequence(message: ValueNumber)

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

        # The host's numbers of the messages that the run names from `first` on.
        def messages(run: PlanRun&, first: usize, numbers: view[ValueNumber]) -> darray[ValueNumber] can[Memory.Allocate, Abort.Panic]:
            [numbers[number] for number in run.told[first:]]

        def invoked(run: PlanRun&, experts: view[ExpertNumber], numbers: view[ValueNumber]) -> ValueNumber error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            expert: ExpertNumber = experts[run.told[1]]
            inputs: darray[ValueNumber] = messages(run, 6, numbers)
            match MessageHost.invoke(expert, inputs[:]):
                Asked.Answered(message): message
                Asked.Abstained: raise HostedError.Abstained(expert)
                Asked.Failed: raise HostedError.Failed(expert)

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
            else:
                raise HostedError.Shape

        # What the run is told of a step: what is read of an element, or below nought where there was none.
        def outcome(run: PlanRun&, action: i64, message: ValueNumber?) -> i64 can[Abort.Panic]:
            return -1 if message == null
            run.told[4] if action == PlanRuns::Next else 0

    public:
        # The message that a run opened with `PlanRuns` ends with. The experts are the plan's, by their places in it, and the
        # host has these messages for its inputs. The run counts messages as they come; `numbers` has the host's of each.
        def followed(run: mutable PlanRun&, experts: view[ExpertNumber], given: view[ValueNumber]) -> ValueNumber error[HostedError] can[MessageHost, Memory.Allocate, Abort.Panic]:
            while action != PlanRuns::Done |run, action: i64 = try told(run, 0, 0), numbers: darray[ValueNumber] = given.clone()| -> numbers[run.told[1]]:
                action <- |run, numbers|
                    came: i64 = |numbers|
                        message: ValueNumber? = try done(run, experts, numbers[:], action)
                        if message is new:
                            numbers.push(new)
                        outcome(run, action, message)
                    try told(run, came, 0)
