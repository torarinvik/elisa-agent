"""
Running a plan whose experts the host asks (THEORY §20, §31.6; lean/NCA/Execution): which expert is asked next and with
what, which arguments nobody reads, which questions of experts are answered, for whom, and what may still be spent.

The host keeps what flows between the experts. Here a value, called a message, is a number in the order in which the host
got it, and a demand is a number the host gives: 0 for everything, 1 for nothing. The run tells the host one thing to do
after another, and is told what came of it.
"""
include "../public/allowance.elisa"
include "./run_watches.elisa.inc"

const enum PlanKind of u8:
    Given
    Map
    Apply

struct PlanNode:
    kind: PlanKind
    # The number of its output's type.
    output: i64
    # An input's place, or -1 where only the type counts; the type of a map's elements; the expert that is applied.
    detail: i64
    # Its children among the links: a map's source and body, or the arguments and then the plans that fill the slots.
    first: i64
    arguments: i64
    slots: i64

struct PlanExpert:
    cost: f64
    # Whether it says what it reads of each argument, and whether an open question among them matters to it.
    reads: bool
    weighs: bool
    # The node that ends the plan which runs in its place, or -1, and what that run may spend at most, if that is limited.
    inside: i64
    allowed: mutable Allowance?
    # The place of the slot whose filling it runs, of the expert that is a plan and has this one in it, or -1.
    slot: mutable i64

struct RunMessage:
    kind: i64
    # Where an expert asked a question instead of answering: that expert, the experts it was asked for, and whether it
    # has an answer of its own. The expert is -1 for a value.
    asker: i64
    chain: i64
    provisional: bool

# The experts whose questions led here, the last first.
struct ChainLink:
    expert: i64
    before: i64

# The plans that fill the slots of an expert which is a plan: where they stand among the links, how many they are, and the
# number of the fillings around them, on which they may call themselves, or -1.
struct RunFillings:
    first: i64
    count: i64
    around: i64

# What a part of a plan runs with: its inputs among the bound messages, the experts it runs for, the number of the fillings
# that it may call or -1, what is read of its output and what a decision rests on, and whether the host checks each expert
# before its arguments are found.
struct RunScope:
    first: i64
    count: i64
    chain: i64
    fillings: i64
    demand: i64
    decision: i64
    checked: bool

const enum TaskStep of u8:
    # A node that was not looked at yet.
    Visit
    # An application: finding its arguments, told what is read of one, settling open questions among them, told whether
    # one matters, given its answer, asking the host for a kept result, invoking, and a question served in its course.
    Arguments
    Reading
    Settling
    Weighing
    Settled
    Looking
    Invoking
    Resuming
    # A map: its source is there, told the next element, and the body's result is there.
    Sourced
    Element
    Mapped
    # A question: to be put to the host, waiting for the plan that answers it, and answered.
    Asking
    Waiting
    Answered
    # The end of a run or of a slot's call.
    Ending
    # The end of a plan that ran in the place of an expert within an allowance.
    Limited

struct RunTask:
    step: TaskStep
    node: i64
    scope: RunScope
    # The argument, element or message it is at.
    place: i64
    # Where its values begin among all.
    base: usize

struct RunSpending:
    calls: mutable i64
    # What may still be paid, which is infinite where nothing limits it.
    funds: mutable f64
    # What the experts asked cost.
    paid: mutable f64

# What may still be spent in the course of one expert that is a plan.
struct RunLimit:
    expert: i64
    calls: mutable i64
    funds: mutable f64

error RunError:
    # Numbers that do not belong together, or an answer that nothing waited for.
    Shape
    # No invocation is left.
    Calls
    # What is left does not pay for the expert.
    Cost
    # The allowance of the run would do, but an expert that is a plan has used up its own.
    Limited
    # The plan reads an input that is not there.
    Unbound

struct PlanRun:
    nodes: mutable darray[PlanNode]
    links: mutable darray[i64]
    experts: mutable darray[PlanExpert]
    messages: mutable darray[RunMessage]
    bound: mutable darray[i64]
    chains: mutable darray[ChainLink]
    fillings: mutable darray[RunFillings]
    tasks: mutable darray[RunTask]
    values: mutable darray[i64]
    spending: mutable RunSpending
    # The experts that are plans, with an allowance each, whose plans are running, the innermost last.
    limits: mutable darray[RunLimit]
    watch: mutable RunWatch
    # Whether the host keeps results of experts.
    cached: bool
    # What the host is told: an action and its numbers. The array is filled again each time.
    told: mutable darray[i64]

# The columns in which a host describes a plan. A node has six numbers: its kind, output type, detail, first link,
# arguments and slots. An expert has two: 1 if it says what it reads plus 2 if it weighs questions, and the node inside.
struct PlanColumns:
    nodes: view[i64]
    links: view[i64]
    experts: view[i64]
    costs: view[f64]

module PlanRuns:
    private:
        const Everything: i64 = 0
        const Nothing: i64 = 1
        const NodeColumns: usize = 6
        const ExpertColumns: usize = 2

        def tell(run: mutable PlanRun&, action: i64, numbers: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            run.told.clear()
            run.told.push(action)
            run.told.extend(numbers)
            true

        def top(run: PlanRun&) -> RunTask can[Abort.Panic]:
            run.tasks[run.tasks.count - 1]

        def moved(run: mutable PlanRun&, step: TaskStep, place: i64) -> void can[Abort.Panic]:
            task: RunTask = top(run)
            run.tasks[run.tasks.count - 1] <- RunTask{step: step, node: task.node, scope: task.scope, place: place, base: task.base}

        # A new last task, a message that ends the last one, and a question to answer all leave the host nothing to do yet.
        def begun(run: mutable PlanRun&, step: TaskStep, node: i64, scope: RunScope, place: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            run.tasks.push(RunTask{step: step, node: node, scope: scope, place: place, base: run.values.count})
            false

        # A message the host has got or is about to get.
        def arrived(run: mutable PlanRun&, kind: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            run.messages.push(RunMessage{kind: kind, asker: -1, chain: -1, provisional: false})
            run.messages.count.i64() - 1

        def finished(run: mutable PlanRun&, message: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            run.values.resize(top(run).base)
            _ = run.tasks.pop()
            run.values.push(message)
            false

        def is_question(run: PlanRun&, message: i64) -> bool can[Abort.Panic]:
            run.messages[message].asker >= 0

        def taken(run: mutable PlanRun&) -> i64 can[Memory.Allocate, Abort.Panic]:
            message: i64 = run.values[run.values.count - 1]
            _ = run.values.pop()
            message

        # Take the last value away and have the question it is answered in its place.
        def served(run: mutable PlanRun&, scope: RunScope) -> bool can[Memory.Allocate, Abort.Panic]:
            begun(run, TaskStep.Asking, -1, scope, taken(run))

        def last_is_question(run: PlanRun&) -> bool can[Abort.Panic]:
            is_question(run, run.values[run.values.count - 1])

        def input_of(run: PlanRun&, node: PlanNode, scope: RunScope) -> i64 error[RunError] can[Abort.Panic]:
            return run.bound[scope.first + node.detail] if node.detail >= 0 and node.detail < scope.count and run.messages[run.bound[scope.first + node.detail]].kind == node.output
            for place in scope.first..<(scope.first + scope.count):
                return run.bound[place] if run.messages[run.bound[place]].kind == node.output
            raise RunError.Unbound

        def reading(scope: RunScope, demand: i64, decision: i64) -> RunScope:
            RunScope{first: scope.first, count: scope.count, chain: scope.chain, fillings: scope.fillings, demand: demand, decision: decision, checked: scope.checked}

        def visit(run: mutable PlanRun&, task: RunTask) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            node: PlanNode = run.nodes[task.node]
            match node.kind:
                PlanKind.Given:
                    finished(run, try input_of(run, node, task.scope))
                PlanKind.Map:
                    moved(run, TaskStep.Sourced, 0)
                    begun(run, TaskStep.Visit, run.links[node.first], reading(task.scope, Everything, Everything), 0)
                PlanKind.Apply:
                    moved(run, TaskStep.Arguments, 0)
                    task.scope.checked and tell(run, Check, [node.detail][:])

        # A part whose output nobody reads is not run: the host puts an empty message in its place.
        def unread(run: mutable PlanRun&, node: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            run.values.push(arrived(run, run.nodes[node].output))
            tell(run, Unread, [node][:])

        def arguments(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            node: PlanNode = run.nodes[task.node]
            if task.place == node.arguments:
                if run.experts[node.detail].weighs:
                    # What it is given, before any question among it is answered.
                    for place in 0..<node.arguments |run|:
                        run.values.push(run.values[task.base.i64() + place])
                moved(run, TaskStep.Settling, 0)
                false
            elif run.experts[node.detail].reads:
                moved(run, TaskStep.Reading, task.place)
                tell(run, Read, [node.detail, task.place, task.scope.demand, task.scope.decision][:])
            else:
                moved(run, TaskStep.Arguments, task.place + 1)
                begun(run, TaskStep.Visit, run.links[node.first + task.place], reading(task.scope, Everything, Everything), 0)

        def read(run: mutable PlanRun&, task: RunTask, demand: i64, decision: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            argument: i64 = run.links[run.nodes[task.node].first + task.place]
            moved(run, TaskStep.Arguments, task.place + 1)
            return unread(run, argument) if demand == Nothing
            begun(run, TaskStep.Visit, argument, reading(task.scope, demand, decision), 0)

        # The next open question among an expert's arguments: whether it matters is the expert's to say, if it can.
        def settling(run: mutable PlanRun&, task: RunTask) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            place: i64 = next_question(run, task)
            return try ready(run, task) if place < 0
            expert: i64 = run.nodes[task.node].detail
            return answered_for(run, task, place) if not (run.experts[expert].weighs and run.messages[run.values[task.base.i64() + place]].provisional)
            moved(run, TaskStep.Weighing, place)
            count: usize = run.nodes[task.node].arguments.usize()
            tell(run, Weigh, [expert, place][:]) and appended(run, task.base + count, count)

        def next_question(run: PlanRun&, task: RunTask) -> i64 can[Abort.Panic]:
            for place in task.place..<run.nodes[task.node].arguments:
                return place if is_question(run, run.values[task.base.i64() + place])
            -1

        # Tell the host COUNT of the values too, from FIRST on.
        def appended(run: mutable PlanRun&, first: usize, count: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            run.told.extend(run.values[first:first + count])
            true

        def answered_for(run: mutable PlanRun&, task: RunTask, place: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            moved(run, TaskStep.Settled, place)
            begun(run, TaskStep.Asking, -1, task.scope, run.values[task.base.i64() + place])

        def weighed(run: mutable PlanRun&, task: RunTask, matters: bool) -> bool can[Memory.Allocate, Abort.Panic]:
            return answered_for(run, task, task.place) if matters
            question: i64 = run.values[task.base.i64() + task.place]
            run.values[task.base.i64() + task.place] <- arrived(run, run.messages[question].kind)
            moved(run, TaskStep.Settling, task.place + 1)
            tell(run, Skip, [question][:])

        def settled(run: mutable PlanRun&, task: RunTask) -> bool can[Abort.Panic]:
            run.values[task.base.i64() + task.place] <- taken(run)
            moved(run, TaskStep.Settling, task.place + 1)
            false

        # All arguments are values.
        def ready(run: mutable PlanRun&, task: RunTask) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            node: PlanNode = run.nodes[task.node]
            run.values.resize(task.base + node.arguments.usize())
            return opened_up(run, task, run.experts[node.detail].inside, fillings_of(run, node, task.scope)) if run.experts[node.detail].inside >= 0
            return try filled(run, task, run.experts[node.detail].slot) if run.experts[node.detail].slot >= 0
            return try invoked(run, task) if not run.cached or node.slots > 0
            moved(run, TaskStep.Looking, 0)
            tell(run, Look, [node.detail, task.node, task.scope.decision][:]) and appended(run, task.base, node.arguments.usize())

        # What fills the slots of an expert that is applied.
        def fillings_of(run: mutable PlanRun&, node: PlanNode, scope: RunScope) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if node.slots == 0
            run.fillings.push(RunFillings{first: node.first + node.arguments, count: node.slots, around: scope.fillings})
            run.fillings.count.i64() - 1

        # Calls a slot of the plan around: its filling runs in the place of the application, on the arguments, with what the
        # filling may call where it stands.
        def filled(run: mutable PlanRun&, task: RunTask, slot: i64) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            raise RunError.Unbound if task.scope.fillings < 0 or slot >= run.fillings[task.scope.fillings].count
            around: RunFillings = run.fillings[task.scope.fillings]
            opened_up(run, task, run.links[around.first + slot], around.around)

        # A plan runs in the place of an application, on the arguments, and may call these fillings.
        def opened_up(run: mutable PlanRun&, task: RunTask, inside: i64, fillings: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            first: i64 = run.bound.count.i64()
            run.bound.extend(run.values[task.base:])
            run.values.resize(task.base)
            if run.experts[run.nodes[task.node].detail].allowed is allowed:
                run.limits.push(RunLimit{expert: run.nodes[task.node].detail, calls: calls_of(allowed), funds: funds_of(allowed)})
                moved(run, TaskStep.Limited, first)
            else:
                _ = run.tasks.pop()
            begun(run, TaskStep.Visit, inside, RunScope{first: first, count: run.bound.count.i64() - first, chain: task.scope.chain, fillings: fillings, demand: task.scope.demand, decision: task.scope.decision, checked: task.scope.checked}, 0)

        def calls_of(allowed: Allowance) -> i64:
            get allowed.calls else 9223372036854775807

        def funds_of(allowed: Allowance) -> f64:
            get allowed.funds else 1.0 / 0.0

        # The end of a plan that ran within an allowance: its message is the expert's.
        def unlimited(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = run.limits.pop()
            message: i64 = taken(run)
            if run.nodes[task.node].detail == run.watch.expert:
                RunWatches::answered(&run.watch, run.bound[task.place:task.place + run.nodes[task.node].arguments], message)
            finished(run, message)

        def spend(run: mutable PlanRun&, cost: f64) -> void error[RunError] can[Abort.Panic]:
            raise RunError.Cost if cost > run.spending.funds
            raise RunError.Calls if run.spending.calls == 0
            raise RunError.Limited if any limit in run.limits where cost > limit.funds or limit.calls == 0
            run.spending.funds <- run.spending.funds - cost
            run.spending.paid <- run.spending.paid + cost
            run.spending.calls <- run.spending.calls - 1
            for place in 0..<run.limits.count |run|:
                run.limits[place].funds <- run.limits[place].funds - cost
                run.limits[place].calls <- run.limits[place].calls - 1

        def invoked(run: mutable PlanRun&, task: RunTask) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            node: PlanNode = run.nodes[task.node]
            try spend(run, run.experts[node.detail].cost)
            moved(run, TaskStep.Invoking, 0)
            tell(run, Invoke, [node.detail, task.node, task.scope.chain, task.scope.demand, task.scope.decision][:]) and appended(run, task.base, node.arguments.usize())

        # What came of an invocation: an answer, a question in place of one, or a question in its course.
        def replied(run: mutable PlanRun&, task: RunTask, outcome: i64, provisional: bool) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            node: PlanNode = run.nodes[task.node]
            return answered_with(run, task, arrived(run, node.output)) if outcome == 0
            raise RunError.Shape if outcome != 1 and outcome != 2
            if outcome == 1:
                run.messages.push(RunMessage{kind: node.output, asker: node.detail, chain: task.scope.chain, provisional: provisional})
                finished(run, run.messages.count.i64() - 1)
            else:
                moved(run, TaskStep.Resuming, 0)
                begun(run, TaskStep.Asking, task.node, task.scope, -1)

        def answered_with(run: mutable PlanRun&, task: RunTask, message: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            if run.nodes[task.node].detail == run.watch.expert:
                RunWatches::answered(&run.watch, run.values[task.base:task.base + run.nodes[task.node].arguments.usize()], message)
            finished(run, message)

        def looked(run: mutable PlanRun&, task: RunTask, found: bool) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            return try invoked(run, task) if not found
            try replied(run, task, 0, false)

        def resumed(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            message: i64 = taken(run)
            moved(run, TaskStep.Invoking, 0)
            tell(run, Resume, [run.nodes[task.node].detail, task.node, task.scope.decision, message][:]) and appended(run, task.base, run.nodes[task.node].arguments.usize())

        def sourced(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            return served(run, task.scope) if last_is_question(run)
            next_element(run, task, 0)

        def next_element(run: mutable PlanRun&, task: RunTask, place: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            moved(run, TaskStep.Element, place)
            tell(run, Next, [task.node, run.values[task.base], place, task.scope.demand, task.scope.decision][:])

        # The host gave the element at hand, with what is read of its result, or said that there is none.
        def element(run: mutable PlanRun&, task: RunTask, demand: i64, decision: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return collected(run, task) if demand < 0
            given: i64 = arrived(run, run.nodes[task.node].detail)
            moved(run, TaskStep.Mapped, task.place)
            return unread(run, body_of(run, task)) if demand == Nothing
            begun(run, TaskStep.Visit, body_of(run, task), alone(run, task.scope, given, demand, decision), 0)

        def body_of(run: PlanRun&, task: RunTask) -> i64 can[Abort.Panic]:
            run.links[run.nodes[task.node].first + 1]

        # What a map's body runs with: the one element.
        def alone(run: mutable PlanRun&, outer: RunScope, given: i64, demand: i64, decision: i64) -> RunScope can[Memory.Allocate, Abort.Panic]:
            run.bound.push(given)
            RunScope{first: run.bound.count.i64() - 1, count: 1, chain: outer.chain, fillings: outer.fillings, demand: demand, decision: decision, checked: outer.checked}

        # The map ends: its source and the results of all elements, in their order, make the last message.
        def collected(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = tell(run, Collect, [task.node][:]) and appended(run, task.base, run.values.count - task.base)
            not finished(run, arrived(run, run.nodes[task.node].output))

        def mapped(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            return served(run, task.scope) if last_is_question(run)
            next_element(run, task, task.place + 1)

        # Put a question to the host, with the experts it is asked for, the last of them first.
        def asking(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            asker, before = (run.nodes[task.node].detail, task.scope.chain) if task.place < 0 else (run.messages[task.place].asker, run.messages[task.place].chain)
            run.chains.push(ChainLink{expert: asker, before: before})
            moved(run, TaskStep.Waiting, task.place)
            tell(run, Resolve, [task.place][:]) and chained(run, run.chains.count.i64() - 1)

        def chained(run: mutable PlanRun&, chain: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            while link >= 0 |run, link: i64 = chain|:
                run.told.push(run.chains[link].expert)
                link <- run.chains[link].before
            true

        def answered(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            return served(run, task.scope) if last_is_question(run)
            answer: i64 = run.values[run.values.count - 1]
            not finished(run, arrived(run, run.messages[task.place].kind if task.place >= 0 else -1)) and tell(run, Deliver, [task.place, answer][:])

        def ending(run: mutable PlanRun&, task: RunTask) -> bool can[Memory.Allocate, Abort.Panic]:
            return served(run, task.scope) if last_is_question(run)
            message: i64 = run.values[run.values.count - 1]
            run.values.resize(task.base)
            _ = run.tasks.pop()
            tell(run, Done, [message][:])

        # Go on with the last task. Gives whether the host has something to do.
        def went(run: mutable PlanRun&, first: i64, second: i64) -> bool error[RunError] can[Memory.Allocate, Abort.Panic]:
            task: RunTask = top(run)
            match task.step:
                TaskStep.Visit: try visit(run, task)
                TaskStep.Arguments: arguments(run, task)
                TaskStep.Reading: read(run, task, first, second)
                TaskStep.Settling: try settling(run, task)
                TaskStep.Weighing: weighed(run, task, first != 0)
                TaskStep.Settled: settled(run, task)
                TaskStep.Looking: try looked(run, task, first != 0)
                TaskStep.Invoking: try replied(run, task, first, second != 0)
                TaskStep.Resuming: resumed(run, task)
                TaskStep.Sourced: sourced(run, task)
                TaskStep.Element: element(run, task, first, second)
                TaskStep.Mapped: mapped(run, task)
                TaskStep.Asking: asking(run, task)
                TaskStep.Waiting: raise RunError.Shape
                TaskStep.Answered: answered(run, task)
                TaskStep.Ending: ending(run, task)
                TaskStep.Limited: unlimited(run, task)

        def fits(columns: PlanColumns, root: i64, links: i64, nodes: i64) -> bool can[Abort.Panic]:
            return false if columns.nodes.len % NodeColumns != 0 or columns.experts.len != ExpertColumns * columns.costs.len or root < 0 or root >= nodes
            return false if any link in columns.links where link < 0 or link >= nodes
            return false if any place in 0..<columns.costs.len where columns.experts[ExpertColumns * place + 1] < -1 or columns.experts[ExpertColumns * place + 1] >= nodes or not (columns.costs[place] >= 0.0)
            all place in 0..<nodes.usize() where node_fits(columns.nodes[NodeColumns * place:NodeColumns * (place + 1)], links, columns.costs.len.i64())

        def node_fits(node: view[i64], links: i64, experts: i64) -> bool can[Abort.Panic]:
            return false if node[0] < 0 or node[0] > 2 or node[3] < 0 or node[4] < 0 or node[5] < 0 or node[4] > links or node[5] > links or node[3] > links - node[4] - node[5]
            return node[4] == 2 and node[5] == 0 if node[0] == 1
            node[0] == 0 or (node[2] >= 0 and node[2] < experts)

        def kind_of(number: i64) -> PlanKind:
            PlanKind.Given if number == 0 else (PlanKind.Map if number == 1 else PlanKind.Apply)

        # Put a plan's nodes behind those that are there. Gives the number of its first node.
        def installed(run: mutable PlanRun&, columns: PlanColumns) -> i64 can[Memory.Allocate, Abort.Panic]:
            node: i64 = run.nodes.count.i64()
            add_nodes(run, columns.nodes, run.links.count.i64(), run.experts.count.i64())
            run.links.extend([child + node for child in columns.links])
            for place, cost in columns.costs.enumerate() |run|:
                inside: i64 = columns.experts[ExpertColumns * place + 1]
                run.experts.push(PlanExpert{cost: cost, reads: columns.experts[ExpertColumns * place] % 2 != 0, weighs: columns.experts[ExpertColumns * place] / 2 % 2 != 0, inside: inside + node if inside >= 0 else -1, allowed: null, slot: -1})
            node

        def add_nodes(run: mutable PlanRun&, columns: view[i64], link: i64, expert: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for place in 0..<(columns.len / NodeColumns) |run|:
                row: view[i64] = columns[NodeColumns * place:NodeColumns * (place + 1)]
                run.nodes.push(PlanNode{kind: kind_of(row[0]), output: row[1], detail: row[2] + expert if row[0] == 2 else row[2], first: row[3] + link, arguments: row[4], slots: row[5]})

        # Bind messages of these types, which the host has got, as a part's inputs.
        def with_inputs(run: mutable PlanRun&, kinds: view[i64], chain: i64, fillings: i64, demand: i64, checked: bool) -> RunScope can[Memory.Allocate, Abort.Panic]:
            first: i64 = run.bound.count.i64()
            for kind in kinds |run|:
                run.bound.push(arrived(run, kind))
            RunScope{first: first, count: kinds.len.i64(), chain: chain, fillings: fillings, demand: demand, decision: Everything, checked: checked}

    public:
        # What the host is told to do. Those of the first group answer nothing.
        const Check: i64 = 0
        const Unread: i64 = 1
        const Skip: i64 = 2
        const Collect: i64 = 3
        const Deliver: i64 = 4
        const Done: i64 = 5
        const Read: i64 = 6
        const Weigh: i64 = 7
        const Look: i64 = 8
        const Invoke: i64 = 9
        const Resume: i64 = 10
        const Next: i64 = 11
        const Resolve: i64 = 12

        def empty(allowed: Allowance, cached: bool) -> PlanRun error[RunError] can[Memory.Allocate]:
            raise RunError.Shape if not Spending::sound(allowed)
            PlanRun{nodes: [], links: [], experts: [], messages: [], bound: [], chains: [], fillings: [], tasks: [], values: [], spending: RunSpending{calls: calls_of(allowed), funds: funds_of(allowed), paid: 0.0}, limits: [], watch: RunWatches::of(-1), cached: cached, told: []}

        # Begin the run of a plan that ends at ROOT on inputs of these types, the first messages the host has.
        def opened(run: mutable PlanRun&, columns: PlanColumns, root: i64, kinds: view[i64], checked: bool) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            raise RunError.Shape if run.nodes.count > 0 or not fits(columns, root, columns.links.len.i64(), (columns.nodes.len / NodeColumns).i64())
            _ = installed(run, columns)
            inputs: RunScope = with_inputs(run, kinds, -1, -1, Everything, checked)
            _ = begun(run, TaskStep.Ending, -1, inputs, 0)
            _ = begun(run, TaskStep.Visit, root, inputs, 0)

        # Lets the plan that runs in the place of an expert spend no more than this, each time.
        def limited(run: mutable PlanRun&, expert: i64, allowed: Allowance) -> void error[RunError] can[Abort.Panic]:
            raise RunError.Shape if expert < 0 or expert >= run.experts.count.i64() or run.experts[expert].inside < 0 or not Spending::sound(allowed)
            run.experts[expert].allowed <- allowed

        # Has an expert run what fills a slot of the plan around it.
        def calling(run: mutable PlanRun&, expert: i64, slot: i64) -> void error[RunError] can[Abort.Panic]:
            raise RunError.Shape if expert < 0 or expert >= run.experts.count.i64() or run.experts[expert].inside >= 0 or slot < 0
            run.experts[expert].slot <- slot

        # The expert within whose plan the run is, the outermost if there are several, or null.
        def outermost(run: PlanRun&) -> i64? can[Abort.Panic]:
            run.limits[0].expert if run.limits.count > 0 else null

        # What the host is to do next, now that it was told or answered FIRST and SECOND: `told` holds it.
        def continued(run: mutable PlanRun&, first: i64, second: i64) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            raise RunError.Shape if run.tasks.count == 0
            while not try went(run, first, second) |run|:
                continue

        # Give the plan that answers the question put to the host, and the types of its inputs, which the host has got.
        def supplied(run: mutable PlanRun&, columns: PlanColumns, root: i64, kinds: view[i64], checked: bool) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            raise RunError.Shape if run.tasks.count == 0 or top(run).step != TaskStep.Waiting or not fits(columns, root, columns.links.len.i64(), (columns.nodes.len / NodeColumns).i64())
            node: i64 = installed(run, columns) + root
            moved(run, TaskStep.Answered, top(run).place)
            inputs: RunScope = with_inputs(run, kinds, run.chains.count.i64() - 1, top(run).scope.fillings, Everything, checked)
            _ = begun(run, TaskStep.Visit, node, inputs, 0)

        # The same with a plan that the run has already, which ends at NODE.
        def supplied_at(run: mutable PlanRun&, node: i64, kinds: view[i64]) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            raise RunError.Shape if run.tasks.count == 0 or top(run).step != TaskStep.Waiting or node < 0 or node >= run.nodes.count.i64()
            moved(run, TaskStep.Answered, top(run).place)
            inputs: RunScope = with_inputs(run, kinds, run.chains.count.i64() - 1, top(run).scope.fillings, Everything, false)
            _ = begun(run, TaskStep.Visit, node, inputs, 0)

        # Nobody answers the question that an expert asked last in its course. The host is told to let it go on, with -1 for
        # the message.
        def unanswered(run: mutable PlanRun&) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            while top(run).step != TaskStep.Answered and top(run).step != TaskStep.Waiting |run|:
                if top(run).step == TaskStep.Limited:
                    _ = run.limits.pop()
                _ = run.tasks.pop()
                raise RunError.Shape if run.tasks.count == 0
            _ = |run|
                run.values.resize(top(run).base)
                _ = run.tasks.pop()
                raise RunError.Shape if run.tasks.count == 0 or top(run).step != TaskStep.Resuming
                run.values.push(-1)
                resumed(run, top(run))

        # An expert calls a slot while it is invoked: run the plan at NODE on inputs of these types, for the same experts.
        def entered(run: mutable PlanRun&, node: i64, kinds: view[i64], chain: i64, demand: i64, checked: bool) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            raise RunError.Shape if node < 0 or node >= run.nodes.count.i64() or chain < -1 or chain >= run.chains.count.i64() or demand < 0
            inputs: RunScope = with_inputs(run, kinds, chain, top(run).scope.fillings if run.tasks.count > 0 else -1, demand, checked)
            _ = begun(run, TaskStep.Ending, -1, inputs, 0)
            _ = begun(run, TaskStep.Visit, node, inputs, 0)

        # Give up the innermost run or slot's call that has not ended.
        def left(run: mutable PlanRun&) -> void error[RunError] can[Memory.Allocate, Abort.Panic]:
            while true |run|:
                raise RunError.Shape if run.tasks.count == 0
                task: RunTask = top(run)
                _ = run.tasks.pop()
                if task.step == TaskStep.Limited:
                    _ = run.limits.pop()
                if task.step == TaskStep.Ending:
                    run.values.resize(task.base)
                    return

        # An expert charges a step of its own.
        def charged(run: mutable PlanRun&) -> void error[RunError]:
            try spend(run, 0.0)
