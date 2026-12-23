"""
Machines whose parts are shown more where they are used (THEORY §52.13).

A machine is kept beside the episodes it was shown, from which it is merged, so that it can be shown one more. A helper that
its states delegate to may be such a machine itself, its part. At a takeover both readings of a step are weighed at which
the machine delegated to a part that gives another action: that the choice was wrong, and that the part was, which is then
shown the action as its own. The reading stays that leaves the fewest states in the machine and all its parts together
(NCA.amended_parts_keep_the_rule, NCA.erring_part_is_not_the_choice). Machines never change: one shown more is another.
"""
include "./lessons.elisa.inc"

effect AmendingCaller:
    # What a helper of the caller answers after a history: an action, or `Refused`, `Unlike` or `Stopped`.
    def help(helper: i64, history: view[i64]) -> i64

# Episodes that machines were shown: the observations, the right action after each or -1 where it is not judged, and the
# histories that they are, as nodes of a tree.
struct ShownEpisodes:
    seen: mutable NumberRows
    right: mutable darray[i64]
    nodes: mutable darray[i64]
    # The node after an observation at a node, how many there are, and what helpers answered at them.
    following: mutable NumberMap
    count: mutable i64
    answers: mutable NumberMap

# The last episode that a machine was shown and the link to those before it, or -1.
struct ShownLinks:
    episodes: mutable darray[i64]
    before: mutable darray[i64]

# How far each machine has read the episode in hand: the reading it is of, the steps read and the state, or -1.
struct Readings:
    now: mutable i64
    readings: mutable darray[i64]
    steps: mutable darray[i64]
    states: mutable darray[i64]

struct AmendedMachines:
    memory: owned region
    episodes: mutable ShownEpisodes @memory
    links: mutable ShownLinks @memory
    # For each machine its link, its helpers, each the caller's number or -1 - m for machine m, and its states with those of
    # its parts.
    shown: mutable darray[i64] @memory
    helpers: mutable NumberRows @memory
    states: mutable darray[i64] @memory
    # Its moves and its answers as a `FinishedMachine` has them, and the places of its moves by what they leave and read.
    moves: mutable NumberRows @memory
    answers: mutable NumberRows @memory
    places: mutable NumberRows @memory
    readings: mutable Readings @memory
    # The machine that is being taught, and what each of its helpers said last.
    learner: mutable i64
    said: mutable darray[i64] @memory

struct AmendingMarks:
    machines: usize
    episodes: usize
    links: usize

# When teaching ends: after so many clean episodes in a row, or so many episodes or takeovers.
struct AmendingRule:
    clean: i64
    episodes: i64
    takeovers: i64

module Amending:
    private:
        const Helpers: i64 = 1048576
        const Mixer: u64 = 0x9e3779b97f4a7c15

        def shrink(rows: mutable NumberRows&, count: usize) -> void can[Memory.Allocate, Abort.Panic]:
            rows.values.resize(rows.ends[count - 1].usize() if count > 0 else 0)
            rows.ends.resize(count)

        def marked(machines: AmendedMachines&) -> AmendingMarks:
            AmendingMarks{machines: machines.shown.count, episodes: machines.episodes.seen.ends.count, links: machines.links.episodes.count}

        # Forgets the machines and episodes that came after the marks.
        def forget(machines: mutable AmendedMachines&, marks: AmendingMarks) -> void can[Memory.Allocate, Abort.Panic]:
            shrink(&machines.episodes.seen, marks.episodes)
            machines.episodes.right.resize(machines.episodes.seen.values.count)
            machines.episodes.nodes.resize(machines.episodes.seen.values.count)
            machines.links.episodes.resize(marks.links)
            machines.links.before.resize(marks.links)
            for rows in [&machines.helpers, &machines.moves, &machines.answers, &machines.places]:
                shrink(rows, marks.machines)
            machines.shown.resize(marks.machines)
            machines.states.resize(marks.machines)
            machines.readings.readings.resize(marks.machines)
            machines.readings.steps.resize(marks.machines)
            machines.readings.states.resize(marks.machines)

        # The place among a machine's places where the move from a state for an observation is or would be.
        def place_of(machines: AmendedMachines&, machine: i64, state: i64, symbol: i64) -> i64 can[Abort.Panic]:
            first: i64 = Rows::start(&machines.places, machine)
            mask: i64 = Rows::size(&machines.places, machine) - 1
            moves: i64 = Rows::start(&machines.moves, machine)
            while machines.places.values[first + slot] >= 0 and not (machines.moves.values[moves + 3 * machines.places.values[first + slot]] == state and machines.moves.values[moves + 3 * machines.places.values[first + slot] + 1] == symbol) |slot: i64 = (((HistoryTrees::key(state, symbol).u64() * Mixer) >> 32) & mask.u64()).i64()| -> first + slot:
                slot <- (slot + 1) & mask

        # How many places a machine of so many moves has: a power of two, more than half of them empty.
        def room(moves: i64) -> i64:
            while room < 2 * (moves + 1) |room: i64 = 4| -> room:
                room <- 2 * room

        # Lays out where each move of the machine added last is found.
        def add_places(machines: mutable AmendedMachines&, machine: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<room(Rows::size(&machines.moves, machine) / 3) |machines|:
                machines.places.values.push(-1)
            machines.places.ends.push(machines.places.values.count.i64())
            for number in 0..<Rows::size(&machines.moves, machine) / 3 |machines|:
                move_start: i64 = Rows::start(&machines.moves, machine) + 3 * number
                machines.places.values[place_of(machines, machine, machines.moves.values[move_start], machines.moves.values[move_start + 1])] <- number

        # The state after an observation in a state, or -1.
        def moved(machines: AmendedMachines&, machine: i64, state: i64, symbol: i64) -> i64 can[Abort.Panic]:
            return -1 if state < 0
            number: i64 = machines.places.values[place_of(machines, machine, state, symbol)]
            Rows::at(&machines.moves, machine, 3 * number + 2) if number >= 0 else -1

        def size(machines: AmendedMachines&, episode: i64) -> i64 can[Abort.Panic]:
            Rows::size(&machines.episodes.seen, episode)

        # The right action after a step, or -1.
        def right_at(machines: AmendedMachines&, episode: i64, step: i64) -> i64 can[Abort.Panic]:
            machines.episodes.right[Rows::start(&machines.episodes.seen, episode) + step]

        # The state in which a machine is after a step of the episode in hand, or -1. Steps are asked for in their order.
        def state_at(machines: mutable AmendedMachines&, machine: i64, episode: i64, step: i64) -> i64 can[Abort.Panic]:
            if machines.readings.readings[machine] != machines.readings.now or machines.readings.steps[machine] > step + 1:
                machines.readings.readings[machine] <- machines.readings.now
                machines.readings.steps[machine] <- 0
                machines.readings.states[machine] <- 0
            while machines.readings.steps[machine] <= step |machines|:
                machines.readings.states[machine] <- moved(machines, machine, machines.readings.states[machine], Rows::at(&machines.episodes.seen, episode, machines.readings.steps[machine]))
                machines.readings.steps[machine] <- machines.readings.steps[machine] + 1
            machines.readings.states[machine]

        # What a machine holds after a step: an action, 0 for none, or -1 - h for what its helper h answers.
        def choice_at(machines: mutable AmendedMachines&, machine: i64, episode: i64, step: i64) -> i64 can[Abort.Panic]:
            state: i64 = state_at(machines, machine, episode, step)
            Rows::at(&machines.answers, machine, state) if state >= 0 else 0

        def told(helper: i64, history: view[i64]) -> i64 error[TeachingError] can[AmendingCaller]:
            answer: i64 = AmendingCaller.help(helper, history)
            raise TeachingError.Stopped if answer < TeachingAnswers::Unlike
            answer

        # What the caller's helper answers after a step. It is asked once for each history.
        def asked(machines: mutable AmendedMachines&, helper: i64, episode: i64, step: i64) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            key: i64 = machines.episodes.nodes[Rows::start(&machines.episodes.seen, episode) + step] * Helpers + helper
            if not NumberMaps::holds(&machines.episodes.answers, key):
                answer: i64 = try told(helper, Rows::row(&machines.episodes.seen, episode)[0:step + 1])
                NumberMaps::put(&machines.episodes.answers, key, answer)
            NumberMaps::found(&machines.episodes.answers, key, TeachingAnswers::Refused)

        # What a helper answers after a step: an action, `Refused` or `Unlike`.
        def helped(machines: mutable AmendedMachines&, helper: i64, episode: i64, step: i64) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            return try asked(machines, helper, episode, step) if helper >= 0
            choice: i64 = choice_at(machines, -1 - helper, episode, step)
            return choice if choice > 0
            return TeachingAnswers::Refused if choice == 0
            try helped(machines, Rows::at(&machines.helpers, -1 - helper, -1 - choice), episode, step)

        # What explains the right action of a step: the action and every helper, of the last row of helpers, that gives it.
        def explaining(machines: mutable AmendedMachines&, episode: i64, step: i64) -> darray[i64] error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            right: i64 = right_at(machines, episode, step)
            helpers: i64 = machines.helpers.ends.count.i64() - 1
            for place in 0..<Rows::size(&machines.helpers, helpers) |machines, row: darray[i64] = [1, 1, 0, right]| -> row:
                if (try helped(machines, Rows::at(&machines.helpers, helpers, place), episode, step)) == right:
                    row[1] <- row[1] + 1
                    row.push(-1 - place)

        # Adds an episode to the tree that a machine is merged from.
        def explain(machines: mutable AmendedMachines&, tree: mutable HistoryTree&, episode: i64) -> void error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            machines.readings.now <- machines.readings.now + 1
            for step in 0..<size(machines, episode) |machines, tree, node: i64 = 0|:
                node <- HistoryTrees::follow(tree, node, Rows::at(&machines.episodes.seen, episode, step))
                if right_at(machines, episode, step) >= 0:
                    row: darray[i64] = try explaining(machines, episode, step)
                    HistoryTrees::learn(tree, node, row[:])

        # The machine merged from the episodes of a link, whose helpers are the last row of them.
        def merged(machines: mutable AmendedMachines&, link: i64) -> FinishedMachine error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            tree: HistoryTree =
                for episode in shown_by(machines, link) |machines, tree: HistoryTree = HistoryTrees::empty()| -> tree:
                    try explain(machines, &tree, episode)
            Merges::machine_of(&tree)

        # The episodes of a link in their order.
        def shown_by(machines: AmendedMachines&, link: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            backwards: darray[i64] =
                while at >= 0 |at: i64 = link, episodes: darray[i64] = []| -> episodes:
                    episodes.push(machines.links.episodes[at])
                    at <- machines.links.before[at]
            [backwards[backwards.count - 1 - at] for at in 0..<backwards.count]

        # The states of the parts of a machine.
        def states_below(machines: AmendedMachines&, machine: i64) -> i64 can[Abort.Panic]:
            for helper in Rows::row(&machines.helpers, machine) |states: i64 = 0| -> states:
                states <- states + (machines.states[-1 - helper] if helper < 0 else 0)

        # Keeps a machine whose helpers were added last, and gives its number.
        def keep(machines: mutable AmendedMachines&, link: i64, moves: view[i64], answers: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            machines.shown.push(link)
            Rows::add(&machines.moves, moves)
            Rows::add(&machines.answers, answers)
            add_places(machines, machines.shown.count.i64() - 1)
            machines.states.push(answers.len.i64() + states_below(machines, machines.shown.count.i64() - 1))
            machines.readings.readings.push(-1)
            machines.readings.steps.push(0)
            machines.readings.states.push(0)
            machines.shown.count.i64() - 1

        def make(machines: mutable AmendedMachines&, link: i64) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            made: FinishedMachine = try merged(machines, link)
            number: i64 = keep(machines, link, made.moves[:], made.answers[:])
            destroy made
            number

        def add_link(machines: mutable AmendedMachines&, before: i64, episode: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            machines.links.episodes.push(episode)
            machines.links.before.push(before)
            machines.links.episodes.count.i64() - 1

        # Adds the helpers of a machine once more, the one at `place` replaced.
        def add_helpers(machines: mutable AmendedMachines&, machine: i64, place: i64, other: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for at in 0..<Rows::size(&machines.helpers, machine) |machines|:
                machines.helpers.values.push(Rows::at(&machines.helpers, machine, at) if at != place else other)
            machines.helpers.ends.push(machines.helpers.values.count.i64())

        # Adds the episode up to a step of which nothing else is judged.
        def add_judged(machines: mutable AmendedMachines&, episode: i64, step: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            for at in 0..<step + 1 |machines|:
                from: i64 = Rows::start(&machines.episodes.seen, episode) + at
                machines.episodes.right.push(machines.episodes.right[from] if at == step else -1)
                machines.episodes.nodes.push(machines.episodes.nodes[from])
                machines.episodes.seen.values.push(machines.episodes.seen.values[from])
            machines.episodes.seen.ends.push(machines.episodes.seen.values.count.i64())
            machines.episodes.seen.ends.count.i64() - 1

        # The machine `current`, or the one with its helper at `place` shown the right action of a step where that is a part
        # that gives another, and the whole then has fewer states.
        def weighed(machines: mutable AmendedMachines&, current: i64, place: i64, episode: i64, step: i64) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            return current if Rows::at(&machines.helpers, current, place) >= 0
            machines.readings.now <- machines.readings.now + 1
            return current if (try helped(machines, Rows::at(&machines.helpers, current, place), episode, step)) == right_at(machines, episode, step)
            marks: AmendingMarks = marked(machines)
            lighter(machines, current, (try with_part(machines, current, place, episode, step)), marks)

        # The machine with its part at `place` shown the right action of a step.
        def with_part(machines: mutable AmendedMachines&, machine: i64, place: i64, episode: i64, step: i64) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            add_helpers(machines, machine, place, -1 - (try amended(machines, -1 - Rows::at(&machines.helpers, machine, place), add_judged(machines, episode, step))))
            try make(machines, machines.shown[machine])

        # The one of two machines that has fewer states, or the first. The other is forgotten if it was made after the marks.
        def lighter(machines: mutable AmendedMachines&, first: i64, second: i64, marks: AmendingMarks) -> i64 can[Memory.Allocate, Abort.Panic]:
            return second if machines.states[second] < machines.states[first]
            forget(machines, marks)
            first

        # The history that an observation makes of another.
        def following(machines: mutable AmendedMachines&, node: i64, symbol: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            key: i64 = HistoryTrees::key(node, symbol)
            if not NumberMaps::holds(&machines.episodes.following, key):
                NumberMaps::put(&machines.episodes.following, key, machines.episodes.count)
                machines.episodes.count <- machines.episodes.count + 1
            NumberMaps::found(&machines.episodes.following, key, 0)

        # Adds a row of helpers, and links the episodes that a machine with these is shown.
        def linked(machines: mutable AmendedMachines&, episodes: view[i64], helpers: view[i64]) -> i64 error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if any helper in helpers where helper >= Helpers or -1 - helper >= machines.shown.count.i64()
            raise TeachingError.Malformed if any episode in episodes where episode < 0 or episode >= machines.episodes.seen.ends.count.i64()
            Rows::add(&machines.helpers, helpers)
            link: i64 =
                for episode in episodes |machines, link: i64 = -1| -> link:
                    link <- add_link(machines, link, episode)
            link

    public:
        def opened() -> AmendedMachines can[Memory.Allocate]:
            region memory(65536)
            AmendedMachines{
                memory: move memory,
                episodes: ShownEpisodes{seen: Rows::empty(), right: [], nodes: [], following: NumberMaps::empty(), count: 1, answers: NumberMaps::empty()},
                links: ShownLinks{episodes: [], before: []}, shown: [], helpers: Rows::empty(), states: [],
                moves: Rows::empty(), answers: Rows::empty(), places: Rows::empty(),
                readings: Readings{now: 0, readings: [], steps: [], states: []}, learner: -1, said: []
            }

        # Adds an episode: the observations and the right action after each, or -1 for a step that is not judged.
        def add_episode(machines: mutable AmendedMachines&, seen: view[i64], right: view[i64]) -> i64 error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if seen.len != right.len
            raise TeachingError.Malformed if any symbol in seen where symbol < 0 or symbol >= HistoryTrees::Symbols
            raise TeachingError.Malformed if any action in right where action < -1
            for symbol in seen |machines, node: i64 = 0|:
                node <- following(machines, node, symbol)
                machines.episodes.nodes.push(node)
            machines.episodes.right.extend(right)
            Rows::add(&machines.episodes.seen, seen)
            machines.episodes.seen.ends.count.i64() - 1

        # Merges a machine from episodes, with these helpers.
        def add_machine(machines: mutable AmendedMachines&, episodes: view[i64], helpers: view[i64]) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            try make(machines, (try linked(machines, episodes, helpers)))

        # Adds a machine as it was merged elsewhere from these episodes.
        def add_given(machines: mutable AmendedMachines&, episodes: view[i64], helpers: view[i64], moves: view[i64], answers: view[i64]) -> i64 error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if not Lessons::machine_fits(moves, answers) or any answer in answers where -1 - answer >= helpers.len.i64()
            keep(machines, (try linked(machines, episodes, helpers)), moves, answers)

        # The machine shown one more episode, with its parts shown what leaves the whole smallest.
        def amended(machines: mutable AmendedMachines&, machine: i64, episode: i64) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            choices: darray[i64] = |machines|
                machines.readings.now <- machines.readings.now + 1
                for step in 0..<size(machines, episode) |machines, choices: darray[i64] = []| -> choices:
                    choices.push(choice_at(machines, machine, episode, step))
            add_helpers(machines, machine, -1, 0)
            more: i64 = try make(machines, add_link(machines, machines.shown[machine], episode))
            for step, choice in choices.enumerate() |machines, current: i64 = more| -> current:
                continue if choice >= 0 or right_at(machines, episode, step.i64()) < 0
                current <- try weighed(machines, current, -1 - choice, episode, step.i64())

        # The choice of a machine after a history: an action, 0 for none, or -1 - h for what its helper h answers.
        def choice(machines: AmendedMachines&, machine: i64, history: view[i64]) -> i64 can[Abort.Panic]:
            requires machine >= 0 and machine < machines.shown.count.i64()
            state: i64 =
                for symbol in history |state: i64 = 0| -> state:
                    return 0 if symbol < 0 or symbol >= HistoryTrees::Symbols
                    state <- moved(machines, machine, state, symbol)
            Rows::at(&machines.answers, machine, state) if state >= 0 else 0

        # The episodes that a machine was shown, in their order.
        def shown(machines: AmendedMachines&, machine: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires machine >= 0 and machine < machines.shown.count.i64()
            shown_by(machines, machines.shown[machine])

        # What a helper of a machine answers after a history that is no episode.
        def answered(machines: AmendedMachines&, helper: i64, history: view[i64]) -> i64 error[TeachingError] can[AmendingCaller, Abort.Panic]:
            return try told(helper, history) if helper >= 0
            held: i64 = choice(machines, -1 - helper, history)
            return held if held > 0
            return TeachingAnswers::Refused if held == 0
            try answered(machines, Rows::at(&machines.helpers, -1 - helper, -1 - held), history)

        # Lets a machine act until enough episodes in a row need no takeover, and shows it each that was taken over. `learner`
        # is the machine that it is in the end. The caller's handler of `TeachingCaller` answers what helpers say by `says`,
        # and takes the choice that takes effect from `taken`.
        def teach(machines: mutable AmendedMachines&, teaching: mutable Teaching&, machine: i64, rule: AmendingRule) -> TeachingCounts error[TeachingError] can[AmendingCaller, TeachingCaller, Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if rule.clean < 1 or rule.episodes < 1 or rule.takeovers < 1 or machine < 0 or machine >= machines.shown.count.i64()
            machines.learner <- machine
            nothing: TeachingCounts = TeachingCounts{run: 0, takeovers: 0, demonstrated: 0, episodes: 0, mistakes: 0}
            while counts.run < rule.clean and counts.episodes < rule.episodes and counts.takeovers < rule.takeovers |machines, teaching, counts: TeachingCounts = nothing| -> counts:
                told: TeachingCounts = try practised(machines, teaching, rule.clean, rule.episodes - counts.episodes)
                if told.takeovers > 0:
                    machines.learner <- try amended(machines, machines.learner, (try add_episode(machines, teaching.lesson.seen[:], teaching.lesson.right[:])))
                counts <- TeachingCounts{run: told.run, takeovers: counts.takeovers + told.takeovers, demonstrated: counts.demonstrated + told.demonstrated, episodes: counts.episodes + told.episodes, mistakes: 0}

        # What a helper of the machine that is taught says after a history.
        def says(machines: mutable AmendedMachines&, helper: i64, history: view[i64]) -> i64 error[TeachingError] can[AmendingCaller, Memory.Allocate, Abort.Panic]:
            machines.said[helper] <- try answered(machines, Rows::at(&machines.helpers, machines.learner, helper), history)
            machines.said[helper]

        # The action of a choice of the machine that is taught.
        def taken(machines: AmendedMachines&, choice: i64) -> i64 can[Abort.Panic]:
            choice if choice >= 0 else machines.said[-1 - choice]

    private:
        def practised(machines: mutable AmendedMachines&, teaching: mutable Teaching&, clean: i64, episodes: i64) -> TeachingCounts error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            machines.said.resize(Rows::size(&machines.helpers, machines.learner).usize())
            rule: TeachingRule = TeachingRule{clean: clean, episodes: episodes, takeovers: 1, states: 1, helpers: machines.said.count.i64(), unjudged: 0, answering: false, delayed: false, judging: false}
            try Lessons::practised(teaching, rule, Rows::row(&machines.moves, machines.learner), Rows::row(&machines.answers, machines.learner))
