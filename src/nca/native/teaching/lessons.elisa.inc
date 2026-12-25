"""
Teaching a machine by takeover (THEORY §52).

The machine acts through episodes until the teacher takes over: at the first action that is wrong, some steps later, or
where the machine has none. What the teacher shows and lets stand from then on, and the machine's actions before it that
are known to be right, are evidence. After each takeover the machine is made anew, by merging the states of the histories
shown (`merging.elisa.inc`) or from the answers of a teacher who answers any history (`answers.elisa.inc`).
"""
include "./answers.elisa.inc"

struct TeachingRule:
    # The clean episodes in a row that end the teaching, and the most episodes, takeovers and states.
    clean: i64
    episodes: i64
    takeovers: i64
    states: i64
    helpers: i64
    # How many actions before a late takeover are evidence for nothing.
    unjudged: i64
    # The teacher answers any history, takes over late, or judges the actions instead of having one right one.
    answering: bool
    delayed: bool
    judging: bool

struct TeachingCounts:
    # The clean episodes in a row at the end.
    run: i64
    takeovers: i64
    demonstrated: i64
    episodes: i64
    mistakes: i64

# One episode: the observations, the actions that the teacher gave, a row of evidence for each step, and what the helpers
# answer at this step.
struct Lesson:
    seen: mutable darray[i64]
    right: mutable darray[i64]
    told: mutable NumberRows
    helped: mutable darray[i64]

# Where an episode stands. The machine's state or -1, the step from which the teacher acts or -1, that of the first wrong
# action or -1, and how many steps after it the teacher takes over.
struct LessonStanding:
    state: i64
    taken: i64
    wrong: i64
    due: i64
    mistakes: i64

struct Teaching:
    tree: mutable HistoryTree
    machine: mutable TaughtMachine
    table: mutable AnswerTable
    lesson: mutable Lesson

# What becomes of the machine's action at a step.
const enum LessonVerdict of i64:
    # There is none.
    Missing = 0
    Wrong = 1
    Good = 2

module Lessons:
    private:
        const Unseen: LessonStanding = LessonStanding{state: 0, taken: -1, wrong: -1, due: 0, mistakes: 0}

        def cleared(lesson: mutable Lesson&) -> void can[Memory.Allocate]:
            lesson.seen.resize(0)
            lesson.right.resize(0)
            lesson.told.values.resize(0)
            lesson.told.ends.resize(0)

        def valid(rule: TeachingRule) -> bool:
            positive: bool = rule.clean > 0 and rule.episodes > 0 and rule.takeovers > 0 and rule.states > 0
            counted: bool = rule.helpers >= 0 and rule.unjudged >= 0 and (rule.delayed or rule.unjudged == 0)
            alone: bool = not rule.answering or rule.helpers == 0 and not rule.delayed and not rule.judging
            positive and counted and alone and not (rule.judging and rule.delayed)

        # The action of a choice at this step.
        def action_of(lesson: Lesson&, choice: i64) -> i64 error[TeachingError] can[Abort.Panic]:
            return choice if choice >= 0
            raise TeachingError.Malformed if -1 - choice >= lesson.helped.count.i64()
            lesson.helped[-1 - choice]

        # Every choice that gives the action: itself and each helper that answered it.
        def explaining(lesson: Lesson&, action: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            choices: mutable darray[i64] = [action]
            choices.extend([-1 - helper.i64() for helper, answer in lesson.helped.enumerate() if answer == action])
            choices

        def ask(lesson: Lesson&, question: TeachingQuestion, number: i64, least: i64) -> i64 error[TeachingError] can[TeachingCaller, Abort.Panic]:
            try Teachers::asked(question, number, lesson.seen[:], least)

        # The next observation and what the helpers answer after it. False where the episode is over.
        def observed(lesson: mutable Lesson&, rule: TeachingRule) -> bool error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            _ = |lesson|
                symbol: i64 = try ask(lesson, TeachingQuestion.Observe, 0, TeachingAnswers::Over)
                return false if symbol == TeachingAnswers::Over
                raise TeachingError.Stopped if symbol >= HistoryTrees::Symbols
                lesson.seen.push(symbol)
            lesson.helped.resize(0)
            for helper in 0..<rule.helpers |lesson| -> true:
                lesson.helped.push(try ask(lesson, TeachingQuestion.Help, helper, TeachingAnswers::Unlike))

        # Keeps what the action of a step tells: that it is the right one, or for a judging teacher that it is good, and
        # that another is bad unless that is `Refused`.
        def tell(lesson: mutable Lesson&, rule: TeachingRule, action: i64, refused: i64) -> void can[Memory.Allocate, Abort.Panic]:
            choices: darray[i64] = explaining(lesson, action)
            if not rule.judging:
                _ = Evidence::add_shown(&lesson.told, choices[:])
            else:
                bad: darray[i64] = explaining(lesson, refused) if refused >= 0 else []
                _ = Evidence::add_judged(&lesson.told, Evidence::once(choices[:])[:], bad[:])

        # The machine's choice takes effect, and the episode stands as given.
        def acted(lesson: mutable Lesson&, rule: TeachingRule, choice: i64, right: i64, standing: LessonStanding) -> LessonStanding error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            tell(lesson, rule, (right if not rule.judging else try action_of(lesson, choice)), TeachingAnswers::Refused)
            lesson.right.push(right)
            _ = try ask(lesson, TeachingQuestion.Act, choice, TeachingAnswers::Unlike)
            standing

        # The teacher acts, from this step on or from one before. With a judging one the action refused is known to be bad.
        def followed(lesson: mutable Lesson&, rule: TeachingRule, shown: i64, refused: i64, standing: LessonStanding) -> LessonStanding error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            _ = |lesson|
                right: i64 = (try ask(lesson, TeachingQuestion.Show, 0, 0)) if rule.judging else shown
                tell(lesson, rule, right, refused)
                lesson.right.push(right)
            _ = try ask(lesson, TeachingQuestion.Follow, 0, TeachingAnswers::Unlike)
            taken: i64 = standing.taken if standing.taken >= 0 else lesson.seen.count.i64() - 1
            LessonStanding{state: -1, taken: taken, wrong: standing.wrong, due: standing.due, mistakes: standing.mistakes}

        def judged(lesson: Lesson&, rule: TeachingRule, choice: i64, right: i64) -> LessonVerdict error[TeachingError] can[TeachingCaller, Abort.Panic]:
            action: i64 = try action_of(lesson, choice)
            return LessonVerdict.Missing if action == 0 or action == TeachingAnswers::Refused
            LessonVerdict.Good if (action == right if not rule.judging else (try ask(lesson, TeachingQuestion.Judge, choice, 0)) != 0) else LessonVerdict.Wrong

        # A step of the episode, from the observation just made to an action that takes effect.
        def stepped(lesson: mutable Lesson&, machine: TaughtMachine&, rule: TeachingRule, before: LessonStanding) -> LessonStanding error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            right: i64 = 0 if rule.judging else try ask(lesson, TeachingQuestion.Show, 0, 0)
            step: i64 = lesson.seen.count.i64() - 1
            if before.taken >= 0 or before.wrong >= 0 and step - before.wrong >= before.due:
                return try followed(lesson, rule, right, TeachingAnswers::Refused, before)
            state: i64 = Machines::moved(machine, before.state, lesson.seen[step])
            choice: i64 = machine.answers[state] if state >= 0 else 0
            verdict: LessonVerdict = try judged(lesson, rule, choice, right)
            if verdict == LessonVerdict.Missing or verdict == LessonVerdict.Wrong and not rule.delayed:
                refused: i64 = TeachingAnswers::Refused if verdict == LessonVerdict.Missing or not rule.judging else try action_of(lesson, choice)
                return try followed(lesson, rule, right, refused, before)
            first: bool = verdict == LessonVerdict.Wrong and before.wrong < 0
            due: i64 = (try ask(lesson, TeachingQuestion.Delay, 0, 0)) if first else before.due
            try acted(lesson, rule, choice, right, LessonStanding{state: state, taken: -1, wrong: step if first else before.wrong, due: due, mistakes: before.mistakes + (0 if verdict == LessonVerdict.Good else 1)})

        # Whether the evidence of a step counts: from the takeover on, or long enough before it or before the end.
        def counts(rule: TeachingRule, standing: LessonStanding, step: i64, steps: i64) -> bool:
            standing.taken >= 0 and step >= standing.taken or step < (standing.taken if standing.taken >= 0 else steps) - rule.unjudged

        # Adds the episode to the histories shown.
        def shown(tree: mutable HistoryTree&, lesson: Lesson&, rule: TeachingRule, standing: LessonStanding) -> void can[Memory.Allocate, Abort.Panic]:
            for step in 0..<lesson.seen.count |tree, node: i64 = 0|:
                node <- HistoryTrees::follow(tree, node, lesson.seen[step])
                HistoryTrees::learn(tree, node, Rows::row(&lesson.told, step.i64())) if counts(rule, standing, step.i64(), lesson.seen.count.i64())

        # Lets the machine act through an episode until the teacher takes over.
        def watched(teaching: mutable Teaching&, rule: TeachingRule) -> LessonStanding error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            cleared(&teaching.lesson)
            _ = try ask(&teaching.lesson, TeachingQuestion.Begin, 0, TeachingAnswers::Unlike)
            while try observed(&teaching.lesson, rule) |teaching, standing: LessonStanding = Unseen| -> standing:
                standing <- try stepped(&teaching.lesson, &teaching.machine, rule, standing)

        # Makes the machine anew after a takeover. False where the teaching ends with it.
        def learned(teaching: mutable Teaching&, rule: TeachingRule, standing: LessonStanding, fresh: bool) -> bool error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            if not rule.answering:
                shown(&teaching.tree, &teaching.lesson, rule, standing)
                _ = |teaching|
                    made: FinishedMachine = Merges::machine_of(&teaching.tree)
                    Machines::replace(&teaching.machine, &made)
                    destroy made
                return teaching.machine.answers.count.i64() <= rule.states
            if not fresh and standing.taken >= 0:
                parted: bool = try AnswerTables::repair(&teaching.table, &teaching.machine, teaching.lesson.seen[0:standing.taken + 1])
                return false if not parted
            try AnswerTables::conjecture(&teaching.table, rule.states, &teaching.machine)

        # Whether ends rise from 0 or more to the count of what they part.
        def parted(ends: view[i64], count: usize) -> bool can[Abort.Panic]:
            return count == 0 if ends.len == 0
            rising: bool = ends[0] >= 0 and not any place in 1..<ends.len where ends[place] < ends[place - 1]
            rising and ends[ends.len - 1] == count.i64()

        def tree_of(seen: view[i64], ends: view[i64], told: view[i64], told_ends: view[i64]) -> HistoryTree error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            for episode in 0..<ends.len |tree: HistoryTree = HistoryTrees::empty()| -> tree:
                first: i64 = ends[episode - 1] if episode > 0 else 0
                for step in first..<ends[episode] |tree, node: i64 = 0|:
                    node <- HistoryTrees::follow(&tree, node, seen[step])
                    row: view[i64] = told[(told_ends[step - 1] if step > 0 else 0):told_ends[step]]
                    continue if row.len == 0
                    raise TeachingError.Malformed if not Evidence::valid(row)
                    HistoryTrees::learn(&tree, node, row)

        # The counts after one more episode of so many steps.
        def counted(before: TeachingCounts, standing: LessonStanding, steps: i64) -> TeachingCounts:
            clean: bool = standing.taken < 0 and standing.wrong < 0
            TeachingCounts{run: before.run + 1 if clean else 0, takeovers: before.takeovers + (0 if clean else 1), demonstrated: before.demonstrated + (steps - standing.taken if standing.taken >= 0 else 0), episodes: before.episodes + 1, mistakes: before.mistakes + standing.mistakes}

    public:
        # Whether numbers describe a machine: the state, the observation and the state it leads to of each move, and the
        # choice of each state.
        def machine_fits(moves: view[i64], answers: view[i64]) -> bool can[Abort.Panic]:
            return false if answers.len == 0 or moves.len % 3 != 0
            return false if any place in 0..<moves.len where moves[place] < 0
            not any number in 0..<moves.len / 3 where moves[3 * number] >= answers.len.i64() or moves[3 * number + 1] >= HistoryTrees::Symbols or moves[3 * number + 2] >= answers.len.i64()

        def opened() -> Teaching can[Memory.Allocate, Abort.Panic]:
            Teaching{tree: HistoryTrees::empty(), machine: Machines::unlabelled(), table: AnswerTables::empty(), lesson: Lesson{seen: [], right: [], told: Rows::empty(), helped: []}}

        # Teaches until enough episodes in a row need no takeover, or a limit is reached.
        def taught(teaching: mutable Teaching&, rule: TeachingRule) -> TeachingCounts error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if not valid(rule)
            nothing: TeachingCounts = TeachingCounts{run: 0, takeovers: 0, demonstrated: 0, episodes: 0, mistakes: 0}
            while counts.run < rule.clean and counts.episodes < rule.episodes and counts.takeovers < rule.takeovers |teaching, counts: TeachingCounts = nothing| -> counts:
                standing: LessonStanding = try watched(teaching, rule)
                fresh: bool = rule.answering and AnswerTables::record(&teaching.table, teaching.lesson.seen[:], teaching.lesson.right[:])
                counts <- counted(counts, standing, teaching.lesson.seen.count.i64())
                if counts.run == 0:
                    more: bool = try learned(teaching, rule, standing, fresh)
                    break if not more

        # Lets a machine given act until enough episodes in a row need no takeover, the teacher takes over once, or there
        # were as many episodes as allowed. The machine stays as it is.
        def practised(teaching: mutable Teaching&, rule: TeachingRule, moves: view[i64], answers: view[i64]) -> TeachingCounts error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if not valid(rule) or rule.answering or not machine_fits(moves, answers)
            Machines::cleared(&teaching.machine)
            teaching.machine.answers.extend(answers)
            for number in 0..<moves.len / 3 |teaching|:
                Machines::add_move(&teaching.machine, moves[3 * number], moves[3 * number + 1], moves[3 * number + 2])
            nothing: TeachingCounts = TeachingCounts{run: 0, takeovers: 0, demonstrated: 0, episodes: 0, mistakes: 0}
            while counts.run < rule.clean and counts.episodes < rule.episodes and counts.takeovers == 0 |teaching, counts: TeachingCounts = nothing| -> counts:
                standing: LessonStanding = try watched(teaching, rule)
                counts <- counted(counts, standing, teaching.lesson.seen.count.i64())

        # The machine left by merging the states of histories given. The observations of each end at `ends`, and the row of
        # evidence after each observation at `told_ends`, an empty one where nothing is known.
        def merged(seen: view[i64], ends: view[i64], told: view[i64], told_ends: view[i64]) -> FinishedMachine error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if told_ends.len != seen.len or not parted(ends, seen.len) or not parted(told_ends, told.len)
            raise TeachingError.Malformed if any symbol in seen where symbol < 0 or symbol >= HistoryTrees::Symbols
            tree: HistoryTree = try tree_of(seen, ends, told, told_ends)
            Merges::machine_of(&tree)
