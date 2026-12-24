"""
Learning from takeovers that are sometimes later than assumed (THEORY §52.9).

A takeover marks one of the learner's actions as bad, and the mark may be wrong. After every takeover each mark is judged
again where the machine puts it: on its transition, the state before with the observation read. A mark is believed while
that transition holds enough marks against the action and they outweigh the times the action stood there, or while the
same mark was made repeatedly after exactly the same history. The machine is merged from what is known to be good and the
marks believed (`merging.elisa.inc`).
"""
include "./merging.elisa.inc"
include "../planning_parts/word_table.elisa.inc"

struct ApprenticeRule:
    # How many of the learner's actions, up to the one marked, are not recorded as good.
    unjudged: i64
    # The marks that a transition needs against an action, and the share of all its judgements that they must exceed.
    needed: i64
    share: f64
    # The most times that marks are judged after one takeover.
    rounds: i64

# Judgements of actions after histories: how often each was made, 0 where it was taken back, and for a mark whether it is
# believed. `next` is the next judgement after the same history or -1.
struct JudgementTable:
    first: mutable darray[i64]
    last: mutable darray[i64]
    actions: mutable darray[i64]
    counts: mutable darray[i64]
    believed: mutable darray[bool]
    next: mutable darray[i64]

struct Apprenticeship:
    memory: owned region
    rule: ApprenticeRule
    takeovers: mutable i64
    tree: mutable HistoryTree @memory
    # The nodes of each episode's histories, and the observations that led to them.
    episodes: mutable NumberRows @memory
    seen: mutable NumberRows @memory
    good: mutable JudgementTable @memory
    marks: mutable JudgementTable @memory
    machine: mutable TaughtMachine @memory

# The marks and the good judgements of an action on each transition, and the transition of each mark.
struct TransitionTally:
    places: mutable WordTable
    good: mutable darray[i64]
    bad: mutable darray[i64]

error ApprenticeError:
    # Numbers do not fit together.
    Malformed

module Judgements:
    public:
        def empty() -> JudgementTable can[Memory.Allocate]:
            JudgementTable{first: [], last: [], actions: [], counts: [], believed: [], next: []}

        # The first judgement after a history, or -1.
        def first_of(table: JudgementTable&, node: i64) -> i64 can[Abort.Panic]:
            table.first[node] if node < table.first.count.i64() else -1

        # The judgement of an action after a history, or -1.
        def found(table: JudgementTable&, node: i64, action: i64) -> i64 can[Abort.Panic]:
            while at >= 0 and table.actions[at] != action |at: i64 = first_of(table, node)| -> at:
                at <- table.next[at]

        def add(table: mutable JudgementTable&, node: i64, action: i64, count: i64) -> void can[Memory.Allocate, Abort.Panic]:
            while table.first.count.i64() <= node |table|:
                table.first.push(-1)
                table.last.push(-1)
            _ = |table|
                known: i64 = found(table, node, action)
                if known >= 0:
                    table.counts[known] <- table.counts[known] + count
                    return
            added: i64 = table.actions.count.i64()
            table.actions.push(action)
            table.counts.push(count)
            table.believed.push(false)
            table.next.push(-1)
            if table.last[node] >= 0:
                table.next[table.last[node]] <- added
            else:
                table.first[node] <- added
            table.last[node] <- added

module Apprentices:
    private:
        def tallied(tally: mutable TransitionTally&, state: i64, symbol: i64, action: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            place: i64 = |tally|
                words: i64[3] = [state, symbol, action]
                WordTables::intern(&tally.places, words[:])
            if place == tally.good.count.i64():
                tally.good.push(0)
                tally.bad.push(0)
            place

        # Adds the judgements after a history to its transition, and notes the transition of each mark.
        def place_judgements(learner: Apprenticeship&, node: i64, state: i64, symbol: i64, tally: mutable TransitionTally&, placed: mutable view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            while at >= 0 |tally, at: i64 = Judgements::first_of(&learner.good, node)|:
                _ = |tally|
                    place: i64 = tallied(tally, state, symbol, learner.good.actions[at])
                    tally.good[place] <- tally.good[place] + learner.good.counts[at]
                at <- learner.good.next[at]
            while at >= 0 |tally, placed, at: i64 = Judgements::first_of(&learner.marks, node)|:
                if learner.marks.counts[at] > 0:
                    placed[at] <- tallied(tally, state, symbol, learner.marks.actions[at])
                    tally.bad[placed[at]] <- tally.bad[placed[at]] + learner.marks.counts[at]
                at <- learner.marks.next[at]

        # Whether the marks of a transition are enough and outweigh what is good there.
        def outweighs(rule: ApprenticeRule, bad: i64, good: i64) -> bool:
            bad >= rule.needed and bad.f64() > rule.share * (bad + good).f64()

        # Judges each mark on the machine, and tells whether any is judged otherwise than before. A history that the machine
        # does not follow to its end holds none.
        def judge(learner: mutable Apprenticeship&) -> bool can[Memory.Allocate, Abort.Panic]:
            placed: mutable darray[i64] = [-1 for _ in learner.marks.actions]
            tally: mutable TransitionTally = TransitionTally{places: WordTables::empty(), good: [], bad: []}
            _ = |placed, tally|
                for episode in 0..<learner.episodes.ends.count.i64() |placed, tally, visited: darray[bool] = [false for _ in learner.tree.nodes]|:
                    nodes: view[i64] = Rows::row(&learner.episodes, episode)
                    symbols: view[i64] = Rows::row(&learner.seen, episode)
                    for step in 0..<nodes.len |placed, tally, visited, state: i64 = 0|:
                        break if state < 0
                        if not visited[nodes[step]]:
                            visited[nodes[step]] <- true
                            place_judgements(learner, nodes[step], state, symbols[step], &tally, placed[:])
                        state <- Machines::moved(&learner.machine, state, symbols[step])
            for mark, place in placed.enumerate() |learner, changed: bool = false| -> changed:
                believed: bool = place >= 0 and (learner.marks.counts[mark] >= learner.rule.needed or outweighs(learner.rule, tally.bad[place], tally.good[place]))
                changed <- changed or believed != learner.marks.believed[mark]
                learner.marks.believed[mark] <- believed

        # Writes what is known after each history, with the marks believed, as the evidence of the tree.
        def give_evidence(learner: mutable Apprenticeship&) -> void can[Memory.Allocate, Abort.Panic]:
            learner.tree.evidence.values.resize(0)
            learner.tree.evidence.ends.resize(0)
            for node in 0..<learner.tree.nodes.count.i64() |learner|:
                good: darray[i64] =
                    while at >= 0 |good: darray[i64] = [], at: i64 = Judgements::first_of(&learner.good, node)| -> good:
                        good.extend([learner.good.actions[at], learner.good.counts[at]])
                        at <- learner.good.next[at]
                bad: darray[i64] =
                    while at >= 0 |bad: darray[i64] = [], at: i64 = Judgements::first_of(&learner.marks, node)| -> bad:
                        bad.push(learner.marks.actions[at]) if learner.marks.believed[at]
                        at <- learner.marks.next[at]
                learner.tree.nodes[node].known <- Evidence::add_judged(&learner.tree.evidence, good[:], bad[:]) if good.count + bad.count > 0 else -1

        # Judges the marks and merges by turns until the same are believed again.
        def merge(learner: mutable Apprenticeship&) -> void can[Memory.Allocate, Abort.Panic]:
            for attempt in 0..<learner.rule.rounds |learner|:
                _ = |learner|
                    changed: bool = judge(learner)
                    return if attempt > 0 and not changed
                rebuild(learner)

        # Keeps an episode's histories and gives their nodes.
        def add_episode(learner: mutable Apprenticeship&, seen: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for symbol in seen |learner, node: i64 = 0|:
                node <- HistoryTrees::follow(&learner.tree, node, symbol)
                learner.episodes.values.push(node)
            learner.episodes.ends.push(learner.episodes.values.count.i64())
            Rows::add(&learner.seen, seen)

        # Takes back the marks after a history against what is known to be good there.
        def take_back(learner: mutable Apprenticeship&, node: i64) -> void can[Abort.Panic]:
            while at >= 0 |learner, at: i64 = Judgements::first_of(&learner.marks, node)|:
                learner.marks.counts[at] <- 0 if Judgements::found(&learner.good, node, learner.marks.actions[at]) >= 0
                at <- learner.marks.next[at]

        def write_judgements(table: JudgementTable&, marked: bool, words: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            words.push((total + (1 if count > 0 else 0) for count in table.counts with total: i64 = 0))
            for node in 0..<table.first.count.i64() |words|:
                while at >= 0 |words, at: i64 = table.first[node]|:
                    if table.counts[at] > 0:
                        words.extend([node, table.actions[at], table.counts[at]])
                        words.push(1 if table.believed[at] else 0) if marked
                    at <- table.next[at]

        # The number at a place, which may not be negative.
        def word_at(words: view[i64], place: i64) -> i64 error[ApprenticeError] can[Abort.Panic]:
            raise ApprenticeError.Malformed if place >= words.len.i64() or words[place] < 0
            words[place]

        # Adds the episodes that the words list and gives the place after them.
        def read_episodes(learner: mutable Apprenticeship&, words: view[i64]) -> i64 error[ApprenticeError] can[Memory.Allocate, Abort.Panic]:
            for episode in 0..<try word_at(words, 1) |learner, place: i64 = 2| -> place:
                size: i64 = try word_at(words, place)
                raise ApprenticeError.Malformed if size > words.len.i64() - place - 1
                seen: view[i64] = words[place + 1:place + 1 + size]
                raise ApprenticeError.Malformed if any symbol in seen where symbol < 0 or symbol >= HistoryTrees::Symbols
                add_episode(learner, seen)
                place <- place + 1 + size

        # Reads judgements from a place on and gives the place after them.
        def read_judgements(words: view[i64], start: i64, nodes: i64, marked: bool, table: mutable JudgementTable&) -> i64 error[ApprenticeError] can[Memory.Allocate, Abort.Panic]:
            for judgement in 0..<try word_at(words, start) |table, place: i64 = start + 1| -> place:
                _ = |table|
                    node: i64 = try word_at(words, place)
                    action: i64 = try word_at(words, place + 1)
                    count: i64 = try word_at(words, place + 2)
                    raise ApprenticeError.Malformed if node >= nodes or count == 0 or Judgements::found(table, node, action) >= 0
                    Judgements::add(table, node, action, count)
                table.believed[table.believed.count - 1] <- (try word_at(words, place + 3)) == 1 if marked
                place <- place + (4 if marked else 3)

    public:
        def opened(rule: ApprenticeRule) -> Apprenticeship error[ApprenticeError] can[Memory.Allocate, Abort.Panic]:
            raise ApprenticeError.Malformed if rule.unjudged < 1 or rule.needed < 1 or rule.rounds < 1 or not (rule.share >= 0.0 and rule.share < 1.0)
            region memory(4096)
            Apprenticeship{memory: move memory, rule: rule, takeovers: 0, tree: HistoryTrees::empty(), episodes: Rows::empty(), seen: Rows::empty(), good: Judgements::empty(), marks: Judgements::empty(), machine: Machines::unlabelled()}

        # Makes the machine anew from what is good and the marks believed.
        def rebuild(learner: mutable Apprenticeship&) -> void can[Memory.Allocate, Abort.Panic]:
            give_evidence(learner)
            _ = |learner|
                made: FinishedMachine = Merges::machine_of(&learner.tree)
                Machines::replace(&learner.machine, &made)
                destroy made

        # Learns from an episode the teacher took over. `actions` answered the observations of `seen`, the first `played` of
        # them the learner's own, and -1 stands for a step the teacher did not show. Unless the learner `asked`, the action
        # marked is the one `late` before its last.
        def taken_over(learner: mutable Apprenticeship&, seen: view[i64], actions: view[i64], played: i64, asked: bool, late: i64) -> void error[ApprenticeError] can[Memory.Allocate, Abort.Panic]:
            raise ApprenticeError.Malformed if seen.len != actions.len or played < 0 or played > seen.len.i64() or late < 0
            raise ApprenticeError.Malformed if any symbol in seen where symbol < 0 or symbol >= HistoryTrees::Symbols
            add_episode(learner, seen)
            learner.takeovers <- learner.takeovers + 1
            _ = |learner|
                episode: i64 = learner.episodes.ends.count.i64() - 1
                _ = |learner|
                    blamed: i64 = played - 1 - late
                    for step in 0..<seen.len.i64() |learner|:
                        good: bool = step <= blamed - learner.rule.unjudged or step >= played and actions[step] >= 0
                        Judgements::add(&learner.good, Rows::at(&learner.episodes, episode, step), actions[step], 1) if good
                    Judgements::add(&learner.marks, Rows::at(&learner.episodes, episode, blamed), actions[blamed], 1) if blamed >= 0 and not asked
                for step in 0..<seen.len.i64() |learner|:
                    take_back(learner, Rows::at(&learner.episodes, episode, step))
            merge(learner)

        # The choice of the state after some observations, or 0.
        def action(learner: Apprenticeship&, seen: view[i64]) -> i64 can[Abort.Panic]:
            state: i64 =
                for symbol in seen |state: i64 = 0| -> state:
                    state <- Machines::moved(&learner.machine, state, symbol) if symbol >= 0 else -1
                    break if state < 0
            learner.machine.answers[state] if state >= 0 else 0

        # Everything that is learned, as numbers: the takeovers; how many episodes there are, and for each how many
        # observations and these; how many actions are known to be good, and for each its history's node, the action and
        # how often; and how many marks there are, each likewise and then 1 where it is believed. A history's node is
        # its number among all histories in the order in which they were met, the empty one first.
        def written(learner: Apprenticeship&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = [learner.takeovers, learner.seen.ends.count.i64()]
            words <- |words|
                for episode in 0..<learner.seen.ends.count.i64() |words|:
                    words.push(Rows::size(&learner.seen, episode))
                    words.extend(Rows::row(&learner.seen, episode))
                write_judgements(&learner.good, false, &words)
                write_judgements(&learner.marks, true, &words)
                words
            words

        # Learns what such numbers describe, as one that has learned nothing.
        def read(learner: mutable Apprenticeship&, words: view[i64]) -> void error[ApprenticeError] can[Memory.Allocate, Abort.Panic]:
            raise ApprenticeError.Malformed if learner.seen.ends.count > 0
            learner.takeovers <- try word_at(words, 0)
            _ = |learner|
                marks: i64 = try read_judgements(words, (try read_episodes(learner, words)), learner.tree.nodes.count.i64(), false, &learner.good)
                raise ApprenticeError.Malformed if (try read_judgements(words, marks, learner.tree.nodes.count.i64(), true, &learner.marks)) != words.len.i64()
            rebuild(learner)
