# 87. What to explore and what to practise

Chapter 65 chooses the next test by how it splits the rules, and 76 weighs one asking against one answer. Each
judges one kind of choice by one measure. This chapter puts every action open at a moment on one scale, keeps
exploring alive under an allowance that bounds what it gives up, practises what is moving, and keeps what was
found out. Nothing here admits an expert or lifts a limit on risk: the scale orders, and the limits decide.

## 87.1 One worth for every action

An **action** may be an answer, a test, a lesson or a look round. Each is offered with four numbers in one
unit: its **usefulness** `u`, what it is expected to pay now; its **knowledge** `g ≥ 0`, what it is expected
to add to the pay of each later opportunity; its **cost** `c`; and its **risk**, a chance `ρ` of a harm `h`.
With `N` opportunities still to come its **worth** is

    W = u + N·g − c − ρ·h.

An action is **permitted** when `ρ` is within the risk limit. The choice is the permitted action of greatest
worth. The limit is not part of the sum, so no amount of usefulness or knowledge buys a risk beyond it.

Knowledge is the host's to estimate; `expected_test_gain` (65) is one estimate, and it is never negative:

**Proposition 87.1 (what is shown never lowers what is had).** Let an observation show outcome `o` with chance
`p o`, and let `v a o` be what action `a` is worth once `o` is shown. Then for every action `a`,
`Σ p o · v a o ≤ Σ p o · max_b v b o`: choosing after the observation is worth at least as much as any one
action chosen before it. In Lean: `NCA.shown_never_lowers`.

Since the sum has four terms, an order by any one of them can differ from the order by worth: the test that
splits best may cost more than what it tells is worth, and an answer may be worth less than one more test. The
choice by worth is at least as good as each of those by the estimates given, and no better than the estimates.

## 87.2 Exploring on an allowance

The worths are estimates, and an action whose estimate is low is never taken by the rule of 87.1, so its
estimate is never mended. Exploring takes such an action knowingly. Keep an **allowance** `b`, which grows by
`β` at every choice up to a cap `B`. At a choice let `W*` be the greatest worth among the permitted actions and
call `W* − W` the **gap** of an action. Each action also has a **bonus**, a sum over several **signals** of the
signal's strength there, between nought and one, times the **trust** in that signal. The action **wanted** is the
permitted action of greatest worth plus bonus. It is taken where the allowance covers its gap, which is then
taken from the allowance. Where the allowance does not, the action of greatest worth is taken and the allowance
is saved, so that a wanted action with a large gap is not put off for ever by wanted actions with small ones.

**Proposition 87.2 (what exploring gives up is bounded).** From an allowance `b₀ ≥ 0`, after `T` choices the
gaps taken sum to at most `b₀ + β·T`. In Lean: `NCA.given_up_bounded`.

**Proposition 87.3 (exploring never ends).** If `β > 0` and every gap is at most `G ≤ B`, then from any
allowance, after finitely many choices that take no gap the allowance covers every action. In Lean:
`NCA.allowance_recovers`.

So exploring is a lasting ability with a fixed price per choice, and no schedule ends it.

A signal says where an estimate may be wrong: an action seldom taken, one not taken for long, one on which
experts disagree, one whose record is still moving (87.3). No one of them is right everywhere, and confidence
alone goes quiet where the world changes after the counts have grown. The trust in a signal is learned from
what the explored actions it spoke for turned out to pay above their estimates. After such an action the
**surplus** is what it paid less its estimate, counted as nought where it paid less: an action found worse than
thought costs nothing later, since it was not going to be taken. Each signal's trust is smoothed toward the
surplus with a weight in proportion to its share of the bonus, and is kept at or above a floor so that no
signal is silenced for good. Trust only orders the actions the
allowance covers; the bound of 87.2 holds whatever the trusts are.

## 87.3 Practice by progress

Let each thing that can be practised have a record of scores. Its **progress** is the mean of its latest `w`
scores less the mean of the `w` before, taken without its sign: a falling score is also one that practice
moves. A thing with fewer than `2w` scores is **unmeasured** and is practised before the others. Practice goes
to the thing of greatest progress for its cost. A thing that is mastered and a thing that is out of reach both
show no progress, and so both are set aside, by one rule and without a threshold on the score itself.

What is set aside may come within reach later, or be forgotten. So every `m`-th turn **returns** to the thing
longest unpractised.

**Proposition 87.4 (nothing is set aside for good).** With `K` things, each is practised at least once in any
`K·m` turns running: of any `K` returns running, each goes to a thing no earlier of them went to unless every
thing was practised in between. And of `T` turns at most `⌈T/m⌉` are returns, so at least `T − ⌈T/m⌉` go by
progress. The first is argued here and not in Lean; the count is `NCA.returns_few`.

The measure of progress is replaceable: any object that takes scores and says how fast a thing is moving
serves, and a learner that knows its own loss can give a better one than two windows of scores.

## 87.4 Hypotheses of its own, kept

A **hypothesis** is a rule in the sense of 65.1 that the agent proposed, from whatever the host installed for
proposing them. The memory keeps two kinds of entry apart: **what was shown**, a test and its outcome, and
**what was proposed**, a named rule. How a hypothesis **stands**, open or refuted, is never stored. It is read
off the two: a hypothesis is refuted when some test shown has an outcome it denies. So a guess is never counted
as evidence, and a refutation can always be traced to the test that made it.

**Proposition 87.5 (refuted stays refuted).** If a hypothesis is refuted by what was shown, it is refuted by
that and anything shown after. Equivalently the open hypotheses only grow fewer as tests are shown. In Lean:
`NCA.refuted_stays`.

So what is kept across sessions is sound to reuse: a test shown need not be paid again, and a refuted
hypothesis need not be proposed again. This holds while the thing tested does not change. A test that shows a
different outcome from the one kept for it is the sign that it did, and is reported as such (86), not written
over the earlier outcome.

## 87.5 Exploring among experts

The experts of a step are asked the likeliest for its cost first (83.1, 84.5), and thinking stops at the first
whose hypothesis is taken. An expert that would do better than the one found first is then never asked, and
its chance is never mended. So the allowance of 87.2 is given to the choice of experts: the action explored is
asking one expert first, out of its turn.

Let the experts ahead of an expert `j` in the order have chances `p i` and costs `c i`, and let at most one
expert do. Asking `j` first pays its cost `c j` also in the cases where one ahead would have done, a chance
`P = Σ p i`, and saves the costs ahead, `C = Σ c i`, in the cases where `j` is the one, a chance `p j`. Its
**gap** is therefore

    c j · P − p j · C.

**Proposition 87.6 (the order by chance for cost gives up nothing).** If every expert ahead of `j` is at
least as likely for its cost, `p j · c i ≤ p i · c j`, the gap of `j` is not negative. In Lean:
`NCA.out_of_turn_costs`.

So the first expert of the order has gap nought, every other a gap that the allowance must cover, and by 87.2
the sum of estimated gaps is bounded by the allowance. A choice counts when the first offer
is actually asked. An abandoned proposal earns and spends nothing. Equal-worth offers can change
places at zero cost. With a complete traversal, an expert asked out of turn that says nothing
is followed by the others in their order, so no expert that would confirm is lost (83.3).
A shortlist or finite execution budget can prevent that traversal. What the expert was
then found to be worth is, where it was the one taken, the costs ahead that it saved and, over the
opportunities to come, what it was paid above what a step is usually paid; and its own cost lost where it was
not. The second term is the knowledge of 87.1: a better expert found once serves every later step like it.

Two signals of 87.2 are read from the asking alone. An expert asked `n` times is doubted `1/√(1 + n)` for
how seldom it was asked; one last asked `a ≥ 0` steps ago is doubted `a/(a + ℓ)` for how long ago, where the
signal's lasting `ℓ > 0` is the age at which that doubt is one half, and an expert never asked is doubted `1`.

**Proposition 87.7 (the asking signals doubt the less known more).** The seldom doubt lies in `(0, 1]`, is
`1` for an expert never asked and does not grow as the expert is asked. The stale doubt of an expert once
asked lies in `[0, 1)`, below that of an expert never asked, and does not fall as the time since it was asked
grows. In Lean: `NCA.seldom_doubt_bounded`, `NCA.seldom_doubt_falls`, `NCA.stale_doubt_bounded`,
`NCA.stale_doubt_grows`.

## 87.6 A concept that wonders

The hypotheses of 87.4 enter thinking as one concept. Asked what a test would show, it gives each outcome the
share of the open hypotheses that foretell it. Beside answering it may ask the kernel to make another test.
Each test still open is an offer in the sense of 87.1, with the chance of the best answer as its usefulness,
`expected_test_gain` of that chance as its knowledge, and the test's price as its cost. Where a test is worth
more than answering now, the concept offers the asking as a hypothesis of chance one, so that the frame takes
it (76.6); what the kernel answers is kept as shown, and the concept is asked again. By Proposition 87.5
what is shown only narrows the open hypotheses, and by 65.2 one left is answered with chance one.
