# 88. Competing explanations, revised as evidence arrives

Chapter 87.4 keeps rules that give each test one outcome, and a rule once refuted stays refuted. Most of what an
agent meets is not like that: what it sees is noisy, part of it is missing, and what held may stop holding and
hold again. This chapter keeps several explanations of what is seen at once, each with a weight, revises the
weights as observations arrive, keeps a place for "none of these", and lets a new explanation in without
crediting it with the evidence it was made from.

## 88.1 Explanations and their weights

An **explanation** is anything that says, of each observation `x`, how likely it was: a likelihood `L(x) ≥ 0`,
a chance where observations are few and a density where they are numbers. It may move on between observations,
as a model of something that changes does. An observation may be **missing**, and a missing observation is no
evidence: it moves nothing. That is not the same as an observation that shows something absent, which is an
observation like any other.

A set of `n` explanations has weights `w i ≥ 0` that sum to one. On an observation `x` the weights become

    w' i = w i · L i(x) / Σ j w j · L j(x),

and `Σ j w j · L j(x)` is the **mixture's** likelihood of `x`. Its negative logarithm is the **surprise** of `x`.

**Proposition 88.1 (the mixture is never far behind the best).** Over any run of observations from a moment
when explanation `i` had weight `w i`, the product of the mixture's likelihoods is at least `w i` times the
product of `i`'s likelihoods. So the mixture's surprise summed over the run exceeds `i`'s by at most
`ln (1 / w i)`, however long the run. In Lean: `NCA.mixture_step` (the product of the mixture's likelihoods is
the sum over the explanations of weight times likelihoods) and `NCA.mixture_ge_member`.

## 88.2 None of these

One explanation is kept apart: **the open one**, which gives every observation the same broad likelihood, as
a host may judge what anything at all would look like. It is never dropped. Its weight is the belief that none
of the named explanations holds, and it grows exactly when every named one does worse than the broad
likelihood. A host may take a weight of the open explanation above a level as a sign that a new explanation is
wanted (86.4, 87.4).

## 88.3 A new explanation

An explanation proposed now was usually made from what was seen so far, and would explain that well by
construction. Scoring it on that would count the agent's own inference as evidence for itself. So a newcomer
**enters with a share of the open explanation's weight**, and from then on is scored on what follows, like the
others. Nothing it was made from is counted. By 88.1 the mixture is then never more than `ln (1 / w)` behind
the newcomer, where `w` is the weight it entered with.

What follows begins at once. Observations of the same moment that the newcomer was not made from are
evidence about it like any later one, and leaving them out would let it stand on its maker alone for a step.
Where several sources look at once and one of them proposes a newcomer, the others' silence counts against it
as far as they would have seen it, and their reports that it explains count for it. A newcomer that one source
proposes and the others, looking, do not see is then barely believed in, and believing in it moves little.

Where room is limited, the explanation of least weight is dropped when a newcomer would pass the limit, and its
weight goes to the open explanation: what was believed of it is not lost, only no longer told apart from
anything else.

## 88.4 Revising

Plain Bayes revision never brings back an explanation that the evidence has made nearly impossible, even after
the world comes to be as it said. So before each observation a share `α` of every weight is spread evenly over
the other explanations, the open one among them:

    w' i = (1 − α) · w i + α · (1 − w i) / (m − 1)

for `m ≥ 2` explanations in all.

**Proposition 88.2 (sharing keeps every explanation revivable).** The weights still sum to one, and every
weight is at least `α · (1 − w i) / (m − 1)` afterwards. In Lean: `NCA.share_sums` and `NCA.share_floor`.

**Proposition 88.3 (how fast an explanation is taken up again).** If an explanation's odds against the rest
are `o` and each observation multiplies them by at least `r`, after `k` observations they are at least `o · rᵏ`.
In Lean: `NCA.odds_grow`.

Together: an explanation that comes to hold again has weight at least `α (1 − w)/(m − 1)` before its evidence
starts, and gains odds of a factor `(1 − α) r` at each observation where every other explanation gives a
likelihood `r` times smaller. Its revival therefore takes a number of observations that grows with
`ln ((m − 1) / α)`, not with how long it was wrong. The price is a loss of `ln (1 / (1 − α))` per observation
while nothing changes; for a run with `s` changes of which explanation holds, the summed surprise exceeds that of
the best sequence of explanations by at most about `ln m + s · ln ((m − 1)/α) + T · ln (1/(1 − α))` (the bound of
fixed sharing, Herbster and Warmuth 1998, cited and not proved here).

## 88.5 What is kept apart

The weights change only on observations. An explanation's own predictions, and what was inferred from the
weights, never enter as observations: an agent that took them so would grow surer of whatever it already
believed. The surprise is the mixture's, so a noisy observation that every explanation expects to be noisy is
not surprising, and one that every explanation rules out is.

## 88.6 Judged by the others

A source that informs a belief can lead it astray, and once it has, the belief can no longer judge that source:
it agrees with the source because it came from it. The sources are instead judged by each other. Where `k`
sources report on the same thing at once, the reports are explained together by `k + 1` competing
explanations: all the sources work, or exactly one is broken. A broken source reports anything at all (the
open explanation of 88.2, the same for every source); the reports of those that work agree with one value,
wherever it is. The prior weight of each explanation is the product of the trust in each source, or of its
complement for the one broken.

For one source the explanations split in two: those in which it works and the one in which it is broken. The
odds that it works are multiplied by the ratio of their likelihoods, as in 88.1. If two sources agree and a
third lies far from both, the explanation "the third is broken" is the only one in which every working
source agrees; the third's odds fall by the likelihood of its distance, and the others' odds rise. The
belief does not enter. With two sources, when they disagree, each is blamed in proportion to the trust in the
other.
