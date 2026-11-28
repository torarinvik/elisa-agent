# 81. A skill passed along a chain

§52 bounds what one teacher must show one learner. Here each learner, once taught, is the
teacher of the next, and the first teacher is gone. The chapter states when the error of the
`n`th learner has a bound that does not grow with `n`, when it has none, and the account by
which teaching is compared with learning alone. It assumes nothing of the learner or the task
beyond the recurrences it names; whether a given way of teaching meets one is measured.

## 81.1 Model

A **chain** is a sequence of learners. Learner `0` is taught by whoever knows the skill; learner
`n + 1` is taught by learner `n` and by nobody else. The **error** `e n` of a learner is the
share of fresh runs it fails acting alone, its teacher gone, a number between nought and one.

A way of teaching **recovers** a share `c` between nought and one, at an **own shortfall** `d`,
when for every `n`

    e (n + 1) ≤ (1 - c) · e n + d.

The share `c` is how much of what the teacher has wrong the pupil does not take on; `d` is what
the pupil lacks though all it was taught was right. A pupil that keeps whatever it is shown
recovers nothing: its lessons are wrong as often as its teacher is, and `c = 0`.

## 81.2 The bound

**Theorem 81.1 (a level no learner passes).** Let a way of teaching recover `c ≤ 1` at own
shortfall `d`. If `e 0 ≤ M` and `d ≤ c · M`, then `e n ≤ M` for every `n`.

The least such level is `d / c` when the first learner is under it. With `c = 1` it is `d`: every
learner of the chain errs as a pupil of a faultless teacher does.

**Theorem 81.2 (the first shortfall fades).** With `d = c · L`,
`e n - L ≤ (1 - c)^n · (e 0 - L)` for every `n`.

So what the first teaching lacked beyond the level is kept by the `n`th learner in at most the
share `(1 - c)^n`, and a poor first learner does not mark the chain.

**Proposition 81.3 (a pupil no worse than its teacher).** If `d ≤ c · e n` then
`e (n + 1) ≤ e n`.

A pupil therefore passes its teacher exactly where the teacher is above the level: the ratio of
a pupil's score to its teacher's is at least one there.

**Proposition 81.4 (nothing recovered, no bound).** For every `d > 0`, every `e 0` and every
level `M` there is a sequence with `e (n + 1) = e n + d` for all `n` and `e n > M` for some `n`.

The recurrence with `c = 0` thus allows the error to pass any level: a chain of copying pupils
has no bound from this account, and an error capped at one is reached in about `1 / d` learners.

## 81.3 Lessons counted by what the world paid

Let the world **pay** a run or not when it ends, and let a pupil keep the lessons of a run only
if the run was paid. Write `q` for the share of kept lessons that are wrong, and `δ(m)` for the
error of a learner taught `m` right lessons, falling in `m`.

Keeping only paid lessons removes wrong lessons and removes none that a paid run held, so it
lowers `q`; but of `r` runs taught by a teacher of error `e` about `(1 - e) · r` are paid, and
the pupil is left `m · (1 - e)` lessons where a pupil of a faultless teacher has `m`. Its error
is `δ(m · (1 - e))`, which rises with `e`: the chain can fall though nothing wrong is passed on.

A lesson is **counted** when its run was paid, and teaching **to a count** goes on until `m`
lessons are counted. Then every learner of the chain is taught `m` lessons of which a share `q`
is wrong, whatever its teacher's error, and its error is that of a learner so taught: the
recurrence holds with `c = 1` and `d = δ(m)` raised by what a share `q` of wrong lessons costs.
The teacher plays `1 / (1 - e)` runs for each run counted, which is bounded since `e ≤ M`.

## 81.4 The account of cost and gain

The **cost** of a learner to a moment is, in passes of one frame through one net: the frames
acted on, once for each net asked at them (its own and its teacher's), and the frames learned
from at each step of learning. A message between two learners costs one pass.

For a **bar**, a score fixed beforehand, the **teaching gain** of a link is the cost at which a
learner alone first reaches the bar, over the cost at which the taught pupil first reaches it,
the teacher's passes being part of the pupil's cost. The **carry-on** of a link is the pupil's
score over its teacher's. Every score is taken alone, from saved weights, the teacher gone.

A chain keeps a skill when its carry-on is at least one wherever the teacher is above the level
(81.3) and its gain stays above one; by 81.1 the first is a property of `c` and `d` alone.

## 81.5 What is assumed and what is left open

The recurrence is an assumption on a way of teaching, to be measured for it: that counting by
pay gives `c` near one requires that a paid run seldom holds a wrong lesson, which fails where
a run is paid in spite of its mistakes. Nothing here says how fast `δ` falls, so the count that
puts the level under a bar is found by trial. Pay that comes only when a run ends judges the
run whole; a pupil judged step by step (§52, §76.13) can recover what such pay cannot.
