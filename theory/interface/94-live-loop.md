# 94. The agent stepped by a host

An episode (§42) is given whole: its observations exist before the first one
is routed. An agent that runs beside something else, whether a person, a
device or another program, has no such episode. Its observations arrive one
step at a time for as long as the other side goes on, and what it does must
leave within the step. Here the stream of §42 is stepped from outside by a
*host*, which owns everything about the other side.

## 94.1 Channels and routes

A host names input channels `a_1, ..., a_m` and output channels
`b_1, ..., b_n`. Each carries a type identifier `τ(a_i)` or `τ(b_j)` and each
input a retention `r_i ≥ 0`. Channel names and type identifiers are the
host's; nothing here interprets them, and two channels carry the same type
exactly when their identifiers are equal.

Let `X` be the experts found in a folder of libraries (§93.4). An expert is
*eligible* when its contract takes one input and has no slots, it exports a
step, it declares its effects and declares none, and its cost is a whole
number of at least one. The loop grants no effects, so an expert that might
have any is left out rather than trusted. A *route* is a pair `(a_i, b_j)`
for which some eligible expert has the contract `τ(a_i) → τ(b_j)`; the
experts of a route are all of those. Routes are ordered by input, then by
output.

## 94.2 A step

In step `t = 1, 2, ...` the host gives each input channel an entry
`e_t(a_i)`, a string of bytes, or nothing. The loop

1. writes every entry that is given to working memory, entry `e_t(a_i)`
   under the clock `t` of channel `a_i` (§64), in one transaction;
2. for every route `(a_i, b_j)` whose input has a non-empty entry, asks the
   route's experts as the stream of §42 asks for one observation: with
   minimum cost among those whose confidence reaches the host's threshold,
   within the host's budget, which is granted anew each step, and with the
   route's last answer as the answer before;
3. returns for every route either the answer, that nothing was asked, or
   that asking failed.

A route's state is its last answer and what its experts have been paid and
confirmed. Routes share no state: the answer of `(a_i, b_j)` in step `t`
depends on `e_1(a_i), ..., e_t(a_i)` and on no other channel's entries.

## 94.3 What is kept

Channel `a_i` with retention `r_i > 0` holds after step `t` the entries of
the steps `s` with `t − r_i + 1 < s ≤ t` in which it was given one: the last
`r_i − 1` steps' entries can be looked back at. With `r_i = 0` every entry
is kept. The count of steps is the store's clock, so a loop opened again on
its store goes on from the step it stopped at.

A step's entries are stored before its answer is given. Let a loop be saved
after step `s` and its process end while the store's clock is `t`. Then
`t ≥ s`, and the entries of the steps `s + 1, ..., t` are kept although the
saved routes know nothing of them. A loop that goes on from both is at step
`t` with the route states of step `s`, and `t − s` is what its host is told.

The loop does not pace steps: a step ends when the host has its answers, and
the host decides when the next begins. Whether the agent keeps up with the
other side is therefore a measured property of a host and its experts, not a
guarantee of the loop.

## 94.4 Optional continuation

For a route with one streaming expert, replace the previous answer by a
bounded private state and a pending bit, initially zero. A step asks this
expert once if its cost fits and either a nonempty entry arrived or the
bit was set. It receives the new entry if present and the empty string
otherwise. An accepted transition supplies a chunk, updated state and the
next pending bit. An invalid or rejected transition returns no chunk and
clears both state and bit. No entry is written to the input channel merely
because a computation resumed. A session reset clears all route states.

Consequently a pending computation and new input cannot cause two calls
on the same route in a step. Whether a chunk reflects a correction depends
on the expert transition. Continuation alone gives no bound on its duration.
