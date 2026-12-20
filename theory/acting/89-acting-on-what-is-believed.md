# 89. Acting on what is believed

An agent rarely knows the world it acts in. It holds a belief: a weight on each of several worlds it might be
in (chapter 88). This chapter is about acting on such a belief: what to look at, how to plan when the world is
not known, what to foretell before acting, how to reach what is far, and how far to look ahead. Throughout,
the worlds, actions, observations and values are the host's; the rules here name none of them.

## 89.1 Looking where it matters

A belief `b` weighs worlds `h`; an action `a` is worth `U(a, h)` in world `h`. Acting now is worth
`V(b) = max_a Σ_h b(h) U(a, h)`. A look shows an outcome `o` with chance `ℓ(o | h)` in world `h`; after it the
belief is `b_o` and acting is worth `V(b_o)`. The look is worth what it adds over acting now, less its price `c`:

`G = Σ_o P(o) V(b_o) − V(b) − c`, where `P(o) = Σ_h b(h) ℓ(o | h)`.

This is the value of information of Howard (1966), and `expected_test_gain` (§65) with the continuation `V`.
A look is taken only where `G > 0`; of several, the one of greatest `G`; when none is worth its price, the agent
acts. Looking where the belief is most uncertain is a different rule: it buys certainty about worlds that call
for the same action.

**Proposition 89.1 (a free look never lowers what acting is worth).** `Σ_o P(o) V(b_o) ≥ V(b)`.

*Proof.* `P(o) b_o(h) = b(h) ℓ(o | h)`, so for every action `a`,
`Σ_h b(h) U(a, h) = Σ_o P(o) Σ_h b_o(h) U(a, h) ≤ Σ_o P(o) V(b_o)`; take the greatest `a`. ∎

**Proposition 89.2 (a look that cannot change the choice is worth nothing).** If one action is best whatever
the look shows, `Σ_o P(o) V(b_o) = V(b)`, and a look with a price is never taken.

*Proof.* Both sides are then the worth of that one action, by the identity in the proof of 89.1. ∎

## 89.2 Plans that branch on what is seen

Where the world is not known, a plan is a tree: an action, then for each outcome that may be seen a plan for
what follows. Each world `h` says what an action does from a state and what is seen after it. The belief over
pairs of world and state is moved on by each action and narrowed by each outcome, and a plan is valued by
looking `d` steps ahead:

`Q(b, a, d) = Σ_o P(o | b, a) [r(b, a, o) + V(b_{a,o}, d − 1)]`, `V(b, d) = max_a Q(b, a, d)`, `V(b, 0) = L(b)`,

with `L` the host's value of what lies beyond the horizon. A discount `γ ≤ 1` may weigh what follows,
`Q = Σ_o P(o) [r + γ V(b_{a,o}, d − 1)]`: without it, a plan that wastes a step now and one that wastes it last
are worth the same within the horizon, and a planner may put the waste first again at every step. Looks are actions that change no state. Two fixed
rules are compared with it: to plan for the likeliest world and plan again when what is seen departs from it,
and to plan one sequence of actions for all worlds at once, which sees nothing on the way.

**Proposition 89.3 (branching is never worse than one sequence).** At every depth, the best plan that may
branch on what is seen is worth at least the best one that may not.

*Proof.* A sequence is a tree that takes the same branch whatever is seen, so the trees include the sequences;
at each step the choice after an outcome can be the choice made without it, as in 89.1. ∎

**What lies beyond the horizon.** Valuing the belief at the horizon at nothing makes a plan that averages over
worlds blind to what it learns there: where most of what an untried action may do leads away from the goal,
trying it loses within the horizon and what it teaches pays only beyond it, so the planner keeps to an action it
knows even when that action achieves nothing. A known remedy (rollout; Bertsekas, Tsitsiklis and Wu, 1997)
values the belief at the horizon by following a simple base policy from it: in each world weighed, the base
policy acts on the belief it would then hold, narrowed by what it sees. Acting on the likeliest world is such a
base policy, and its value already counts what it learns on the way.

**Proposition 89.8 (a rollout is never worse than its base policy).** Let `W(b)` be what the base policy is
worth from belief `b`, and let the rollout choose, from `b`, the action of greatest `Q(b, a) = r(b, a) +
γ Σ_o P(o | b, a) W(b_{a,o})`. Then `max_a Q(b, a) ≥ Q(b, π(b)) = W(b)`, where `π(b)` is the base policy's
action; by induction over the steps taken, following the rollout is worth at least `W` from every belief.

*Proof.* The base policy's action is among those the rollout chooses from, and `W(b)` is the worth of taking it
and then following the base policy. The induction is that of Bertsekas, Tsitsiklis and Wu (1997). ∎

## 89.3 Foretold before acting

A model that foretells what an action will bring says so before the action is taken, as a chance for each
outcome, and is scored when the outcome comes by the log of the chance it gave it. Two things follow. A model is
best scored, in expectation, by saying what it believes (the log score is proper); and a forecast made after the
outcome is seen tells nothing, since it can give the outcome chance one and score the most possible.

**Proposition 89.4 (the log score is proper).** For chances `p` and `q` over the same outcomes, both positive and
each summing to one, `Σ_o p(o) log q(o) ≤ Σ_o p(o) log p(o)`.

*Proof.* `log x ≤ x − 1`, so `Σ_o p(o) log (q(o) / p(o)) ≤ Σ_o (q(o) − p(o)) = 0`. ∎

**Proposition 89.5 (a forecast made afterwards scores the most).** For every chance `q ≤ 1`, `log q ≤ log 1 = 0`.

Competing models are kept as the explanations of chapter 88, each scored only on what it foretold before; the
open explanation grows when none of them foretells well, and that is the time to plan again or to learn a new
model. A model judged after it was fitted to what it is judged on looks better than it is, and the more so the
more freely it was fitted.

**Sequence loss of a mixture.** Let each predictor assign conditional
probabilities to the same outcomes before they are seen. Give predictor
`j` prior mass `w_j`, with nonnegative masses summing to one. Let `P_j(t)`
be its joint probability of the first `t` outcomes and
`M(t) = Σ_j w_j P_j(t)`. Start with `M(0) = 1` and suppose all prefix
masses are positive. Updating each posterior weight in proportion to the
probability assigned to the observed outcome makes the next predictive
probability `M(t+1) / M(t)`. The negative log scores telescope to
`−log M(n)`. Since `M(n) ≥ w_j P_j(n)`, the mixture loses at most
`−log w_j` more than any component with positive prior and joint mass.
An equal two-component prior therefore costs at most `log 2` nats per
sequence. Resetting the prior starts a new bound. Switching between
components or measuring the rewards of actions chosen by the mixture
requires a separate argument.

## 89.4 Goals within goals

A search that looks at most `B` ways from each state finds a way of length `n` after at most `B^n` states. A
goal far away is reached instead through waypoints: states that the ways to it have passed through before. With
`k` legs, each of length at most `m`, the search costs at most `k · B^m` states.

**Proposition 89.6 (legs cost less than the whole).** For `B ≥ 2`, `k ≥ 1` and `m ≥ 1`, `k · B^m ≤ B^(k·m)`.

*Proof.* `B^(k·m) = B^m · B^((k−1)·m) ≥ B^m · 2^(k−1) ≥ B^m · k`. ∎

Waypoints are learned from the ways that reached goals before: a state passed by many of them lies on a way
between many starts and goals, as bottleneck states do (McGovern and Barto, 2001; Şimşek and Barto, 2008).
The legs are planned from the nearest waypoint to the next, and a leg that cannot be planned within its budget
is a sign that a waypoint is missing or no longer holds.

## 89.5 How far to look ahead

Looking `d` steps ahead costs search; acting on a shallower look may choose worse. The objective is fixed: at
every depth the same `L` values what lies beyond the horizon, so a deeper look changes only how well the
objective is served, never what it is. For each context `x` the agent learns, in hindsight, how much a look of
depth `d` lost against the deepest it made there, `g(x, d)`, and looks to the depth that loses least for its
cost: a reflex at depth nought where nothing deeper has helped, tactics or strategy where it has
(Russell and Wefald, 1991).

**Proposition 89.7 (estimates within ε lose at most 2ε).** If every estimate `ĝ(d)` of the net worth `g(d)` of
looking to depth `d` is within `ε` of it, the depth of greatest estimate is worth at least the best less `2ε`.

*Proof.* `g(d̂) ≥ ĝ(d̂) − ε ≥ ĝ(d*) − ε ≥ g(d*) − 2ε`. ∎

## 89.6 What is assumed

The worlds weighed are given or learned elsewhere: none of these rules finds a world not among them, beyond the
open explanation of 88.2 saying that none fits. Outcomes are finite. The values are the host's, and so is the
price of a look and of a step of search. 89.6 counts only states looked at, not the cost of each. 89.8 holds
for the worth under the belief: where the worlds weighed miss the truth, a rollout can do worse than its base
policy in fact.
