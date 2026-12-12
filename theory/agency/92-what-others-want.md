# 92. What others want, from what they do

Chapter 90 measured another's choices against the goals it may have, and took those goals from the host. This
chapter learns them by watching the other act: inverse planning over a set of goals (Ramachandran and Amir,
2007; Baker, Saxe and Tenenbaum, 2009), and maximum-entropy inverse reinforcement learning over weights on
features of states (Ziebart et al., 2008, 2010). The other's moves, the model of how they go, the goals and
the features are the host's.

## 92.1 Inverse planning

The other is watched in a model `P` of how its moves go. For a goal `θ`, `Q_θ(s, a, k)` is the most it can
expect, by 90.1's planning, from taking `a` in `s` with `k` steps to go and acting best after. The other is taken
to act nearly best: it takes `a` with chance

`π_θ(a | s, k) = exp(β Q_θ(s, a, k)) / Σ_b exp(β Q_θ(s, b, k))`,

where `β ≥ 0` is how sure the watcher is that the other acts well: at `0` its moves say nothing; as `β` grows,
only best moves are expected. Valued at the last step only, a goal makes every move that keeps it in reach worth
the same while there are steps to spare, and such moves say nothing of it; where the other prefers to arrive
sooner, the value is counted at every state reached, `Q_θ(s, a, k) = Σ_{s'} P(s' | s, a) [v_θ(s') + V_θ(s', k − 1)]`. Watching moves `(s_t, a_t, k_t)`, the weight of a goal is

`P(θ | moves) ∝ P(θ) Π_t π_θ(a_t | s_t, k_t)`,

and the weights are the goals and their weights `w(θ)` of 90.1. What the other will do next is the mixture
`Σ_θ P(θ | moves) π_θ(a | s, k)`.

Where the goal may change from one episode to the next, the episodes `e = 1, …, E` are watched each afresh, and
the next episode's goal is weighed as one of those seen or a new one drawn from the prior, as in the predictive
of a Dirichlet process (Ferguson, 1973): `(Σ_e P_e(θ) + α P(θ)) / (E + α)`. Averaging the episodes alone gives a
goal not yet pursued almost no weight, however likely the next episode is to pursue it.

**Proposition 92.1 (what every move is worth alike says nothing).** Adding the same amount to `Q_θ(s, a, k)` for
every action `a` leaves `π_θ(· | s, k)` as it was. So goals that differ only by such amounts, for instance by a
constant added to every state's value, cannot be told apart by watching (Ng and Russell, 2000).

*Proof.* The factor `exp(βc)` is in every term of the numerator and the denominator. ∎

**Proposition 92.2 (moves that favour a goal raise its weight).** If every move seen is at least as likely under
`θ₁` as under `θ₂`, the ratio of their weights after watching is at least the ratio before.

*Proof.* The ratio after is the ratio before times `Π_t π_{θ₁}(a_t | s_t, k_t) / π_{θ₂}(a_t | s_t, k_t)`, each
factor at least one. ∎

## 92.2 Maximum entropy over paths

Where the goals are not a short list, the values are weights `w` on features `φ(s)` of states, and a path
`s₀, a₀, s₁, …, s_n` is worth `Σ_{t≥1} w · φ(s_t)`. Of the ways of choosing moves that give the features
seen, in expectation from the same starts, the one of greatest causal entropy (Ziebart, Bagnell and Dey, 2010)
is the soft policy

`Q(s, a, k) = Σ_{s'} P(s' | s, a) [w · φ(s') + V(s', k − 1)]`, `V(s, k) = log Σ_a exp Q(s, a, k)`, `V(s, 0) = 0`,

`π_w(a | s, k) = exp(Q(s, a, k) − V(s, k))`. The weights are fitted to the paths seen by greatest likelihood of
their moves. The gradient depends on how actions influence the distribution of later states.

**Proposition 92.3 (the log partition derivative is an expectation).** Over a nonempty finite set of paths `ξ`,
each with a weight `exp(a_ξ + t b_ξ)`, the derivative at `t = 0` of `log Σ_ξ exp(a_ξ + t b_ξ)` is
`Σ_ξ exp(a_ξ) b_ξ / Σ_ξ exp(a_ξ)`, the expectation of `b` under the weights at `t = 0`.

*Proof.* The derivative of `exp(a_ξ + t b_ξ)` is `b_ξ exp(a_ξ + t b_ξ)`, and that of the logarithm of a positive
sum is the derivative of the sum over the sum. ∎

For a finite model with transition probabilities independent of `w`, differentiate each action value
along a weight coordinate `i`. Write `D` for this derivative. By linearity and the chain rule,

`DQ(s,a,k) = Σ_{s′} P(s′ | s,a) [φ_i(s′) + DV(s′,k−1)]`,

`DV(s,k) = Σ_b π_w(b | s,k) DQ(s,b,k)`, with `DV(s,0) = 0`.

The second identity follows by differentiating the log of the sum of exponentials as in 92.3.
Each observed move contributes `DQ(s,a,k) − DV(s,k)` to the log likelihood derivative. This
compares expected future feature counts conditional on the move with those under the policy.
A zero-mean isotropic Gaussian prior of standard deviation `σ > 0` adds `−w_i / σ²` once to
the sum over all observations.

For deterministic transitions on a feasible path, the continuation derivatives cancel
between successive moves. This leaves the realized feature sum less its expectation from
the start. With stochastic transitions the sampled successor can differ from the expectation.
For example, if all actions have identical transitions, each move contributes zero even
when the realized features differ from their mean.

## 92.3 What is assumed

The watcher's model of how the other's moves go, and its `β`, are assumptions, and so is that the other acts
nearly best for one goal held over the moves watched. An other that acts on a wrong belief is read as wanting
what its moves would serve in the watcher's model (Evans, Stuhlmüller and Goodman, 2016, treat such errors).
Watching settles goals only up to the changes of 92.1.

## References

- Baker, C. L., Saxe, R. and Tenenbaum, J. B. (2009). Action understanding as inverse planning. *Cognition*
  113, 329–349.
- Ferguson, T. S. (1973). A Bayesian analysis of some nonparametric problems. *Annals of Statistics* 1,
  209–230.
- Evans, O., Stuhlmüller, A. and Goodman, N. D. (2016). Learning the preferences of ignorant, inconsistent
  agents. *AAAI*.
- Ng, A. Y. and Russell, S. (2000). Algorithms for inverse reinforcement learning. *ICML*.
- Ramachandran, D. and Amir, E. (2007). Bayesian inverse reinforcement learning. *IJCAI*.
- Ziebart, B. D., Maas, A., Bagnell, J. A. and Dey, A. K. (2008). Maximum entropy inverse reinforcement
  learning. *AAAI*.
- Ziebart, B. D., Bagnell, J. A. and Dey, A. K. (2010). Modeling interaction via the principle of maximum causal
  entropy. *ICML*.
