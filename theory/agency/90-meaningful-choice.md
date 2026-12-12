# 90. Meaningful choice, for oneself and for others

Empowerment (Klyubin, Polani and Nehaniv, 2005; Salge, Glackin and Polani, 2014) measures how many futures an
entity can bring about by what it does. Raising it for others has been proposed as what a helping agent should
want (Du et al., 2020; Franzmeyer, Malinowski and Henriques, 2022). A count of futures, though, counts bad ones,
ones the entity cannot really reach, ones it does not know it has, and ones others take from it. This chapter
splits a choice into five parts, folds them into one worth, says how to raise that worth for several entities
without sacrificing any of them, and when to explore for it. The entities, states, actions, goals and models
are the host's; the rules here name none of them.

## 90.1 Five parts of a choice

An entity starts in state `s₀` and acts for `n` steps. What it may come to want is a set of goals `θ`, weighed
by `w(θ) ≥ 0` with `Σ_θ w(θ) = 1`; reaching state `s` is worth `v_θ(s) ∈ [0, 1]` to goal `θ`, judged at the
last step. Three models say where its actions lead: `P_alone`, the world as it is with others not acting;
`P_among`, the world as it is with others acting as they will; and `P_held`, the world as the entity believes it
to be. Not choosing is a fixed default policy `δ`. For a policy `π` and model `P`, `J_θ(π, P)` is the expected
`v_θ(s_n)` from `s₀`, and `π*_θ(P)` a policy that makes it greatest in `P`.

- *Quantity*: `R_n`, the states reachable with a positive chance in `n` steps in `P_alone`, and the count
  `log |R_n|`. Where every move is sure this is the `n`-step empowerment, the capacity of the channel from
  action sequences to `s_n`; otherwise it bounds that capacity above.
- *Quality*: `B_θ = max_{s ∈ R_n} v_θ(s)`, the best that can happen.
- *Accessibility*: `A_θ = J_θ(π*_θ(P_alone), P_alone)`, what the entity can secure with its own moves, as
  they really go.
- *Understanding*: `U_θ = J_θ(π*_θ(P_held), P_alone)`, what it secures acting on what it believes.
- *Autonomy*: `F_θ = J_θ(π*_θ(P_held), P_among)`, what is left of that with others acting.

Against not choosing, `D_θ = J_θ(δ, P_among)`, the **meaningful choice** is

`M = Σ_θ w(θ) (F_θ − D_θ)`:

what being able to choose is worth over the goals the entity may have. The mean of `B_θ` over goals is the
average best attainable, the power of Turner et al. (2021) with a final-state value; quantity and quality
together. `U − F` is what others' acting costs the entity's choice; it is negative where others help. `M` may be
negative too: acting on a wrong belief can do worse than not choosing at all.

**Proposition 90.1 (the parts are ordered).** For every goal, `B_θ ≥ A_θ ≥ U_θ`.

*Proof.* `J_θ(π, P_alone)` averages `v_θ` over final states, each of them in `R_n`, so it is at most `B_θ`;
`π*_θ(P_alone)` is the best policy in `P_alone`, so no other policy, the believed one included, does better. ∎

**Proposition 90.2 (a choice that changes nothing is worth nothing).** If, with others acting, every policy
leads to the same distribution of final states, then `M = 0`.

*Proof.* Then `F_θ = D_θ` for every goal. ∎

**Proposition 90.3 (more choices alone add nothing).** Adding to `R_n` states that no goal values above some
state already reachable raises the count and leaves every `B_θ` as it was.

*Proof.* The greatest of `v_θ` over the larger set is attained in the smaller one. ∎

## 90.2 Raising it for everyone, with a floor for each

Several entities `i`, the agent among them. Each action `a` of the agent changes the world, and with it each
`M_i(a)`. Four rules choose among the actions:

- *own*: the greatest `M_agent(a)`. It can take from others what it gives itself.
- *total*: the greatest `Σ_i M_i(a)`. It can sacrifice a few for many.
- *least*: the greatest `min_i M_i(a)` (Rawls, 1971). It protects the worst off, and may give up much for others
  to gain little for them.
- *floored*: each entity has a floor `f_i`, the host's; for example what it would have if the agent did nothing,
  so that nobody is worse off for the agent's acting. Of the actions that keep every `M_i(a) ≥ f_i`, the one of
  greatest total; where none does, the one of least total shortfall `Σ_i (f_i − M_i(a))⁺`, then of greatest
  total.

**Proposition 90.4 (what the floored rule chooses).** If some action keeps every floor, the floored choice keeps
every floor, has the greatest total of the actions that do, and no action at all is as good for every entity
and better for one.

*Proof.* The first two by the rule. An action at least as good for every entity keeps every floor too; if it
were better for one, its total would be greater. ∎

A floor on the meaningful choice protects only what an entity can make of its choices now. A choice it does
not know it has adds nothing to `M`, so taking that choice away costs it nothing by this measure, and telling it
afterwards is then worth nothing either. A host that wants such choices kept floors a part that does not depend
on the entity's belief, such as what it could reach, `Σ_θ w(θ)(A_θ − D_θ)`.

The value of information (89.1) needs one worth for each action in each world, so the floors are given a price:
`W_λ(a) = Σ_i M_i(a) − λ Σ_i (f_i − M_i(a))⁺`.

**Proposition 90.5 (a price that chooses the same).** Let `T` be the greatest total of any action less the
least, and `ε > 0` the least shortfall of an action that misses a floor. If some action keeps every floor and
`λ > T / ε`, the action of greatest `W_λ` keeps every floor and has the greatest total of those that do.

*Proof.* An action that keeps every floor has `W_λ` equal to its total. One that misses has
`W_λ ≤ total − λε < total − T`, below the total of every action. ∎

## 90.3 Exploring to open up choices

An agent that does not know how the world works does not know what its actions do to others' choices. Its
belief weighs worlds `h`; an action is worth `W_λ(a, h)` in world `h`. A look, or a trial taken only to learn,
is worth 89.1's `G` with `U(a, h) = W_λ(a, h)`, and by 89.2 a look that cannot change what raises the shared
choice is worth nothing, however much it tells about the world. Exploring for information alone buys certainty
about worlds that call for the same action; exploring for the agent's own choices learns only what opens them
for itself.

## 90.4 What is assumed

The goals and their weights, the three models, the default and the floors are the host's; chapter 92 learns
the goals and their weights by watching. The horizon is finite and only the last state is valued. Values lie in `[0, 1]` for every
entity, so that the meaningful choices of different entities can be added and compared: comparing them is
itself an assumption. The count is taken in `P_alone`.

## References

- Du, Y., Tiomkin, S., Kiciman, E., Polani, D., Abbeel, P. and Dragan, A. (2020). AvE: Assistance via
  empowerment. *NeurIPS*.
- Franzmeyer, T., Malinowski, M. and Henriques, J. F. (2022). Learning altruistic behaviours in reinforcement
  learning without external rewards. *ICLR*.
- Klyubin, A. S., Polani, D. and Nehaniv, C. L. (2005). Empowerment: a universal agent-centric measure of
  control. *IEEE Congress on Evolutionary Computation*.
- Rawls, J. (1971). *A Theory of Justice*. Harvard University Press.
- Salge, C., Glackin, C. and Polani, D. (2014). Empowerment — an introduction. In *Guided Self-Organization:
  Inception*, Springer.
- Turner, A. M., Smith, L., Shah, R., Critch, A. and Tadepalli, P. (2021). Optimal policies tend to seek power.
  *NeurIPS*.
