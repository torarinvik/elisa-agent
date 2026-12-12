# 91. Watching, doing, and what would have been

That two things go together does not say that one makes the other happen, and an agent that acts on how
things go together can do what was never going to help. Pearl (2009) orders the questions in three rungs:
what goes with what (watching), what happens if something is made so (doing), and what would have happened, in
a case already seen, had something been otherwise. This chapter states the three on finite causal models, says
how competing models are told apart, and when doing is needed. The variables, their values and the models are
the host's.

## 91.1 Three rungs

A causal model has variables `X₁, …, X_m` in an order in which each variable's parents come before it. Each
variable is made by its own mechanism from its parents and a noise of its own, `X_j = f_j(pa_j, U_j)`; the
noises are independent, each with finitely many values `u` of chance `q_j(u)`. A choice of every noise makes
every variable, so the model gives the chance of anything as a sum over the choices of noise.

- *Watching*: `P(y | x)`, from the rows in which `x` was seen.
- *Doing*: `P(y | do(x))`, from the model in which the mechanism of `X` is replaced by the constant `x`.
- *What would have been*: `P(Y_{x'} = y | e)`, for a case in which `e` was seen. Weigh each choice of noise by
  its chance given `e`; in each, make `X` be `x'` and the rest by their mechanisms; add up the chance that `Y`
  is `y`.

**Proposition 91.1 (watching is doing where nothing drives both).** Assume the three-variable model
`Z → X`, `Z → Y`, `X → Y` with independent noises and `P(x | z) > 0` for every supported `z`. Then `P(y | do(x)) = Σ_z P(z) P(y | x, z)`; if `X` does not depend on `Z`, this is
`P(y | x)`.

*Proof.* Replacing the mechanism of `X` removes the factor `P(x | z)` from `P(z) P(x | z) P(y | x, z)`, which
leaves the first sum. If `P(x | z) = P(x)` for every `z`, then
`P(y | x) = Σ_z P(z) P(x) P(y | x, z) / Σ_z P(z) P(x)`, and `P(x)` cancels. ∎

More generally, a sufficient back-door adjustment set contains no descendants of `X` and blocks
every path from `X` to `Y` entering `X` by an arrow. Adjustment from observations also needs overlap.

**Proposition 91.2 (watching cannot tell which way a cause runs).** For two variables, a model in which `X`
makes `Y` and one in which `Y` makes `X` can represent the same joint distributions. On their support,
`P(x) P(y | x) = P(x, y) = P(y) P(x | y)`. Under `do(x)`, the first predicts `Y` by `P(y | x)` and the second by
`P(y)`, which differ for some supported `x, y` when the variables are dependent.

*Proof.* Both factorisations are the definition of the conditional chances. ∎

**Proposition 91.3 (what would have been, unchanged, is what was).** If `P(e) > 0` and `x'` is the `x` that was seen, then
`P(Y_{x'} = y | e) = 1` for the `y` seen in `e`.

*Proof.* Every choice of noise with a positive chance given `e` makes `e` by the mechanisms; making `X` what it
already was changes none of them. ∎

**Proposition 91.4 (doing does not settle what would have been).** Two models can agree on `P(y | do(x))` for
every `x` and disagree on what would have been. Let `U` and `X` be independent fair coins; in one model `Y = X ⊕ U`, in the other
`Y = U`. Under each, `P(Y = 1 | do(x)) = ½` for both `x`. Having seen `X = 1, Y = 1`, the first says that `Y`
would have been `0` had `X` been `0`, the second that it would have been `1`.

*Proof.* Having seen `X = 1, Y = 1`, the first model leaves only `U = 0`, under which `X = 0` makes `Y = 0`; the
second leaves only `U = 1`, under which `Y = 1` whatever `X` is. ∎

What would have been is thus a claim about mechanisms that no experiment on a population settles; a model of
them is an assumption that the host makes, and is to be reported as such.

## 91.2 Learning which causes hold

The structures that may hold, each a choice of parents for every variable with no variable its own ancestor,
compete as explanations of the rows seen (chapter 88). A structure gives each variable's values, for each
choice of its parents' values, a Dirichlet prior; with the prior of Heckerman, Geiger and Chickering (1995),
weight `κ / (q_j r_j)` for each of `r_j` values and `q_j` choices of parents, Markov-equivalent structures with complete data are given the same evidence by watched rows. A row in which some variables were set is scored
by the mechanisms of the rest only: a variable that was set says nothing of how it is made (Cooper and Yoo,
1999), so rows made by doing tell apart what watching cannot.

What to do next is the setting whose row is expected to tell most: of watching and every choice of variables
to set and values to set them to, the one of greatest expected gain in information about the structure,
`expected_test_gain` (§65) with the negative entropy of the weights as the continuation. Where a decision rests
on the structure, the worth of the experiment for that decision (89.1) takes the place of information.

## 91.3 What is assumed

The variables are given and finite; no mechanism of the model is left out of it, and the noises are
independent; a common cause that is not a variable of the model breaks this, so the causal interpretation may fail even when the observed distribution fits. The structures compared are the host's or all of those with a bounded number of
parents. What would have been needs the mechanisms, not only how a population answers to doing (91.4).

## References

- Cooper, G. F. and Yoo, C. (1999). Causal discovery from a mixture of experimental and observational data.
  *Uncertainty in Artificial Intelligence*.
- Heckerman, D., Geiger, D. and Chickering, D. M. (1995). Learning Bayesian networks: the combination of
  knowledge and statistical data. *Machine Learning* 20, 197–243.
- Pearl, J. (1993). Comment: graphical models, causality and intervention. *Statistical Science* 8, 266–269.
- Pearl, J. (2009). *Causality: Models, Reasoning, and Inference*, second edition. Cambridge University Press.
