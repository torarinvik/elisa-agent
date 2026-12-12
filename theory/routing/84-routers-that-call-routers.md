# 84. Routers that call routers

In chapter 83 every expert that might be asked is in one list. An expert may also be a **router**: asked,
it answers nothing but leads to further experts, perhaps after doing part of the work, so that they find
the situation changed. Routers may lead to routers, and several may lead to the same expert. This chapter
says when such depth helps and when it cannot, and how to search through it. It gives routers, experts
and situations no meaning.

## 84.1 Model

At each choice the experts offered have **chances** of being the one that leads to what is wanted, none
below nought and at most one together. What a router leads to has the router's own chance times its chance
there, so no more than the router's. An expert come to by a path of `D` choices has the product of `D`
chances.

Everything that may be asked next **waits**: at first the experts first offered. The likeliest is asked.
If it is a router, what it leads to joins those waiting. This goes on until an expert confirms.

## 84.2 A wrong branch is left at once

**Proposition 84.1 (nothing less likely first).** Whatever is asked before the expert wanted is at least
as likely as it is, however the routers lie.

**Proposition 84.2 (counting levels searched).** Fix a reachable target of chance `π > 0`.
Assume the search always selects a highest-chance waiting occurrence, without pruning the
target path. In any prefix through the first visit to the target or ending earlier, let `L`
count the distinct levels visited. At most `L/π` occurrences are asked in that prefix.

*Proof.* Count paths separately even if they end at the same expert. At the first level
the sum of chances is at most one. Each parent distributes at most its own chance to its
children, so the same bound holds at every level by induction. By 84.1 each occurrence
in the prefix has chance at least `π`. Thus each visited level contributes at most `1/π`
occurrences. Summing over the visited levels gives the bound. ∎

The target's depth alone cannot bound the search. Give the root a router of chance 0.6
and a target of chance 0.4. Let the router lead through six more routers to a silent leaf,
each transition certain. All eight occurrences on that branch precede the target at depth
one. With an infinite chain the target may never be reached. A finite maximum depth of
the entire tree bounds `L`. The counting argument requires ordering by chance, which holds
for equal positive costs without exploration.

**Proposition 84.3 (errors multiply).** Choices that are each right at least a share `r` of the time are
all right at least `r^D`, where each is right as often whatever the others were.

Three choices each right nine times in ten are right together 73 times in a hundred. Where a choice is
final, that is a bound on the answers found. Where branches can be left it is not: `π` is smaller and more
is asked, but by 83.3 the expert is found.

## 84.3 What depth is for

A list whose chances are the products of 84.1 asks the same experts in the same order, and no routers
beside them. So where every expert can be listed, depth brings no better choice. It may save reading the
keys of experts far down the list, which is cheap, and it costs the routers asked. Two levels can be better
only if the deeper one reads something that the list does not.

That is so when **the work is done in steps**. If what is wanted is one expert after another, `N` experts
make up to `N^D` chains of `D`.

**Proposition 84.4 (a list serves what it holds).** A list of `M` chains serves at most `M` of them.

A key must be made for every chain listed, so the list's cost is set by `N^D`. Routers need the keys of
the `N` experts at each choice. The price is the first choices: they are made before the work is far enough
on to be recognised, so their chances are lower than a listed chain's, and the upper bound in 84.2 grows for fixed search depth.

The two go together. A chain that was found can be **kept** as an expert of its own, with the situation it
was found in as its key. It then waits beside the routers and is asked at once where it fits. By 83.1 it
pushes each of the others back by one place at most. No credit need be shared out over the choices that led
to it, since the whole chain was right.

## 84.4 When to go no further

**Proposition 84.5 (worth its cost).** Let an expert have chance `p` of being the one wanted, cost `c`
and be worth `w` if it is. Asking it gains on average exactly where `p w ≥ c`. Of two experts at most one
of which will do, the one with the larger `p / c` is better asked first. If a router is not worth asking,
neither is anything it leads to that costs no less.

So what waits is taken in order of `p / c`, and a search that knew its chances would end when the first of
them has `p w < c`. This weighs going deeper against what it costs, where a threshold on the chance alone
would not. But it needs chances that mean what they say: a description that is sure where it should not
be stops too early. A cap on what the search may cost needs no chances.

With unequal costs the order is by `p / c`, and 84.1 speaks of `p / c` in place of chances. It then asks that
nothing a router leads to has a larger one than the router, which a router cheaper than its experts ensures.

## 84.5 What is left open

Routers are taken to be cheap to ask beside the search they save. What a first choice can be told from is
the whole situation, in which the second step's work is mixed in; a better first choice would have to undo
it. How a router that is missing should come to be, where the same kind of situation keeps finding nothing,
is not said here.

In Lean 84.1 is `NCA.asked_before_is_likelier`, 84.2 `NCA.level_below_no_more`, `NCA.likely_are_few` and
`NCA.asked_over_levels`, 84.3 `NCA.chain_right_at_least`, 84.4 `NCA.listed_serve_no_more`, and 84.5
`NCA.likelier_for_its_cost_first`, `NCA.asking_gains_iff` and `NCA.unworthy_router_leads_nowhere`.

[Theory index](../../THEORY.md)
