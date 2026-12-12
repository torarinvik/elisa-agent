# 86. When to change an expert, and when to make something new

Chapter 43.8 gives each key, a piece in a region, one number: a plasticity smoothed toward `s(1 − w)` for
surprise `s` and stability `w`. That number answers two questions at once, whether something is wrong and
whether the piece may be changed, and so a piece that many routes rely on stays shut however long it fails.
This chapter keeps the two apart, tells the reasons for surprise apart, and says when a new expert is due.
Nothing here admits a change: every changed or new expert is a candidate until the gate admits it (43.1).

## 86.1 Need and permission

Beside the plasticity `p` of 43.8, which is the **permission** to change a piece in place, keep its **need**

    n' = (1 − η)n + η·s,

the same smoothing with the stability left out. Both open at `hi` and close at `lo`, as in 43.8.

**Proposition 86.1.** Let `0 ≤ η ≤ 1`, `0 ≤ s` and `0 ≤ w ≤ 1`.

1. If `p ≤ n` then `p' ≤ n'`. So from equal starts permission never passes need.
2. Under a constant surprise `s`, after `k` windows `n = s − (1 − η)^k (s − n₀)`. So for `0 < η` and any level
   `h < s`, need is above `h` after finitely many windows, whatever the stability.
3. If `p ≤ c` and `s(1 − w) ≤ c` then `p' ≤ c`. A closed piece remains closed if its initial permission and every signal are below `hi`.

With positive rate, constant surprise above `hi`, equal closed starts and signals below `hi`, need eventually opens while permission remains shut. This argument assumes exact arithmetic and exponential smoothing. In Lean: `NCA.permission_le_need`, `NCA.need_after`,
`NCA.need_passes` and `NCA.permission_stays_below`.

## 86.2 What is asked for

| Need | Permission | Asked for |
|---|---|---|
| shut | any | nothing |
| open | open | a change of the piece in place |
| open | shut | something beside the piece: a correction, an adapter, or a new expert |

What is put beside a piece leaves the piece as it is, so every route that relied on it computes what it did.

## 86.3 Reasons for surprise

Need says that something is wrong and not what. For a key, take from the record of its cases: `m` earlier
cases with a share `b` failed, the `n` latest with a share `r` failed, the share `f` of the latest failures
whose situations are **familiar**, as the host judges it, and, where other installed experts were tried on the
latest failures, the least share `e` of them that one of those fails. With an allowance

    ε = sqrt((1/n + 1/m) · ln(1/δ) / 2),

and levels `high` for a share of failures and `half` for a share of situations, the reason is the first that
holds:

| Reason | Holds when | Calls for |
|---|---|---|
| none | there are no latest cases or `r` is low | nothing |
| a wrong prediction | no earlier cases | a correction |
| noise | `r − b ≤ ε` and `b` is low | waiting |
| a wrong prediction | `r − b ≤ ε` and `b` is high: it was never right here | a correction |
| a known context | another expert fails few of the failures: `e` is low | asking that expert here |
| something unfamiliar | `f < half`: the failures lie in situations not met before | more cases, before anything is made |
| an unknown context | the piece still succeeds on part of the latest cases | a new expert beside it |
| a lasting change | it fails nearly all the latest cases | a change in place, or a new expert where shut |

**Proposition 86.3 (noise is seldom taken for change).** If earlier and latest cases fail independently with
the same probability in two disjoint windows fixed in advance, with positive sizes and `0 < δ < 1`, then `r − b > ε` with chance at most `δ`. This is Hoeffding's inequality for the difference of two
means and is not proved here. This bound covers one comparison. Repeated tests and the adaptive
earlier record, which stops accepting cases when the difference exceeds the allowance, use this
threshold as a heuristic. They have no such false alarm guarantee.

Familiarity and the other experts' failures are the host's to measure; the frame gives them no meaning beyond
shares between nought and one.

## 86.4 A new expert, and its place

A reason may pass. A new expert is **due** for a key when a reason that calls for one has held for a given
number of windows running; a window with any other reason starts the count again. The expert is made by
whatever the host installed for making them, from the failures that called for it. Its **place** is beside the
piece it was split from: among the same experts, under a key drawn from those failures, so that it is asked
where they recur and the old piece where they do not (83). It enters as a candidate like any other.
