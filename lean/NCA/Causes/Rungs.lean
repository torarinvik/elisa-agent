import Mathlib.Tactic

/-! Watching, doing and what would have been (§91): watching is doing where nothing drives both, watching
cannot tell which way a cause runs, what would have been unchanged is what was, and doing does not settle what
would have been. -/
namespace NCA

open Finset

/-- 91.1: where `X` does not depend on `Z`, `P(y | x)` is the adjusted sum, which is `P(y | do(x))`. -/
theorem watching_is_doing {Z : Type*} (zs : Finset Z) (pz pyxz : Z → ℝ) (px : ℝ) (positive : 0 < px)
    (total : ∑ z ∈ zs, pz z = 1) :
    (∑ z ∈ zs, pz z * px * pyxz z) / (∑ z ∈ zs, pz z * px) = ∑ z ∈ zs, pz z * pyxz z := by
  have joint : ∑ z ∈ zs, pz z * px * pyxz z = px * ∑ z ∈ zs, pz z * pyxz z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have seen : ∑ z ∈ zs, pz z * px = px := by rw [← Finset.sum_mul, total, one_mul]
  rw [joint, seen, mul_div_cancel_left₀ _ positive.ne']

/-- 91.2: `X` making `Y` and `Y` making `X` give a joint chance the same likelihood. -/
theorem watching_cannot_tell_direction (pxy px py : ℝ) (hx : px ≠ 0) (hy : py ≠ 0) :
    px * (pxy / px) = py * (pxy / py) := by
  field_simp

/-- 91.3: under every noise left by what was seen, making `X` what it was makes `Y` what it was. -/
theorem unchanged_is_what_was {U X Y : Type*} [DecidableEq Y] (noises : Finset U) (posterior : U → ℝ)
    (f : X → U → Y) (x : X) (y : Y) (total : ∑ u ∈ noises, posterior u = 1)
    (consistent : ∀ u ∈ noises, posterior u ≠ 0 → f x u = y) :
    ∑ u ∈ noises, posterior u * (if f x u = y then 1 else 0) = 1 := by
  conv_rhs => rw [← total]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases h : posterior u = 0
  · simp [h]
  · simp [consistent u hu h]

/-- Conditioning and predicting use the same noise assignment. Summing the
bins of the hypothetical outcome preserves exactly the observed evidence mass. -/
theorem counterfactual_mass {U Y : Type*} [Fintype Y] [DecidableEq Y]
    (noises : Finset U) (mass : U → ℝ) (consistent : U → Prop) [DecidablePred consistent]
    (hypothetical : U → Y) :
    ∑ y : Y, ∑ u ∈ noises, (if consistent u ∧ hypothetical u = y then mass u else 0) =
      ∑ u ∈ noises, (if consistent u then mass u else 0) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : consistent u
  · simp [h]
  · simp [h]

/-- Replacing every mechanism makes the row's likelihood one for every
candidate structure. Assimilating the row preserves the prior weights. -/
theorem fully_intervened_row {V H : Type*} (vars : Finset V) (weight : H → ℝ)
    (predictive : H → V → ℝ) (fixed : V → Prop) [DecidablePred fixed]
    (all_fixed : ∀ v ∈ vars, fixed v) (h : H) :
    weight h * ∏ v ∈ vars, (if fixed v then 1 else predictive h v) = weight h := by
  have unit : ∏ v ∈ vars, (if fixed v then 1 else predictive h v) = 1 :=
    Finset.prod_eq_one fun v hv => by simp [all_fixed v hv]
  rw [unit, mul_one]

/-- A positive joint cell contributes the same information whether written
as a likelihood ratio or as the change in log belief. -/
theorem information_cell (prior likelihood mixture : ℝ)
    (hp : 0 < prior) (hl : 0 < likelihood) (hm : 0 < mixture) :
    prior * likelihood * (Real.log likelihood - Real.log mixture) =
      prior * likelihood * (Real.log (prior * likelihood / mixture) - Real.log prior) := by
  rw [Real.log_div (mul_pos hp hl).ne' hm.ne', Real.log_mul hp.ne' hl.ne']
  ring

/-- Every completion of a cyclic partial graph is cyclic. Search can
discard that prefix regardless of the parent sets chosen later. -/
theorem cyclic_prefix_prunes {V : Type*} {prefixEdges finalEdges : V → V → Prop}
    (included : prefixEdges ≤ finalEdges) (v : V) (cycle : Relation.TransGen prefixEdges v v) :
    Relation.TransGen finalEdges v v :=
  Relation.TransGen.mono included v v cycle

/-- 91.4: `Y = X ⊕ U` and `Y = U`, with `U` a fair coin, answer doing alike for both values of `X`; having seen
`X = 1, Y = 1`, the first says `Y` would have been `0` had `X` been `0`, the second that it would have been `1`. -/
theorem doing_does_not_settle :
    let first := fun (x u : Bool) => xor x u
    let second := fun (_ u : Bool) => u
    (∀ x : Bool, (Finset.univ.filter fun u => first x u = true).card =
        (Finset.univ.filter fun u => second x u = true).card) ∧
    (∀ u : Bool, first true u = true → first false u = false) ∧
    (∀ u : Bool, second true u = true → second false u = true) := by
  decide

end NCA
