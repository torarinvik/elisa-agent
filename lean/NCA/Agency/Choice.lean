import Mathlib.Tactic

/-! Meaningful choice (§90): an average is at most the best it averages, so the parts of a choice are ordered; a
choice that changes nothing is worth nothing; outcomes no goal values add nothing to the best; the floored
choice is beaten for nobody without being worse for another; and a large enough price on the floors chooses as
the floors do. -/
namespace NCA

open Finset

/-- 90.1: what a policy secures averages the values of final states, each at most the best. -/
theorem average_at_most_best {S : Type*} (support : Finset S) (p v : S → ℝ) (B : ℝ)
    (nonneg : ∀ s ∈ support, 0 ≤ p s) (total : ∑ s ∈ support, p s = 1)
    (bounded : ∀ s ∈ support, v s ≤ B) : ∑ s ∈ support, p s * v s ≤ B := by
  calc ∑ s ∈ support, p s * v s ≤ ∑ s ∈ support, p s * B :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (bounded s hs) (nonneg s hs)
    _ = B := by rw [← Finset.sum_mul, total, one_mul]

/-- 90.1: the best policy secures at least the believed one, and at most the best that can happen. -/
theorem parts_ordered {Policy : Type*} (J : Policy → ℝ) (best believed : Policy) (B : ℝ)
    (optimal : ∀ π, J π ≤ J best) (bounded : ∀ π, J π ≤ B) : J believed ≤ J best ∧ J best ≤ B :=
  ⟨optimal believed, bounded best⟩

/-- One layer of the coupled Bellman updates preserves accessibility
over understanding. The taken move may come from any belief model. -/
theorem choice_bellman_step {S A : Type*} (support : Finset S) (transition : A → S → ℝ)
    (optimal judged : S → ℝ) (taken : A) (best : ℝ)
    (nonnegative : ∀ s ∈ support, 0 ≤ transition taken s)
    (bounded : ∀ s ∈ support, judged s ≤ optimal s)
    (bestBounds : ∑ s ∈ support, transition taken s * optimal s ≤ best) :
    ∑ s ∈ support, transition taken s * judged s ≤ best :=
  (Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (bounded s hs) (nonnegative s hs)).trans bestBounds

/-- 90.2: where choosing ends as not choosing does for every goal, the choice is worth nothing. -/
theorem no_choice_no_worth {G : Type*} (goals : Finset G) (w F D : G → ℝ) (same : ∀ θ ∈ goals, F θ = D θ) :
    ∑ θ ∈ goals, w θ * (F θ - D θ) = 0 := by
  apply Finset.sum_eq_zero
  intro θ hθ
  rw [same θ hθ, sub_self, mul_zero]

/-- 90.3: states no goal values above one already reachable leave the best as it was. -/
theorem more_choices_add_nothing {S : Type*} [DecidableEq S] (R added : Finset S) (nonempty : R.Nonempty)
    (v : S → ℝ) (worthless : ∀ s ∈ added, ∃ t ∈ R, v s ≤ v t) :
    (R ∪ added).sup' (nonempty.mono Finset.subset_union_left) v = R.sup' nonempty v := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro s hs
    rcases Finset.mem_union.1 hs with h | h
    · exact Finset.le_sup' v h
    · obtain ⟨t, ht, hle⟩ := worthless s h
      exact hle.trans (Finset.le_sup' v ht)
  · apply Finset.sup'_le
    intro s hs
    exact Finset.le_sup' v (Finset.mem_union_left _ hs)

/-- 90.4: an action at least as good as the floored choice for every entity is better for none. -/
theorem floored_unbeaten {E A : Type*} (entities : Finset E) (M : E → A → ℝ) (f : E → ℝ) (chosen : A)
    (keeps : ∀ i ∈ entities, f i ≤ M i chosen)
    (greatest : ∀ b, (∀ i ∈ entities, f i ≤ M i b) → ∑ i ∈ entities, M i b ≤ ∑ i ∈ entities, M i chosen)
    (b : A) (asGood : ∀ i ∈ entities, M i chosen ≤ M i b) : ¬ ∃ j ∈ entities, M j chosen < M j b := by
  rintro ⟨j, hj, better⟩
  have keepsB : ∀ i ∈ entities, f i ≤ M i b := fun i hi => (keeps i hi).trans (asGood i hi)
  have strict : ∑ i ∈ entities, M i chosen < ∑ i ∈ entities, M i b :=
    Finset.sum_lt_sum asGood ⟨j, hj, better⟩
  exact absurd (greatest b keepsB) (not_le.2 strict)

/-- 90.5: with the price above the spread of totals over the least shortfall, an action that misses a floor is
worth less than one that keeps them all. -/
theorem price_chooses_same (kept missed shortfall spread least price : ℝ) (within : missed - kept ≤ spread)
    (spread_nonneg : 0 ≤ spread) (positive : 0 < least) (atLeast : least ≤ shortfall)
    (enough : spread / least < price) : missed - price * shortfall < kept - price * 0 := by
  have high : spread < price * least := by rwa [div_lt_iff₀ positive] at enough
  have pricePositive : 0 < price := by nlinarith
  have scaled : price * least ≤ price * shortfall := mul_le_mul_of_nonneg_left atLeast pricePositive.le
  linarith

end NCA
