import Mathlib.Tactic

/-! Acting on what is believed (§89): a free look never lowers what acting is worth, a look that cannot change
the choice is worth nothing, branching is never worse than one sequence, the log score is proper, a forecast
made afterwards scores the most, legs cost less than the whole, estimates within `ε` lose at most `2ε`, and a
rollout is never worse than its base policy. -/
namespace NCA

open Finset

/-- Summing the surprises of a sequence of positive predictive masses
scores its joint likelihood without multiplying small probabilities. -/
theorem forecast_episode_surprise {T : Type*} (steps : Finset T) (chance : T → ℝ)
    (positive : ∀ t ∈ steps, 0 < chance t) :
    ∑ t ∈ steps, -Real.log (chance t) = -Real.log (∏ t ∈ steps, chance t) := by
  rw [Real.log_prod (fun t ht => (positive t ht).ne'), Finset.sum_neg_distrib]

/-- Successive predictive probabilities are ratios of joint mixture
masses. The posterior must be carried forward for this premise to hold. -/
theorem forecast_mixture_surprise (mass : ℕ → ℝ) (initial : mass 0 = 1)
    (positive : ∀ i, 0 < mass i) (n : ℕ) :
    ∑ i ∈ range n, -Real.log (mass (i + 1) / mass i) = -Real.log (mass n) := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [sum_range_succ, ih, Real.log_div (positive _).ne' (positive _).ne']
    ring

/-- A component with positive prior keeps a joint-likelihood floor.
The other components may contribute no mass at all. -/
theorem forecast_mixture_retention (mass : ℕ → ℝ) (initial : mass 0 = 1)
    (positive : ∀ i, 0 < mass i) (n : ℕ) {prior baseline : ℝ}
    (hp : 0 < prior) (hb : 0 < baseline) (floorMass : prior * baseline ≤ mass n) :
    ∑ i ∈ range n, -Real.log (mass (i + 1) / mass i) ≤
      -Real.log baseline - Real.log prior := by
  rw [forecast_mixture_surprise mass initial positive]
  have bound := Real.log_le_log (mul_pos hp hb) floorMass
  rw [Real.log_mul hp.ne' hb.ne'] at bound
  linarith

/-- A linear terminal value on an unnormalized branch equals its
conditional terminal value multiplied by the branch's probability. -/
theorem linear_branch_mass {S : Type*} (states : Finset S) (mass value : S → ℝ)
    (probability : ℝ) (nonzero : probability ≠ 0) :
    probability * (∑ s ∈ states, (mass s / probability) * value s) =
      ∑ s ∈ states, mass s * value s := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  field_simp

/-- A choice that is optimal at the branch's unnormalized mass is
optimal after dividing all alternatives by its positive probability. -/
theorem branch_choice_normalized {A : Type*} (worth : A → ℝ) (selected other : A)
    (mass : ℝ) (positive : 0 < mass) (chosen : worth other ≤ worth selected) :
    worth other / mass ≤ worth selected / mass :=
  div_le_div_of_nonneg_right chosen positive.le

/-- Every stochastic transition contributes its joint mass to exactly
one observation branch. Grouping them conserves their total mass. -/
theorem stochastic_branch_mass {E O : Type*} [Fintype O] [DecidableEq O]
    (edges : Finset E) (observation : E → O) (prior chance : E → ℝ) :
    (∑ o : O, ∑ e ∈ edges, if observation e = o then prior e * chance e else 0) =
      ∑ e ∈ edges, prior e * chance e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp

/-- The adaptive horizon's running loss stays between any common bounds
on the old loss and the new audit regret. -/
theorem horizon_loss_bounds (held regret rate lower upper : ℝ)
    (rate_nonneg : 0 ≤ rate) (rate_le_one : rate ≤ 1)
    (held_lo : lower ≤ held) (regret_lo : lower ≤ regret)
    (held_hi : held ≤ upper) (regret_hi : regret ≤ upper) :
    lower ≤ held + rate * (regret - held) ∧ held + rate * (regret - held) ≤ upper := by
  have stay : 0 ≤ 1 - rate := sub_nonneg.mpr rate_le_one
  have lo := add_le_add (mul_le_mul_of_nonneg_left held_lo stay)
    (mul_le_mul_of_nonneg_left regret_lo rate_nonneg)
  have hi := add_le_add (mul_le_mul_of_nonneg_left held_hi stay)
    (mul_le_mul_of_nonneg_left regret_hi rate_nonneg)
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

/-- Comparing shallow and deep choices under the same deep value
gives a nonnegative audit regret, with no loss for a deep maximizer. -/
theorem depth_audit_regret {A : Type*} (deepValue : A → ℝ) (deep shallow : A)
    (optimal : ∀ a, deepValue a ≤ deepValue deep) :
    0 ≤ deepValue deep - deepValue shallow ∧ deepValue deep - deepValue deep = 0 :=
  ⟨sub_nonneg.mpr (optimal shallow), sub_self _⟩

/-- A supported observation leaves a unit-mass belief after
normalizing the joint masses of its possible successors. -/
theorem observation_posterior_mass {S : Type*} (states : Finset S) (joint : S → ℝ)
    (supported : 0 < ∑ s ∈ states, joint s) :
    (∑ s ∈ states, joint s / (∑ t ∈ states, joint t)) = 1 := by
  rw [← Finset.sum_div, div_self supported.ne']

/-- 89.1: with `w o h = b(h) ℓ(o | h)` split over the outcomes and `best o` at least what every action is worth
once `o` is seen (weighted by its chance), every action is worth now at most what acting after a free look is. -/
theorem look_never_lowers {O H A : Type*} (outcomes : Finset O) (worlds : Finset H) (b : H → ℝ)
    (w : O → H → ℝ) (U : A → H → ℝ) (best : O → ℝ)
    (split : ∀ h ∈ worlds, b h = ∑ o ∈ outcomes, w o h)
    (bounds : ∀ o ∈ outcomes, ∀ a, ∑ h ∈ worlds, w o h * U a h ≤ best o) (a : A) :
    ∑ h ∈ worlds, b h * U a h ≤ ∑ o ∈ outcomes, best o := by
  calc ∑ h ∈ worlds, b h * U a h = ∑ h ∈ worlds, ∑ o ∈ outcomes, w o h * U a h := by
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [split h hh, Finset.sum_mul]
    _ = ∑ o ∈ outcomes, ∑ h ∈ worlds, w o h * U a h := Finset.sum_comm
    _ ≤ ∑ o ∈ outcomes, best o := Finset.sum_le_sum fun o ho => bounds o ho a

/-- 89.2: where one action is best whatever is seen, acting after the look is worth what that action is now. -/
theorem look_worthless {O H A : Type*} (outcomes : Finset O) (worlds : Finset H) (b : H → ℝ)
    (w : O → H → ℝ) (U : A → H → ℝ) (best : O → ℝ)
    (split : ∀ h ∈ worlds, b h = ∑ o ∈ outcomes, w o h) (a : A)
    (attains : ∀ o ∈ outcomes, best o = ∑ h ∈ worlds, w o h * U a h) :
    ∑ o ∈ outcomes, best o = ∑ h ∈ worlds, b h * U a h := by
  rw [Finset.sum_congr rfl attains, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [split h hh, Finset.sum_mul]

/-- 89.3: a plan that takes the same branch whatever is seen is worth no more than the best branch for each
outcome. -/
theorem branch_never_worse {O A : Type*} (outcomes : Finset O) (v : O → A → ℝ) (best : O → ℝ)
    (bounds : ∀ o ∈ outcomes, ∀ a, v o a ≤ best o) (a : A) :
    ∑ o ∈ outcomes, v o a ≤ ∑ o ∈ outcomes, best o :=
  Finset.sum_le_sum fun o ho => bounds o ho a

/-- 89.4: the log score is proper. -/
theorem log_score_proper {O : Type*} (s : Finset O) (p q : O → ℝ) (hp : ∀ o ∈ s, 0 < p o)
    (hq : ∀ o ∈ s, 0 < q o) (sp : ∑ o ∈ s, p o = 1) (sq : ∑ o ∈ s, q o = 1) :
    ∑ o ∈ s, p o * Real.log (q o) ≤ ∑ o ∈ s, p o * Real.log (p o) := by
  have key : ∀ o ∈ s, p o * Real.log (q o) - p o * Real.log (p o) ≤ q o - p o := by
    intro o ho
    have positive := hp o ho
    have below := Real.log_le_sub_one_of_pos (div_pos (hq o ho) positive)
    rw [Real.log_div (hq o ho).ne' positive.ne'] at below
    have scaled : p o * (Real.log (q o) - Real.log (p o)) ≤ p o * (q o / p o - 1) :=
      mul_le_mul_of_nonneg_left below positive.le
    have cancel : p o * (q o / p o - 1) = q o - p o := by
      field_simp
    linarith [scaled, cancel, mul_sub (p o) (Real.log (q o)) (Real.log (p o))]
  have summed := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sq, sp] at summed
  linarith

/-- 89.5: a forecast made after the outcome is seen gives it chance one and scores the most possible. -/
theorem forecast_after_scores_most (q : ℝ) (positive : 0 < q) (most : q ≤ 1) : Real.log q ≤ Real.log 1 := by
  rw [Real.log_one]
  exact Real.log_nonpos positive.le most

/-- 89.6: `k` legs of length `m` cost less to search than one way of length `k · m`. -/
theorem legs_cost_less (B k m : ℕ) (wide : 2 ≤ B) (some : 1 ≤ k) (long : 1 ≤ m) :
    k * B ^ m ≤ B ^ (k * m) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have count : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have grow : 2 ^ j ≤ B ^ (j * m) :=
    calc 2 ^ j ≤ B ^ j := Nat.pow_le_pow_left wide j
      _ ≤ B ^ (j * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc (j + 1) * B ^ m ≤ 2 ^ j * B ^ m := Nat.mul_le_mul_right _ count
    _ ≤ B ^ (j * m) * B ^ m := Nat.mul_le_mul_right _ grow
    _ = B ^ ((j + 1) * m) := by rw [← pow_add, add_mul, one_mul]

/-- 89.7: choosing the depth of greatest estimate, with every estimate within `ε`, loses at most `2ε`. -/
theorem estimates_lose_little {D : Type*} (s : Finset D) (g estimate : D → ℝ) (ε : ℝ)
    (close : ∀ d ∈ s, |estimate d - g d| ≤ ε) (chosen best : D) (hc : chosen ∈ s) (hb : best ∈ s)
    (greatest : ∀ d ∈ s, estimate d ≤ estimate chosen) : g best - 2 * ε ≤ g chosen := by
  have near_chosen := abs_le.mp (close chosen hc)
  have near_best := abs_le.mp (close best hb)
  have := greatest best hb
  linarith [near_chosen.1, near_chosen.2, near_best.1, near_best.2]

/-- 89.8: the rollout chooses among actions that include the base policy's, so what it chooses is worth at
least the base policy's worth, the worth of the base policy's own action. -/
theorem rollout_improves {A : Type*} (actions : Finset A) (worth : A → ℝ) (base : A) (among : base ∈ actions)
    (chosen : A) (greatest : ∀ a ∈ actions, worth a ≤ worth chosen) (W : ℝ) (followed : worth base = W) :
    W ≤ worth chosen := by
  rw [← followed]
  exact greatest base among

end NCA
