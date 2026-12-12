import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! What others want (§92): what every move is worth alike says nothing, moves that favour a goal raise its
weight, and the gradient of the log of a sum of exponentials is the expectation under its weights. -/
namespace NCA

open Finset

/-- 92.1: adding the same amount to every action's worth leaves the chance of each action as it was. -/
theorem shift_says_nothing {A : Type*} (actions : Finset A) (Q : A → ℝ) (β c : ℝ) (a : A) :
    Real.exp (β * (Q a + c)) / ∑ b ∈ actions, Real.exp (β * (Q b + c)) =
      Real.exp (β * Q a) / ∑ b ∈ actions, Real.exp (β * Q b) := by
  have split : ∀ b, Real.exp (β * (Q b + c)) = Real.exp (β * Q b) * Real.exp (β * c) := fun b => by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [split, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- 92.2: if every move seen is at least as likely under the first goal, its weight against the second grows. -/
theorem favouring_moves_raise {T : Type*} (moves : Finset T) (p₁ p₂ : T → ℝ) (w₁ w₂ : ℝ)
    (likely : ∀ t ∈ moves, 0 < p₂ t) (favour : ∀ t ∈ moves, p₂ t ≤ p₁ t) (first : 0 ≤ w₁) (second : 0 < w₂) :
    w₁ / w₂ ≤ (w₁ * ∏ t ∈ moves, p₁ t) / (w₂ * ∏ t ∈ moves, p₂ t) := by
  have positive : 0 < ∏ t ∈ moves, p₂ t := Finset.prod_pos likely
  have products : ∏ t ∈ moves, p₂ t ≤ ∏ t ∈ moves, p₁ t :=
    Finset.prod_le_prod (fun t ht => (likely t ht).le) favour
  rw [div_le_div_iff₀ second (mul_pos second positive)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left products first) second.le
  nlinarith

/-- 92.3: the derivative of `log Σ exp(a + t b)` at `t = 0` is the expectation of `b` under the weights `exp a`. -/
theorem gradient_is_expectation {P : Type*} (paths : Finset P) (a b : P → ℝ) (nonempty : paths.Nonempty) :
    HasDerivAt (fun t => Real.log (∑ ξ ∈ paths, Real.exp (a ξ + t * b ξ)))
      ((∑ ξ ∈ paths, Real.exp (a ξ) * b ξ) / ∑ ξ ∈ paths, Real.exp (a ξ)) 0 := by
  have each : ∀ ξ ∈ paths, HasDerivAt (fun t => Real.exp (a ξ + t * b ξ)) (Real.exp (a ξ + 0 * b ξ) * b ξ) 0 :=
    fun ξ _ => by
      have line : HasDerivAt (fun t => a ξ + t * b ξ) (b ξ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b ξ)).const_add (a ξ)
      exact line.exp
  have sum := HasDerivAt.fun_sum each
  have positive : (∑ ξ ∈ paths, Real.exp (a ξ + 0 * b ξ)) ≠ 0 :=
    (Finset.sum_pos (fun ξ _ => Real.exp_pos _) nonempty).ne'
  simpa using sum.log positive

/-- The log policy derivative for a chosen move, given differentiable action values.
The derivatives can include continuation values under stochastic transitions. -/
theorem log_policy_derivative {A : Type*} (actions : Finset A) (chosen : A)
    (member : chosen ∈ actions) (q : A → ℝ → ℝ) (dq : A → ℝ) (x : ℝ)
    (smooth : ∀ a ∈ actions, HasDerivAt (q a) (dq a) x) :
    HasDerivAt (fun t => q chosen t - Real.log (∑ a ∈ actions, Real.exp (q a t)))
      (dq chosen - (∑ a ∈ actions, Real.exp (q a x) * dq a) / ∑ a ∈ actions, Real.exp (q a x)) x := by
  have each : ∀ a ∈ actions, HasDerivAt (fun t => Real.exp (q a t)) (Real.exp (q a x) * dq a) x :=
    fun a ha => (smooth a ha).exp
  have positive : (∑ a ∈ actions, Real.exp (q a x)) ≠ 0 :=
    (Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨chosen, member⟩).ne'
  exact (smooth chosen member).sub ((HasDerivAt.fun_sum each).log positive)

/-- The stochastic action update in §92.2 moves a coordinate derivative through
the transition sum. Transition weights must be independent of that coordinate. -/
theorem stochastic_action_derivative {S : Type*} (states : Finset S)
    (transition feature fixedReward : S → ℝ) (future : S → ℝ → ℝ)
    (derivative : S → ℝ) (x : ℝ)
    (suffix : ∀ s ∈ states, HasDerivAt (future s) (derivative s) x) :
    HasDerivAt (fun t => ∑ s ∈ states, transition s *
        (fixedReward s + t * feature s + future s t))
      (∑ s ∈ states, transition s * (feature s + derivative s)) x := by
  apply HasDerivAt.fun_sum
  intro s hs
  have reward : HasDerivAt (fun t => fixedReward s + t * feature s) (feature s) x := by
    simpa using ((hasDerivAt_id x).mul_const (feature s)).const_add (fixedReward s)
  exact (reward.add (suffix s hs)).const_mul (transition s)

/-- A common positive scale on the prior cancels from a Bayesian update.
This justifies recentering log weights between observations. -/
theorem goal_update_scale {G : Type*} (goals : Finset G) (weight likelihood : G → ℝ)
    (scale : ℝ) (nonzero : scale ≠ 0) (g : G) :
    (scale * weight g * likelihood g) /
        (∑ h ∈ goals, scale * weight h * likelihood h) =
      (weight g * likelihood g) / (∑ h ∈ goals, weight h * likelihood h) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ nonzero]

end NCA
