import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A skill passed along a chain of learners: when the error of the `n`th has a bound that does
not grow with `n`, and when it has none. -/

namespace NCA

/-- Theorem 81.1: where each learner keeps at most the share `1 - c` of its teacher's error and
adds at most `d` of its own, no learner of the chain errs more than a level `M` that the first
is under and that `d ≤ c * M` holds for. -/
theorem passed_on_error_bounded (e : ℕ → ℚ) (c d M : ℚ) (hc : c ≤ 1)
    (step : ∀ n, e (n + 1) ≤ (1 - c) * e n + d) (first : e 0 ≤ M) (level : d ≤ c * M) :
    ∀ n, e n ≤ M := by
  intro n
  induction n with
  | zero => exact first
  | succ n ih =>
    have kept : (1 - c) * e n ≤ (1 - c) * M := mul_le_mul_of_nonneg_left ih (by linarith)
    have := step n
    linarith

/-- Theorem 81.2: what the first learner lacked beyond the level `L` with `d = c * L` is kept by
the `n`th at most in the share `(1 - c) ^ n`. -/
theorem first_shortfall_fades (e : ℕ → ℚ) (c d L : ℚ) (hc : c ≤ 1)
    (step : ∀ n, e (n + 1) ≤ (1 - c) * e n + d) (level : d = c * L) :
    ∀ n, e n - L ≤ (1 - c) ^ n * (e 0 - L) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have kept : (1 - c) * (e n - L) ≤ (1 - c) * ((1 - c) ^ n * (e 0 - L)) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have := step n
    have shape : (1 - c) ^ (n + 1) * (e 0 - L) = (1 - c) * ((1 - c) ^ n * (e 0 - L)) := by ring
    rw [shape]
    have : e (n + 1) - L ≤ (1 - c) * (e n - L) := by rw [level] at this; linarith
    linarith

/-- Proposition 81.3: a pupil is no worse than its teacher wherever the teacher's error is at
least the level. -/
theorem pupil_no_worse (e : ℕ → ℚ) (c d : ℚ) (n : ℕ)
    (step : e (n + 1) ≤ (1 - c) * e n + d) (above : d ≤ c * e n) : e (n + 1) ≤ e n := by
  linarith

/-- Proposition 81.4: with nothing of the teacher's error recovered (`c = 0`) the recurrence is
met by a chain whose error passes every level. -/
theorem nothing_recovered_grows (e0 d M : ℚ) (hd : 0 < d) :
    ∃ e : ℕ → ℚ, e 0 = e0 ∧ (∀ n, e (n + 1) = (1 - 0) * e n + d) ∧ ∃ n, M < e n := by
  refine ⟨fun n => e0 + n * d, by simp, fun n => by push_cast; ring, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - e0) / d)
  refine ⟨n, ?_⟩
  have := (div_lt_iff₀ hd).mp hn
  linarith

end NCA
