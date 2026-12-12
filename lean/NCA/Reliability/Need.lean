import NCA.Reliability.Plasticity
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Need apart from permission (§86.1). Permission to change a piece is the plasticity of §43.8; need is the same
smoothing with the stability left out. -/
namespace NCA

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- One smoothing step of need toward the surprise. -/
def need (η n s : α) : α := smooth η n s 0

/-- Need after `k` windows of one surprise. -/
def needAfter (η s start : α) : ℕ → α
  | 0 => start
  | k + 1 => need η (needAfter η s start k) s

/-- 86.1(1): permission never passes need. -/
theorem permission_le_need {η p n s w : α} (hη : 0 ≤ η ∧ η ≤ 1) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (below : p ≤ n) : smooth η p s w ≤ need η n s := by
  unfold need smooth
  have : s * (1 - w) ≤ s * (1 - 0) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left below (sub_nonneg.mpr hη.2)]

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- 86.1(2): need under a constant surprise, in closed form. -/
theorem need_after (η s start : α) (k : ℕ) :
    needAfter η s start k = s - (1 - η) ^ k * (s - start) := by
  induction k with
  | zero => simp [needAfter]
  | succ k ih => simp only [needAfter, need, smooth, ih]; ring

/-- 86.1(2): need passes every level below the surprise, whatever the stability. -/
theorem need_passes [Archimedean α] {η s start h : α} (hη : 0 < η ∧ η ≤ 1) (level : h < s) :
    ∃ k, h < needAfter η s start k := by
  by_cases above : s ≤ start
  · exact ⟨0, lt_of_lt_of_le level above⟩
  · have gap : 0 < s - start := by linarith [not_le.mp above]
    obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr level) gap) (by linarith : 1 - η < 1)
    refine ⟨k, ?_⟩
    rw [need_after]
    have := (lt_div_iff₀ gap).mp small
    linarith

/-- 86.1(3): a piece whose signal stays below a level never rises above it. -/
theorem permission_stays_below {η p s w c : α} (hη : 0 ≤ η ∧ η ≤ 1) (held : p ≤ c)
    (signal : s * (1 - w) ≤ c) : smooth η p s w ≤ c := by
  unfold smooth
  nlinarith [mul_le_mul_of_nonneg_left held (sub_nonneg.mpr hη.2), mul_le_mul_of_nonneg_left signal hη.1]

end NCA
