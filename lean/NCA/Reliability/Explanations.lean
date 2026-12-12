import Mathlib.Tactic

/-! Competing explanations revised by evidence (§88): the mixture against its best member, sharing that keeps
every explanation revivable, and how fast odds grow. -/
namespace NCA

open Finset

/-- 88.1: the product of the mixture's likelihoods over two observations is the sum, over the explanations,
of weight times both likelihoods: revising after the first and mixing the second gives the joint mixture. -/
theorem mixture_step {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (seen : ∑ i ∈ s, w i * a i ≠ 0) :
    (∑ i ∈ s, w i * a i) * ∑ i ∈ s, (w i * a i / ∑ j ∈ s, w j * a j) * b i = ∑ i ∈ s, w i * a i * b i := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  field_simp

/-- 88.1: the mixture's likelihood is at least any one explanation's weight times its likelihood. -/
theorem mixture_ge_member {ι : Type*} (s : Finset ι) (w L : ι → ℝ) (weights : ∀ i ∈ s, 0 ≤ w i)
    (likely : ∀ i ∈ s, 0 ≤ L i) {i : ι} (member : i ∈ s) : w i * L i ≤ ∑ j ∈ s, w j * L j :=
  single_le_sum (f := fun j => w j * L j) (fun j hj => mul_nonneg (weights j hj) (likely j hj)) member

/-- The weight of one explanation after a share `α` of every weight is spread over the `m - 1` others. -/
noncomputable def shared (α : ℝ) (m : ℕ) (w : ℝ) : ℝ := (1 - α) * w + α * (1 - w) / (m - 1)

/-- 88.2: sharing keeps the weights summing to one. -/
theorem share_sums {ι : Type*} (s : Finset ι) (w : ι → ℝ) (α : ℝ) (two : 2 ≤ s.card)
    (one : ∑ i ∈ s, w i = 1) : ∑ i ∈ s, shared α s.card (w i) = 1 := by
  have apart : ((s.card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ s.card := by exact_mod_cast two
    linarith
  unfold shared
  rw [sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum, sum_sub_distrib, one, sum_const, nsmul_eq_mul,
    mul_one]
  field_simp
  ring

/-- 88.2: after sharing, every weight is at least its share of what the others held. -/
theorem share_floor {α w : ℝ} {m : ℕ} (hα : α ≤ 1) (hw : 0 ≤ w) :
    α * (1 - w) / (m - 1) ≤ shared α m w := by
  unfold shared
  nlinarith [mul_nonneg (sub_nonneg.mpr hα) hw]

/-- 88.3: odds multiplied by at least `r ≥ 0` at each of `k` observations are at least `o · r ^ k`. -/
theorem odds_grow (odds : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (each : ∀ t, r * odds t ≤ odds (t + 1)) :
    ∀ k, odds 0 * r ^ k ≤ odds k
  | 0 => by simp
  | k + 1 => by
      have := odds_grow odds r hr each k
      calc odds 0 * r ^ (k + 1) = r * (odds 0 * r ^ k) := by ring
        _ ≤ r * odds k := mul_le_mul_of_nonneg_left this hr
        _ ≤ odds (k + 1) := each k

end NCA
