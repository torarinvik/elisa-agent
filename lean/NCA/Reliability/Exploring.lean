import Mathlib.Tactic

/-! What to explore and what to practise (§87): what is shown never lowers what is had, the allowance that
bounds exploring and never ends it, the count of returns, and refuted hypotheses. -/
namespace NCA

/-- 87.1: one action chosen before an observation is worth no more than the best chosen after it. -/
theorem shown_never_lowers {O A : Type*} [Fintype O] (p : O → ℝ) (v : A → O → ℝ) (best : O → ℝ)
    (chance : ∀ o, 0 ≤ p o) (top : ∀ a o, v a o ≤ best o) (a : A) :
    ∑ o, p o * v a o ≤ ∑ o, p o * best o :=
  Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (top a o) (chance o)

/-- The allowance after a choice: it grows by `β` up to the cap `B` and pays the gap taken. -/
def allowance (β B : ℝ) (b gap : ℝ) : ℝ := min (b + β) B - gap

/-- The allowance after the first `T` of a run of gaps. -/
def allowanceAfter (β B start : ℝ) (gap : ℕ → ℝ) : ℕ → ℝ
  | 0 => start
  | T + 1 => allowance β B (allowanceAfter β B start gap T) (gap T)

/-- 87.2: the gaps taken in `T` choices sum to at most the starting allowance and `β` for each choice, as long
as no gap is taken that the allowance does not cover. -/
theorem given_up_bounded (β B start : ℝ) (gap : ℕ → ℝ) (T : ℕ) (some : 0 ≤ start)
    (covered : ∀ t, t < T → 0 ≤ allowanceAfter β B start gap (t + 1)) :
    ∑ t ∈ Finset.range T, gap t ≤ start + β * T := by
  have held : ∀ T, ∑ t ∈ Finset.range T, gap t + allowanceAfter β B start gap T ≤ start + β * T := by
    intro T
    induction T with
    | zero => simp [allowanceAfter]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      simp only [allowanceAfter, allowance]
      have := min_le_left (allowanceAfter β B start gap T + β) B
      push_cast
      linarith
  cases T with
  | zero => simpa using some
  | succ T => linarith [held (T + 1), covered T (Nat.lt_succ_self T)]

/-- The allowance after `k` choices that take no gap. -/
def saved (β B start : ℝ) : ℕ → ℝ
  | 0 => start
  | k + 1 => allowance β B (saved β B start k) 0

/-- 87.3: with `β > 0`, saving reaches any gap up to the cap after finitely many choices. -/
theorem allowance_recovers {β B start G : ℝ} (grows : 0 < β) (within : G ≤ B) :
    ∃ k, G ≤ saved β B start k := by
  have least : ∀ k : ℕ, min (start + β * k) B ≤ saved β B start k := by
    intro k
    induction k with
    | zero => simp [saved]
    | succ k ih =>
      simp only [saved, allowance, sub_zero]
      push_cast
      refine le_min ?_ (min_le_right _ _)
      rcases le_total (start + β * k) B with small | large
      · rw [min_eq_left small] at ih
        calc min (start + β * (k + 1)) B ≤ start + β * (k + 1) := min_le_left _ _
          _ ≤ saved β B start k + β := by linarith
      · rw [min_eq_right large] at ih
        calc min (start + β * (k + 1)) B ≤ B := min_le_right _ _
          _ ≤ saved β B start k + β := by linarith
  obtain ⟨k, far⟩ := exists_nat_gt ((G - start) / β)
  refine ⟨k, le_trans (le_min ?_ within) (least k)⟩
  have := (div_lt_iff₀ grows).mp far
  linarith

/-- 87.4: with a return at every `m`-th turn, at most `T / m + 1` of `T` turns are returns. -/
theorem returns_few (m T : ℕ) :
    ((Finset.range T).filter (fun t => t % m = 0)).card ≤ T / m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | positive
  · simp only [Nat.mod_zero, Nat.div_zero, zero_add]
    calc ((Finset.range T).filter (fun t => t = 0)).card ≤ ({0} : Finset ℕ).card :=
          Finset.card_le_card fun t among => by
            simpa using (Finset.mem_filter.mp among).2
      _ = 1 := Finset.card_singleton 0
  · calc ((Finset.range T).filter (fun t => t % m = 0)).card
        ≤ ((Finset.range (T / m + 1)).image (fun j => m * j)).card := by
          refine Finset.card_le_card fun t => ?_
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          rintro ⟨below, divides⟩
          exact ⟨t / m, Nat.lt_succ_of_le (Nat.div_le_div_right below.le),
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero divides)⟩
      _ ≤ (Finset.range (T / m + 1)).card := Finset.card_image_le
      _ = T / m + 1 := Finset.card_range _

/-- 87.5: a hypothesis that fits what was shown and more fits what was shown: refuted stays refuted. -/
theorem refuted_stays {H X O : Type*} [DecidableEq O] (read : H → X → O) (shown more : List (X × O)) (h : H)
    (fits : ∀ entry ∈ shown ++ more, read h entry.1 = entry.2) :
    ∀ entry ∈ shown, read h entry.1 = entry.2 :=
  fun entry among => fits entry (List.mem_append_left more among)

/-- 87.6: an expert asked ahead of others that are each at least as likely for their cost gives up
`c j · P − p j · C`, which is not negative. -/
theorem out_of_turn_costs {ι : Type*} (ahead : Finset ι) (p c : ι → ℝ) (chance cost : ℝ)
    (order : ∀ i ∈ ahead, chance * c i ≤ p i * cost) :
    0 ≤ cost * ∑ i ∈ ahead, p i - chance * ∑ i ∈ ahead, c i := by
  rw [Finset.mul_sum, Finset.mul_sum, sub_nonneg]
  exact Finset.sum_le_sum fun i among => by linarith [order i among, mul_comm cost (p i)]

/-- The doubt of an expert last asked `age` steps ago, with half-life `lasting`. -/
noncomputable def staleDoubt (lasting age : ℝ) : ℝ := age / (age + lasting)

/-- The doubt of an expert asked `taken` times. -/
noncomputable def seldomDoubt (taken : ℕ) : ℝ := 1 / Real.sqrt (1 + taken)

/-- 87.7: with `lasting > 0`, the stale doubt of an expert asked at some point lies in `[0, 1)`, below
the doubt `1` given to one never asked, and grows with the time since it was asked. -/
theorem stale_doubt_bounded {lasting age : ℝ} (positive : 0 < lasting) (since : 0 ≤ age) :
    0 ≤ staleDoubt lasting age ∧ staleDoubt lasting age < 1 := by
  unfold staleDoubt
  have sum_positive : 0 < age + lasting := by linarith
  exact ⟨div_nonneg since sum_positive.le, (div_lt_one sum_positive).2 (by linarith)⟩

theorem stale_doubt_grows {lasting earlier later : ℝ} (positive : 0 < lasting) (since : 0 ≤ earlier)
    (older : earlier ≤ later) : staleDoubt lasting earlier ≤ staleDoubt lasting later := by
  unfold staleDoubt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- 87.7: the seldom doubt lies in `(0, 1]`, is `1` for an expert never asked, and falls as it is asked. -/
theorem seldom_doubt_bounded (taken : ℕ) : 0 < seldomDoubt taken ∧ seldomDoubt taken ≤ 1 := by
  unfold seldomDoubt
  have root_one : 1 ≤ Real.sqrt (1 + taken) := by
    rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) taken]
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact root_one⟩

theorem seldom_doubt_falls {fewer more : ℕ} (asked : fewer ≤ more) : seldomDoubt more ≤ seldomDoubt fewer := by
  unfold seldomDoubt
  have count : (fewer : ℝ) ≤ more := Nat.cast_le.2 asked
  have root_positive : 0 < Real.sqrt (1 + fewer) := Real.sqrt_pos.2 (by positivity)
  exact one_div_le_one_div_of_le root_positive (Real.sqrt_le_sqrt (by linarith))

end NCA
