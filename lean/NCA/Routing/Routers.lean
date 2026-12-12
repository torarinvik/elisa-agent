import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Routers that call routers (chapter 84). Whatever may be asked next waits with a chance. The likeliest is asked
first, and a router that is asked puts what it leads to among those waiting, at no more than its own chance. -/
namespace NCA

section Likeliest

variable {A : Type} [DecidableEq A] (chance : A → ℝ) (leads : A → List A)

/-- Those asked, in order, from some that wait: each time one no less likely than any other waiting. -/
inductive Asked : List A → List A → Prop
  | none (waiting : List A) : Asked waiting []
  | next (waiting : List A) (now : A) (later : List A) (waits : now ∈ waiting)
      (likeliest : ∀ other ∈ waiting, chance other ≤ chance now)
      (rest : Asked (waiting.erase now ++ leads now) later) : Asked waiting (now :: later)

/-- What is wanted can be come to from something, by way of routers. -/
inductive Reaches (wanted : A) : A → Prop
  | here : Reaches wanted wanted
  | through (router next : A) (member : next ∈ leads router) (on : Reaches wanted next) : Reaches wanted router

omit [DecidableEq A] in
/-- What leads to the one wanted is no less likely than it. -/
theorem reaches_likelier (narrows : ∀ router, ∀ next ∈ leads router, chance next ≤ chance router)
    (wanted start : A) (way : Reaches leads wanted start) : chance wanted ≤ chance start := by
  induction way with
  | here => exact le_refl _
  | through router next member _ ih => exact le_trans ih (narrows router next member)

/-- 84.1: whatever is asked before the one wanted is no less likely than it is, however the routers lie. -/
theorem asked_before_is_likelier (narrows : ∀ router, ∀ next ∈ leads router, chance next ≤ chance router)
    (wanted : A) (waiting asked : List A) (run : Asked chance leads waiting asked)
    (reachable : ∃ start ∈ waiting, Reaches leads wanted start) (notYet : wanted ∉ asked) :
    ∀ earlier ∈ asked, chance wanted ≤ chance earlier := by
  induction run with
  | none => simp
  | next waiting now later waits likeliest rest ih =>
    obtain ⟨start, waitsToo, way⟩ := reachable
    have other : wanted ≠ now := fun same => notYet (same ▸ List.mem_cons_self ..)
    have still : ∃ from_ ∈ waiting.erase now ++ leads now, Reaches leads wanted from_ := by
      by_cases same : start = now
      · subst same
        cases way with
        | here => exact absurd rfl other
        | through _ next member on => exact ⟨next, List.mem_append.mpr (Or.inr member), on⟩
      · exact ⟨start, List.mem_append.mpr (Or.inl ((List.mem_erase_of_ne same).mpr waitsToo)), way⟩
    intro earlier member
    rcases List.mem_cons.mp member with rfl | after
    · exact le_trans (reaches_likelier chance leads narrows wanted start way) (likeliest start waitsToo)
    · exact ih still (fun inside => notYet (List.mem_cons_of_mem _ inside)) earlier after

end Likeliest

section Count

variable {A B : Type}

/-- 84.2: where the chances of those a router leads to come to no more than its own, the chances one level down
come to no more than those of the level above. -/
theorem level_below_no_more [DecidableEq B] (above : Finset A) (below : A → Finset B) (chance : A → ℝ)
    (under : A → B → ℝ) (narrows : ∀ router ∈ above, ∑ next ∈ below router, under router next ≤ chance router) :
    ∑ router ∈ above, ∑ next ∈ below router, under router next ≤ ∑ router ∈ above, chance router :=
  Finset.sum_le_sum narrows

/-- 84.2: of things whose chances come to at most one, those no less likely than `least` are at most `1 / least`. -/
theorem likely_are_few (things : Finset A) (chance : A → ℝ) (least : ℝ) (whole : ∑ thing ∈ things, chance thing ≤ 1)
    (likely : ∀ thing ∈ things, least ≤ chance thing) : things.card * least ≤ 1 := by
  have bound := Finset.card_nsmul_le_sum things chance least likely
  rw [nsmul_eq_mul] at bound
  exact le_trans bound whole

/-- 84.2: over so many levels, at most that many times as many are asked. -/
theorem asked_over_levels {L : Type} (levels : Finset L) (asked : L → Finset A) (chance : L → A → ℝ) (least : ℝ)
    (whole : ∀ level ∈ levels, ∑ thing ∈ asked level, chance level thing ≤ 1)
    (likely : ∀ level ∈ levels, ∀ thing ∈ asked level, least ≤ chance level thing) :
    (∑ level ∈ levels, ((asked level).card : ℝ)) * least ≤ levels.card := by
  rw [Finset.sum_mul]
  calc ∑ level ∈ levels, ((asked level).card : ℝ) * least ≤ ∑ _level ∈ levels, (1 : ℝ) :=
        Finset.sum_le_sum (fun level member => likely_are_few _ _ _ (whole level member) (likely level member))
    _ = levels.card := by simp

/-- 84.4: a list of chains holds at most its length of all that could be made, so it serves no more of them. -/
theorem listed_serve_no_more [DecidableEq A] (listed situations : Finset A) :
    (situations.filter (· ∈ listed)).card ≤ listed.card :=
  Finset.card_le_card (fun _ member => (Finset.mem_filter.mp member).2)

end Count

section Worth

/-- 84.5: of two, at most one of which will do, the one likelier for its cost is better asked first. -/
theorem likelier_for_its_cost_first (one other dear cheap : ℝ) (better : other * dear ≤ one * cheap) :
    dear + (1 - one) * cheap ≤ cheap + (1 - other) * dear := by
  nlinarith

/-- 84.5: asking once more gains on average exactly where the chance times what it would be worth exceeds the cost. -/
theorem asking_gains_iff (chance worth cost : ℝ) : 0 ≤ chance * (worth - cost) + (1 - chance) * (0 - cost) ↔
    cost ≤ chance * worth := by
  constructor <;> intro held <;> nlinarith

/-- 84.5: what is come to through a router is worth asking only if the router was, where it costs no less. -/
theorem unworthy_router_leads_nowhere (router next worth cost dearer : ℝ) (narrows : next ≤ router)
    (positive : 0 ≤ worth) (no_cheaper : cost ≤ dearer) (unworthy : router * worth < cost) :
    next * worth < dearer := by
  have := mul_le_mul_of_nonneg_right narrows positive
  linarith

end Worth

section Chain

/-- 84.3: choices each right at least so often, one after the other, are all right at least this often. -/
theorem chain_right_at_least (often : ℝ) (positive : 0 ≤ often) (choices : List ℝ)
    (each : ∀ choice ∈ choices, often ≤ choice) : often ^ choices.length ≤ choices.prod := by
  induction choices with
  | nil => simp
  | cons first rest ih =>
    have here := each first (List.mem_cons_self ..)
    have later := ih (fun choice member => each choice (List.mem_cons_of_mem _ member))
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [mul_comm]
    exact mul_le_mul here later (by positivity) (le_trans positive here)

end Chain

end NCA
