import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Which experts to ask (chapter 83). The experts installed are ordered for a situation by a score that is read
from the situation and the expert alone, and asked in that order until one confirms. -/
namespace NCA

section Order

variable {E : Type} (score : E → ℝ) (fits : E → Bool)

/-- An expert put into an order: behind all those ahead of it that score at least as much. -/
noncomputable def placed (expert : E) : List E → List E
  | [] => [expert]
  | first :: rest => if score expert ≤ score first then first :: placed expert rest else expert :: first :: rest

/-- The order in which the experts that fit are asked. The library lists its experts newest first. -/
noncomputable def askingOrder : List E → List E
  | [] => []
  | newest :: older => if fits newest then placed score newest (askingOrder older) else askingOrder older

/-- An expert is put into an order as it stands, behind others that score at least as much. -/
theorem placed_between (expert : E) (order : List E) :
    ∃ before after, order = before ++ after ∧ placed score expert order = before ++ expert :: after ∧
      ∀ ahead ∈ before, score expert ≤ score ahead := by
  induction order with
  | nil => exact ⟨[], [], rfl, rfl, by simp⟩
  | cons first rest ih =>
    by_cases behind : score expert ≤ score first
    · obtain ⟨before, after, split, joined, least⟩ := ih
      refine ⟨first :: before, after, by simp [split], by simp [placed, behind, joined], ?_⟩
      intro ahead member
      rcases List.mem_cons.mp member with rfl | later
      · exact behind
      · exact least ahead later
    · exact ⟨[], first :: rest, rfl, by simp [placed, behind], by simp⟩

/-- 83.1: installing an expert that does not fit changes nothing. -/
theorem unfitting_changes_nothing (newest : E) (older : List E) (unfit : fits newest = false) :
    askingOrder score fits (newest :: older) = askingOrder score fits older := by
  simp [askingOrder, unfit]

/-- 83.1: installing an expert that fits leaves the others in the order they had. -/
theorem installing_keeps_order (newest : E) (older : List E) (fit : fits newest = true) :
    ∃ before after, askingOrder score fits older = before ++ after ∧
      askingOrder score fits (newest :: older) = before ++ newest :: after := by
  obtain ⟨before, after, split, joined, _⟩ := placed_between score newest (askingOrder score fits older)
  exact ⟨before, after, split, by simp [askingOrder, fit, joined]⟩

/-- 83.1: of the first few experts asked, only the one installed is new. -/
theorem shortlist_gains_only_newest (newest : E) (older : List E) (count : Nat) (expert : E)
    (member : expert ∈ (askingOrder score fits (newest :: older)).take count) :
    expert = newest ∨ expert ∈ (askingOrder score fits older).take count := by
  cases fit : fits newest with
  | false => exact Or.inr (by simpa [askingOrder, fit] using member)
  | true =>
    obtain ⟨before, after, split, joined⟩ := installing_keeps_order score fits newest older fit
    rw [joined, List.take_append] at member
    rw [split, List.take_append]
    rcases List.mem_append.mp member with early | late
    · exact Or.inr (List.mem_append.mpr (Or.inl early))
    · cases left : count - before.length with
      | zero => simp [left] at late
      | succ more =>
        rw [left, List.take_succ_cons] at late
        rcases List.mem_cons.mp late with same | later
        · exact Or.inl same
        · exact Or.inr (List.mem_append.mpr (Or.inr (List.take_subset_take_left _ (Nat.le_succ more) later)))

/-- 83.2: an expert that fewer than so many of the others score as much as is among the first so many asked. -/
theorem shortlisted_if_few_score_more (newest : E) (older : List E) (count : Nat) (fit : fits newest = true)
    (few : (askingOrder score fits older).countP (fun other => decide (score newest ≤ score other)) < count) :
    newest ∈ (askingOrder score fits (newest :: older)).take count := by
  obtain ⟨before, after, split, joined, least⟩ := placed_between score newest (askingOrder score fits older)
  have short : before.length < count := by
    have all : before.countP (fun other => decide (score newest ≤ score other)) = before.length :=
      List.countP_eq_length.mpr (fun ahead member => by simpa using least ahead member)
    rw [split, List.countP_append, all] at few
    omega
  have order : askingOrder score fits (newest :: older) = before ++ newest :: after := by
    simp [askingOrder, fit, joined]
  rw [order, List.take_append]
  refine List.mem_append.mpr (Or.inr ?_)
  obtain ⟨more, left⟩ : ∃ more, count - before.length = more + 1 := ⟨count - before.length - 1, by omega⟩
  simp [left]

theorem mem_placed (expert other : E) (order : List E) :
    other ∈ placed score expert order ↔ other = expert ∨ other ∈ order := by
  obtain ⟨before, after, split, joined, _⟩ := placed_between score expert order
  rw [joined, split]
  simp only [List.mem_append, List.mem_cons]
  tauto

/-- Exactly the experts installed that fit are asked, whatever they score. -/
theorem mem_askingOrder (library : List E) (expert : E) :
    expert ∈ askingOrder score fits library ↔ expert ∈ library ∧ fits expert = true := by
  induction library with
  | nil => simp [askingOrder]
  | cons newest older ih =>
    cases fit : fits newest with
    | true =>
      simp only [askingOrder, fit, if_true, mem_placed, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨member, suits⟩)
        · exact ⟨Or.inl rfl, fit⟩
        · exact ⟨Or.inr member, suits⟩
      · rintro ⟨rfl | member, suits⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨member, suits⟩
    | false =>
      rw [unfitting_changes_nothing score fits newest older fit, ih, List.mem_cons]
      constructor
      · rintro ⟨member, suits⟩
        exact ⟨Or.inr member, suits⟩
      · rintro ⟨rfl | member, suits⟩
        · simp [fit] at suits
        · exact ⟨member, suits⟩

/-- 83.3: one confirms if and only if one that fits would, whatever the experts score. -/
theorem some_confirms_iff (confirms : E → Bool) (library : List E) :
    ((askingOrder score fits library).find? confirms).isSome ↔
      ∃ expert ∈ library, fits expert = true ∧ confirms expert = true := by
  rw [List.find?_isSome]
  constructor
  · rintro ⟨expert, member, yes⟩
    have inside := (mem_askingOrder score fits library expert).mp member
    exact ⟨expert, inside.1, inside.2, yes⟩
  · rintro ⟨expert, member, suits, yes⟩
    exact ⟨expert, (mem_askingOrder score fits library expert).mpr ⟨member, suits⟩, yes⟩

/-- 83.3: where only one expert that fits would confirm, it is the one found, whatever the experts score. -/
theorem only_confirmer_found (confirms : E → Bool) (library : List E) (right : E) (member : right ∈ library)
    (suits : fits right = true) (yes : confirms right = true)
    (only : ∀ other ∈ library, fits other = true → confirms other = true → other = right) :
    (askingOrder score fits library).find? confirms = some right := by
  cases found : (askingOrder score fits library).find? confirms with
  | none =>
    have none := List.find?_eq_none.mp found right ((mem_askingOrder score fits library right).mpr ⟨member, suits⟩)
    exact absurd yes none
  | some other =>
    have inside := (mem_askingOrder score fits library other).mp (List.mem_of_find?_eq_some found)
    rw [only other inside.1 inside.2 (List.find?_some found)]

end Order

section Wrong

/-- 83.4: where in no place of the order more than `rate` of the situations has an expert that confirms wrongly,
the situations in which one of the first `depth` places confirms wrongly are at most `depth` times as many. -/
theorem wrong_confirmations_le {S : Type} [DecidableEq S] (situations : Finset S) (wrongly : Nat → S → Prop)
    [∀ place, DecidablePred (wrongly place)] (depth rate : Nat)
    (rare : ∀ place < depth, (situations.filter (wrongly place)).card ≤ rate) :
    (situations.filter (fun situation => ∃ place < depth, wrongly place situation)).card ≤ depth * rate := by
  have covered : situations.filter (fun situation => ∃ place < depth, wrongly place situation) ⊆
      (Finset.range depth).biUnion (fun place => situations.filter (wrongly place)) := by
    intro situation member
    obtain ⟨inside, place, near, wrong⟩ := Finset.mem_filter.mp member
    exact Finset.mem_biUnion.mpr ⟨place, Finset.mem_range.mpr near, Finset.mem_filter.mpr ⟨inside, wrong⟩⟩
  calc _ ≤ _ := Finset.card_le_card covered
    _ ≤ ∑ place ∈ Finset.range depth, (situations.filter (wrongly place)).card := Finset.card_biUnion_le
    _ ≤ ∑ _place ∈ Finset.range depth, rate :=
      Finset.sum_le_sum (fun place near => rare place (Finset.mem_range.mp near))
    _ = depth * rate := by simp

end Wrong

section Turns

variable {E : Type}

/-- Two orders taken in turn, the first beginning. -/
def inTurns : List E → List E → List E
  | [], other => other
  | first :: rest, other => first :: inTurns other rest
termination_by one other => one.length + other.length
decreasing_by simp; omega

/-- 83.5: what is at a place of either order comes by twice that place when the two are taken in turn. -/
theorem in_turns_soon (one other : List E) (place : Nat) (expert : E) :
    (one[place]? = some expert → ∃ sooner ≤ 2 * place, (inTurns one other)[sooner]? = some expert) ∧
      (other[place]? = some expert → ∃ sooner ≤ 2 * place + 1, (inTurns one other)[sooner]? = some expert) := by
  induction one, other using inTurns.induct generalizing place with
  | case1 other => exact ⟨by simp, fun here => ⟨place, by omega, by simpa [inTurns] using here⟩⟩
  | case2 first rest other ih =>
    constructor
    · intro here
      cases place with
      | zero => exact ⟨0, by omega, by simpa [inTurns] using here⟩
      | succ earlier =>
        obtain ⟨sooner, near, found⟩ := (ih earlier).2 (by simpa using here)
        exact ⟨sooner + 1, by omega, by simpa [inTurns] using found⟩
    · intro here
      obtain ⟨sooner, near, found⟩ := (ih place).1 here
      exact ⟨sooner + 1, by omega, by simpa [inTurns] using found⟩

end Turns

section Lessons

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every lesson was one that what had been learned until then got wrong. -/
def MistakenAll (learned : V) : List V → Prop
  | [] => True
  | lesson :: later => inner ℝ learned lesson ≤ 0 ∧ MistakenAll (learned + lesson) later

theorem learned_small (learned : V) (lessons : List V) (size : ℝ) (small : ∀ lesson ∈ lessons, ‖lesson‖ ≤ size)
    (mistaken : MistakenAll learned lessons) :
    ‖learned + lessons.sum‖ ^ 2 ≤ ‖learned‖ ^ 2 + lessons.length * size ^ 2 := by
  induction lessons generalizing learned with
  | nil => simp
  | cons lesson later ih =>
    have rest := ih (learned + lesson) (fun other member => small other (List.mem_cons_of_mem _ member)) mistaken.2
    have step : ‖learned + lesson‖ ^ 2 ≤ ‖learned‖ ^ 2 + size ^ 2 := by
      have bound := small lesson (List.mem_cons_self ..)
      have square : ‖lesson‖ ^ 2 ≤ size ^ 2 := pow_le_pow_left₀ (norm_nonneg _) bound 2
      rw [norm_add_sq_real]
      nlinarith [mistaken.1]
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [← add_assoc]
    linarith

theorem learned_far (target : V) (lessons : List V) (margin : ℝ) (apart : ∀ lesson ∈ lessons, margin ≤ inner ℝ target lesson) :
    lessons.length * margin ≤ inner ℝ target lessons.sum := by
  induction lessons with
  | nil => simp
  | cons lesson later ih =>
    have here := apart lesson (List.mem_cons_self ..)
    have rest := ih (fun other member => apart other (List.mem_cons_of_mem _ member))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, inner_add_right]
    linarith

/-- 83.6: where something that could be learned tells the right expert from every other by a margin, the first
asked is wrong at most so many times, however many experts are installed and whenever. -/
theorem mistakes_bounded (target : V) (lessons : List V) (margin size : ℝ) (positive : 0 < margin)
    (apart : ∀ lesson ∈ lessons, margin ≤ inner ℝ target lesson) (small : ∀ lesson ∈ lessons, ‖lesson‖ ≤ size)
    (mistaken : MistakenAll 0 lessons) :
    lessons.length * margin ^ 2 ≤ ‖target‖ ^ 2 * size ^ 2 := by
  have far := learned_far target lessons margin apart
  have near := learned_small 0 lessons size small mistaken
  simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at near
  rcases Nat.eq_zero_or_pos lessons.length with none | some
  · rw [none]; simp; positivity
  · have count : (0 : ℝ) < lessons.length := by exact_mod_cast some
    have along : lessons.length * margin ≤ ‖target‖ * ‖lessons.sum‖ := le_trans far (real_inner_le_norm _ _)
    have squared : (lessons.length * margin) ^ 2 ≤ (‖target‖ * ‖lessons.sum‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) along 2
    rw [mul_pow, mul_pow] at squared
    have bounded : ‖target‖ ^ 2 * ‖lessons.sum‖ ^ 2 ≤ ‖target‖ ^ 2 * (lessons.length * size ^ 2) :=
      mul_le_mul_of_nonneg_left near (by positivity)
    have whole : (lessons.length : ℝ) * (lessons.length * margin ^ 2) ≤ lessons.length * (‖target‖ ^ 2 * size ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left whole count

end Lessons

end NCA
