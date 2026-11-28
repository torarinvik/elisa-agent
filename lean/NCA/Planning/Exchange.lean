import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-! Rules learned part by part and passed between learners: what parts save, what a check keeps, why an exchange
with challenges ends, and what no exchange mends. -/

namespace NCA

/-- **Proposition 82.1 (parts ask for no more than wholes).** Two places of at least two values each have no more
values between them than there are joinings of the two. -/
theorem parts_no_more_than_wholes (a b : ℕ) (two : 2 ≤ a) (also : 2 ≤ b) : a + b ≤ a * b := by
  nlinarith [Nat.mul_le_mul two also]

/-- **Proposition 82.2 (a taken part is right on all that is held).** A receiver that takes an offered rule only
when it is right on every held case, and keeps its own otherwise, is right on every held case if its own was. -/
theorem taken_part_right_on_held {X Y : Type*} (own offered : X → Y) (held : List (X × Y))
    (fits : ∀ c ∈ held, own c.1 = c.2) [Decidable (∀ c ∈ held, offered c.1 = c.2)] :
    ∀ c ∈ held, (if ∀ c ∈ held, offered c.1 = c.2 then offered else own) c.1 = c.2 := by
  split_ifs with right
  · exact right
  · exact fits

/-- **Proposition 82.3 (challenges are bounded).** If every challenge adds to what a maker holds a case it did not
hold, out of a finite set of cases, there are at most as many challenges as cases in that set. -/
theorem challenges_bounded {C : Type*} (every : Finset C) (known : ℕ → Finset C) (count : ℕ)
    (inside : ∀ n, known n ⊆ every) (grows : ∀ n, n < count → known n ⊂ known (n + 1)) : count ≤ every.card := by
  have reached : ∀ n, n ≤ count → n ≤ (known n).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m before =>
      intro within
      have earlier := before (Nat.le_of_succ_le within)
      have more := Finset.card_lt_card (grows m (Nat.lt_of_succ_le within))
      omega
  exact (reached count le_rfl).trans (Finset.card_le_card (inside count))

/-- **Proposition 82.4 (what none met is not mended by exchange).** Whatever is learned from the world's answers on
what was met alone is the same in two worlds alike there, so where the two differ it is wrong in one of them. -/
theorem unmet_not_mended {X Y : Type*} (met : Set X) (learned : (X → Y) → X → Y)
    (only : ∀ one other : X → Y, (∀ m ∈ met, one m = other m) → learned one = learned other)
    (one other : X → Y) (alike : ∀ m ∈ met, one m = other m) (x : X) (differ : one x ≠ other x) :
    learned one x ≠ one x ∨ learned other x ≠ other x := by
  by_contra both
  have first : learned one x = one x := Classical.not_not.mp fun wrong => both (Or.inl wrong)
  have second : learned other x = other x := Classical.not_not.mp fun wrong => both (Or.inr wrong)
  exact differ (by rw [← first, ← second, only one other alike])

/-- **Proposition 82.5 (as many cases as values unmet).** Cases that show every value of a set show, between them,
one value each: there are at least as many of them as values. -/
theorem unmet_values_need_as_many_cases {X V : Type*} [DecidableEq V] (asked : Finset X) (value : X → V)
    (unmet : Finset V) (shown : unmet ⊆ asked.image value) : unmet.card ≤ asked.card :=
  (Finset.card_le_card shown).trans Finset.card_image_le

/-- **Proposition 82.6 (an amended rule is right on what is held and unchanged elsewhere).** A rule with the answers
of the held cases put over it gives each held case its answer, where the cases do not contradict one another, and
answers as the rule did on everything that is not a held case. -/
theorem amended_right_on_held {X Y : Type*} [DecidableEq X] (rule : X → Y) (held : List (X × Y))
    (agree : ∀ c ∈ held, ∀ d ∈ held, c.1 = d.1 → c.2 = d.2) :
    (∀ c ∈ held, ((held.find? fun d => d.1 = c.1).map Prod.snd).getD (rule c.1) = c.2) ∧
      ∀ x, (∀ c ∈ held, c.1 ≠ x) → ((held.find? fun d => d.1 = x).map Prod.snd).getD (rule x) = rule x := by
  constructor
  · intro c inside
    cases found : held.find? fun d => d.1 = c.1 with
    | none =>
      have none := List.find?_eq_none.mp found c inside
      simp at none
    | some d =>
      have here := List.mem_of_find?_eq_some found
      have same : d.1 = c.1 := by simpa using List.find?_some found
      simpa using agree d here c inside same
  · intro x apart
    cases found : held.find? fun d => d.1 = x with
    | none => rfl
    | some d =>
      have here := List.mem_of_find?_eq_some found
      have same : d.1 = x := by simpa using List.find?_some found
      exact absurd same (apart d here)

end NCA
