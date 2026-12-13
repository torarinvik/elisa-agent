import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A table of behaviour classes shared between goals: staged evaluation, how many
adaptive labels identify a class, and failure read from labels alone. -/

namespace NCA

/-- Theorem 50.1: evaluating only survivors on further inputs costs no more than all candidates. -/
theorem staged_evaluation {C S a e : ℕ} (survivors : S ≤ C) :
    C * (1 + a) + S * e ≤ C * (1 + a + e) := by
  have : S * e ≤ C * e := Nat.mul_le_mul_right e survivors
  nlinarith

/-- Theorem 50.2: `d` answers from `b` possibilities separate at most `b ^ d` classes. -/
theorem identification_lower_bound {M : Type} [Fintype M] {d b : ℕ}
    (answers : M → Fin d → Fin b) (separates : Function.Injective answers) :
    Fintype.card M ≤ b ^ d := by
  simpa using Fintype.card_le_of_injective answers separates

/-- Theorem 50.3: a label differing from every remaining class excludes them all. -/
theorem failure_certificate {M I V : Type} (remaining : M → Prop) (output : M → I → V)
    (goal : I → V) (j : I) (differs : ∀ m, remaining m → output m j ≠ goal j) :
    ¬ ∃ m, remaining m ∧ ∀ i, output m i = goal i := by
  rintro ⟨m, member, fits⟩
  exact differs m member (fits j)

/-- Theorem 50.6: `M` tests on the first case and at most `r` on each of `s` others. -/
theorem narrowing_cost {M r s : ℕ} (count : ℕ → ℕ) (first : count 0 ≤ M)
    (later : ∀ i, count (i + 1) ≤ r) :
    ∑ i ∈ Finset.range (s + 1), count i ≤ M + s * r := by
  induction s with
  | zero => simpa using first
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := later n
    nlinarith

/-- Theorem 50.7: equal longer prefixes have equal shorter ones. -/
theorem prefixes_refine {M V : Type} (vector : M → ℕ → V) {p q : ℕ} (le : p ≤ q) {a b : M}
    (same : ∀ i < q, vector a i = vector b i) : ∀ i < p, vector a i = vector b i :=
  fun i below => same i (lt_of_lt_of_le below le)

/-- Theorem 50.8: a pair of functions agrees with a pair-valued goal exactly when each part agrees. -/
theorem product_is_parts {X A B : Type} (g g' : X → A) (h h' : X → B) (x : X) :
    (g' x, h' x) = (g x, h x) ↔ g' x = g x ∧ h' x = h x := Prod.mk_inj

/-- Theorem 50.9: steps agreeing on all visited states and items give equal folds. -/
theorem equal_steps_fold_equally {S A : Type} (f g : S → A → S) (xs : List A) (s : S)
    (agree : ∀ t, ∀ a ∈ xs, f t a = g t a) : xs.foldl f s = xs.foldl g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [agree s a (by simp)]
    exact ih _ (fun t b member => agree t b (by simp [member]))

/-- Narrowing as the kernel runs it: read labelled cases in turn, keep the hypotheses that
answer a case with exactly its label (an abstention, `none`, agrees with nothing), and stop
once at most one stays after a case was read. -/
def narrowCases {H X Y : Type} [DecidableEq Y] (run : H → X → Option Y) :
    List H → List (X × Y) → Bool → List H
  | staying, [], _ => staying
  | staying, (x, y) :: rest, read =>
    if staying.length ≤ 1 ∧ read = true then staying
    else narrowCases run (staying.filter (fun h => run h x = some y)) rest true

/-- Theorem 50.10 (narrowing keeps the consistent, in order): the hypotheses left are a
sublist of the family, so the first left is the earliest of them, and a hypothesis that
answers every case with its label is never dropped. -/
theorem narrowing_sublist {H X Y : Type} [DecidableEq Y] (run : H → X → Option Y) :
    ∀ (staying : List H) (cases : List (X × Y)) (read : Bool),
      (narrowCases run staying cases read).Sublist staying
  | staying, [], _ => by simp [narrowCases]
  | staying, (x, y) :: rest, read => by
    unfold narrowCases
    split
    · exact List.Sublist.refl _
    · exact (narrowing_sublist run _ rest true).trans List.filter_sublist

theorem narrowing_keeps_consistent {H X Y : Type} [DecidableEq Y] (run : H → X → Option Y) (h : H) :
    ∀ (staying : List H) (cases : List (X × Y)) (read : Bool), h ∈ staying →
      (∀ c ∈ cases, run h c.1 = some c.2) → h ∈ narrowCases run staying cases read
  | staying, [], _, member, _ => by simpa [narrowCases] using member
  | staying, (x, y) :: rest, read, member, agrees => by
    unfold narrowCases
    split
    · exact member
    · refine narrowing_keeps_consistent run h _ rest true ?_ (fun c inRest => agrees c (by simp [inRest]))
      exact List.mem_filter.mpr ⟨member, by simpa using agrees (x, y) (by simp)⟩

/-- Theorem 50.11 (a class's earliest member): in a list of behaviour vectors, the first
position holding a vector equal to position `i`'s comes no later than `i` and holds the same
vector, so taking it as the class's member groups exactly the equal vectors. -/
theorem earliest_alike {V : Type} [DecidableEq V] (vectors : List V) (i : ℕ) (inside : i < vectors.length) :
    vectors.idxOf vectors[i] ≤ i ∧
      ∃ found : vectors.idxOf vectors[i] < vectors.length, vectors[vectors.idxOf vectors[i]] = vectors[i] := by
  have found : vectors.idxOf vectors[i] < vectors.length :=
    List.idxOf_lt_length_iff.mpr (List.getElem_mem inside)
  refine ⟨?_, found, List.getElem_idxOf found⟩
  by_contra later
  have differs := List.not_of_lt_findIdx (p := (· == vectors[i])) (Nat.lt_of_not_le later)
  simp at differs

end NCA
