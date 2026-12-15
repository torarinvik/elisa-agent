import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import NCA.Execution.Continuation

/-!
# Recorded exchanges and bounded nesting

A host that serves an expert's questions records each exchange: the question and
the answer it gave. Feeding a record to a program checks every question against
it and gives what remains of the program, so one operation describes both an
inquiry that stands still at a question and a replay without the host.

A host may let an expert wait several times in one chain of requests, as a
recursive expert must. Chains stay bounded by how often each expert may wait.
-/

namespace NCA

namespace Prog

variable {Q : Type} {A : Q → Type} {α : Type}

/-- A run that also records each question with its answer, in order. -/
def record (h : (q : Q) → Option (A q)) : Prog Q A α → Option (α × List (Σ q, A q))
  | pure a => some (a, [])
  | ask q k => (h q).bind fun a => (record h (k a)).map fun r => (r.1, ⟨q, a⟩ :: r.2)

/-- What remains of a program after the recorded exchanges, or `none` where it
does not put the recorded questions in order. -/
def feed [DecidableEq Q] : List (Σ q, A q) → Prog Q A α → Option (Prog Q A α)
  | [], p => some p
  | _ :: _, pure _ => none
  | ⟨q', a⟩ :: rest, ask q k => if e : q' = q then feed rest (k (e ▸ a)) else none

/-- Recording changes neither the result nor the number of questions. -/
theorem record_run (h : (q : Q) → Option (A q)) (p : Prog Q A α) :
    p.run h = (p.record h).map fun r => (r.1, r.2.length) := by
  induction p with
  | pure a => rfl
  | ask q k ih =>
    cases hq : h q with
    | none => simp [run, record, hq]
    | some a =>
      simp only [run, record, hq, Option.bind_some, ih a, Option.map_map]
      rfl

variable [DecidableEq Q]

/-- **Replay.** A program fed the exchanges of a run puts the same questions and
ends with the same result, with no handler. -/
theorem feed_record {h : (q : Q) → Option (A q)} {p : Prog Q A α} {x : α}
    {exchanges : List (Σ q, A q)} (hx : p.record h = some (x, exchanges)) :
    p.feed exchanges = some (pure x) := by
  induction p generalizing exchanges with
  | pure a =>
    simp only [record, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx; rfl
  | ask q k ih =>
    simp only [record, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨a, _, ⟨y, tail⟩, hr, hrx⟩ := hx
    simp only [Prod.mk.injEq] at hrx
    obtain ⟨rfl, rfl⟩ := hrx
    simpa [feed] using ih a hr

/-- **Standing still changes nothing.** A program taken through exchanges its
handler would have made, and continued later under that handler, gives the result
of one uninterrupted run. -/
theorem feed_resume {h : (q : Q) → Option (A q)} {exchanges : List (Σ q, A q)}
    {p rest : Prog Q A α} (served : ∀ e ∈ exchanges, h e.1 = some e.2)
    (hrest : p.feed exchanges = some rest) :
    (p.record h).map Prod.fst = (rest.record h).map Prod.fst := by
  induction exchanges generalizing p with
  | nil => simp only [feed, Option.some.injEq] at hrest; rw [hrest]
  | cons e tail ih =>
    obtain ⟨q', a⟩ := e
    cases p with
    | pure _ => simp [feed] at hrest
    | ask q k =>
      simp only [feed] at hrest
      split at hrest
      · rename_i e; subst e
        have first : h q' = some a := served ⟨q', a⟩ List.mem_cons_self
        rw [← ih (fun e he => served e (List.mem_cons_of_mem _ he)) hrest]
        simp [record, first, Option.map_map, Function.comp_def]
      · simp at hrest

end Prog

/-- **Bounded nesting.** Where every waiting expert is installed and none waits
more than `occurrences` times, a chain of requests is at most that many times as
long as the library. -/
theorem chain_length_le {Expert : Type} [DecidableEq Expert] {installed : Finset Expert}
    {chain : List Expert} {occurrences : Nat} (known : ∀ e ∈ chain, e ∈ installed)
    (limited : ∀ e, chain.count e ≤ occurrences) :
    chain.length ≤ occurrences * installed.card := by
  have subset : chain.toFinset ⊆ installed := fun e he => known e (List.mem_toFinset.mp he)
  calc chain.length = ∑ e ∈ chain.toFinset, chain.count e := (List.sum_toFinset_count_eq_length chain).symm
    _ ≤ ∑ _e ∈ chain.toFinset, occurrences := Finset.sum_le_sum fun e _ => limited e
    _ = chain.toFinset.card * occurrences := by simp
    _ ≤ occurrences * installed.card := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Finset.card_le_card subset)

end NCA
