import Std

/-!
# Reuse of a prefix after one observation

The owner supplies a non-reused stream and publication revision. A
dependency identity denotes the complete state needed by a deterministic
transition. Cancellation removes the saved snapshot.
-/

namespace NCA.RollingPrefix

structure Snapshot where
  stream : Nat
  revision : Nat
  route : Nat
  dependency : Nat
  sequence : Nat
  deriving DecidableEq

structure Saved where
  snapshot : Snapshot
  count : Nat

structure Work where
  retained : Nat
  extendBy : Nat

def schedule (saved : Option Saved) (observed : Snapshot) (limit budget : Nat) : Work :=
  let available := match saved with
    | none => 0
    | some prior =>
      if prior.snapshot = observed ∧ observed.stream ≠ 0 ∧ observed.revision ≠ 0
      then prior.count - 1 else 0
  let retained := min limit available
  ⟨retained, min budget (limit - retained)⟩

theorem bounded (s : Option Saved) (o : Snapshot) (limit budget : Nat) :
    let work := schedule s o limit budget
    work.retained + work.extendBy ≤ limit ∧ work.extendBy ≤ budget := by
  simp only [schedule]
  omega

theorem reuse_requires_match (s : Option Saved) (o : Snapshot) (limit budget : Nat)
    (h : 0 < (schedule s o limit budget).retained) :
    ∃ prior, s = some prior ∧ prior.snapshot = o ∧ o.stream ≠ 0 ∧ o.revision ≠ 0 ∧
      (schedule s o limit budget).retained + 1 ≤ prior.count := by
  cases s with
  | none => simp [schedule] at h
  | some prior =>
    refine ⟨prior, rfl, ?_⟩
    simp only [schedule] at h ⊢
    split at h <;> rename_i cond
    · rw [if_pos cond]
      exact ⟨cond.1, cond.2.1, cond.2.2, by omega⟩
    · omega

/-- After matching the first predicted state, the retained suffix agrees
with a fresh rollout of the same length from the actual observation. -/
def rollout {α : Type} (step : α → α) (state : α) : Nat → List α
  | 0 => []
  | n + 1 => step state :: rollout step (step state) n

theorem suffix_correct {α : Type} (step : α → α) (state observed : α)
    (matched : step state = observed) (n keep : Nat) (enough : keep ≤ n) :
    ((rollout step state (n + 1)).drop 1).take keep = rollout step observed keep := by
  subst observed
  simp only [rollout, List.drop_succ_cons, List.drop_zero]
  generalize step state = current
  induction keep generalizing current n with
  | zero => simp [rollout]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [rollout, List.take_succ_cons]
      rw [ih (n := n) (by omega)]

/-- The payload may contain spare capacity after the declared forecast. -/
def resume {α : Type} (saved : Option Saved) (observed : Snapshot)
    (storage : List α) (limit : Nat) : List α :=
  match saved with
  | none => []
  | some prior =>
    if prior.count ≤ storage.length then
      (storage.drop 1).take (schedule saved observed limit 0).retained
    else []

theorem resume_sound {α : Type} (saved : Option Saved) (o : Snapshot)
    (storage : List α) (limit : Nat) (used : resume saved o storage limit ≠ []) :
    ∃ prior, saved = some prior ∧ prior.snapshot = o ∧ o.stream ≠ 0 ∧ o.revision ≠ 0 ∧
      prior.count ≤ storage.length ∧
      (schedule saved o limit 0).retained + 1 ≤ prior.count ∧
      (resume saved o storage limit).length ≤ limit := by
  cases saved with
  | none => simp [resume] at used
  | some prior =>
    have fits : prior.count ≤ storage.length := by
      apply Classical.byContradiction
      intro bad
      simp [resume, bad] at used
    have positive : 0 < (schedule (some prior) o limit 0).retained := by
      apply Classical.byContradiction
      intro bad
      have zero : (schedule (some prior) o limit 0).retained = 0 := by omega
      simp [resume, fits, zero] at used
    obtain ⟨p, eq, same, stream, revision, bound⟩ :=
      reuse_requires_match _ _ _ _ positive
    cases eq
    refine ⟨_, rfl, same, stream, revision, fits, bound, ?_⟩
    have h := bounded (some prior) o limit 0
    simp only [resume, if_pos fits, List.length_take]
    omega

theorem resume_correct {α : Type} (step : α → α) (state observed : α)
    (matched : step state = observed) (o : Snapshot)
    (valid : o.stream ≠ 0 ∧ o.revision ≠ 0) (n limit : Nat) (spare : List α) :
    resume (some ⟨o, n+1⟩) o (rollout step state (n+1) ++ spare) limit =
      rollout step observed (min limit n) := by
  have len (s : α) (k : Nat) : (rollout step s k).length = k := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => simp [rollout, ih]
  rw [← suffix_correct step state observed matched n (min limit n) (Nat.min_le_right _ _)]
  have fits : n + 1 ≤ (rollout step state (n+1) ++ spare).length := by
    simp [len]
  rw [resume, if_pos fits]
  simp only [schedule, if_pos valid,
    true_and, Nat.add_sub_cancel, rollout, List.cons_append,
    List.drop_succ_cons, List.drop_zero]
  apply List.take_append_of_le_length
  rw [len]
  exact Nat.min_le_right limit n

end NCA.RollingPrefix
