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

end NCA.RollingPrefix
