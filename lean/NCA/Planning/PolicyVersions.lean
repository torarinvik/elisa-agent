import Mathlib.Data.Nat.ModEq

/-!
# Selection of resident policy bundles

The host assigns immutable bundle identities in one lineage and attests the
evaluation results. A successful change must cover every manifest slot in
order. Natural numbers model non-wrapping counters. Revision exhaustion
removes the transition instead of wrapping to an earlier publication.
-/

namespace NCA.PolicyVersions

structure Selection where
  required : Nat
  lineage : Nat
  revision : Nat
  active : Nat
  prior : Nat
  newest : Nat

structure Component where
  lineage : Nat
  bundle : Nat
  slot : Nat

structure Review where
  lineage : Nat
  revision : Nat
  baseline : Nat
  candidate : Nat
  compatible : Bool
  fresh : Bool
  retained : Bool

def Valid (s : Selection) : Prop :=
  0 < s.required ∧ 0 < s.lineage ∧ 0 < s.revision ∧ s.revision < 2^64 ∧
  s.prior < s.active ∧ s.active ≤ s.newest ∧ s.newest < 2^64 ∧
  (s.prior ≠ 0 → s.active = s.newest)

theorem initial_valid {n lineage bundle : Nat} (nonempty : 0 < n)
    (owned : 0 < lineage) (live : 0 < bundle) (bounded : bundle < 2^64) :
    Valid ⟨n, lineage, 1, bundle, 0, bundle⟩ := by
  unfold Valid
  dsimp
  omega

def Matches (s : Selection) (r : Review) : Prop :=
  r.lineage = s.lineage ∧ r.revision = s.revision ∧ r.baseline = s.active

structure Approved (s : Selection) (r : Review) (parts : List Component) : Prop where
  valid : Valid s
  room : s.revision + 1 < 2^64
  bound : r.candidate < 2^64
  current : Matches s r
  evidence : r.compatible ∧ r.fresh ∧ r.retained
  complete : parts.length = s.required
  coherent : ∀ i (h : i < parts.length),
    parts[i] = ⟨s.lineage, r.candidate, i⟩

inductive Change (s : Selection) (r : Review) (parts : List Component) : Selection → Prop
  | publish (checked : Approved s r parts) (later : s.newest < r.candidate) :
    Change s r parts { s with revision := s.revision + 1, active := r.candidate,
                              prior := s.active, newest := r.candidate }
  | rollback (checked : Approved s r parts) (available : s.prior ≠ 0)
      (target : r.candidate = s.prior) :
    Change s r parts { s with revision := s.revision + 1, active := s.prior, prior := 0 }

variable {s t : Selection} {r : Review} {parts : List Component}

theorem Change.preserves (step : Change s r parts t) :
    Valid t ∧ t.revision = s.revision + 1 ∧ s.newest ≤ t.newest ∧
    t.lineage = s.lineage ∧ t.required = s.required := by
  cases step with
  | publish checked later =>
    have room := checked.room
    have bound := checked.bound
    have h := checked.valid
    unfold Valid at h ⊢
    dsimp
    omega
  | rollback checked available target =>
    have room := checked.room
    have h := checked.valid
    unfold Valid at h ⊢
    dsimp
    omega

theorem Change.covers (step : Change s r parts t) :
    parts.length = t.required ∧
    ∀ i (h : i < parts.length), parts[i] = ⟨t.lineage, t.active, i⟩ := by
  cases step with
  | publish checked _ => exact ⟨checked.complete, checked.coherent⟩
  | rollback checked _ target =>
    exact ⟨checked.complete, fun i h => by rw [checked.coherent i h, target]⟩

/-- A sequence of successful changes, possibly using different reviews. -/
inductive History (start : Selection) : Selection → Nat → Prop
  | empty : History start start 0
  | append {before after : Selection} {review : Review} {manifest : List Component}
      {length : Nat} (priorSteps : History start before length)
      (step : Change before review manifest after) : History start after (length + 1)

theorem History.monotone {n : Nat} (history : History s t n) :
    t.revision = s.revision + n ∧ s.newest ≤ t.newest := by
  induction history with
  | empty => exact ⟨rfl, Nat.le_refl _⟩
  | append _ step ih =>
    obtain ⟨_, advance, high, _⟩ := step.preserves
    omega

/-- Even when rollback restores the same baseline, a review from before
the first transition cannot authorize any later publication. -/
theorem Change.invalidates (step : Change s r parts t) (old : Review)
    (earlier : Matches s old) {later : Selection} {n : Nat} (reached : History t later n) :
    ¬ Matches later old := by
  have advance := step.preserves.2.1
  have revision := reached.monotone.1
  unfold Matches at earlier ⊢
  omega

/-! The bounded publication log includes learner replies that leave the
policy unchanged. Sequence numbers are consecutive and never wrap. -/
namespace Publications

structure Stamp where
  revision : Nat
  bundle : Nat

def live (latest capacity index : Nat) : Prop :=
  index ≤ latest ∧ latest - index < capacity

def accurate (latest capacity : Nat) (slots trace : Nat → Stamp) : Prop :=
  ∀ i, live latest capacity i → slots (i % capacity) = trace i

theorem initial (capacity : Nat) (trace : Nat → Stamp) :
    accurate 0 capacity (fun _ => trace 0) trace := by
  intro i h
  have : i = 0 := Nat.eq_zero_of_le_zero h.1
  rw [this]

theorem remember {latest capacity : Nat} {slots trace : Nat → Stamp}
    (prior : accurate latest capacity slots trace) :
    accurate (latest + 1) capacity
      (fun slot => if slot = (latest + 1) % capacity then trace (latest + 1) else slots slot)
      trace := by
  intro i h
  dsimp
  by_cases last : i = latest + 1
  · subst i
    simp
  · unfold live at h
    have different : i % capacity ≠ (latest + 1) % capacity := by
      intro equal
      have same : 0 ≡ latest + 1 - i [MOD capacity] := by
        apply Nat.ModEq.add_left_cancel' i
        rw [Nat.add_zero, Nat.add_sub_of_le h.1]
        exact equal
      have := same.eq_of_lt_of_lt (by omega) h.2
      omega
    rw [if_neg different]
    apply prior
    unfold live
    omega

/-- A payload ring of the same length as the update log suffices if the
owner advances the policy revision by zero or one on each reply. -/
theorem revision_bound (trace : Nat → Stamp)
    (bounded : ∀ k, (trace (k+1)).revision ≤ (trace k).revision + 1)
    {latest capacity index : Nat} (h : live latest capacity index) :
    (trace latest).revision - (trace index).revision < capacity := by
  have growth : ∀ n, (trace (index + n)).revision ≤ (trace index).revision + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := bounded (index + n)
      rw [← Nat.add_assoc]
      omega
  have bound := growth (latest - index)
  rw [Nat.add_sub_of_le h.1] at bound
  unfold live at h
  omega

end Publications

end NCA.PolicyVersions
