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

/-- Temporal part of a loss review. The host binds all observations to a
single decision stream. The numerical comparisons are premises, including
the finite-precision retention allowance. -/
structure Panels where
  retainedFirst : Nat
  retainedStop : Nat
  fitFirst : Nat
  fitStop : Nat
  freshFirst : Nat
  freshStop : Nat

def Panels.ordered (p : Panels) : Prop :=
  p.retainedFirst < p.retainedStop ∧ p.retainedStop ≤ p.fitFirst ∧
  p.fitFirst < p.fitStop ∧ p.fitStop ≤ p.freshFirst ∧ p.freshFirst < p.freshStop

/-- No fitted observation can also count toward either evaluation, and
every retained decision precedes every fresh one, even with gaps. -/
theorem Panels.separate {p : Panels} (ok : p.ordered) {i j k : Nat}
    (earlier : p.retainedFirst ≤ i ∧ i < p.retainedStop)
    (fit : p.fitFirst ≤ j ∧ j < p.fitStop)
    (fresh : p.freshFirst ≤ k ∧ k < p.freshStop) :
    i < j ∧ j < k ∧ i < k := by
  unfold ordered at ok
  omega

theorem Change.requires_both_panels (step : Change s r parts t) :
    r.fresh = true ∧ r.retained = true := by
  cases step with
  | publish checked _ => exact checked.evidence.2
  | rollback checked _ _ => exact checked.evidence.2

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

/-- Structural continuity of a reply. Admission evidence remains the
responsibility of the publisher. -/
def Continues (s t : Selection) : Prop :=
  t.lineage = s.lineage ∧ t.required = s.required ∧
  (t.revision = s.revision ∧ t.active = s.active ∧
     t.prior = s.prior ∧ t.newest = s.newest ∨
   t.revision = s.revision + 1 ∧
     (t.prior = 0 ∧ t.active = s.prior ∧ t.newest = s.newest ∨
      t.prior ≠ 0 ∧ t.prior = s.active ∧ s.newest < t.active))

theorem repeat_continues (current : Selection) : Continues current current :=
  ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

theorem change_continues (step : Change s r parts t) : Continues s t := by
  cases step with
  | publish checked later =>
    have positive : s.active ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt checked.valid.2.2.2.2.1)
    exact ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr ⟨positive, rfl, later⟩⟩⟩
  | rollback checked available target =>
    exact ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩

theorem Continues.same (reply : Continues s t) (unchanged : t.revision = s.revision) :
    t = s := by
  cases s
  cases t
  simp only [Continues] at reply
  simp only at unchanged
  obtain ⟨rfl, rfl, unchangedReply | advance⟩ := reply
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := unchangedReply
    rfl
  · omega

theorem Continues.fresh_or_restored (reply : Continues s t) (valid : Valid t)
    (changed : t.revision ≠ s.revision) :
    (t.active = s.prior ∧ t.prior = 0 ∧ t.newest = s.newest) ∨
    (s.newest < t.active ∧ t.newest = t.active ∧ t.prior = s.active) := by
  obtain ⟨_, _, same | ⟨_, back | forward⟩⟩ := reply
  · exact False.elim (changed same.1)
  · exact Or.inl ⟨back.2.1, back.1, back.2.2⟩
  · exact Or.inr ⟨forward.2.2, (valid.2.2.2.2.2.2.2 forward.1).symm, forward.2.1⟩

/-- Bundle stamps describe membership. A slot origin describes which
publication supplied the contents, even if other slots changed later.
The host attests unchanged contents and representation compatibility. -/
structure SlotVersion where
  origin : Component
  priorOrigin : Nat

def SlotVersion.valid (v : SlotVersion) (owner : Selection) : Prop :=
  v.origin.lineage = owner.lineage ∧ v.origin.slot < owner.required ∧
  0 < v.origin.bundle ∧ v.origin.bundle ≤ owner.active ∧
  v.priorOrigin ≤ owner.prior ∧ (v.priorOrigin = 0 ↔ owner.prior = 0) ∧
  (owner.prior ≠ 0 → v.origin.bundle = owner.active ∨ v.origin.bundle = v.priorOrigin)

def Advances (s t : Selection) (old new : SlotVersion) : Prop :=
  Continues s t ∧ t.revision ≠ s.revision ∧
  new.origin.lineage = t.lineage ∧ new.origin.slot = old.origin.slot ∧
  (if t.prior = 0 then
     new.origin.bundle = old.priorOrigin ∧ new.priorOrigin = 0
   else
     (new.origin.bundle = t.active ∨ new.origin.bundle = old.origin.bundle) ∧
     new.priorOrigin = old.origin.bundle)

theorem Advances.preserves {old new : SlotVersion} (step : Advances s t old new)
    (live : old.valid s) (before : Valid s) (after : Valid t) : new.valid t := by
  obtain ⟨reply, changed, lineage, slot, origin⟩ := step
  have size := reply.2.1
  have cases := reply.fresh_or_restored after changed
  unfold SlotVersion.valid at live ⊢
  unfold Valid at before after
  split at origin <;> omega

/-- Rollback recovers the previous slot contents even when those contents
were themselves carried through an earlier publication. -/
theorem Advances.restores {old middle last : SlotVersion} {u : Selection}
    (publish : Advances s t old middle) (forward : t.prior ≠ 0)
    (rollback : Advances t u middle last) (back : u.prior = 0)
    (live : old.valid s) : last.origin = old.origin := by
  obtain ⟨first, _, _, index, saved⟩ := publish
  obtain ⟨second, _, lineage, position, restored⟩ := rollback
  rw [if_neg forward] at saved
  rw [if_pos back] at restored
  have sameLineage := lineage.trans (second.1.trans (first.1.trans live.1.symm))
  have sameSlot := position.trans index
  have sameBundle := restored.1.trans saved.2
  cases last with
  | mk final _ =>
    cases old with
    | mk original _ =>
      cases final
      cases original
      simp_all only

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

/-- Consecutive accepted replies supply the growth hypothesis of
revision_bound, even when a rollback returns to an older bundle. -/
theorem covered_revision (trace : Nat → Selection)
    (accepted : ∀ k, Continues (trace k) (trace (k+1)))
    {latest capacity index : Nat} (h : live latest capacity index) :
    (trace index).revision ≤ (trace latest).revision ∧
    (trace latest).revision - (trace index).revision < capacity := by
  have step (k : Nat) : (trace k).revision ≤ (trace (k+1)).revision ∧
      (trace (k+1)).revision ≤ (trace k).revision + 1 := by
    rcases (accepted k).2.2 with ⟨same, _⟩ | ⟨advance, _⟩ <;> omega
  constructor
  · exact monotone_nat_of_le_succ (f := fun k => (trace k).revision)
      (fun k => (step k).1) h.1
  · exact revision_bound (fun k => ⟨(trace k).revision, (trace k).active⟩)
      (fun k => (step k).2) h

end Publications

end NCA.PolicyVersions
