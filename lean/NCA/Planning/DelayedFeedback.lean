import NCA.Planning.PolicyVersions

/-!
# Delayed feedback in a bounded ring

One owner serializes writes. Sequence numbers do not wrap. We model a
fixed stream and a fixed interval of live tickets during settlement.
Decision references and outcomes are opaque immutable values.
-/

namespace NCA.DelayedFeedback

structure Window where
  first : Nat
  next : Nat
  capacity : Nat
  bounded : next ≤ first + capacity

def Window.live (w : Window) (i : Nat) : Prop := w.first ≤ i ∧ i < w.next

theorem distinct_slots {w : Window} {i j : Nat} (hi : w.live i) (hj : w.live j)
    (hne : i ≠ j) : i % w.capacity ≠ j % w.capacity := by
  intro same
  have bound := w.bounded
  unfold Window.live at hi hj
  have shifted : i - w.first ≡ j - w.first [MOD w.capacity] := by
    apply Nat.ModEq.add_left_cancel' w.first
    rw [Nat.add_sub_of_le hi.1, Nat.add_sub_of_le hj.1]
    exact same
  have := shifted.eq_of_lt_of_lt (by omega) (by omega)
  omega

variable {Decision Outcome : Type}

structure Entry (Decision Outcome : Type) where
  sequence : Nat
  decision : Decision
  outcome : Option Outcome

abbrev Ring (Decision Outcome : Type) := Nat → Entry Decision Outcome

def pending (w : Window) (r : Ring Decision Outcome) (i : Nat) : Prop :=
  w.live i ∧ (r (i % w.capacity)).sequence = i ∧ (r (i % w.capacity)).outcome = none

/-- The write performed after the owner checks the stream and pending ticket. -/
def write (w : Window) (r : Ring Decision Outcome) (i : Nat) (value : Outcome) :
    Ring Decision Outcome :=
  fun slot => if slot = i % w.capacity then { r slot with outcome := some value } else r slot

theorem attributed {w : Window} {r : Ring Decision Outcome} {i : Nat}
    (h : pending w r i) (value : Outcome) :
    let slot := i % w.capacity
    let updated := write w r i value
    updated slot = ⟨i, (r slot).decision, some value⟩ ∧ ¬pending w updated i := by
  simp [write, pending, h.2.1]

theorem other_pending {w : Window} {r : Ring Decision Outcome} {i j : Nat}
    (hi : pending w r i) (hj : pending w r j) (hne : i ≠ j) (value : Outcome) :
    pending w (write w r i value) j := by
  have apart := distinct_slots hj.1 hi.1 (Ne.symm hne)
  simpa [pending, write, apart] using hj

theorem settlement_commutes {w : Window} {r : Ring Decision Outcome} {i j : Nat}
    (hi : pending w r i) (hj : pending w r j) (hne : i ≠ j) (x y : Outcome) :
    write w (write w r i x) j y = write w (write w r j y) i x := by
  have apart := distinct_slots hi.1 hj.1 hne
  funext slot
  by_cases h : slot = i % w.capacity
  · subst slot
    simp [write, apart]
  · simp [write, h]

/-- Record only after checking the next ticket, publication and available space. -/
def record (w : Window) (r : Ring Decision Outcome) (d : Decision) :
    Ring Decision Outcome :=
  fun slot => if slot = w.next % w.capacity then ⟨w.next, d, none⟩ else r slot

def advance (w : Window) (space : w.next < w.first + w.capacity) : Window :=
  ⟨w.first, w.next + 1, w.capacity, by omega⟩

theorem record_preserves {w : Window} (space : w.next < w.first + w.capacity)
    (r : Ring Decision Outcome) (d : Decision) {i : Nat} (live : w.live i) :
    record w r d (i % w.capacity) = r (i % w.capacity) := by
  have hi : (advance w space).live i := ⟨live.1, Nat.lt_succ_of_lt live.2⟩
  have hn : (advance w space).live w.next :=
    ⟨live.1.trans (Nat.le_of_lt live.2), Nat.lt_succ_self _⟩
  have apart : i % w.capacity ≠ w.next % w.capacity :=
    distinct_slots (w := advance w space) hi hn (Nat.ne_of_lt live.2)
  simp [record, apart]

/-! One parallel slot per decision in the same stream. Evidence includes
the publication ID, dependency ID and immutable value. The unused outcome
lets the evidence ring share the decision ring's insertion model. -/
variable {Evidence : Type}

def snapshotFor (capacity : Nat) (storage : Ring Evidence Unit) (ticket : Nat) :
    Option Evidence :=
  let saved := storage (ticket % capacity)
  if saved.sequence = ticket then some saved.decision else none

/-- A successful paired insertion extends the agreement between the two
rings and the original decision trace, including all earlier live tickets. -/
theorem record_snapshot {w : Window} (space : w.next < w.first + w.capacity)
    (decisions : Ring Decision Outcome) (storage : Ring Evidence Unit)
    (trace : Nat → Decision × Evidence)
    (accurate : ∀ i, w.live i →
      (decisions (i % w.capacity)).decision = (trace i).1 ∧
      snapshotFor w.capacity storage i = some (trace i).2)
    (i : Nat) (live : (advance w space).live i) :
    (record w decisions (trace w.next).1 (i % w.capacity)).decision = (trace i).1 ∧
    snapshotFor w.capacity (record w storage (trace w.next).2) i = some (trace i).2 := by
  by_cases same : i = w.next
  · subst i
    simp [record, snapshotFor]
  · have old : w.live i := ⟨live.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ live.2) same⟩
    unfold snapshotFor
    rw [record_preserves space decisions _ old, record_preserves space storage _ old]
    exact accurate i old

/-- A lookup for an old sequence cannot observe its replacement even
when the two publications share a policy revision and bundle. -/
theorem recycled_snapshot (w : Window) (storage : Ring Evidence Unit)
    (value : Evidence) {old : Nat} (earlier : old < w.next)
    (sameSlot : old % w.capacity = w.next % w.capacity) :
    snapshotFor w.capacity (record w storage value) old = none := by
  simp [snapshotFor, record, sameSlot, (Nat.ne_of_lt earlier).symm]

/-- The serialized owner has already checked the head ticket and its
settlement or explicit expiry. The evidence lookup is the last check. -/
def takeSnapshot (w : Window) (storage : Ring Evidence Unit) :
    Nat × Option Evidence :=
  match snapshotFor w.capacity storage w.first with
  | none => (w.first, none)
  | some value => (w.first + 1, some value)

/-- Missing evidence leaves the same ticket available. Replacing the
reader's storage with an accurate one retires exactly that head and
leaves every later live decision within the remaining interval. -/
theorem retry_snapshot (w : Window) (head : w.first < w.next)
    (stale accurate : Ring Evidence Unit) (trace : Nat → Evidence)
    (mismatch : (stale (w.first % w.capacity)).sequence ≠ w.first)
    (ok : ∀ i, w.live i → snapshotFor w.capacity accurate i = some (trace i)) :
    takeSnapshot w stale = (w.first, none) ∧
    takeSnapshot w accurate = (w.first + 1, some (trace w.first)) ∧
    ∀ i, w.live i → i ≠ w.first → (takeSnapshot w accurate).1 ≤ i ∧ i < w.next := by
  have found := ok w.first ⟨le_rfl, head⟩
  have missing : snapshotFor w.capacity stale w.first = none := by
    simp [snapshotFor, mismatch]
  simp only [takeSnapshot, missing, found, true_and]
  intro i live different
  unfold Window.live at live
  omega

/-- Sequence is checked by the ring. These are the remaining identifiers
on the original decision and on its separately stored evidence. -/
structure Attribution where
  stream : Nat
  lineage : Nat
  publication : Nat
  revision : Nat
  bundle : Nat
  route : Nat
  dependencies : Nat
  chosen : Nat
  executed : Nat
  fallback : Bool
  deriving DecidableEq

/-- After settlement or explicit expiry, compare against the head decision
before committing the cursor returned by the sequence-only lookup. -/
def takeAttributed (w : Window) (storage : Ring (Attribution × Evidence) Unit)
    (expected : Attribution) : Nat × Option Evidence :=
  let (next, found) := takeSnapshot w storage
  match found with
  | some (actual, value) =>
    if actual = expected then (next, some value) else (w.first, none)
  | none => (w.first, none)

/-- Exact characterization for any supplied ring, including stale ones. -/
theorem attributed_success (w : Window) (storage : Ring (Attribution × Evidence) Unit)
    (expected : Attribution) (value : Evidence) :
    takeAttributed w storage expected = (w.first + 1, some value) ↔
      snapshotFor w.capacity storage w.first = some (expected, value) := by
  unfold takeAttributed takeSnapshot
  cases snapshotFor w.capacity storage w.first with
  | none => simp
  | some pair =>
    obtain ⟨actual, saved⟩ := pair
    by_cases same : actual = expected <;> simp [same]

/-- Even if sequence numbers match, a different publication or action
must leave the head available for retry with the original storage. -/
theorem retry_attributed (w : Window) (stale accurate : Ring (Attribution × Evidence) Unit)
    (actual expected : Attribution) (wrong value : Evidence)
    (hit : snapshotFor w.capacity stale w.first = some (actual, wrong))
    (different : actual ≠ expected)
    (original : snapshotFor w.capacity accurate w.first = some (expected, value)) :
    takeAttributed w stale expected = (w.first, none) ∧
      takeAttributed w accurate expected = (w.first + 1, some value) := by
  exact ⟨by simp [takeAttributed, takeSnapshot, hit, different],
    (attributed_success w accurate expected value).mpr original⟩

/-- After a paired insertion, an eligible head reads its original value
using the identity from the decision ring, even across slot reuse. -/
theorem attributed_after_record {w : Window} (space : w.next < w.first + w.capacity)
    (decisions : Ring Attribution Outcome) (storage : Ring (Attribution × Evidence) Unit)
    (trace : Nat → Attribution × Evidence)
    (accurate : ∀ i, w.live i →
      (decisions (i % w.capacity)).decision = (trace i).1 ∧
      snapshotFor w.capacity storage i = some (trace i))
    (head : (advance w space).live w.first) :
    takeAttributed (advance w space) (record w storage (trace w.next))
      (record w decisions (trace w.next).1 (w.first % w.capacity)).decision =
      (w.first + 1, some (trace w.first).2) := by
  obtain ⟨identity, found⟩ := record_snapshot space decisions storage
    (fun i => ((trace i).1, trace i)) accurate w.first head
  rw [identity]
  exact (attributed_success (advance w space) _ _ _).mpr found

open NCA.PolicyVersions

/-- Copy the stamp into the decision. Settlement uses no policy lookup,
so subsequent publication history changes cannot relabel this decision. -/
theorem publication_attribution {Action : Type}
    {latest capacity sequence : Nat} {slots trace : Nat → Publications.Stamp}
    (accurate : Publications.accurate latest capacity slots trace)
    (available : Publications.live latest capacity sequence)
    (w : Window) (ordered : w.first ≤ w.next) (space : w.next < w.first + w.capacity)
    (r : Ring (Publications.Stamp × Action) Outcome) (action : Action) (value : Outcome) :
    let recorded := record w r (slots (sequence % capacity), action)
    let next := advance w space
    pending next recorded w.next ∧
      write next recorded w.next value (w.next % w.capacity) =
        ⟨w.next, (trace sequence, action), some value⟩ := by
  simp [pending, advance, Window.live, ordered, record, write, accurate sequence available]

/-- On a fixed stream, an offer succeeds only for a settled entry accepted
by the receiver. A missing or pending entry counts as a refusal. -/
def delivered (accepted : Nat → Bool) (first : Nat) : Nat → Nat
  | 0 => 0
  | limit + 1 =>
    if accepted first then delivered accepted (first + 1) limit + 1 else 0

/-- Retire exactly the longest accepted prefix within the delivery budget. -/
theorem delivered_prefix (accepted : Nat → Bool) (first limit : Nat) :
    let count := delivered accepted first limit
    count ≤ limit ∧ (∀ i < count, accepted (first + i) = true) ∧
      (count < limit → accepted (first + count) = false) := by
  induction limit generalizing first with
  | zero => simp [delivered]
  | succ n ih =>
    cases h : accepted first with
    | false => simp [delivered, h]
    | true =>
      obtain ⟨bound, prefix_ok, stop⟩ := ih (first + 1)
      simp only [delivered, h, if_true]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact h
        | succ k =>
          rw [show first + k.succ = first + 1 + k by omega]
          exact prefix_ok k (by omega)
      · intro short
        rw [show first + (delivered accepted (first + 1) n + 1) =
          first + 1 + delivered accepted (first + 1) n by omega]
        exact stop (by omega)

/-- With no acceptance beyond the live interval, advancing the head cannot
overtake the next ticket. A pending or declined ticket remains live. -/
theorem delivered_preserves (w : Window) (ordered : w.first ≤ w.next)
    (accepted : Nat → Bool) (live : ∀ i, accepted i = true → w.live i) (limit : Nat) :
    let first := w.first + delivered accepted w.first limit
    first ≤ w.next ∧ ∀ i, w.live i → accepted i = false → first ≤ i := by
  obtain ⟨_, ok, _⟩ := delivered_prefix accepted w.first limit
  have reached : ∀ i, w.first ≤ i → i < w.first + delivered accepted w.first limit →
      accepted i = true := by
    intro i lo hi
    have h := ok (i - w.first) (by omega)
    rwa [Nat.add_sub_of_le lo] at h
  constructor
  · by_contra excess
    have := (live w.next (reached w.next ordered (by omega))).2
    omega
  · intro i hi declined
    by_contra skipped
    have := reached i hi.1 (by omega)
    simp [declined] at this

/-- On a fixed trace, a live ticket advances only when its outcome has
arrived and the receiver accepts it. Remaining counts all live tickets,
including later tickets whose outcomes may already have arrived. -/
theorem delivery_accounting (w : Window) (ordered : w.first ≤ w.next)
    (settled willing : Nat → Bool) (limit : Nat) :
    let accepted := fun i => decide (i < w.next) && settled i && willing i
    let count := delivered accepted w.first limit
    let head := w.first + count
    let remaining := w.next - head
    count + remaining = w.next - w.first ∧
      (remaining = 0 ↔ head = w.next) ∧
      (remaining > 0 → count < limit →
        settled head = false ∨ (settled head = true ∧ willing head = false)) := by
  intro accepted count head remaining
  obtain ⟨_, acceptedBefore, stop⟩ := delivered_prefix accepted w.first limit
  have bound : head ≤ w.next := by
    by_contra over
    have last := acceptedBefore (w.next - w.first) (by omega)
    rw [Nat.add_sub_of_le ordered] at last
    simp [accepted] at last
  refine ⟨by omega, by omega, ?_⟩
  intro pending short
  have live : head < w.next := by omega
  have declined : accepted head = false := stop short
  cases h : settled head <;> simp [accepted, live, h] at declined ⊢
  exact declined

/-- A caller that matches the live cursor and supplies an exclusive stop
can bound both work and the range of decisions offered to the receiver. -/
theorem delivered_range (accepted : Nat → Bool) {first stop : Nat}
    (ordered : first ≤ stop) (limit : Nat) :
    let count := delivered accepted first (min limit (stop - first))
    count ≤ limit ∧ first + count ≤ stop ∧
      (∀ i < count, first + i < stop ∧ accepted (first + i) = true) ∧
      (count < limit → first + count < stop → accepted (first + count) = false) := by
  obtain ⟨bound, prefix_ok, halted⟩ := delivered_prefix accepted first (min limit (stop - first))
  exact ⟨by omega, by omega, fun i hi => ⟨by omega, prefix_ok i hi⟩,
    fun _ _ => halted (by omega)⟩

/-- Varying readiness or receiver responses outside the requested
interval cannot change the accepted prefix length. The stop can lie
past the current tail. The report's remaining count still uses that tail. -/
theorem range_independent (left right : Nat → Bool) (first stop tail budget : Nat)
    (same : ∀ i, first ≤ i → i < stop → i < tail → left i = right i) :
    let limit := min budget (min stop tail - first)
    delivered left first limit = delivered right first limit := by
  suffices bounded : ∀ n start, first ≤ start → n ≤ min stop tail - start →
      delivered left start n = delivered right start n by
    exact bounded _ first le_rfl (min_le_right _ _)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro start lower fits
    have agree := same start lower (by omega) (by omega)
    simp only [delivered, agree, ih (start + 1) (by omega) (by omega)]

/-- Splitting a range across two dispatches does not change the consumed
prefix if the same tickets remain acceptable. A refusal is retried. -/
theorem delivered_resume (accepted : Nat → Bool) (first stop a b : Nat) :
    let count := delivered accepted first (min a (stop - first))
    count + delivered accepted (first + count) (min b (stop - (first + count))) =
      delivered accepted first (min (a + b) (stop - first)) := by
  induction a generalizing first with
  | zero => simp [delivered]
  | succ a ih =>
    by_cases ended : stop ≤ first
    · simp [Nat.sub_eq_zero_of_le ended, delivered]
    have limit (n : Nat) :
        min (n + 1) (stop - first) = min n (stop - (first + 1)) + 1 := by omega
    rw [show Nat.succ a + b = a + b + 1 by omega, limit (a + b), limit a]
    cases h : accepted first with
    | false =>
      cases hm : min b (stop - first) <;> simp [delivered, h, hm]
    | true =>
      simp only [delivered, h, if_true]
      have next := ih (first + 1)
      have shift (n : Nat) : first + (n + 1) = first + 1 + n := by omega
      rw [shift (delivered accepted (first + 1) (min a (stop - (first + 1))))]
      omega

/-- A reader can cross a retirement and a publication between calls.
If retirement does not overtake its cursor, the accepted prefixes
remain disjoint even if readiness changes between calls. -/
theorem reader_resume (w later : Window) (cursor firstBudget secondBudget : Nat)
    (ready nowReady : Nat → Bool)
    (live : w.first ≤ cursor) (within : cursor ≤ w.next)
    (grows : w.next ≤ later.next) :
    let first := delivered ready cursor (min firstBudget (w.next - cursor))
    let resume := cursor + first
    let second := delivered nowReady resume (min secondBudget (later.next - resume))
    later.first ≤ resume →
      first ≤ firstBudget ∧ second ≤ secondBudget ∧
      resume + second ≤ later.next ∧
      (∀ i < first, w.live (cursor + i) ∧ ready (cursor + i) = true) ∧
      (∀ j < second, later.live (resume + j) ∧ nowReady (resume + j) = true ∧
        ∀ i < first, cursor + i < resume + j) := by
  obtain ⟨bound, stop, prefix_ok, _⟩ := delivered_range ready within firstBudget
  obtain ⟨bound', stop', prefix_ok', _⟩ :=
    delivered_range nowReady (stop.trans grows) secondBudget
  intro first resume second retained
  refine ⟨bound, bound', stop', ?_, ?_⟩
  · intro i hi
    exact ⟨⟨by omega, (prefix_ok i hi).1⟩, (prefix_ok i hi).2⟩
  · intro j hj
    exact ⟨⟨by omega, (prefix_ok' j hj).1⟩, (prefix_ok' j hj).2, by intros; omega⟩

/-- Folding the minimum computes the greatest stop respecting both
the caller's interval and every supplied learner cursor. -/
theorem shared_stop (readers : List Nat) (stop position : Nat) :
    position ≤ readers.foldl min stop ↔
      position ≤ stop ∧ ∀ cursor ∈ readers, position ≤ cursor := by
  induction readers generalizing stop with
  | nil => simp
  | cons head rest ih =>
    rw [List.foldl_cons, ih]
    simp [and_assoc]

/-- After stream and cursor validation, retirement cannot overtake
any supplied reader, even on a partial delivery. -/
theorem shared_retirement (accepted : Nat → Bool) (readers : List Nat)
    (first stop limit : Nat) (ordered : first ≤ stop)
    (live : ∀ cursor ∈ readers, first ≤ cursor) :
    let count := delivered accepted first (min limit (readers.foldl min stop - first))
    count ≤ limit ∧ first + count ≤ stop ∧
      ∀ cursor ∈ readers, first + count ≤ cursor := by
  have within := (shared_stop readers stop first).mpr ⟨ordered, live⟩
  obtain ⟨bound, safe, _⟩ := delivered_range accepted within limit
  exact ⟨bound, (shared_stop readers stop _).mp safe⟩

/-- After stream, ticket, settlement and reader validation, guard the
evidence lookup by the first unread position across all learners. -/
def takeSharedSnapshot (w : Window) (storage : Ring Evidence Unit) (readers : List Nat) :
    Nat × Option Evidence :=
  if readers ≠ [] ∧ w.first < readers.foldl min w.next then takeSnapshot w storage else (w.first, none)

/-- A successful retirement needs both matching evidence and permission
from every supplied cursor. Otherwise the same head is available to retry. -/
theorem shared_snapshot (w : Window) (storage : Ring Evidence Unit)
    (readers : List Nat) (head : w.first < w.next) :
    takeSharedSnapshot w storage readers =
      if readers ≠ [] ∧ (∀ cursor ∈ readers, w.first < cursor) then
        match snapshotFor w.capacity storage w.first with
        | some value => (w.first + 1, some value)
        | none => (w.first, none)
      else (w.first, none) := by
  have ready : w.first < readers.foldl min w.next ↔ ∀ cursor ∈ readers, w.first < cursor := by
    exact (shared_stop readers w.next (w.first + 1)).trans (and_iff_right head)
  unfold takeSharedSnapshot
  simp only [ready, takeSnapshot]
  split
  · cases snapshotFor w.capacity storage w.first <;> rfl
  · rfl

/-- A tick exposes a contiguous prefix of settled, acceptable outcomes.
The cursor may lag that prefix by old debt plus newly ready entries.
A refusal or pending ticket ends the prefix, even if later tickets settled. -/
theorem reader_debt (accepted : Nat → Bool) (cursor debt arrivals limit : Nat)
    (ready : ∀ i < debt + arrivals, accepted (cursor + i) = true)
    (boundary : accepted (cursor + (debt + arrivals)) = false) :
    let count := delivered accepted cursor limit
    count ≤ debt + arrivals ∧
      debt + arrivals - count = debt + arrivals - limit := by
  obtain ⟨bound, prefix_ok, halted⟩ := delivered_prefix accepted cursor limit
  have available : delivered accepted cursor limit ≤ debt + arrivals := by
    by_contra over
    have ok := prefix_ok (debt + arrivals) (by omega)
    simp [boundary] at ok
  refine ⟨available, ?_⟩
  by_cases short : delivered accepted cursor limit < limit
  · have empty : debt + arrivals ≤ delivered accepted cursor limit := by
      by_contra more
      have ok := ready _ (Nat.lt_of_not_ge more)
      simp [halted short] at ok
    omega
  · omega

/-- After a pause, if each tick exposes at most the service limit in
newly acceptable outcomes, all spare offers pay down the initial debt.
This concerns ready work only, not outstanding or out-of-order outcomes. -/
theorem reader_catchup (arrivals : List Nat) (debt limit : Nat)
    (bounded : ∀ n ∈ arrivals, n ≤ limit) :
    arrivals.sum ≤ arrivals.length * limit ∧
    arrivals.foldl (fun remaining n => remaining + n - limit) debt =
      debt + arrivals.sum - arrivals.length * limit := by
  induction arrivals generalizing debt with
  | nil => simp
  | cons n rest ih =>
    simp only [List.forall_mem_cons] at bounded
    obtain ⟨capacity, service⟩ := ih (debt + n - limit) bounded.2
    rw [List.foldl_cons, service, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The private interval starts at the learner and ends at the live
retirement head. Evidence here is the entire immutable delivery. Model
the capacity guard assuming all other retirement checks succeed. -/
def deferSnapshot (privateRing : Window) (storage : Ring Evidence Unit) (value : Evidence) :
    Nat × Ring Evidence Unit :=
  if privateRing.next < privateRing.first + privateRing.capacity then
    (privateRing.next + 1, record privateRing storage value)
  else (privateRing.next, storage)

theorem deferred_full (w : Window) (storage : Ring Evidence Unit) (value : Evidence)
    (full : w.next = w.first + w.capacity) :
    deferSnapshot w storage value = (w.next, storage) := by
  simp [deferSnapshot, full]

/-- A successful transfer preserves every older unread delivery and
makes the new one available even after the live slot is recycled. -/
theorem deferred_prefix (w : Window) (storage : Ring Evidence Unit) (trace : Nat → Evidence)
    (space : w.next < w.first + w.capacity)
    (accurate : ∀ i, w.live i → snapshotFor w.capacity storage i = some (trace i)) :
    let moved := deferSnapshot w storage (trace w.next)
    moved.1 = w.next + 1 ∧ ∀ i, (advance w space).live i →
      snapshotFor w.capacity moved.2 i = some (trace i) := by
  simp only [deferSnapshot, if_pos space]
  refine ⟨trivial, ?_⟩
  intro i live
  by_cases last : i = w.next
  · subst i
    simp [snapshotFor, record]
  · have old : w.live i := ⟨live.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ live.2) last⟩
    unfold snapshotFor
    rw [record_preserves space storage _ old]
    exact accurate i old

end NCA.DelayedFeedback
