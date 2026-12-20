import Mathlib.Data.Nat.ModEq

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

end NCA.DelayedFeedback
