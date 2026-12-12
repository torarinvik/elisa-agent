import NCA.Execution.State

/-! Accounting for budgeted native episodes (§20.24). The trace records selected
experts after type matching. Confidence and feedback availability are inputs. -/

namespace NCA.Episode

structure Event where
  cost : Nat
  accepted : Bool
  feedback : Bool

structure Ledger where
  spent : Nat
  attempts : Nat
  accepted : Nat
  updates : Nat
  deriving DecidableEq, Repr

def empty : Ledger := ⟨0, 0, 0, 0⟩

/-- A missing selection, zero cost or unaffordable invocation cannot spend.
The runtime rejects zero-cost registrations before selecting any expert. -/
def charge (budget : Nat) (s : Ledger) (choice : Option Event) : Ledger :=
  match choice with
  | none => s
  | some e =>
    if 0 < e.cost ∧ e.cost ≤ budget - s.spent then
      ⟨s.spent + e.cost, s.attempts + 1, s.accepted + e.accepted.toNat,
        s.updates + (e.accepted && e.feedback).toNat⟩
    else s

def Valid (budget : Nat) (s : Ledger) : Prop :=
  s.updates ≤ s.accepted ∧ s.accepted ≤ s.attempts ∧ s.attempts ≤ s.spent ∧ s.spent ≤ budget

theorem charge_valid {budget : Nat} {s : Ledger} (h : Valid budget s)
    (choice : Option Event) : Valid budget (charge budget s choice) := by
  cases choice with
  | none => exact h
  | some e =>
    simp only [charge]
    split
    · rcases e with ⟨cost, answer, reward⟩
      cases answer <;> cases reward <;> simp [Valid, Bool.toNat] at * <;> omega
    · exact h

/-- Every prefix satisfies the inequalities, including traces containing
abstentions, missing feedback and steps without a matching expert. -/
theorem run_valid (budget : Nat) (trace : List (Option Event)) {s : Ledger}
    (h : Valid budget s) : Valid budget (stateRun (charge budget) s trace) := by
  exact stateRun_invariant (charge budget) (Valid budget)
    (fun _ e valid => charge_valid valid e) trace s h

theorem episode_bounds (budget : Nat) (trace : List (Option Event)) :
    Valid budget (stateRun (charge budget) empty trace) :=
  run_valid budget trace (by simp [Valid, empty])

/-- Charging an affordable event uses the exact sum, even for an abstention.
If the incoming budget is representable, the addition cannot overflow. -/
theorem exact_charge {budget : Nat} {s : Ledger} {e : Event}
    (valid : Valid budget s) (positive : 0 < e.cost)
    (fits : e.cost ≤ budget - s.spent) (bounded : budget ≤ 2^63 - 1) :
    (charge budget s (some e)).spent = s.spent + e.cost ∧
    s.spent + e.cost ≤ 2^63 - 1 := by
  have within := valid.2.2.2
  constructor
  · simp [charge, positive, fits]
  omega

end NCA.Episode
