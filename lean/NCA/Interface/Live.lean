/-! Optional live routes (§94.4). A nonempty entry is represented by some
input. A cooperative expert is a function of its private state and the
current input. It returns none when validation or admission fails. -/

namespace NCA.Live

structure Route (σ : Type) where
  privateState : σ
  pending : Bool

variable {σ ι ο : Type}

def reset (zero : σ) : Route σ := ⟨zero, false⟩

abbrev Expert (σ ι ο : Type) := σ → Option ι → Option (Route σ × Option ο)

def step (zero : σ) (ask : Expert σ ι ο) (s : Route σ) (entry : Option ι) :
    Route σ × Option ο :=
  if entry.isSome || s.pending then
    (ask s.privateState entry).getD (reset zero, none)
  else (s, none)

def run (zero : σ) (ask : Expert σ ι ο) (s : Route σ) :
    List (Option ι) → List (Option ο)
  | [] => []
  | entry :: rest =>
    let (next, output) := step zero ask s entry
    output :: run zero ask next rest

theorem refused (zero : σ) (ask : Expert σ ι ο) (s : Route σ) (entry : Option ι)
    (active : entry.isSome || s.pending) (fails : ask s.privateState entry = none) :
    step zero ask s entry = (reset zero, none) := by
  simp [step, active, fails]

theorem silent_after_reset (zero : σ) (ask : Expert σ ι ο) (n : Nat) :
    run zero ask (reset zero) (List.replicate n none) = List.replicate n none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, run]
    exact congrArg (List.cons none) ih

/-- A replacement that erases the old computation in one step makes the
entire subsequent output trace independent of that computation. -/
theorem replacement (zero : σ) (ask : Expert σ ι ο) (input : ι)
    (independent : ∀ x y, ask x (some input) = ask y (some input))
    (s t : Route σ) (rest : List (Option ι)) :
    run zero ask s (some input :: rest) = run zero ask t (some input :: rest) := by
  simp only [run, step, Option.isSome_some, Bool.true_or, if_true]
  rw [independent s.privateState t.privateState]

end NCA.Live
