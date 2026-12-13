import NCA.Reliability.SampledGate

/-! Fixed-size tolerant admission (§20.22). Sampling/coupling and the reference
CDF bound are hypotheses, not a proof of an arbitrary external sampler. -/
namespace NCA
open MeasureTheory

def lossTest : ℕ → List Bool → Bool × ℕ
  | _, [] => (true, 0)
  | k, true :: rest => ((lossTest k rest).1, (lossTest k rest).2 + 1)
  | 0, false :: _ => (false, 1)
  | k + 1, false :: rest => ((lossTest k rest).1, (lossTest k rest).2 + 1)

theorem lossTest_admits (cases : List Bool) (allowance : ℕ) :
    (lossTest allowance cases).1 = true ↔ cases.count false ≤ allowance := by
  induction cases generalizing allowance with
  | nil => simp [lossTest]
  | cons bit rest ih =>
    cases bit <;> cases allowance <;> simp [lossTest, ih]

theorem lossTest_reads (cases : List Bool) (allowance : ℕ) :
    (lossTest allowance cases).2 ≤ cases.length ∧
      ((lossTest allowance cases).1 = true → (lossTest allowance cases).2 = cases.length) := by
  induction cases generalizing allowance with
  | nil => simp [lossTest]
  | cons bit rest ih =>
    cases bit
    · cases allowance with
      | zero => simp [lossTest]
      | succ n =>
        have h := ih n
        simp only [lossTest, List.length_cons]
        exact ⟨by omega, fun passed => by rw [h.2 passed]⟩
    · have h := ih allowance
      simp only [lossTest, List.length_cons]
      exact ⟨by omega, fun passed => by rw [h.2 passed]⟩

theorem tolerant_test_miss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (passed : Set Ω) (errors reference : Ω → ℕ) (cutoff : ℕ) (α : ℝ)
    (admission : passed ⊆ {ω | errors ω ≤ cutoff})
    (coupling : ∀ ω, reference ω ≤ errors ω)
    (cdf : μ {ω | reference ω ≤ cutoff} ≤ ENNReal.ofReal α) :
    μ passed ≤ ENNReal.ofReal α := by
  apply le_trans (measure_mono admission)
  apply le_trans (measure_mono (show {ω | errors ω ≤ cutoff} ⊆
      {ω | reference ω ≤ cutoff} from fun ω h => (coupling ω).trans h))
  exact cdf

/-! A case source's room protocol (`sourcing.elisa.inc`, `filled`). A source answers a call
with its room either with the cases, a refusal, or the room it needs. The caller retries once
with the named room; any other answer makes the source unavailable. -/
inductive SourceAnswer
  | made
  | refused
  | needs (room : ℕ)
  deriving DecidableEq

def sourceFill (source : ℕ → SourceAnswer) (room : ℕ) : Bool :=
  match source room with
  | .made => true
  | .refused => false
  | .needs needed => if needed ≤ room then false else decide (source needed = .made)

/-- The rooms `sourceFill` calls the source with: never more than two, so a source that keeps
asking for more cannot hold the caller in a loop. -/
def sourceCalls (source : ℕ → SourceAnswer) (room : ℕ) : List ℕ :=
  match source room with
  | .needs needed => if needed ≤ room then [room] else [room, needed]
  | _ => [room]

theorem sourceCalls_length (source : ℕ → SourceAnswer) (room : ℕ) :
    (sourceCalls source room).length ≤ 2 := by
  unfold sourceCalls; split
  · split <;> simp
  · simp

/-- Success is only ever reported for cases the source made at one of the rooms it was called with. -/
theorem sourceFill_made (source : ℕ → SourceAnswer) (room : ℕ)
    (filled : sourceFill source room = true) :
    ∃ called ∈ sourceCalls source room, source called = .made := by
  unfold sourceFill at filled; unfold sourceCalls
  split at filled
  · rename_i h; simp [h]
  · simp at filled
  · rename_i needed h
    simp only [h]
    split at filled
    · simp at filled
    · rename_i bigger; simp only [bigger, if_false]
      exact ⟨needed, by simp, of_decide_eq_true filled⟩

/-- A source honouring the contract (it needs a fixed room `needed` and makes its cases at any
room at least that) is always filled, whatever room the caller starts from. -/
theorem sourceFill_honest (source : ℕ → SourceAnswer) (needed room : ℕ)
    (honest : ∀ given, source given = if needed ≤ given then .made else .needs needed) :
    sourceFill source room = true := by
  unfold sourceFill
  rw [honest room]
  by_cases enough : needed ≤ room
  · simp [enough]
  · simp [enough, honest needed]

end NCA
