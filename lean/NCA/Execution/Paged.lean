import NCA.Execution.Memory

/-! One address for an entry, wherever it lies (64.10). A paged memory is what is resident and what the store
holds. An entry is written to both, moving out takes it from the resident part alone, and forgetting from both. -/
namespace NCA

variable {K V : Type} [DecidableEq K]

/-- A paged memory: what lies in RAM and what lies in the store. -/
structure Paged (K V : Type) where
  resident : K → Option V
  stored : K → Option V

/-- A read looks in RAM first and in the store otherwise. -/
def Paged.read (memory : Paged K V) (address : K) : Option V :=
  (memory.resident address).orElse (fun _ => memory.stored address)

/-- What is resident is a copy of what is stored. -/
def Paged.Faithful (memory : Paged K V) : Prop :=
  ∀ address value, memory.resident address = some value → memory.stored address = some value

/-- An entry written is written through. -/
def Paged.write (memory : Paged K V) (address : K) (value : V) : Paged K V :=
  ⟨fun query => if query = address then some value else memory.resident query,
   fun query => if query = address then some value else memory.stored query⟩

/-- An entry moved out is no longer resident. -/
def Paged.moveOut (memory : Paged K V) (address : K) : Paged K V :=
  ⟨fun query => if query = address then none else memory.resident query, memory.stored⟩

/-- An entry fetched is resident again. -/
def Paged.fetch (memory : Paged K V) (address : K) : Paged K V :=
  ⟨fun query => if query = address then memory.stored address else memory.resident query, memory.stored⟩

/-- An entry forgotten is in neither. -/
def Paged.forget (memory : Paged K V) (address : K) : Paged K V :=
  ⟨fun query => if query = address then none else memory.resident query,
   fun query => if query = address then none else memory.stored query⟩

omit [DecidableEq K] in
/-- A faithful memory reads what its store holds. -/
theorem Paged.read_eq_stored (memory : Paged K V) (faithful : memory.Faithful) (address : K) :
    memory.read address = memory.stored address := by
  unfold Paged.read
  cases held : memory.resident address with
  | none => simp
  | some value => simp [faithful address value held]

theorem Paged.write_faithful (memory : Paged K V) (faithful : memory.Faithful) (address : K) (value : V) :
    (memory.write address value).Faithful := by
  intro query found
  by_cases same : query = address
  · simp [Paged.write, same]
  · simpa [Paged.write, same] using faithful query found

theorem Paged.moveOut_faithful (memory : Paged K V) (faithful : memory.Faithful) (address : K) :
    (memory.moveOut address).Faithful := by
  intro query found
  by_cases same : query = address
  · simp [Paged.moveOut, same]
  · simpa [Paged.moveOut, same] using faithful query found

theorem Paged.fetch_faithful (memory : Paged K V) (faithful : memory.Faithful) (address : K) :
    (memory.fetch address).Faithful := by
  intro query found
  by_cases same : query = address
  · subst same; simp [Paged.fetch]
  · simpa [Paged.fetch, same] using faithful query found

theorem Paged.forget_faithful (memory : Paged K V) (faithful : memory.Faithful) (address : K) :
    (memory.forget address).Faithful := by
  intro query found
  by_cases same : query = address
  · simp [Paged.forget, same]
  · simpa [Paged.forget, same] using faithful query found

/-- 64.10: a read after an entry is moved out is the read before, at every address. -/
theorem Paged.read_after_moving_out (memory : Paged K V) (faithful : memory.Faithful) (moved address : K) :
    (memory.moveOut moved).read address = memory.read address := by
  rw [Paged.read_eq_stored _ (memory.moveOut_faithful faithful moved), Paged.read_eq_stored _ faithful]
  rfl

/-- 64.10: fetching an entry changes no read either. -/
theorem Paged.read_after_fetching (memory : Paged K V) (faithful : memory.Faithful) (fetched address : K) :
    (memory.fetch fetched).read address = memory.read address := by
  rw [Paged.read_eq_stored _ (memory.fetch_faithful faithful fetched), Paged.read_eq_stored _ faithful]
  rfl

/-- What paging does, as against writing and forgetting. -/
inductive Paging (K : Type) where
  | out (address : K)
  | back (address : K)

/-- A memory after a run of movings out and fetchings. -/
def Paged.paged (memory : Paged K V) : List (Paging K) → Paged K V
  | [] => memory
  | .out address :: rest => (memory.moveOut address).paged rest
  | .back address :: rest => (memory.fetch address).paged rest

/-- 64.10: however entries are moved out and fetched, in whatever order and number, every read is what it was.
So no resident budget and no rule for what to move out can change an answer. -/
theorem Paged.read_after_paging (memory : Paged K V) (faithful : memory.Faithful) (moves : List (Paging K))
    (address : K) : (memory.paged moves).read address = memory.read address := by
  induction moves generalizing memory with
  | nil => rfl
  | cons move rest ih =>
    cases move with
    | out moved =>
      exact (ih _ (memory.moveOut_faithful faithful moved)).trans (memory.read_after_moving_out faithful moved address)
    | back fetched =>
      exact (ih _ (memory.fetch_faithful faithful fetched)).trans (memory.read_after_fetching faithful fetched address)

/-- 64.10: moving out is not forgetting: a forgotten entry is read by nobody, and every other as before. -/
theorem Paged.moved_out_differs_from_forgotten (memory : Paged K V) (faithful : memory.Faithful) (gone address : K) :
    (memory.forget gone).read gone = none ∧
      (address ≠ gone → (memory.forget gone).read address = memory.read address) := by
  refine ⟨by simp [Paged.read, Paged.forget], fun other => ?_⟩
  rw [Paged.read_eq_stored _ (memory.forget_faithful faithful gone), Paged.read_eq_stored _ faithful]
  simp [Paged.forget, other]

/-- 64.10: an entry written is read back, and a write leaves every other read as it was. -/
theorem Paged.read_after_write (memory : Paged K V) (faithful : memory.Faithful) (written address : K) (value : V) :
    (memory.write written value).read written = some value ∧
      (address ≠ written → (memory.write written value).read address = memory.read address) := by
  refine ⟨by simp [Paged.read, Paged.write], fun other => ?_⟩
  rw [Paged.read_eq_stored _ (memory.write_faithful faithful written value), Paged.read_eq_stored _ faithful]
  simp [Paged.write, other]

end NCA
