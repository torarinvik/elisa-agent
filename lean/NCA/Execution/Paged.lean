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

/-- The per-frame clock and byte charges after identifying expired and admitted pages. -/
structure PageCharge where
  clock : Nat
  expired : Nat
  admitted : Nat

/-- An admitted frame advances the clock without exceeding the shared byte budget. -/
def chargePageFrame (capacity : Nat) (state : Nat × Nat) (frame : PageCharge) :
    Option (Nat × Nat) :=
  if state.1 ≤ frame.clock ∧ frame.expired ≤ state.2 ∧
      state.2 - frame.expired + frame.admitted ≤ capacity
  then some (frame.clock, state.2 - frame.expired + frame.admitted)
  else none

/-- In the accounting model, admission charges exactly the retained and newly admitted bytes. -/
theorem chargePageFrame_spec {capacity : Nat} {state next : Nat × Nat} {frame : PageCharge}
    (admitted : chargePageFrame capacity state frame = some next) :
    state.1 ≤ next.1 ∧ next.2 = state.2 - frame.expired + frame.admitted ∧ next.2 ≤ capacity := by
  unfold chargePageFrame at admitted
  split at admitted
  · obtain ⟨clock, _, room⟩ := ‹_ ∧ _ ∧ _›
    simp only [Option.some.injEq] at admitted
    subst next
    exact ⟨clock, rfl, room⟩
  · simp at admitted

/-- Evaluate a journal on a tentative balance. Any rejected frame rejects the batch. -/
def chargePageJournal (capacity : Nat) (state : Nat × Nat) :
    List PageCharge → Option (Nat × Nat)
  | [] => some state
  | frame :: rest => (chargePageFrame capacity state frame).bind
      (fun next => chargePageJournal capacity next rest)

/-- A committed journal respects the capacity and preserves clock order. -/
theorem chargePageJournal_safe {capacity : Nat} {state next : Nat × Nat}
    (frames : List PageCharge) (bounded : state.2 ≤ capacity)
    (admitted : chargePageJournal capacity state frames = some next) :
    state.1 ≤ next.1 ∧ next.2 ≤ capacity := by
  induction frames generalizing state with
  | nil =>
    simp [chargePageJournal] at admitted
    subst next
    exact ⟨le_refl _, bounded⟩
  | cons frame rest ih =>
    cases step : chargePageFrame capacity state frame with
    | none => simp [chargePageJournal, step] at admitted
    | some after =>
      obtain ⟨clock, _, budget⟩ := chargePageFrame_spec step
      have continued : chargePageJournal capacity after rest = some next := by
        simpa [chargePageJournal, step] using admitted
      obtain ⟨monotone, safe⟩ := ih budget continued
      exact ⟨le_trans clock monotone, safe⟩

/-- Give each (expired, admitted) pair the clock immediately after its write. -/
def consecutiveCharges (start : Nat) : List (Nat × Nat) → List PageCharge
  | [] => []
  | (expired, added) :: rest =>
      ⟨start + 1, expired, added⟩ :: consecutiveCharges (start + 1) rest

/-- A successful batch advances exactly once per step, including empty steps. -/
theorem consecutiveCharges_clock {capacity start used : Nat} {next : Nat × Nat}
    (changes : List (Nat × Nat))
    (admitted : chargePageJournal capacity (start, used) (consecutiveCharges start changes) = some next) :
    next.1 = start + changes.length := by
  induction changes generalizing start used with
  | nil =>
    simp [consecutiveCharges, chargePageJournal] at admitted
    simp [← admitted]
  | cons change rest ih =>
    obtain ⟨expired, added⟩ := change
    simp only [consecutiveCharges, chargePageJournal, chargePageFrame] at admitted
    split at admitted
    · simp only [Option.bind_some] at admitted
      rw [ih admitted, List.length_cons]
      omega
    · simp at admitted

/-- An addressed durable page in a snapshot ordered by address within a channel. -/
structure SnapshotPage (K V : Type) where
  channel : K
  address : Int
  payload : V

/-- An inclusive range in one channel. -/
structure PageRange (K : Type) where
  channel : K
  first : Int
  last : Int

/-- Select the pages in one range while preserving their snapshot order. -/
def readPageRange (stored : List (SnapshotPage K V)) (request : PageRange K) :
    List (SnapshotPage K V) :=
  stored.filter fun page =>
    decide (page.channel = request.channel ∧ request.first ≤ page.address ∧ page.address ≤ request.last)

theorem readPageRange_spec (stored : List (SnapshotPage K V)) (request : PageRange K)
    (page : SnapshotPage K V) :
    page ∈ readPageRange stored request ↔
      page ∈ stored ∧ page.channel = request.channel ∧
        request.first ≤ page.address ∧ page.address ≤ request.last := by
  simp [readPageRange]

theorem readPageRange_order (stored : List (SnapshotPage K V)) (request : PageRange K) :
    (readPageRange stored request).Sublist stored := by
  exact List.filter_sublist

/-- A zero retention limit encodes an unbounded history. Compare the
address against the cutoff so even extreme signed addresses are safe. -/
abbrev visiblePage (clock limit : Nat) (address : Int) (pinned : Bool) : Prop :=
  (address ≤ clock ∧ (limit = 0 ∨ (clock : Int) - limit < address)) ∨ pinned

theorem visiblePage_age (clock limit : Nat) (address : Int) (pinned : Bool) :
    visiblePage clock limit address pinned ↔
      pinned ∨ (0 ≤ (clock : Int) - address ∧
        (limit = 0 ∨ (clock : Int) - address < limit)) := by
  unfold visiblePage
  cases pinned <;> simp
  omega

/-- Overlay a pending page only at the working clock. -/
def workingPage (clock limit : Nat) (address : Int) (pinned : Bool)
    (pending stored : Option V) : Option V :=
  if address = clock ∧ pending.isSome then pending
  else if visiblePage clock limit address pinned then stored else none

theorem workingPage_pending (clock limit : Nat) (pinned : Bool) (value : V) (stored : Option V) :
    workingPage clock limit clock pinned (some value) stored = some value := by
  simp [workingPage]

theorem workingPage_other (clock limit : Nat) (address : Int) (pinned : Bool)
    (pending stored : Option V) (other : address ≠ clock) :
    workingPage clock limit address pinned pending stored =
      workingPage clock limit address pinned none stored := by
  simp [workingPage, other]

/-- A private edit names an earlier revision. Node zero denotes the shared base. -/
structure PageEdit (K V : Type) where
  parent : Nat
  key : K
  value : V

namespace PageEdit

variable (base : K → Option V) (edits : Nat → PageEdit K V)

/-- Invalid links fail closed. For a valid tree every nonzero node has a smaller parent. -/
def lookup (node : Nat) (key : K) : Option V :=
  if node = 0 then base key
  else if _h : (edits node).parent < node then
    if (edits node).key = key then some (edits node).value
    else lookup (edits node).parent key
  else none
termination_by node

/-- A live root retains its entire history, even if a newer edit shadows an older one. -/
inductive Live (roots : Nat → Prop) : Nat → Prop where
  | root {node} : roots node → Live roots node
  | parent {node} : Live roots node → node ≠ 0 → Live roots (edits node).parent

/-- Compaction may renumber nodes and discard arbitrary unreachable edits. -/
theorem lookup_retained (roots : Nat → Prop) (packed : Nat → PageEdit K V)
    (rename : Nat → Nat) (zero : rename 0 = 0)
    (ordered : ∀ n, Live edits roots n → n ≠ 0 → (edits n).parent < n)
    (earlier : ∀ n, Live edits roots n → n ≠ 0 → rename (edits n).parent < rename n)
    (copied : ∀ n, Live edits roots n → n ≠ 0 →
      packed (rename n) = { edits n with parent := rename (edits n).parent })
    (node : Nat) (live : Live edits roots node) (key : K) :
    lookup base packed (rename node) key = lookup base edits node key := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : n = 0
    · subst n
      simp [zero, lookup]
    have old := ordered n live empty
    have new := earlier n live empty
    have positive : rename n ≠ 0 := by omega
    have prior := ih _ old (.parent live empty)
    conv_lhs => rw [lookup]
    conv_rhs => rw [lookup]
    simp only [positive, empty, ↓reduceIte, copied n live empty, new, old, prior]

/-- The durable view after a successful publication of explicitly selected edits. -/
def published (node : Nat) (selected : K → Bool) (key : K) : Option V :=
  if selected key then lookup base edits node key else base key

theorem unpublished_unchanged (node : Nat) (selected : K → Bool) (key : K)
    (excluded : selected key = false) :
    published base edits node selected key = base key := by
  simp [published, excluded]

theorem published_retained (packed : Nat → PageEdit K V) (old new : Nat)
    (same : ∀ k, lookup base packed new k = lookup base edits old k)
    (selected : K → Bool) :
    published base packed new selected = published base edits old selected := by
  funext key
  simp [published, same]

/-- Appending a sibling cannot change any read through a previously valid tip. -/
theorem lookup_append (extended : Nat → PageEdit K V) (count : Nat)
    (unchanged : ∀ i, i ≤ count → extended i = edits i)
    (node : Nat) (existing : node ≤ count) (key : K) :
    lookup base extended node key = lookup base edits node key := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    conv_lhs => rw [lookup]
    conv_rhs => rw [lookup]
    rw [unchanged n existing]
    by_cases earlier : (edits n).parent < n
    · simp only [earlier, ↓reduceDIte, ih _ earlier (Nat.le_trans earlier.le existing)]
    · simp [earlier]

end PageEdit

namespace Checkpoint

/-- A validated descriptor. File reads, checksums and locking are external assumptions. -/
structure Root where
  store : Nat
  generation : Nat
  transaction : Nat
  offset : Nat
  length : Nat
  checksum : Nat
  deriving DecidableEq

inductive Version where
  | generation (store number : Nat)
  | snapshot (root : Root)

def Version.accepts (v : Version) (root : Root) : Prop :=
  match v with
  | .generation store number => root.store = store ∧ root.generation = number
  | .snapshot expected => root = expected

/-- Both version forms agree on the identity used for the publication request. -/
theorem publication_identity {version : Version} {first second : Root}
    (a : version.accepts first) (b : version.accepts second) :
    first.store = second.store ∧ first.generation = second.generation := by
  cases version with
  | generation store number =>
    simp only [Version.accepts] at a b
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  | snapshot root =>
    simp only [Version.accepts] at a b
    rw [a, b]
    exact ⟨rfl, rfl⟩

/-- A retained snapshot binds even fields that the store and generation alone cannot identify. -/
theorem snapshot_unique {expected first second : Root}
    (a : (Version.snapshot expected).accepts first)
    (b : (Version.snapshot expected).accepts second) : first = second :=
  (show first = expected from a).trans (show second = expected from b).symm

/-- If publication succeeded but the acknowledgement was lost, reconstruct
the append position from the installed successor, ignoring any orphan tail. -/
def retryStart (current prior : Root) (transaction payload : Nat) : Option Nat :=
  if current.store = prior.store ∧ current.generation = prior.generation + 1 ∧
      current.transaction = transaction ∧ payload ≤ current.offset ∧
      prior.offset + prior.length ≤ current.offset - payload then
    some (current.offset - payload)
  else none

theorem retryStart_spec (current prior : Root) (transaction payload start : Nat) :
    retryStart current prior transaction payload = some start ↔
      current.store = prior.store ∧ current.generation = prior.generation + 1 ∧
      current.transaction = transaction ∧ prior.offset + prior.length ≤ start ∧
      start + payload = current.offset := by
  unfold retryStart
  constructor
  · intro admitted
    split at admitted
    · rename_i valid
      obtain ⟨store, generation, tx, fits, priorEnd⟩ := valid
      have position := Option.some.inj admitted
      exact ⟨store, generation, tx, by omega, by omega⟩
    · contradiction
  · rintro ⟨store, generation, tx, priorEnd, position⟩
    rw [if_pos ⟨store, generation, tx, by omega, by omega⟩]
    exact congrArg some (by omega)

/-- Under a retained snapshot, any two admissible retries of a fixed payload
length agree on predecessor, transaction and append position. -/
theorem retry_unique {current expected first second : Root} {a b payload x y : Nat}
    (fa : (Version.snapshot expected).accepts first)
    (fb : (Version.snapshot expected).accepts second)
    (ra : retryStart current first a payload = some x)
    (rb : retryStart current second b payload = some y) :
    first = second ∧ a = b ∧ x = y := by
  obtain ⟨_, _, ta, _, xa⟩ := (retryStart_spec ..).mp ra
  obtain ⟨_, _, tb, _, yb⟩ := (retryStart_spec ..).mp rb
  exact ⟨snapshot_unique fa fb, ta.symm.trans tb, Nat.add_right_cancel (xa.trans yb.symm)⟩

end Checkpoint

end NCA
