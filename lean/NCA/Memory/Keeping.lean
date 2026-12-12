import Mathlib.Tactic

/-! Which resident entry to move out (85.1). The reads to come are a list of addresses. -/
namespace NCA

variable {K : Type} [DecidableEq K]

/-- The place of the first read of an entry that is not resident; the length of the list where there is none. -/
def firstMiss (resident : K → Bool) : List K → Nat
  | [] => 0
  | read :: rest => if resident read then firstMiss resident rest + 1 else 0

/-- The place of the first read of an entry; the length of the list where it is not read. -/
def nextUse (entry : K) : List K → Nat
  | [] => 0
  | read :: rest => if read = entry then 0 else nextUse entry rest + 1

/-- The resident set with one entry moved out. -/
def without (resident : K → Bool) (entry : K) : K → Bool :=
  fun other => resident other && decide (other ≠ entry)

/-- 85.1: with an entry moved out, the first miss is the lesser of the first miss before and its next use. -/
theorem first_miss_without (resident : K → Bool) (entry : K) (reads : List K) :
    firstMiss (without resident entry) reads = min (firstMiss resident reads) (nextUse entry reads) := by
  induction reads with
  | nil => simp [firstMiss, nextUse]
  | cons read rest ih =>
    by_cases same : read = entry
    · simp [firstMiss, nextUse, without, same]
    · cases held : resident read
      · simp [firstMiss, nextUse, without, held]
      · have kept : without resident entry read = true := by simp [without, held, same]
        simp only [firstMiss, nextUse, kept, held, same, if_true, if_false]
        omega

/-- 85.1: moving out the entry used later puts the first miss no earlier. -/
theorem later_used_misses_later (resident : K → Bool) (sooner later : K) (reads : List K)
    (order : nextUse sooner reads ≤ nextUse later reads) :
    firstMiss (without resident sooner) reads ≤ firstMiss (without resident later) reads := by
  rw [first_miss_without, first_miss_without]
  omega

/-- Take the newest entries whose combined encoded sizes fit, in recency order. -/
def residentPrefix (budget : Nat) : List Nat → List Nat
  | [] => []
  | size :: older =>
      if size ≤ budget then size :: residentPrefix (budget - size) older else []

/-- The bytes through an entry at a given recency rank, including its own bytes. -/
def residentBytesThrough (sizes : List Nat) (rank : Nat) : Nat :=
  (sizes.take (rank + 1)).sum

/-- An in-range rank is resident exactly at budgets that cover its recency prefix. -/
theorem resident_prefix_iff (sizes : List Nat) (rank budget : Nat) (valid : rank < sizes.length) :
    rank < (residentPrefix budget sizes).length ↔ residentBytesThrough sizes rank ≤ budget := by
  induction sizes generalizing rank budget with
  | nil => simp at valid
  | cons size older ih =>
    by_cases fits : size ≤ budget
    · cases rank with
      | zero => simp [residentPrefix, residentBytesThrough, fits]
      | succ rank =>
        have inOlder : rank < older.length := by simpa using valid
        simp only [residentPrefix, if_pos fits, List.length_cons, Nat.succ_lt_succ_iff]
        rw [ih rank (budget - size) inOlder]
        simp only [residentBytesThrough, ← Nat.succ_eq_add_one, List.take_succ_cons, List.sum_cons]
        omega
    · cases rank with
      | zero => simp [residentPrefix, residentBytesThrough, fits]
      | succ rank =>
        simp [residentPrefix, residentBytesThrough, fits, List.take_succ_cons]
        omega

/-- Apply the byte and entry caps to a newest-first list of candidate pages. -/
def boundedResident (bytes entries : Nat) (sizes : List Nat) : List Nat :=
  (residentPrefix bytes sizes).take entries

/-- A replay hit has to fit both the rank and the inclusive byte sum. -/
theorem bounded_resident_iff (sizes : List Nat) (rank bytes entries : Nat)
    (valid : rank < sizes.length) :
    rank < (boundedResident bytes entries sizes).length ↔
      rank < entries ∧ residentBytesThrough sizes rank ≤ bytes := by
  rw [boundedResident, List.length_take, lt_min_iff, resident_prefix_iff sizes rank bytes valid]

theorem bounded_resident_entries (bytes entries : Nat) (sizes : List Nat) :
    (boundedResident bytes entries sizes).length ≤ entries := by
  simp [boundedResident, List.length_take]

theorem bounded_resident_bytes (bytes entries : Nat) (sizes : List Nat) :
    (boundedResident bytes entries sizes).sum ≤ bytes := by
  induction sizes generalizing bytes entries with
  | nil => simp [boundedResident, residentPrefix]
  | cons size older ih =>
    by_cases fits : size ≤ bytes
    · cases entries with
      | zero => simp [boundedResident]
      | succ entries =>
        simp only [boundedResident, residentPrefix, if_pos fits, List.take_succ_cons, List.sum_cons]
        have rest := ih (bytes - size) entries
        unfold boundedResident at rest
        omega
    · simp [boundedResident, residentPrefix, fits]

/-- An over-budget admission empties the resident list, including empty pages. -/
theorem bounded_resident_oversized (bytes entries size : Nat) (older : List Nat)
    (tooLarge : bytes < size) : boundedResident bytes entries (size :: older) = [] := by
  simp [boundedResident, residentPrefix, Nat.not_le.mpr tooLarge]

/-- Sizes in fixed victim order, with earlier victims at the head. -/
def evictionCount (bytes entries : Nat) : List Nat → Nat
  | [] => 0
  | size :: rest =>
    if size + rest.sum ≤ bytes ∧ rest.length + 1 ≤ entries then 0
    else evictionCount bytes entries rest + 1

theorem eviction_fits (bytes entries : Nat) (sizes : List Nat) :
    let kept := sizes.drop (evictionCount bytes entries sizes)
    kept.sum ≤ bytes ∧ kept.length ≤ entries := by
  induction sizes with
  | nil => simp
  | cons size rest ih =>
    simp only [evictionCount]
    split
    · rename_i fits
      simpa using fits
    · simpa using ih

/-- No shorter prefix of this same order suffices, even with empty pages. -/
theorem eviction_minimal (bytes entries : Nat) (sizes : List Nat) (n : Nat)
    (fits : (sizes.drop n).sum ≤ bytes ∧ (sizes.drop n).length ≤ entries) :
    evictionCount bytes entries sizes ≤ n := by
  induction sizes generalizing n with
  | nil => simp [evictionCount]
  | cons size rest ih =>
    rw [evictionCount]
    split
    · exact Nat.zero_le _
    · rename_i exceeds
      cases n with
      | zero => exact (exceeds (by simpa using fits)).elim
      | succ n => exact Nat.succ_le_succ (ih n (by simpa using fits))


/-- For a single page, true means a write and false means a read.
The last open interval yields one censored observation at the log boundary. -/
def waitRows (openInterval : Bool) : List Bool → Nat
  | [] => if openInterval then 1 else 0
  | write :: rest =>
      (if openInterval && !write then 1 else 0) + waitRows true rest

/-- Starting from a known touch, each subsequent read closes one interval.
Rewrites reset its start without manufacturing a read. -/
theorem waitRows_open (events : List Bool) :
    waitRows true events = events.count false + 1 := by
  induction events with
  | nil => simp [waitRows]
  | cons write rest ih =>
    cases write <;> simp [waitRows, ih]
    omega

/-- From a cold start, a log has room for every emitted row, including
the last censored one, with one reserved row per access. -/
theorem waitRows_bound (events : List Bool) : waitRows false events ≤ events.length := by
  cases events with
  | nil => simp [waitRows]
  | cons write rest =>
    simp [waitRows, waitRows_open, List.count_le_length]

theorem censored_wait_bound {since logEnd nextRead : Nat}
    (censored : logEnd ≤ nextRead) : logEnd - since ≤ nextRead - since :=
  Nat.sub_le_sub_right censored since

/-- Each lesson occupies exactly one ticket for each possible elapsed
step. A zero wait has a single ticket with elapsed time zero. -/
theorem wait_ticket_count (start wait : Nat) :
    (Finset.Ico start (start + max 1 wait)).card = max 1 wait := by
  simp

theorem wait_ticket_elapsed {start wait ticket : Nat}
    (inside : ticket ∈ Finset.Ico start (start + max 1 wait)) :
    ticket - start ≤ wait ∧ (0 < wait → ticket - start < wait) := by
  rw [Finset.mem_Ico] at inside
  omega

/-- Under uniform draws, choosing an interval by weight then choosing
a position uniformly has the same mass per position as one flat draw. -/
theorem wait_ticket_mass (wait total : Nat) :
    ((max 1 wait : Nat) : ℚ) / total * (1 / ((max 1 wait : Nat) : ℚ)) = 1 / (total : ℚ) := by
  have positive : 0 < ((max 1 wait : Nat) : ℚ) := by positivity
  rw [div_mul_div_comm, mul_comm (total : ℚ), mul_div_mul_left _ _ positive.ne']

/-- Discounted miss counts in clock order, one pair per completed step (§85.5). -/
def shadowTotals (fade : ℚ) (steps : List (Nat × Nat)) : ℚ × ℚ :=
  steps.foldl (fun totals missed =>
    (fade * totals.1 + missed.1, fade * totals.2 + missed.2)) (0, 0)

/-- No access in the current step or any later step can affect this decision. -/
def useCandidate (fade : ℚ) (clock : Nat) (steps : List (Nat × Nat)) : Prop :=
  let totals := shadowTotals fade (steps.take clock)
  totals.1 < totals.2

theorem guard_causal (fade : ℚ) (past future other : List (Nat × Nat)) :
    useCandidate fade past.length (past ++ future) ↔
    useCandidate fade past.length (past ++ other) := by
  simp [useCandidate]

/-- Collapsing an arbitrary gap of idle steps preserves both shadow totals. -/
theorem shadow_idle (fade : ℚ) (past : List (Nat × Nat)) (gap : Nat) :
    shadowTotals fade (past ++ List.replicate gap (0, 0)) =
      (fade ^ gap * (shadowTotals fade past).1, fade ^ gap * (shadowTotals fade past).2) := by
  induction gap with
  | zero => simp
  | succ gap ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    unfold shadowTotals at *
    rw [List.foldl_append, ih]
    simp [pow_succ, mul_assoc, mul_left_comm]

end NCA
