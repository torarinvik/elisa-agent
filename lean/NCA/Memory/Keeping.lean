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

end NCA
