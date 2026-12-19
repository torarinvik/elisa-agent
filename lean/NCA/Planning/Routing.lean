import NCA.Planning.Planner

/-!
# Routing stability

Installing a module should not silently change how previously solved tasks
are solved (the add-and-freeze protocol). The plain planner does not have this
property; the generation-layered planner does, while remaining sound and
complete.
-/

namespace NCA

section Counterexample

/-- Types are naturals; odd numbers `2t + 1` encode `seq t`. -/
private instance : SeqTypes Nat where
  seq t := 2 * t + 1
  elem? u := if u % 2 = 1 then some (u / 2) else none
  elem?_eq_some := by
    intro u t
    split <;> simp <;> omega

private def need1 : Contract Nat := ⟨0, [2], 0⟩
private def from2 : Contract Nat := ⟨1, [4], 0⟩
private def make1 : Contract Nat := ⟨2, [4], 2⟩

/-- **Instability of the plain planner.** Installing `make1` makes the
higher-priority `need1` applicable, so the route to goal `0` changes even
though the old route is still valid. -/
theorem plan_not_stable :
    plan [need1, from2] [4] 3 0 = some (.apply from2 [.given 4]) ∧
    plan [need1, from2, make1] [4] 3 0 =
      some (.apply need1 [.apply make1 [.given 4]]) := by
  constructor <;> rfl

end Counterexample

variable {Ty : Type} [DecidableEq Ty] [SeqTypes Ty]

/-- Generation-layered planning: use only the first `k` installed contracts,
for the smallest `k` that succeeds. -/
def planStable (lib : List (Contract Ty)) (avail : List Ty) (n : Nat) (t : Ty) :
    Option (Plan Ty) :=
  firstSome (fun k => plan (lib.take k) avail n t) (List.range (lib.length + 1))

theorem firstSome_append_of_isSome {α β : Type} {f : α → Option β} {l₁ : List α}
    (l₂ : List α) (h : (firstSome f l₁).isSome) :
    firstSome f (l₁ ++ l₂) = firstSome f l₁ := by
  induction l₁ with
  | nil => simp [firstSome] at h
  | cons a as ih =>
    cases ha : f a with
    | some b => simp [firstSome, ha]
    | none =>
      simp only [List.cons_append, firstSome, ha] at h ⊢
      exact ih h

/-- If the first feasible rule is the same in both traversal directions,
then the list of feasible rule identifiers consists of that rule alone. -/
theorem unique_feasible_of_reverse_agreement {α : Type} {rules : List α} {rule : α}
    (distinct : rules.Nodup) (forward : rules.head? = some rule)
    (backward : rules.reverse.head? = some rule) : rules = [rule] := by
  cases rules with
  | nil => simp at forward
  | cons first rest =>
    have same : first = rule := by simpa using forward
    subst first
    cases rest with
    | nil => rfl
    | cons next rest =>
      have noRepeat : rule ∉ next :: rest := (List.nodup_cons.mp distinct).1
      have last : (next :: rest).getLast? = some rule := by
        simpa only [List.head?_reverse, List.getLast?_cons_cons] using backward
      exact (noRepeat (List.mem_of_getLast? last)).elim

/-- A candidate whose upper rank is below every competitor's lower rank
precedes every feasible competitor, even with unresolved exact ranks. -/
theorem precedes_of_disjoint_rank_bounds {α : Type} {rank lower : α → Nat}
    {winner : α} {upper : Nat} {feasible : List α}
    (winnerBound : rank winner ≤ upper)
    (lowerBound : ∀ x ∈ feasible, lower x ≤ rank x)
    (separated : ∀ x ∈ feasible, x ≠ winner → upper < lower x) :
    ∀ x ∈ feasible, x ≠ winner → rank winner < rank x := by
  intro x member distinct
  exact Nat.lt_of_le_of_lt winnerBound
    (Nat.lt_of_lt_of_le (separated x member distinct) (lowerBound x member))

theorem firstSome_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → firstSome f l = firstSome g l
  | [], _ => rfl
  | a :: as, h => by
    simp only [firstSome, h a List.mem_cons_self,
      firstSome_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **Soundness** of layered planning. -/
theorem planStable_sound {lib : List (Contract Ty)} {avail : List Ty} {n : Nat}
    {t : Ty} {p : Plan Ty} (h : planStable lib avail n t = some p) :
    WellTyped lib avail p t := by
  obtain ⟨k, _, hk⟩ := firstSome_spec h
  exact WellTyped.mono (fun _ hc => List.mem_of_mem_take hc)
    (plan_sound _ n avail t p hk)

/-- **Completeness** of layered planning. -/
theorem planStable_complete {lib : List (Contract Ty)} {avail : List Ty} {n : Nat}
    {t : Ty} (h : Derivable lib avail n t) : (planStable lib avail n t).isSome := by
  apply firstSome_isSome (a := lib.length) (by simp)
  simpa using plan_complete h

/-- **Stability.** Installing new modules never changes the route of a task
that was already solvable. -/
theorem planStable_append {lib : List (Contract Ty)} (extra : List (Contract Ty))
    {avail : List Ty} {n : Nat} {t : Ty} (h : (planStable lib avail n t).isSome) :
    planStable (lib ++ extra) avail n t = planStable lib avail n t := by
  unfold planStable at h ⊢
  have hrange : List.range ((lib ++ extra).length + 1) =
      List.range (lib.length + 1) ++
        (List.range extra.length).map (lib.length + 1 + ·) := by
    rw [show (lib ++ extra).length + 1 = (lib.length + 1) + extra.length by
      simp; omega, List.range_add]
  rw [hrange, firstSome_append_of_isSome _ (by
    rwa [firstSome_congr fun k hk => by
      rw [List.take_append_of_le_length (by simp at hk; omega)]])]
  exact firstSome_congr fun k hk => by
    rw [List.take_append_of_le_length (by simp at hk; omega)]

/-- Search depth limits in increasing order, preserving contract order at each depth. -/
def planShallow (lib : List (Contract Ty)) (avail : List Ty) (n : Nat) (t : Ty) :
    Option (Plan Ty) :=
  firstSome (fun depth => plan lib avail depth t) (List.range (n + 1))

theorem planShallow_sound {lib : List (Contract Ty)} {avail : List Ty} {n : Nat}
    {t : Ty} {p : Plan Ty} (h : planShallow lib avail n t = some p) :
    WellTyped lib avail p t := by
  obtain ⟨depth, _, hd⟩ := firstSome_spec h
  exact plan_sound _ depth avail t p hd

theorem planShallow_complete {lib : List (Contract Ty)} {avail : List Ty} {n : Nat}
    {t : Ty} (h : Derivable lib avail n t) : (planShallow lib avail n t).isSome := by
  apply firstSome_isSome (a := n) (by simp)
  exact plan_complete h

/-- Prefer the earliest successful library prefix, then the shallowest depth. -/
def planShallowStable (lib : List (Contract Ty)) (avail : List Ty) (n : Nat) (t : Ty) :
    Option (Plan Ty) :=
  firstSome (fun k => planShallow (lib.take k) avail n t) (List.range (lib.length + 1))

theorem planShallowStable_sound {lib : List (Contract Ty)} {avail : List Ty} {n : Nat}
    {t : Ty} {p : Plan Ty} (h : planShallowStable lib avail n t = some p) :
    WellTyped lib avail p t := by
  obtain ⟨k, _, hk⟩ := firstSome_spec h
  exact WellTyped.mono (fun _ hc => List.mem_of_mem_take hc) (planShallow_sound hk)

theorem planShallowStable_complete {lib : List (Contract Ty)} {avail : List Ty} {n : Nat}
    {t : Ty} (h : Derivable lib avail n t) : (planShallowStable lib avail n t).isSome := by
  apply firstSome_isSome (a := lib.length) (by simp)
  simpa using planShallow_complete h

theorem planShallowStable_append {lib : List (Contract Ty)} (extra : List (Contract Ty))
    {avail : List Ty} {n : Nat} {t : Ty} (h : (planShallowStable lib avail n t).isSome) :
    planShallowStable (lib ++ extra) avail n t = planShallowStable lib avail n t := by
  unfold planShallowStable at h ⊢
  have hrange : List.range ((lib ++ extra).length + 1) =
      List.range (lib.length + 1) ++
        (List.range extra.length).map (lib.length + 1 + ·) := by
    rw [show (lib ++ extra).length + 1 = (lib.length + 1) + extra.length by
      simp; omega, List.range_add]
  rw [hrange, firstSome_append_of_isSome _ (by
    rwa [firstSome_congr fun k hk => by
      rw [List.take_append_of_le_length (by simp at hk; omega)]])]
  exact firstSome_congr fun k hk => by
    rw [List.take_append_of_le_length (by simp at hk; omega)]

namespace Shallow

variable {V : Type} (step : (V → Prop) → V → Prop)

/-- The next layer sees only facts from the preceding layer. -/
def reachable : Nat → V → Prop
  | 0, _ => False
  | n + 1, v => reachable n v ∨ step (reachable n) v

/-- Zero denotes absence. A first arrival at depth d can be used by
a parent at depth d+1, even after later layers have been computed. -/
theorem arrival_correct (a : V → Nat)
    (limit : Nat) (first : ∀ n < limit, ∀ v, a v = n + 1 ↔
      (¬ (0 < a v ∧ a v ≤ n)) ∧ step (fun u => 0 < a u ∧ a u ≤ n) v)
    (n : Nat) (hn : n ≤ limit) (v : V) :
    reachable step n v ↔ 0 < a v ∧ a v ≤ n := by
  induction n generalizing v with
  | zero => simp [reachable]; omega
  | succ n ih =>
    have eq : reachable step n = fun u => 0 < a u ∧ a u ≤ n :=
      funext fun u => propext (ih (by omega) u)
    rw [reachable, eq]
    have h := first n hn v
    by_cases prior : 0 < a v ∧ a v ≤ n
    · exact iff_of_true (Or.inl prior) ⟨prior.1, Nat.le.step prior.2⟩
    · simp only [prior, not_false_eq_true, true_and, false_or] at h ⊢
      rw [← h]
      omega

/-- Once a whole layer adds no vertices, no later layer can add any. -/
theorem saturation (n : Nat) (fixed : reachable step (n + 1) = reachable step n)
    (k : Nat) : reachable step (n + k) = reachable step n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    rw [Nat.add_succ, reachable, ih]
    have h := congrFun fixed v
    rw [reachable] at h
    exact h

end Shallow

namespace PrefixSearch

variable {V : Type}

/-- A rule carries the prefix at which it becomes available and all
its premises. A given is a nullary rule with prefix zero. -/
abbrev Rule (V : Type) := Nat × List V

def need (previous : V → Nat) (r : Rule V) : Nat :=
  r.2.foldr (fun v limit => max (previous v) limit) r.1

theorem need_le (previous : V → Nat) (r : Rule V) (k : Nat) :
    need previous r ≤ k ↔ r.1 ≤ k ∧ ∀ v ∈ r.2, previous v ≤ k := by
  rcases r with ⟨g, ports⟩
  simp only [need]
  induction ports with
  | nil => simp
  | cons v vs ih => simp [Nat.max_le, ih, and_left_comm]

def best (previous : V → Nat) (absent : Nat) (rules : List (Rule V)) : Nat :=
  rules.foldr (fun r limit => min (need previous r) limit) absent

private theorem minimum_threshold {a b k : Nat} :
    min a b ≤ k ↔ a ≤ k ∨ b ≤ k := by omega

theorem best_le (previous : V → Nat) (rules : List (Rule V)) {k absent : Nat}
    (hk : k < absent) :
    best previous absent rules ≤ k ↔ ∃ r ∈ rules, need previous r ≤ k := by
  unfold best
  induction rules with
  | nil => simp [Nat.not_le.mpr hk]
  | cons r rs ih => simp [minimum_threshold, ih]

variable (rules : V → List (Rule V))

/-- A sentinel above every tested prefix represents an unavailable vertex. -/
def minimum (absent : Nat) : Nat → V → Nat
  | 0, _ => absent
  | d + 1, v => min (minimum absent d v) (best (minimum absent d) absent (rules v))

def step (k : Nat) (seen : V → Prop) (v : V) : Prop :=
  ∃ r ∈ rules v, r.1 ≤ k ∧ ∀ u ∈ r.2, seen u

/-- Thresholding the single minimum-prefix table recovers the reachability
of every individual prefix, at every depth. -/
theorem minimum_le {k absent : Nat} (hk : k < absent) (d : Nat) (v : V) :
    minimum rules absent d v ≤ k ↔ Shallow.reachable (step rules k) d v := by
  induction d generalizing v with
  | zero => simp [minimum, Shallow.reachable, Nat.not_le.mpr hk]
  | succ d ih =>
    rw [minimum, minimum_threshold, best_le _ _ hk, Shallow.reachable]
    simp only [need_le, ih, step]

/-- Keep producer occurrences in declaration order. Each rule is tested
against the depth budget for its premises, before position screening. -/
def eligible (absent k d : Nat) (v : V) : List (Rule V) :=
  (rules v).filter fun r => decide (need (minimum rules absent d) r ≤ k)

/-- Later declarations cannot change the ordered eligible producers of
a fixed prefix, even by making an earlier producer feasible. -/
theorem eligible_append (later : V → List (Rule V)) {k absent : Nat}
    (hk : k < absent) (late : ∀ v, ∀ r ∈ later v, k < r.1) (d : Nat) (v : V) :
    eligible (fun u => rules u ++ later u) absent k d v = eligible rules absent k d v := by
  have same : step (fun u => rules u ++ later u) k = step rules k := by
    funext seen u
    apply propext
    constructor
    · rintro ⟨r, hr, hg, hp⟩
      rcases List.mem_append.mp hr with h | h
      · exact ⟨r, h, hg, hp⟩
      · exact (Nat.not_le.mpr (late u r h) hg).elim
    · rintro ⟨r, hr, hg, hp⟩
      exact ⟨r, List.mem_append_left _ hr, hg, hp⟩
  unfold eligible
  rw [List.filter_append]
  have none : (later v).filter (fun r =>
      decide (need (minimum (fun u => rules u ++ later u) absent d) r ≤ k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [need_le, Nat.not_le.mpr (late v r hr)]
  rw [none, List.append_nil]
  apply List.filter_congr
  intro r _
  apply decide_eq_decide.mpr
  simp only [need_le, minimum_le _ hk, same]

end PrefixSearch

/-- A route's preorder has one record per node. When every record has
positive cost and at most `width` words, the cost budget bounds the number
of words in the concatenated records. -/
theorem routeWords_le (records : List (Nat × Nat)) (width budget : Nat)
    (cost : (records.map Prod.fst).sum ≤ budget)
    (positive : ∀ r ∈ records, 1 ≤ r.1)
    (bounded : ∀ r ∈ records, r.2 ≤ width) :
    (records.map Prod.snd).sum ≤ width * budget := by
  have aggregate : (records.map Prod.snd).sum ≤ width * (records.map Prod.fst).sum := by
    clear cost
    induction records with
    | nil => simp
    | cons r rest ih =>
      have head : r.2 ≤ width * r.1 := calc
        r.2 ≤ width := bounded r (List.mem_cons_self)
        _ = width * 1 := (Nat.mul_one width).symm
        _ ≤ width * r.1 := Nat.mul_le_mul_left width (positive r (List.mem_cons_self))
      have tail := ih
        (fun item h => positive item (List.mem_cons_of_mem _ h))
        (fun item h => bounded item (List.mem_cons_of_mem _ h))
      simpa [Nat.mul_add] using Nat.add_le_add head tail
  exact Nat.le_trans aggregate (Nat.mul_le_mul_left width cost)

end NCA
