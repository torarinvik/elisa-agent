import Mathlib.Data.Finset.Card
import NCA.Planning.Cost
import NCA.Planning.Loading

/-!
# Minimum-cost planning

`planMin` returns, for each goal, a plan of least cost among all plans the
planner can express within its depth bound: a Bellman-style recursion that
keeps the cheapest candidate at every type. It is sound (well-typed, with the
reported cost) and optimal against every *searchable* plan of smaller depth,
where searchable plans are those whose map elements are candidate element
types, the space the planner enumerates.
-/

namespace NCA

variable {Ty : Type} [DecidableEq Ty] [SeqTypes Ty]
open SeqTypes

mutual
/-- Depth of a plan (a `given` has depth 0). -/
def Plan.depth : Plan Ty → Nat
  | .given _ => 0
  | .apply _ ps => Plan.depthArgs ps + 1
  | .map _ body src => max body.depth src.depth + 1

/-- Largest depth in a list of plans. -/
def Plan.depthArgs : List (Plan Ty) → Nat
  | [] => 0
  | p :: ps => max p.depth (Plan.depthArgs ps)
end

mutual
/-- Well-typed plans whose map elements are candidate element types. -/
inductive Searchable (lib : List (Contract Ty)) : List Ty → Plan Ty → Ty → Prop
  | given {avail : List Ty} {t : Ty} : t ∈ avail → Searchable lib avail (.given t) t
  | apply {avail : List Ty} {c : Contract Ty} {ps : List (Plan Ty)} :
      c ∈ lib → SearchableArgs lib avail ps c.inputs →
      Searchable lib avail (.apply c ps) c.output
  | map {avail : List Ty} {a e : Ty} {body src : Plan Ty} :
      a ∈ elemCandidates lib avail → Searchable lib [a] body e →
      Searchable lib avail src (seq a) → Searchable lib avail (.map a body src) (seq e)

/-- Pointwise `Searchable` for argument lists. -/
inductive SearchableArgs (lib : List (Contract Ty)) :
    List Ty → List (Plan Ty) → List Ty → Prop
  | nil {avail : List Ty} : SearchableArgs lib avail [] []
  | cons {avail : List Ty} {p : Plan Ty} {ps : List (Plan Ty)} {t : Ty} {ts : List Ty} :
      Searchable lib avail p t → SearchableArgs lib avail ps ts →
      SearchableArgs lib avail (p :: ps) (t :: ts)
end

/-- The cheapest entry of a list of costed plans (the first among ties). -/
def best : List (Plan Ty × Nat) → Option (Plan Ty × Nat)
  | [] => none
  | x :: xs =>
    match best xs with
    | none => some x
    | some y => if x.2 ≤ y.2 then some x else some y

omit [DecidableEq Ty] [SeqTypes Ty] in
theorem best_mem : ∀ {l : List (Plan Ty × Nat)} {y : Plan Ty × Nat},
    best l = some y → y ∈ l
  | [], _, h => by simp [best] at h
  | x :: xs, y, h => by
    unfold best at h
    cases hb : best xs with
    | none => simp [hb] at h; simp [h]
    | some z =>
      simp only [hb] at h
      split at h
      · cases h; simp
      · cases h; exact List.mem_cons_of_mem _ (best_mem hb)

omit [DecidableEq Ty] [SeqTypes Ty] in
theorem best_le : ∀ {l : List (Plan Ty × Nat)} {x : Plan Ty × Nat},
    x ∈ l → ∃ y, best l = some y ∧ y.2 ≤ x.2
  | x' :: xs, x, hx => by
    unfold best
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hb : best xs with
      | none => exact ⟨x, rfl, le_refl _⟩
      | some z =>
        by_cases hle : x.2 ≤ z.2
        · exact ⟨x, by simp [hle], le_refl _⟩
        · exact ⟨z, by simp [hle], by omega⟩
    · obtain ⟨z, hz, hzx⟩ := best_le hx
      rw [hz]
      by_cases hle : x'.2 ≤ z.2
      · exact ⟨x', by simp [hle], by omega⟩
      · exact ⟨z, by simp [hle], hzx⟩

/-- Cheapest plan for `t` within depth `fuel`, with its cost, for per-invocation
costs `κ` and sequence length `L`. -/
def planMin (lib : List (Contract Ty)) (κ : Contract Ty → Nat) (L : Nat) :
    List Ty → Nat → Ty → Option (Plan Ty × Nat)
  | _, 0, _ => none
  | avail, n + 1, t =>
    if t ∈ avail then some (.given t, 0)
    else
      best (lib.filterMap (fun c =>
          if c.output = t then
            (traverse (planMin lib κ L avail n) c.inputs).map fun pcs =>
              (.apply c (pcs.map Prod.fst), κ c + (pcs.map Prod.snd).sum)
          else none) ++
        match elem? t with
        | none => []
        | some e => (elemCandidates lib avail).filterMap fun a =>
            match planMin lib κ L [a] n e, planMin lib κ L avail n (seq a) with
            | some (b, cb), some (s, cs) => some (.map a b s, L * cb + cs)
            | _, _ => none)

omit [DecidableEq Ty] [SeqTypes Ty] in
theorem costArgs_map_fst (κ : Contract Ty → Nat) (L : Nat) :
    ∀ (pcs : List (Plan Ty × Nat)), (∀ x ∈ pcs, x.1.cost κ L = x.2) →
      Plan.costArgs κ L (pcs.map Prod.fst) = (pcs.map Prod.snd).sum
  | [], _ => by simp [Plan.costArgs]
  | x :: xs, h => by
    simp only [List.map_cons, Plan.costArgs, List.sum_cons]
    rw [h x List.mem_cons_self, costArgs_map_fst κ L xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

omit [DecidableEq Ty] in
theorem traverse_costed {lib : List (Contract Ty)} {avail : List Ty} {κ : Contract Ty → Nat}
    {L : Nat} {f : Ty → Option (Plan Ty × Nat)}
    (hsound : ∀ i x, f i = some x → WellTyped lib avail x.1 i ∧ x.1.cost κ L = x.2) :
    ∀ {ts : List Ty} {pcs : List (Plan Ty × Nat)}, traverse f ts = some pcs →
      WellTypedArgs lib avail (pcs.map Prod.fst) ts ∧ ∀ x ∈ pcs, x.1.cost κ L = x.2
  | [], pcs, h => by simp [traverse] at h; subst h; exact ⟨.nil, by simp⟩
  | t :: ts, pcs, h => by
    cases hp : f t <;> cases hr : traverse f ts <;> simp [traverse, hp, hr] at h
    subst h
    obtain ⟨hw, hc⟩ := traverse_costed hsound hr
    refine ⟨.cons (hsound _ _ hp).1 hw, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hsound _ _ hp).2
    · exact hc x hx

/-- **Soundness.** `planMin` returns a well-typed plan together with its cost. -/
theorem planMin_sound (lib : List (Contract Ty)) (κ : Contract Ty → Nat) (L : Nat) :
    ∀ (n : Nat) (avail : List Ty) (t : Ty) (q : Plan Ty) (c : Nat),
      planMin lib κ L avail n t = some (q, c) → WellTyped lib avail q t ∧ q.cost κ L = c
  | 0, _, _, _, _, h => by simp [planMin] at h
  | n + 1, avail, t, q, cost, h => by
    unfold planMin at h
    split at h
    next ht =>
      cases h
      exact ⟨.given ht, rfl⟩
    next =>
      have hmem := best_mem h
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨c, hc, hf⟩ := List.mem_filterMap.mp hmem
        split at hf
        next heq =>
          cases hr : traverse (planMin lib κ L avail n) c.inputs with
          | none => simp [hr] at hf
          | some pcs =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            subst heq
            have hsound : ∀ i x, planMin lib κ L avail n i = some x →
                WellTyped lib avail x.1 i ∧ x.1.cost κ L = x.2 :=
              fun i x hx => planMin_sound lib κ L n avail i x.1 x.2 hx
            obtain ⟨hw, hcost⟩ := traverse_costed hsound hr
            refine ⟨.apply hc hw, ?_⟩
            simp only [Plan.cost]
            rw [costArgs_map_fst κ L pcs hcost]
        next => simp at hf
      · cases he : elem? t with
        | none => simp [he] at hmem
        | some e =>
          simp only [he] at hmem
          obtain ⟨a, _, hf⟩ := List.mem_filterMap.mp hmem
          cases hb : planMin lib κ L [a] n e with
          | none => simp [hb] at hf
          | some bc =>
            cases hs : planMin lib κ L avail n (seq a) with
            | none => simp [hb, hs] at hf
            | some sc =>
              simp only [hb, hs, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              obtain ⟨hbw, hbc⟩ := planMin_sound lib κ L n [a] e bc.1 bc.2 hb
              obtain ⟨hsw, hsc⟩ := planMin_sound lib κ L n avail (seq a) sc.1 sc.2 hs
              rw [elem?_eq_some.mp he]
              exact ⟨.map hbw hsw, by simp [Plan.cost, hbc, hsc]⟩

omit [DecidableEq Ty] in
theorem traverse_optimal {lib : List (Contract Ty)} {avail : List Ty} {κ : Contract Ty → Nat}
    {L n : Nat} {f : Ty → Option (Plan Ty × Nat)}
    (hopt : ∀ p t, Searchable lib avail p t → p.depth < n →
      ∃ x, f t = some x ∧ x.2 ≤ p.cost κ L) :
    ∀ {ps : List (Plan Ty)} {ts : List Ty}, SearchableArgs lib avail ps ts →
      Plan.depthArgs ps < n →
      ∃ pcs, traverse f ts = some pcs ∧ (pcs.map Prod.snd).sum ≤ Plan.costArgs κ L ps
  | _, _, .nil, _ => ⟨[], rfl, by simp [Plan.costArgs]⟩
  | p :: ps, t :: ts, .cons h hs, hd => by
    simp only [Plan.depthArgs] at hd
    obtain ⟨x, hx, hxle⟩ := hopt p t h (by omega)
    obtain ⟨pcs, hr, hle⟩ := traverse_optimal hopt hs (by omega)
    refine ⟨x :: pcs, by simp [traverse, hx, hr], ?_⟩
    simp only [List.map_cons, List.sum_cons, Plan.costArgs]
    omega

omit [DecidableEq Ty] [SeqTypes Ty] in
theorem best_le_of_mem {l : List (Plan Ty × Nat)} {x : Plan Ty × Nat} {bound : Nat}
    (hx : x ∈ l) (hb : x.2 ≤ bound) : ∃ y, best l = some y ∧ y.2 ≤ bound :=
  (best_le hx).imp fun _ h => ⟨h.1, h.2.trans hb⟩

/-- **Optimality.** For every searchable plan `p` of depth below `n`, `planMin`
with fuel `n` returns a plan costing at most `p`. -/
theorem planMin_optimal (lib : List (Contract Ty)) (κ : Contract Ty → Nat) (L : Nat) :
    ∀ (n : Nat) (avail : List Ty) (t : Ty) (p : Plan Ty), Searchable lib avail p t →
      p.depth < n → ∃ x, planMin lib κ L avail n t = some x ∧ x.2 ≤ p.cost κ L
  | 0, _, _, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | n + 1, avail, t, p, h, hd => by
    by_cases ht : t ∈ avail
    · exact ⟨(.given t, 0), by simp [planMin, ht], Nat.zero_le _⟩
    · have ih : ∀ A p t, Searchable lib A p t → p.depth < n →
          ∃ x, planMin lib κ L A n t = some x ∧ x.2 ≤ p.cost κ L :=
        fun A p t h hd => planMin_optimal lib κ L n A t p h hd
      cases h with
      | given hm => exact absurd hm ht
      | @apply _ c ps hc hargs =>
        simp only [Plan.depth] at hd
        obtain ⟨pcs, hr, hsum⟩ := traverse_optimal (ih avail) hargs (by omega)
        unfold planMin
        rw [if_neg ht]
        apply best_le_of_mem (x := (Plan.apply c (pcs.map Prod.fst),
          κ c + (pcs.map Prod.snd).sum))
        · apply List.mem_append_left
          rw [List.mem_filterMap]
          exact ⟨c, hc, by simp [hr]⟩
        · simp only [Plan.cost]
          omega
      | @map _ a e body src ha hb hs =>
        simp only [Plan.depth] at hd
        obtain ⟨⟨qb, cb⟩, hbq, hble⟩ := ih [a] body e hb (by omega)
        obtain ⟨⟨qs, cs⟩, hsq, hsle⟩ := ih avail src (seq a) hs (by omega)
        have he : elem? (seq e) = some e := elem?_eq_some.mpr rfl
        unfold planMin
        rw [if_neg ht]
        apply best_le_of_mem (x := (Plan.map a qb qs, L * cb + cs))
        · apply List.mem_append_right
          rw [he, List.mem_filterMap]
          exact ⟨a, ha, by simp [hbq, hsq]⟩
        · simp only [Plan.cost] at hble hsle ⊢
          exact add_le_add (Nat.mul_le_mul_left _ hble) hsle

/-- A forward scan replaces the incumbent only on a strict improvement. -/
def considerPlan (incumbent : Option (Plan Ty × Nat)) (candidate : Plan Ty × Nat) :
    Option (Plan Ty × Nat) :=
  match incumbent with
  | none => some candidate
  | some prior => if candidate.2 < prior.2 then some candidate else some prior

omit [DecidableEq Ty] [SeqTypes Ty] in
theorem scan_best (xs : List (Plan Ty × Nat)) :
    xs.foldl considerPlan none = best xs := by
  suffices start : ∀ x : Plan Ty × Nat, ∀ ys : List (Plan Ty × Nat),
      ys.foldl considerPlan (some x) = best (x :: ys) by
    cases xs with
    | nil => rfl
    | cons x ys => exact start x ys
  intro x ys
  induction ys generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    simp only [List.foldl_cons, considerPlan]
    split <;> rw [ih] <;> cases h : best ys with
    | none =>
      simp [best, h]
      grind
    | some z =>
      by_cases hy : y.2 ≤ z.2 <;> by_cases hx : x.2 ≤ z.2 <;>
        simp [best, h, hy, hx] <;> grind

/-- One simultaneous update of all goals, reading only the previous depth. -/
def minLayer (lib : List (Contract Ty)) (κ : Contract Ty → Nat) (L : Nat)
    (prior : List Ty → Ty → Option (Plan Ty × Nat)) (avail : List Ty) (t : Ty) :
    Option (Plan Ty × Nat) :=
  if t ∈ avail then some (.given t, 0)
  else
    (lib.filterMap (fun c =>
        if c.output = t then
          (traverse (prior avail) c.inputs).map fun pcs =>
            (.apply c (pcs.map Prod.fst), κ c + (pcs.map Prod.snd).sum)
        else none) ++
      match elem? t with
      | none => []
      | some e => (elemCandidates lib avail).filterMap fun a =>
          match prior [a] e, prior avail (seq a) with
          | some (b, cb), some (s, cs) => some (.map a b s, L * cb + cs)
          | _, _ => none).foldl considerPlan none

/-- Full plan equality, including registration order among equal costs. -/
theorem minLayers_eq (lib : List (Contract Ty)) (κ : Contract Ty → Nat) (L n : Nat) :
    Nat.rec (motive := fun _ => List Ty → Ty → Option (Plan Ty × Nat))
      (fun _ _ => none) (fun _ => minLayer lib κ L) n =
    fun avail t => planMin lib κ L avail n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change minLayer lib κ L _ = _
    rw [ih]
    funext avail t
    simp only [minLayer, planMin, scan_best]

/-- Each obligatory position needs a witness in just one ordinary argument.
Other arguments may also use that input. This includes nullary rules. -/
theorem positionCoverage {I : Type} (required : Set Nat) (used : I → Set Nat) :
    (∀ p ∈ required, ∃ i, p ∈ used i) ↔
      ∃ parts : I → Set Nat, (∀ i, parts i ⊆ used i) ∧
        (∀ p i, p ∈ parts i → p ∈ required) ∧
        (∀ p ∈ required, ∃! i, p ∈ parts i) := by
  constructor
  · intro h
    let f := fun p : {p // p ∈ required} => Classical.choose (h p.val p.property)
    refine ⟨fun i => {p | ∃ hp : p ∈ required, f ⟨p, hp⟩ = i}, ?_, ?_, ?_⟩
    · intro i p hp
      obtain ⟨hm, rfl⟩ := hp
      exact Classical.choose_spec (h p hm)
    · intro p i hp
      exact hp.choose
    · intro p hp
      refine ⟨f ⟨p, hp⟩, ⟨hp, rfl⟩, ?_⟩
      intro j hj
      obtain ⟨_, heq⟩ := hj
      exact heq.symm
  · rintro ⟨parts, sub, _, cover⟩ p hp
    obtain ⟨i, hi, _⟩ := cover p hp
    exact ⟨i, sub i hi⟩

omit [DecidableEq Ty] in
/-- Restricting a ground library to goals explored at sufficient remaining
fuel preserves derivability. The map condition includes candidate discovery,
which depends on the available inputs as well as on the library. -/
theorem Derivable.specialize {lib kept : List (Contract Ty)} (active : Nat → Ty → Prop)
    (rules : ∀ n c, c ∈ lib → active (n + 1) c.output →
      c ∈ kept ∧ ∀ t ∈ c.inputs, active n t)
    (maps : ∀ n avail a e, a ∈ elemCandidates lib avail → active (n + 1) (seq e) →
      a ∈ elemCandidates kept avail ∧ active n e ∧ active n (seq a))
    {avail : List Ty} {n : Nat} {t : Ty} (h : Derivable lib avail n t)
    (root : active n t) : Derivable kept avail n t := by
  induction h with
  | given ht => exact .given ht
  | @apply avail n c hc _ ih =>
    obtain ⟨member, inputs⟩ := rules n c hc root
    exact .apply member fun t ht => ih t ht (inputs t ht)
  | @map avail n a e ha _ _ body source =>
    obtain ⟨candidate, he, hs⟩ := maps n avail a e ha root
    exact .map candidate (body he) (source hs)

omit [DecidableEq Ty] in
/-- In a scope with no map candidates, discarding all instances that
require arguments outside the candidate pool preserves derivability. -/
theorem Derivable.finiteJoin {lib kept : List (Contract Ty)}
    {avail pool : List Ty} {n : Nat} {t : Ty}
    (noMaps : elemCandidates lib avail = [])
    (givenIn : ∀ x ∈ avail, x ∈ pool)
    (outputIn : ∀ c ∈ lib, c.output ∈ pool)
    (keep : ∀ c ∈ lib, (∀ x ∈ c.inputs, x ∈ pool) → c ∈ kept)
    (h : Derivable lib avail n t) : t ∈ pool ∧ Derivable kept avail n t := by
  induction h with
  | given ht => exact ⟨givenIn _ ht, .given ht⟩
  | apply hc _ ih =>
    exact ⟨outputIn _ hc, .apply (keep _ hc fun x hx => (ih x hx noMaps givenIn).1)
      fun x hx => (ih x hx noMaps givenIn).2⟩
  | map ha _ _ _ _ => simp [noMaps] at ha

omit [DecidableEq Ty] in
/-- An input-driven enumerator may use just the preceding layer. If it
keeps every enabled instance through the depth bound, the retained
library preserves derivations when no source is reachable early enough. -/
theorem Derivable.forwardWithoutSources {lib kept : List (Contract Ty)}
    {avail : List Ty} {n fuel : Nat} {t : Ty} (pool : Nat → Ty → Prop)
    (noSource : ∀ d, d < fuel → ∀ a ∈ elemCandidates lib avail, ¬ pool d (seq a))
    (givenIn : ∀ d x, x ∈ avail → pool (d + 1) x)
    (extend : ∀ d, d < fuel → ∀ c ∈ lib, (∀ x ∈ c.inputs, pool d x) →
      pool (d + 1) c.output ∧ c ∈ kept)
    (h : Derivable lib avail n t) (bound : n ≤ fuel) :
    pool n t ∧ Derivable kept avail n t := by
  induction h with
  | given ht => exact ⟨givenIn _ _ ht, .given ht⟩
  | @apply avail d c hc _ ih =>
    have inputs := fun x hx => ih x hx noSource givenIn (Nat.le_of_succ_le bound)
    obtain ⟨out, member⟩ := extend d bound c hc fun x hx => (inputs x hx).1
    exact ⟨out, .apply member fun x hx => (inputs x hx).2⟩
  | @map avail d a e ha _ _ _ source =>
    exact (noSource d bound a ha (source noSource givenIn (Nat.le_of_succ_le bound)).1).elim

omit [DecidableEq Ty] in
/-- A negative query against a forward closure is conclusive even if
that closure admits extra sources, ignores positions or drops costs.
The body must use its own singleton scope at the preceding depth. -/
theorem Derivable.scopedReach {lib : List (Contract Ty)}
    {avail : List Ty} {n : Nat} {t : Ty}
    (reach : List Ty → Nat → Ty → Prop)
    (givenIn : ∀ ctx d x, x ∈ ctx → reach ctx (d + 1) x)
    (extend : ∀ ctx d, ∀ c ∈ lib, (∀ x ∈ c.inputs, reach ctx d x) →
      reach ctx (d + 1) c.output)
    (lift : ∀ ctx d a e, reach ctx d (seq a) → reach [a] d e →
      reach ctx (d + 1) (seq e))
    (h : Derivable lib avail n t) : reach avail n t := by
  induction h with
  | given hx => exact givenIn _ _ _ hx
  | apply hc _ ih => exact extend _ _ _ hc ih
  | map _ _ _ body source => exact lift _ _ _ _ source body

omit [DecidableEq Ty] in
/-- Forward grounding scope by scope (§2.19). A pool for every context,
closed below the fuel bound under givens, enabled instances and map results
in the element's own scope, that keeps every instance it enables preserves
every derivation within the bound, maps included, as long as each map
candidate of a reachable source remains a candidate of the kept library. -/
theorem Derivable.forwardScoped {lib kept : List (Contract Ty)}
    {fuel : Nat} (pool : List Ty → Nat → Ty → Prop)
    (givenIn : ∀ ctx d x, x ∈ ctx → pool ctx (d + 1) x)
    (extend : ∀ ctx d, d < fuel → ∀ c ∈ lib, (∀ x ∈ c.inputs, pool ctx d x) →
      pool ctx (d + 1) c.output ∧ c ∈ kept)
    (lift : ∀ ctx d a e, d < fuel → pool ctx d (seq a) → pool [a] d e →
      pool ctx (d + 1) (seq e))
    (candidates : ∀ ctx d a, a ∈ elemCandidates lib ctx → pool ctx d (seq a) →
      a ∈ elemCandidates kept ctx)
    {avail : List Ty} {n : Nat} {t : Ty}
    (h : Derivable lib avail n t) (bound : n ≤ fuel) :
    pool avail n t ∧ Derivable kept avail n t := by
  induction h with
  | given ht => exact ⟨givenIn _ _ _ ht, .given ht⟩
  | @apply avail d c hc _ ih =>
    have inputs := fun x hx => ih x hx (Nat.le_of_succ_le bound)
    obtain ⟨out, member⟩ := extend avail d bound c hc fun x hx => (inputs x hx).1
    exact ⟨out, .apply member fun x hx => (inputs x hx).2⟩
  | @map avail d a e ha _ _ body source =>
    have inner := body (Nat.le_of_succ_le bound)
    have outer := source (Nat.le_of_succ_le bound)
    exact ⟨lift avail d a e bound outer.1 inner.1,
      .map (candidates avail d a ha outer.1) inner.2 outer.2⟩

omit [DecidableEq Ty] in
/-- A sole viable map source can be tested without reproducing the
candidate order. The actual source must be enumerable and its successful
answer must agree with the full body and source searches. -/
theorem firstSome_sole_source {α β : Type} {candidates : List α}
    {chosen : α} {answer : β} (search : α → Option β) (possible : α → Prop)
    (present : chosen ∈ candidates)
    (complete : ∀ x ∈ candidates, ∀ b, search x = some b → possible x)
    (sole : ∀ x, possible x → x = chosen)
    (hit : search chosen = some answer) :
    firstSome search candidates = some answer := by
  induction candidates with
  | nil => simp at present
  | cons x xs ih =>
    cases hx : search x with
    | some b =>
      have same := sole x (complete x List.mem_cons_self b hx)
      subst x
      simp [firstSome, hit]
    | none =>
      have tail : chosen ∈ xs := by
        rcases List.mem_cons.mp present with eq | rest
        · subst x; simp [hit] at hx
        · exact rest
      simpa [firstSome, hx] using ih tail (fun a ha => complete a (List.mem_cons_of_mem _ ha))

omit [DecidableEq Ty] in
/-- Repeated uses of the same root source still need just one body
scope while no source is reachable early enough inside that body. -/
theorem Derivable.singleSource {lib kept : List (Contract Ty)}
    {avail : List Ty} {n fuel : Nat} {t first : Ty}
    (root body : Nat → Ty → Prop)
    (unique : ∀ d, d < fuel → ∀ x ∈ elemCandidates lib avail, root d (seq x) → x = first)
    (simple : ∀ d, d + 1 < fuel → ∀ x ∈ elemCandidates lib [first], ¬ body d (seq x))
    (givenIn : ∀ d x, x ∈ avail → root (d + 1) x)
    (element : ∀ d, body (d + 1) first)
    (extend : ∀ pool ∈ [root, body], ∀ d, d < fuel → ∀ c ∈ lib,
      (∀ x ∈ c.inputs, pool d x) → pool (d + 1) c.output ∧ c ∈ kept)
    (lift : ∀ d e, root d (seq first) → body d e → root (d + 1) (seq e))
    (retain : first ∈ elemCandidates kept avail)
    (h : Derivable lib avail n t) (bound : n ≤ fuel) :
    root n t ∧ Derivable kept avail n t := by
  induction h with
  | given hx => exact ⟨givenIn _ _ hx, .given hx⟩
  | @apply ctx d c hc _ ih =>
    have inputs := fun x hx => ih x hx unique givenIn retain (Nat.le_of_succ_le bound)
    obtain ⟨out, member⟩ := extend root (by simp) d bound c hc fun x hx => (inputs x hx).1
    exact ⟨out, .apply member fun x hx => (inputs x hx).2⟩
  | @map ctx d a e ha inner _ _ ih =>
    obtain ⟨reached, outer⟩ := ih unique givenIn retain (Nat.le_of_succ_le bound)
    have same := unique d bound a ha reached
    subst a
    obtain ⟨value, inside⟩ := inner.forwardWithoutSources (fuel := d) body
      (fun k hk => simple k (by omega))
      (by intro k x hx; simp only [List.mem_singleton] at hx; exact hx.symm ▸ element k)
      (fun k hk => extend body (by simp) k (by omega)) (Nat.le_refl d)
    exact ⟨lift d e reached value, .map retain inside outer⟩

omit [DecidableEq Ty] in
/-- At the first possible map layer the source has used the full
preceding depth. If it is unique, only its element scope needs to be
checked for a nested map. Both subderivations survive retention under
the respective forward closure hypotheses. -/
theorem Derivable.firstMap {lib kept : List (Contract Ty)}
    {avail : List Ty} {n depth : Nat} {a e first : Ty}
    (root body : Nat → Ty → Prop)
    (early : ∀ d, d < depth → ∀ x ∈ elemCandidates lib avail, ¬ root d (seq x))
    (unique : ∀ x ∈ elemCandidates lib avail, root depth (seq x) → x = first)
    (simple : ∀ d, d < depth → ∀ x ∈ elemCandidates lib [first], ¬ body d (seq x))
    (givenIn : ∀ d x, x ∈ avail → root (d + 1) x)
    (element : ∀ d, body (d + 1) first)
    (extend : ∀ pool ∈ [root, body], ∀ d, d < depth → ∀ c ∈ lib,
      (∀ x ∈ c.inputs, pool d x) → pool (d + 1) c.output ∧ c ∈ kept)
    (candidate : a ∈ elemCandidates lib avail)
    (retain : first ∈ elemCandidates kept avail)
    (source : Derivable lib avail n (seq a)) (inner : Derivable lib [a] n e)
    (bound : n ≤ depth) :
    n = depth ∧ a = first ∧ Derivable kept avail (n + 1) (seq e) := by
  obtain ⟨reachable, outer⟩ := source.forwardWithoutSources root early givenIn
    (extend root (by simp)) bound
  have atDepth := bound.eq_or_lt.resolve_right fun lt => early n lt a candidate reachable
  subst n
  have same := unique a candidate reachable
  subst a
  have inside := inner.forwardWithoutSources body simple
    (by intro d x hx; simp only [List.mem_singleton] at hx; exact hx.symm ▸ element d)
    (extend body (by simp)) (Nat.le_refl depth)
  exact ⟨rfl, rfl, .map retain inside.2 outer⟩

omit [DecidableEq Ty] in
/-- An input-driven enumerator may use just the preceding layer. If it
keeps every enabled instance through the depth bound, the retained
library preserves every derivation in that scope within the bound. -/
theorem Derivable.forwardJoin {lib kept : List (Contract Ty)}
    {avail : List Ty} {n fuel : Nat} {t : Ty} (pool : Nat → Ty → Prop)
    (noMaps : elemCandidates lib avail = [])
    (givenIn : ∀ d x, x ∈ avail → pool (d + 1) x)
    (extend : ∀ d, d < fuel → ∀ c ∈ lib, (∀ x ∈ c.inputs, pool d x) →
      pool (d + 1) c.output ∧ c ∈ kept)
    (h : Derivable lib avail n t) (bound : n ≤ fuel) :
    pool n t ∧ Derivable kept avail n t := by
  exact h.forwardWithoutSources pool (by simp [noMaps]) givenIn extend bound

/-- Every producer ranking determined by the preceding reachable set
stabilizes after at most one additional layer beyond the vertex bound. -/
theorem producerRank_stable {V R : Type} (reach : Nat → Finset V)
    (step : Finset V → Finset V) (rank : Finset V → R) (bound : Nat)
    (advance : ∀ n, reach (n + 1) = step (reach n))
    (grow : ∀ n, reach n ⊆ reach (n + 1))
    (limit : ∀ n, (reach n).card ≤ bound) (extra : Nat) :
    rank (reach (bound + extra)) = rank (reach bound) := by
  have fixed : ∃ k ≤ bound, reach k = reach (k + 1) := by
    by_contra h
    have strict : ∀ n, n ≤ bound + 1 → n ≤ (reach n).card := by
      intro n
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih =>
        intro hn
        have ne : reach n ≠ reach (n + 1) := fun eq => h ⟨n, by omega, eq⟩
        have lt := Finset.card_lt_card (show reach n ⊂ reach (n + 1) from
          ⟨grow n, fun sub => ne (Finset.Subset.antisymm (grow n) sub)⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) lt)
    exact Nat.not_succ_le_self bound (le_trans (strict _ le_rfl) (limit _))
  obtain ⟨k, hk, eq⟩ := fixed
  have stable : ∀ n, k ≤ n → reach n = reach k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [advance, ih, ← advance, ← eq]
  rw [stable _ (by omega : k ≤ bound + extra), stable bound hk]

/-- Relocating the ordinary ports of a template while keeping its
callable ports absolute preserves the ordered list of premise values.
A map has one fixed body port and one local source port. -/
theorem scopeTemplate_reads {Value : Type} (width caller : Nat)
    (slots : List (Nat × Nat)) (args : List Nat)
    (table : Nat → Value) (values : Nat → Nat → Value)
    (layout : ∀ scope vertex, table (scope * width + vertex) = values scope vertex) :
    ((slots.map fun p => p.1 * width + p.2) ++
      (args.map fun v => caller * width + v)).map table =
      (slots.map fun p => values p.1 p.2) ++ args.map (values caller) := by
  simp only [List.map_append, List.map_map, Function.comp_def, layout]

/-- Replaying a dependency-ordered stream agrees with the source DAG
when each record preserves its constructor and ordered child references.
The source map need not be injective and child ordinals may repeat. -/
theorem replayWitness {Node Value : Type} (count : Nat)
    (source : Nat → Node) (ports : Nat → List Nat) (children : Node → List Node)
    (assemble : Node → List Value → Value) (meaning : Node → Value) (replay : Nat → Value)
    (earlier : ∀ i < count, ∀ j ∈ ports i, j < i)
    (faithful : ∀ i < count, (ports i).map source = children (source i))
    (interpret : ∀ n, meaning n = assemble n ((children n).map meaning))
    (decode : ∀ i < count, replay i = assemble (source i) ((ports i).map replay))
    (i : Nat) (hi : i < count) : replay i = meaning (source i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [decode i hi, interpret (source i), ← faithful i hi, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have lt := earlier i hi j hj
    exact ih j lt (lt_trans lt hi)

end NCA
