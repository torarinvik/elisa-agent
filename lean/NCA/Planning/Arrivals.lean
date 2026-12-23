import NCA.Planning.Eliminators

/-!
# How many of the first contracts a type needs at least

A search for the shortest run of installed contracts with a route to a goal
may start at any length below which there is none. `Arrives` bounds this
length without searching (THEORY §12, Theorem 12.23). It takes a type of
interest to be there as soon as a contract may make it: a contract without
variables in its output once its inputs without variables are there, and one
with variables at once for every type of interest its output could become.
Types of interest are the goal and what contracts of the first kind need, so
only finitely many are ever asked about, although a contract with variables
has infinitely many instances.
-/

namespace NCA

open SeqTypes

/-- A type without variables, which every substitution leaves as it is. -/
def Term.Fixed (t : Term) : Prop := ∀ σ : Nat → Term, Term.subst σ t = t

/-- The goal, and the inputs without variables of contracts without variables
in their output, apart from sequence types. -/
def OfInterest (lib : List (HContract Term)) (goal t : Term) : Prop :=
  t = goal ∨ ∃ d ∈ lib, d.output.Fixed ∧ t ∈ d.inputs ∧ t.Fixed ∧ (elem? t).isSome = false

/-- The types taken to be there with the contracts of `lib`. -/
inductive Arrives (lib : List (HContract Term)) (avail : List Term) (interest : Term → Prop) :
    Term → Prop
  | given {t : Term} : t ∈ avail → Arrives lib avail interest t
  | fixed {d : HContract Term} : d ∈ lib → d.output.Fixed →
      (∀ i ∈ d.inputs, i.Fixed → (elem? i).isSome = false → Arrives lib avail interest i) →
      Arrives lib avail interest d.output
  | shaped {d : HContract Term} {f : String} {ts us : List Term} : d ∈ lib →
      d.output = .app f ts → us.length = ts.length → interest (.app f us) →
      Arrives lib avail interest (.app f us)
  | bare {d : HContract Term} {v : Nat} {t : Term} : d ∈ lib → d.output = .var v →
      interest t → Arrives lib avail interest t

/-- What is there stays there when contracts are installed. -/
theorem Arrives.mono {lib lib' : List (HContract Term)} {avail : List Term}
    {interest interest' : Term → Prop} (hlib : ∀ d ∈ lib, d ∈ lib')
    (hinterest : ∀ t, interest t → interest' t) {t : Term}
    (h : Arrives lib avail interest t) : Arrives lib' avail interest' t := by
  induction h with
  | given ht => exact .given ht
  | fixed hd ho _ ih => exact .fixed (hlib _ hd) ho ih
  | shaped hd ho hl hi => exact .shaped (hlib _ hd) ho hl (hinterest _ hi)
  | bare hd ho hi => exact .bare (hlib _ hd) ho (hinterest _ hi)

variable {lib : List (HContract Term)} {mapId : Nat} {interest : Term → Prop}

mutual
/-- Every type of interest that a plan gives is there, unless it is a
sequence type. -/
theorem HTyped.arrives
    (needs : ∀ d ∈ lib, d.output.Fixed → ∀ i ∈ d.inputs, i.Fixed →
      (elem? i).isSome = false → interest i) :
    {avail : List Term} → {p : HPlan Term} → {t : Term} →
    HTyped (Usable lib mapId) avail p t → (elem? t).isSome = false → interest t →
    Arrives lib avail interest t
  | _, _, _, .given ht, _, _ => .given ht
  | _, _, _, .apply (c := c) hc _ ha, hseq, hi => by
    have hargs := HTypedArgs.arrives needs ha
    rcases hc with ⟨d, hd, σ, rfl⟩ | ⟨a, e, rfl⟩
    · have ht : (d.subst σ).output = Term.subst σ d.output := rfl
      by_cases hfixed : d.output.Fixed
      · rw [ht, hfixed σ]
        refine .fixed hd hfixed fun i hmem hf hs => ?_
        have := hargs _ (HContract.mem_subst_inputs σ hmem)
        rw [hf σ] at this
        exact this hs (needs d hd hfixed i hmem hf hs)
      · rw [ht] at hi ⊢
        match ho : d.output with
        | .app f ts =>
          rw [ho, Term.subst_app] at hi
          rw [Term.subst_app]
          exact .shaped hd ho (by simp) hi
        | .var v =>
          rw [ho] at hi
          exact .bare hd ho hi
    · exact absurd (elem?_seq_isSome e) (by simpa [mapContract] using hseq)

theorem HTypedArgs.arrives
    (needs : ∀ d ∈ lib, d.output.Fixed → ∀ i ∈ d.inputs, i.Fixed →
      (elem? i).isSome = false → interest i) :
    {avail : List Term} → {ps : List (HPlan Term)} → {ts : List Term} →
    HTypedArgs (Usable lib mapId) avail ps ts →
    ∀ t ∈ ts, (elem? t).isSome = false → interest t → Arrives lib avail interest t
  | _, _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, _, .cons hp hps => fun t ht hseq hi => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact HTyped.arrives needs hp hseq hi
    · exact HTypedArgs.arrives needs hps t ht hseq hi
end

/-- **Theorem 12.23.** If the first `k` contracts have a plan for a goal that
is no sequence type, the goal is there with the first `k`. So a run of
contracts shorter than the shortest with which it is there has no plan. The
types of interest may be those of the whole library. -/
theorem goal_arrives {avail : List Term} {goal : Term} {p : HPlan Term} {k : Nat}
    (h : HTyped (Usable (lib.take k) mapId) avail p goal)
    (hseq : (elem? goal).isSome = false) :
    Arrives (lib.take k) avail (OfInterest lib goal) goal :=
  HTyped.arrives
    (fun d hd ho _ hmem hf hs => .inr ⟨d, List.mem_of_mem_take hd, ho, hmem, hf, hs⟩)
    h hseq (.inl rfl)

/-- The goal of a run is there with every longer run, so the lengths with
which it is there have no gaps. -/
theorem goal_arrives_later {avail : List Term} {goal : Term} {j k : Nat} (hjk : j ≤ k)
    (h : Arrives (lib.take j) avail (OfInterest lib goal) goal) :
    Arrives (lib.take k) avail (OfInterest lib goal) goal :=
  h.mono (fun _ hd => (List.take_subset_take_left lib hjk) hd) fun _ hi => hi

end NCA
