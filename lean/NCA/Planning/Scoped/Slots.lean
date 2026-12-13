import NCA.Planning.Planner

/-!
# Scoped grounding with callable slots

The derivation model of `NCA.Planning.Planner` has no callable slots. Here a
contract may declare slots, each asking for a type from givens of its own.
A slot is filled by a derivation in the slot's scope at one less depth, as
a map body is in its element's scope (§2.19).

* `SlotDerivable.forwardScoped` is Theorem 2.19 for this model: a pool that
  is closed under givens, enabled instances, slot fillings and map results
  holds every derivation within the bound, and the instances it enables
  derive it again.
* `SlotDerivable.iff_derivable` shows that a library without slots derives
  exactly what the slotless model derives.
* `SlotDerivable.rounds` and `RoundDerivable.sound` give the round schedule:
  round `r` grounds each scope with the map results of the rounds before it
  as extra givens, a derivation within depth `n` is found by round `n`, and
  every result of every round is a derivation.
-/

namespace NCA

variable {Ty : Type} [SeqTypes Ty]
open SeqTypes

/-- A contract whose callable slots each ask for an output from given inputs. -/
structure SlottedContract (Ty : Type) extends Contract Ty where
  slots : List (List Ty × Ty)

/-- A contract as one with no slots. -/
def Contract.unslotted (contract : Contract Ty) : SlottedContract Ty :=
  ⟨contract, []⟩

/-- The candidate element types of a map in a context, as for the slotless
model: the elements of the context's sequences and of the sequences the
library's contracts produce. -/
def slotCandidates (library : List (SlottedContract Ty)) (context : List Ty) : List Ty :=
  elemCandidates (library.map SlottedContract.toContract) context

/-- Derivations with callable slots: a given at any positive depth, an
application whose inputs are derived in its context and whose slots are
derived in their own givens at the preceding depth, and a map. -/
inductive SlotDerivable (library : List (SlottedContract Ty)) : List Ty → Nat → Ty → Prop
  | given {context : List Ty} {depth : Nat} {goal : Ty} :
      goal ∈ context → SlotDerivable library context (depth + 1) goal
  | apply {context : List Ty} {depth : Nat} {contract : SlottedContract Ty} :
      contract ∈ library →
      (∀ input ∈ contract.inputs, SlotDerivable library context depth input) →
      (∀ slot ∈ contract.slots, SlotDerivable library slot.1 depth slot.2) →
      SlotDerivable library context (depth + 1) contract.output
  | map {context : List Ty} {depth : Nat} {element result : Ty} :
      element ∈ slotCandidates library context →
      SlotDerivable library [element] depth result →
      SlotDerivable library context depth (seq element) →
      SlotDerivable library context (depth + 1) (seq result)

/-- **Theorem 2.19 with slots.** A pool that contains the givens, the output
of every instance whose inputs and slot results it contains at the preceding
depth, and every map result whose source and body it contains, holds every
derivation within the bound. If every instance it enables is kept, and every
map candidate whose sequence it contains stays a candidate, the derivation
remains one over the kept library. -/
theorem SlotDerivable.forwardScoped {library kept : List (SlottedContract Ty)}
    {fuel : Nat} (pool : List Ty → Nat → Ty → Prop)
    (givenIn : ∀ context depth goal, goal ∈ context → pool context (depth + 1) goal)
    (extend : ∀ context depth, depth < fuel → ∀ contract ∈ library,
      (∀ input ∈ contract.inputs, pool context depth input) →
      (∀ slot ∈ contract.slots, pool slot.1 depth slot.2) →
      pool context (depth + 1) contract.output ∧ contract ∈ kept)
    (lift : ∀ context depth element result, depth < fuel →
      pool context depth (seq element) → pool [element] depth result →
      pool context (depth + 1) (seq result))
    (candidates : ∀ context depth element, element ∈ slotCandidates library context →
      pool context depth (seq element) → element ∈ slotCandidates kept context)
    {context : List Ty} {depth : Nat} {goal : Ty}
    (derivation : SlotDerivable library context depth goal) (bound : depth ≤ fuel) :
    pool context depth goal ∧ SlotDerivable kept context depth goal := by
  induction derivation with
  | given member => exact ⟨givenIn _ _ _ member, .given member⟩
  | @apply context depth contract present _ _ inputs slots =>
    have inputs := fun input member => inputs input member (Nat.le_of_succ_le bound)
    have slots := fun slot member => slots slot member (Nat.le_of_succ_le bound)
    obtain ⟨output, retained⟩ := extend context depth bound contract present
      (fun input member => (inputs input member).1) (fun slot member => (slots slot member).1)
    exact ⟨output, .apply retained (fun input member => (inputs input member).2)
      fun slot member => (slots slot member).2⟩
  | @map context depth element result candidate _ _ body source =>
    have body := body (Nat.le_of_succ_le bound)
    have source := source (Nat.le_of_succ_le bound)
    exact ⟨lift context depth element result bound source.1 body.1,
      .map (candidates context depth element candidate source.1) body.2 source.2⟩

omit [SeqTypes Ty] in
theorem unslotted_contracts (library : List (Contract Ty)) :
    (library.map Contract.unslotted).map SlottedContract.toContract = library := by
  induction library with
  | nil => rfl
  | cons contract rest ih => simp only [List.map_cons, ih]; rfl

/-- A library without slots derives what the slotless model derives. -/
theorem SlotDerivable.of_derivable {library : List (Contract Ty)} {context : List Ty}
    {depth : Nat} {goal : Ty} (derivation : Derivable library context depth goal) :
    SlotDerivable (library.map Contract.unslotted) context depth goal := by
  induction derivation with
  | given member => exact .given member
  | @apply context depth contract present _ inputs =>
    exact .apply (contract := contract.unslotted) (List.mem_map_of_mem present) inputs
      fun _ member => absurd member List.not_mem_nil
  | map candidate _ _ body source =>
    exact .map (by rw [slotCandidates, unslotted_contracts]; exact candidate) body source

/-- What a library without slots derives with slots, it derives without. -/
theorem SlotDerivable.to_derivable {library : List (Contract Ty)} {context : List Ty}
    {depth : Nat} {goal : Ty}
    (derivation : SlotDerivable (library.map Contract.unslotted) context depth goal) :
    Derivable library context depth goal := by
  induction derivation with
  | given member => exact .given member
  | @apply context depth contract present _ _ inputs _ =>
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
    exact .apply member inputs
  | map candidate _ _ body source =>
    exact .map (by rw [slotCandidates, unslotted_contracts] at candidate; exact candidate)
      body source

theorem SlotDerivable.iff_derivable {library : List (Contract Ty)} {context : List Ty}
    {depth : Nat} {goal : Ty} :
    SlotDerivable (library.map Contract.unslotted) context depth goal ↔
      Derivable library context depth goal :=
  ⟨SlotDerivable.to_derivable, SlotDerivable.of_derivable⟩

/-- A derivation is one at every greater depth. -/
theorem SlotDerivable.deepen {library : List (SlottedContract Ty)} {context : List Ty}
    {depth : Nat} {goal : Ty} (derivation : SlotDerivable library context depth goal) :
    SlotDerivable library context (depth + 1) goal := by
  induction derivation with
  | given member => exact .given member
  | apply present _ _ inputs slots => exact .apply present inputs slots
  | map candidate _ _ body source => exact .map candidate body source

theorem SlotDerivable.deepen_to {library : List (SlottedContract Ty)} {context : List Ty}
    {depth deeper : Nat} {goal : Ty} (derivation : SlotDerivable library context depth goal)
    (le : depth ≤ deeper) : SlotDerivable library context deeper goal := by
  induction le with
  | refl => exact derivation
  | step _ ih => exact ih.deepen

/-- Finitely many facts, each true from some depth on, are true together
from one depth on. -/
theorem common_depth {α : Type} (holds : α → Nat → Prop)
    (deepen : ∀ item depth deeper, depth ≤ deeper → holds item depth → holds item deeper) :
    ∀ items : List α, (∀ item ∈ items, ∃ depth, holds item depth) →
      ∃ depth, ∀ item ∈ items, holds item depth
  | [], _ => ⟨0, fun _ member => absurd member List.not_mem_nil⟩
  | item :: rest, all => by
    obtain ⟨first, holds_first⟩ := all item (List.mem_cons_self ..)
    obtain ⟨others, holds_others⟩ :=
      common_depth holds deepen rest fun other member => all other (List.mem_cons_of_mem _ member)
    refine ⟨max first others, fun other member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact deepen _ _ _ (Nat.le_max_left _ _) holds_first
    · exact deepen _ _ _ (Nat.le_max_right _ _) (holds_others other member)

/-- An instance whose inputs and slot results are each derived at some depth
derives its output at some depth. -/
theorem SlotDerivable.collect {library : List (SlottedContract Ty)} {context : List Ty}
    {contract : SlottedContract Ty} (present : contract ∈ library)
    (inputs : ∀ input ∈ contract.inputs, ∃ depth, SlotDerivable library context depth input)
    (slots : ∀ slot ∈ contract.slots, ∃ depth, SlotDerivable library slot.1 depth slot.2) :
    ∃ depth, SlotDerivable library context depth contract.output := by
  obtain ⟨first, inputs⟩ := common_depth (fun input depth => SlotDerivable library context depth input)
    (fun _ _ _ le derivation => derivation.deepen_to le) _ inputs
  obtain ⟨second, slots⟩ := common_depth
    (fun (slot : List Ty × Ty) depth => SlotDerivable library slot.1 depth slot.2)
    (fun _ _ _ le derivation => derivation.deepen_to le) _ slots
  exact ⟨max first second + 1, .apply present
    (fun input member => (inputs input member).deepen_to (Nat.le_max_left _ _))
    fun slot member => (slots slot member).deepen_to (Nat.le_max_right _ _)⟩

/-- One round's grounding: derivations without maps, in which `known` adds
the map results found before the round as givens of their context. -/
inductive RoundDerivable (library : List (SlottedContract Ty))
    (known : List Ty → Ty → Prop) : List Ty → Nat → Ty → Prop
  | given {context : List Ty} {depth : Nat} {goal : Ty} :
      goal ∈ context → RoundDerivable library known context (depth + 1) goal
  | known {context : List Ty} {depth : Nat} {goal : Ty} :
      known context goal → RoundDerivable library known context (depth + 1) goal
  | apply {context : List Ty} {depth : Nat} {contract : SlottedContract Ty} :
      contract ∈ library →
      (∀ input ∈ contract.inputs, RoundDerivable library known context depth input) →
      (∀ slot ∈ contract.slots, RoundDerivable library known slot.1 depth slot.2) →
      RoundDerivable library known context (depth + 1) contract.output

/-- The map results known before round `round`: `seq result` in a context
where an earlier round derived the source `seq element`, a candidate, and
derived `result` in the element's scope. -/
def mapResults (library : List (SlottedContract Ty)) : Nat → List Ty → Ty → Prop
  | 0 => fun _ _ => False
  | round + 1 => fun context goal => ∃ element result, goal = seq result ∧
      element ∈ slotCandidates library context ∧
      (∃ depth, RoundDerivable library (mapResults library round) context depth (seq element)) ∧
      ∃ depth, RoundDerivable library (mapResults library round) [element] depth result

omit [SeqTypes Ty] in
theorem RoundDerivable.widen {library : List (SlottedContract Ty)}
    {known more : List Ty → Ty → Prop} (within : ∀ context goal, known context goal → more context goal)
    {context : List Ty} {depth : Nat} {goal : Ty}
    (derivation : RoundDerivable library known context depth goal) :
    RoundDerivable library more context depth goal := by
  induction derivation with
  | given member => exact .given member
  | known found => exact .known (within _ _ found)
  | apply present _ _ inputs slots => exact .apply present inputs slots

/-- A later round knows every map result an earlier one knew. -/
theorem mapResults_succ {library : List (SlottedContract Ty)} :
    ∀ (round : Nat) (context : List Ty) (goal : Ty),
      mapResults library round context goal → mapResults library (round + 1) context goal
  | 0, _, _, found => by simp only [mapResults] at found
  | round + 1, _, _, found => by
    simp only [mapResults] at found ⊢
    obtain ⟨element, result, equal, candidate, ⟨depth, source⟩, ⟨inner, body⟩⟩ := found
    exact ⟨element, result, equal, candidate, ⟨depth, source.widen (mapResults_succ round)⟩,
      ⟨inner, body.widen (mapResults_succ round)⟩⟩

theorem mapResults_mono {library : List (SlottedContract Ty)} {round later : Nat}
    (le : round ≤ later) (context : List Ty) (goal : Ty)
    (found : mapResults library round context goal) : mapResults library later context goal := by
  induction le with
  | refl => exact found
  | step _ ih => exact mapResults_succ _ _ _ ih

/-- **Rounds find every derivation.** A derivation within depth `depth` is
found by round `depth`: grounding the scopes in `fuel + 1` rounds, numbered
from nought, finds every result a derivation within the fuel can use. -/
theorem SlotDerivable.rounds {library : List (SlottedContract Ty)} {context : List Ty}
    {depth : Nat} {goal : Ty} (derivation : SlotDerivable library context depth goal) :
    RoundDerivable library (mapResults library depth) context depth goal := by
  induction derivation with
  | given member => exact .given member
  | apply present _ _ inputs slots =>
    exact .apply present (fun input member => (inputs input member).widen (mapResults_succ _))
      fun slot member => (slots slot member).widen (mapResults_succ _)
  | @map context depth element result candidate _ _ body source =>
    refine .known ?_
    simp only [mapResults]
    exact ⟨element, result, rfl, candidate, ⟨depth, source⟩, ⟨depth, body⟩⟩

/-- **Rounds are sound.** Every result of every round is a derivation, at
some depth. -/
theorem RoundDerivable.sound {library : List (SlottedContract Ty)} :
    ∀ (round : Nat) {context : List Ty} {depth : Nat} {goal : Ty},
      RoundDerivable library (mapResults library round) context depth goal →
      ∃ deeper, SlotDerivable library context deeper goal := by
  intro round
  induction round with
  | zero =>
    intro context depth goal derivation
    induction derivation with
    | given member => exact ⟨_, .given (depth := 0) member⟩
    | known found => simp only [mapResults] at found
    | @apply context depth contract present _ _ inputs slots =>
      exact SlotDerivable.collect present inputs slots
  | succ round earlier =>
    intro context depth goal derivation
    induction derivation with
    | given member => exact ⟨_, .given (depth := 0) member⟩
    | known found =>
      simp only [mapResults] at found
      obtain ⟨element, result, rfl, candidate, ⟨_, source⟩, ⟨_, body⟩⟩ := found
      obtain ⟨outer, source⟩ := earlier source
      obtain ⟨inner, body⟩ := earlier body
      exact ⟨max inner outer + 1, .map candidate (body.deepen_to (Nat.le_max_left _ _))
        (source.deepen_to (Nat.le_max_right _ _))⟩
    | @apply context depth contract present _ _ inputs slots =>
      exact SlotDerivable.collect present inputs slots

end NCA
