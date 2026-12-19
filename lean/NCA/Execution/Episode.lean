import NCA.Planning.Cost
import NCA.Execution.State

/-! Accounting for budgeted native episodes (§20.24). The trace records selected
experts after type matching. Confidence and feedback availability are inputs. -/

namespace NCA.Episode

structure Event where
  cost : Nat
  accepted : Bool
  feedback : Bool

structure Ledger where
  spent : Nat
  attempts : Nat
  accepted : Nat
  updates : Nat
  deriving DecidableEq, Repr

def empty : Ledger := ⟨0, 0, 0, 0⟩

/-- A missing selection, zero cost or unaffordable invocation cannot spend.
The runtime rejects zero-cost registrations before selecting any expert. -/
def charge (budget : Nat) (s : Ledger) (choice : Option Event) : Ledger :=
  match choice with
  | none => s
  | some e =>
    if 0 < e.cost ∧ e.cost ≤ budget - s.spent then
      ⟨s.spent + e.cost, s.attempts + 1, s.accepted + e.accepted.toNat,
        s.updates + (e.accepted && e.feedback).toNat⟩
    else s

def Valid (budget : Nat) (s : Ledger) : Prop :=
  s.updates ≤ s.accepted ∧ s.accepted ≤ s.attempts ∧ s.attempts ≤ s.spent ∧ s.spent ≤ budget

theorem charge_valid {budget : Nat} {s : Ledger} (h : Valid budget s)
    (choice : Option Event) : Valid budget (charge budget s choice) := by
  cases choice with
  | none => exact h
  | some e =>
    simp only [charge]
    split
    · rcases e with ⟨cost, answer, reward⟩
      cases answer <;> cases reward <;> simp [Valid, Bool.toNat] at * <;> omega
    · exact h

/-- Every prefix satisfies the inequalities, including traces containing
abstentions, missing feedback and steps without a matching expert. -/
theorem run_valid (budget : Nat) (trace : List (Option Event)) {s : Ledger}
    (h : Valid budget s) : Valid budget (stateRun (charge budget) s trace) := by
  exact stateRun_invariant (charge budget) (Valid budget)
    (fun _ e valid => charge_valid valid e) trace s h

theorem episode_bounds (budget : Nat) (trace : List (Option Event)) :
    Valid budget (stateRun (charge budget) empty trace) :=
  run_valid budget trace (by simp [Valid, empty])

/-- Charging an affordable event uses the exact sum, even for an abstention.
If the incoming budget is representable, the addition cannot overflow. -/
theorem exact_charge {budget : Nat} {s : Ledger} {e : Event}
    (valid : Valid budget s) (positive : 0 < e.cost)
    (fits : e.cost ≤ budget - s.spent) (bounded : budget ≤ 2^63 - 1) :
    (charge budget s (some e)).spent = s.spent + e.cost ∧
    s.spent + e.cost ≤ 2^63 - 1 := by
  have within := valid.2.2.2
  constructor
  · simp [charge, positive, fits]
  omega


/-- Dividing the available budget by the positive body price before
starting a map bounds the total even at the signed integer limit. -/
theorem sequence_reservation {budget price count : Nat}
    (positive : 0 < price) (fits : count ≤ budget / price)
    (bounded : budget ≤ 2^63 - 1) :
    count * price ≤ budget ∧ count * price ≤ 2^63 - 1 := by
  have total := (Nat.le_div_iff_mul_le positive).mp fits
  exact ⟨total, total.trans bounded⟩

/-- Charge the source first. A reservation from the remaining budget
then bounds the combined price of producing and mapping the sequence. -/
theorem computed_map_reservation {budget source price count : Nat}
    (sourceFits : source ≤ budget) (positive : 0 < price)
    (fits : count ≤ (budget - source) / price) :
    source + count * price ≤ budget := by
  have bodyFits := (Nat.le_div_iff_mul_le positive).mp fits
  omega

/-- Compare a prefix instance one constructor or substituted subtree at a time. -/
def instanceMatches {Token : Type}
    (pieces : List (List Token)) (actual : List Token) : Prop :=
  match pieces with
  | [] => actual = []
  | piece :: rest =>
    actual.take piece.length = piece ∧ instanceMatches rest (actual.drop piece.length)

/-- The streaming port comparison accepts exactly the expanded type word. -/
theorem instanceMatches_iff {Token : Type}
    (pieces : List (List Token)) (actual : List Token) :
    instanceMatches pieces actual ↔ actual = pieces.flatten := by
  induction pieces generalizing actual with
  | nil => rfl
  | cons piece rest ih =>
    simp only [instanceMatches, ih, List.flatten_cons]
    constructor
    · rintro ⟨headEq, tailEq⟩
      exact (List.take_append_drop piece.length actual).symm.trans (congrArg₂ List.append headEq tailEq)
    · rintro rfl
      simp

/-- Reindexing child ordinals leaves the whole type header of a row intact,
including any variable-width binding fields preceding the children. -/
theorem remap_preserves_witness_fields {Word : Type}
    (header children : List Word) (remap : Word → Word) :
    (header ++ children.map remap).take header.length = header ∧
    (header ++ children.map remap).drop header.length = children.map remap := by
  simp

/-- Flattening supplied branches into one batch keeps their total price. -/
theorem flattened_branch_price {Value : Type} (branches : List (List Value)) (price : Nat) :
    branches.flatten.length * price = (branches.map (fun branch => branch.length * price)).sum := by
  induction branches with
  | nil => simp
  | cons branch branches ih =>
    simp only [List.flatten_cons, List.length_append, Nat.add_mul, List.map_cons, List.sum_cons, ih]

/-- Reserve the combined leaf price after a source has produced the branches. -/
theorem computed_branch_reservation {Value : Type} (branches : List (List Value))
    {budget source price : Nat} (sourceFits : source ≤ budget) (positive : 0 < price)
    (fits : branches.flatten.length ≤ (budget - source) / price) :
    source + (branches.map (fun branch => branch.length * price)).sum ≤ budget := by
  rw [← flattened_branch_price branches price]
  exact computed_map_reservation sourceFits positive fits

/-- The next computed branch preserves the budget of the entire outer prefix. -/
theorem inner_map_reservation {budget spent source price count : Nat}
    (prefixFits : spent ≤ budget) (sourceFits : source ≤ budget - spent)
    (positive : 0 < price) (fits : count ≤ (budget - spent - source) / price) :
    spent + source + count * price ≤ budget := by
  have nextFits := computed_map_reservation sourceFits positive fits
  omega

/-- A mapped argument can only use the portion outside the remaining shell
reservation. Paying a reserved expert preserves the same invariant. -/
theorem graph_map_reservation {budget spent reserved mapCost expert : Nat}
    (fits : spent + reserved ≤ budget)
    (mapFits : mapCost ≤ budget - spent - reserved)
    (expertFits : expert ≤ reserved) :
    (spent + mapCost + expert) + (reserved - expert) ≤ budget := by
  omega

/-- A partial traversal of a fully affordable path pays exactly for the
invoked prefix. The unused suffix cannot affect this bill. -/
theorem prefix_spending (budget : Nat) (s : Ledger) (events suffix : List Event)
    (valid : Valid budget s) (positive : ∀ e ∈ events, 0 < e.cost)
    (fits : s.spent + ((events ++ suffix).map Event.cost).sum ≤ budget)
    (bounded : budget ≤ 2^63 - 1) :
    (stateRun (charge budget) s (events.map some)).spent =
      s.spent + (events.map Event.cost).sum := by
  induction events generalizing s with
  | nil => simp [stateRun]
  | cons e rest ih =>
    simp only [List.cons_append, List.map_cons, List.sum_cons] at fits
    have paid := (exact_charge valid (positive e (by simp)) (by omega) bounded).1
    simp only [List.map_cons, stateRun, List.sum_cons]
    rw [ih _ (charge_valid valid _) (fun x hx => positive x (by simp [hx])) (by omega)]
    omega

variable {Ty : Type}

/-- A nonempty chain, stored goal-first as in predecessor reconstruction. -/
inductive Chain (lib : List (Contract Ty)) (source : Ty) :
    Contract Ty → Plan Ty → Prop
  | first {c : Contract Ty} : c ∈ lib → c.inputs = [source] →
      Chain lib source c (.apply c [.given source])
  | next {c d : Contract Ty} {p : Plan Ty} : Chain lib source c p →
      d ∈ lib → d.inputs = [c.output] → Chain lib source d (.apply d [p])

theorem Chain.typed [SeqTypes Ty] {lib : List (Contract Ty)} {source : Ty}
    {c : Contract Ty} {p : Plan Ty} (h : Chain lib source c p) :
    WellTyped lib [source] p c.output := by
  induction h with
  | first member inputs =>
    apply WellTyped.apply member
    rw [inputs]
    exact .cons (.given (by simp)) .nil
  | next _ member inputs ih =>
    apply WellTyped.apply member
    rw [inputs]
    exact .cons ih .nil

/-- A unary plan can be read in child-first order as a tape of expert
invocations. The given itself requires no invocation. -/
def chainTape : Plan Ty → Option (List (Contract Ty))
  | .given _ => some []
  | .apply c [child] => (chainTape child).map (· ++ [c])
  | _ => none

theorem Chain.tape_cost {lib : List (Contract Ty)} {source : Ty}
    {c : Contract Ty} {p : Plan Ty} (route : Chain lib source c p)
    (price : Contract Ty → Nat) (length : Nat) :
    ∃ tape, chainTape p = some tape ∧ (tape.map price).sum = p.cost price length := by
  induction route with
  | first member inputs => exact ⟨[_], rfl, by simp [Plan.cost, Plan.costArgs]⟩
  | @next c d p _ member inputs ih =>
    obtain ⟨tape, projected, cost⟩ := ih
    refine ⟨tape ++ [d], ?_, ?_⟩
    · simp [chainTape, projected]
    · simp [List.map_append, List.sum_append, cost, Plan.cost, Plan.costArgs, Nat.add_comm]

mutual
/-- Child-first execution of an ordinary application tree, preserving
argument order and repetitions. Maps require a separate runtime. -/
def applicationTape : Plan Ty → Option (List (Contract Ty))
  | .given _ => some []
  | .apply c args => (argumentTape args).map (· ++ [c])
  | .map _ _ _ => none

def argumentTape : List (Plan Ty) → Option (List (Contract Ty))
  | [] => some []
  | p :: ps => do
    let first ← applicationTape p
    let rest ← argumentTape ps
    pure (first ++ rest)
end

mutual
/-- Every application occurrence contributes its own price. -/
theorem applicationTape_cost (price : Contract Ty → Nat) (length : Nat) :
    (p : Plan Ty) → ∀ {tape}, applicationTape p = some tape →
      (tape.map price).sum = p.cost price length
  | .given _, _, h => by
    simp [applicationTape] at h
    simp [h, Plan.cost]
  | .apply c args, tape, h => by
    cases projected : argumentTape args with
    | none => simp [applicationTape, projected] at h
    | some calls =>
      simp [applicationTape, projected] at h
      subst tape
      simpa [Plan.cost, Nat.add_comm] using argumentTape_cost price length args projected
  | .map _ _ _, _, h => by simp [applicationTape] at h

theorem argumentTape_cost (price : Contract Ty → Nat) (length : Nat) :
    (ps : List (Plan Ty)) → ∀ {tape}, argumentTape ps = some tape →
      (tape.map price).sum = Plan.costArgs price length ps
  | [], _, h => by
    simp [argumentTape] at h
    simp [h, Plan.costArgs]
  | p :: ps, tape, h => by
    cases head : applicationTape p with
    | none => simp [argumentTape, head] at h
    | some first =>
      cases tail : argumentTape ps with
      | none => simp [argumentTape, head, tail] at h
      | some rest =>
        simp [argumentTape, head, tail] at h
        subst tape
        simp [Plan.costArgs, applicationTape_cost price length p head,
          argumentTape_cost price length ps tail]
end

/-- Unit cost counts every expert invocation in an expanded application tape. -/
theorem applicationTape_invocations {p : Plan Ty} {tape : List (Contract Ty)}
    (compiled : applicationTape p = some tape) :
    tape.length = p.cost (fun _ => 1) 0 := by
  simpa using applicationTape_cost (fun _ => 1) 0 p compiled

/-- A lower-bound certificate for nonempty routes. Labels can be capped
at the winning price, including on vertices outside the budget. -/
structure Certificate (lib : List (Contract Ty)) (source target : Ty)
    (price label : Contract Ty → Nat) (winning : Nat) : Prop where
  start : ∀ c ∈ lib, c.inputs = [source] → label c ≤ price c
  relax : ∀ c ∈ lib, ∀ d ∈ lib, d.inputs = [c.output] → label d ≤ label c + price d
  goal : ∀ c ∈ lib, c.output = target → winning ≤ label c

theorem Certificate.lower {lib : List (Contract Ty)} {source target : Ty}
    {price label : Contract Ty → Nat} {winning : Nat}
    (cert : Certificate lib source target price label winning)
    {c : Contract Ty} {p : Plan Ty} (route : Chain lib source c p) :
    c ∈ lib ∧ label c ≤ p.cost price 0 := by
  induction route with
  | first member inputs =>
    exact ⟨member, by simpa [Plan.cost, Plan.costArgs] using cert.start _ member inputs⟩
  | next _ member inputs ih =>
    have step := cert.relax _ ih.1 _ member inputs
    refine ⟨member, ?_⟩
    simp only [Plan.cost, Plan.costArgs]
    have := ih.2
    omega

theorem Certificate.optimal [SeqTypes Ty] {lib : List (Contract Ty)} {source target : Ty}
    {price label : Contract Ty → Nat} {winner alternative : Plan Ty}
    {last other : Contract Ty}
    (cert : Certificate lib source target price label (winner.cost price 0))
    (winning : Chain lib source last winner) (goal : last.output = target)
    (path : Chain lib source other alternative) (reaches : other.output = target) :
    WellTyped lib [source] winner target ∧ winner.cost price 0 ≤ alternative.cost price 0 := by
  refine ⟨goal ▸ winning.typed, ?_⟩
  obtain ⟨installed, lower⟩ := cert.lower path
  exact (cert.goal _ installed reaches).trans lower

/-- Threading the same transition through a batch boundary preserves the
whole state, including evidence and the previous answer when modeled in S. -/
theorem stream_append {S I : Type} (step : S → I → S) (state : S) (xs ys : List I) :
    stateRun step state (xs ++ ys) =
      stateRun step (stateRun step state xs) ys := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih => exact ih (step state x)

/-- Charging from a fresh ledger with the remaining budget incurs exactly
the additional cost of continuing the original ledger. -/
theorem stream_spending (budget : Nat) (s : Ledger) (trace : List (Option Event)) :
    (stateRun (charge budget) s trace).spent =
      s.spent + (stateRun (charge (budget - s.spent)) empty trace).spent := by
  suffices h : ∀ (start offset : Nat) (a b : Ledger),
      a.spent = offset + b.spent →
      (stateRun (charge start) a trace).spent =
        offset + (stateRun (charge (start - offset)) b trace).spent from
    h budget s.spent s empty (by simp [empty])
  induction trace with
  | nil => intro start offset a b eq; exact eq
  | cons e rest ih =>
    intro start offset a b eq
    apply ih
    cases e with
    | none => exact eq
    | some event =>
      simp only [charge, eq, Nat.sub_sub]
      split <;> simp [eq, Nat.add_assoc]

/-- Every price is positive, so a batch invokes experts at most as often as its
budget allows, however often they call their slots (§20.27). -/
theorem invocations_within_budget (budget : Nat) (trace : List (Option Event)) :
    (stateRun (charge budget) empty trace).attempts ≤ budget :=
  let valid := episode_bounds budget trace
  valid.2.2.1.trans valid.2.2.2

/-- An increasing chain of indices between `low` and `m` has at most
`m + 1 - low` members. -/
theorem increasing_chain_length {m : Nat} : (chain : List Nat) → (low : Nat) →
    chain.Pairwise (· < ·) → (∀ i ∈ chain, low ≤ i ∧ i ≤ m) → chain.length ≤ m + 1 - low
  | [], _, _, _ => Nat.zero_le _
  | first :: rest, low, increasing, bounded => by
    have head := bounded first (List.mem_cons_self ..)
    have tail := increasing_chain_length rest (first + 1) (List.pairwise_cons.mp increasing).2
      (fun i member => ⟨(List.pairwise_cons.mp increasing).1 i member,
        (bounded i (List.mem_cons_of_mem _ member)).2⟩)
    simp only [List.length_cons]
    omega

/-- A slot body names only later bodies as fillings, so the bodies on a chain of
nested slot calls have strictly increasing indices. With bodies `0, …, m` such a
chain is at most `m + 1` long (§20.27). -/
theorem slot_nesting_depth {m : Nat} (chain : List Nat)
    (increasing : chain.Pairwise (· < ·)) (bounded : ∀ i ∈ chain, i ≤ m) :
    chain.length ≤ m + 1 :=
  increasing_chain_length chain 0 increasing (fun i member => ⟨Nat.zero_le i, bounded i member⟩)

end NCA.Episode
