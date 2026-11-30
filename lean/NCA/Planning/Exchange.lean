import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rules learned part by part and passed between learners: what parts save, what a check keeps, why an exchange
with challenges ends, and what no exchange mends. -/

namespace NCA

/-- **Proposition 82.1 (parts ask for no more than wholes).** Two places of at least two values each have no more
values between them than there are joinings of the two. -/
theorem parts_no_more_than_wholes (a b : ℕ) (two : 2 ≤ a) (also : 2 ≤ b) : a + b ≤ a * b := by
  nlinarith [Nat.mul_le_mul two also]

/-- **Proposition 82.2 (a taken part is right on all that is held).** A receiver that takes an offered rule only
when it is right on every held case, and keeps its own otherwise, is right on every held case if its own was. -/
theorem taken_part_right_on_held {X Y : Type*} (own offered : X → Y) (held : List (X × Y))
    (fits : ∀ c ∈ held, own c.1 = c.2) [Decidable (∀ c ∈ held, offered c.1 = c.2)] :
    ∀ c ∈ held, (if ∀ c ∈ held, offered c.1 = c.2 then offered else own) c.1 = c.2 := by
  split_ifs with right
  · exact right
  · exact fits

/-- **Proposition 82.3 (challenges are bounded).** If every challenge adds to what a maker holds a case it did not
hold, out of a finite set of cases, there are at most as many challenges as cases in that set. -/
theorem challenges_bounded {C : Type*} (every : Finset C) (known : ℕ → Finset C) (count : ℕ)
    (inside : ∀ n, known n ⊆ every) (grows : ∀ n, n < count → known n ⊂ known (n + 1)) : count ≤ every.card := by
  have reached : ∀ n, n ≤ count → n ≤ (known n).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m before =>
      intro within
      have earlier := before (Nat.le_of_succ_le within)
      have more := Finset.card_lt_card (grows m (Nat.lt_of_succ_le within))
      omega
  exact (reached count le_rfl).trans (Finset.card_le_card (inside count))

/-- **Proposition 82.4 (what none met is not mended by exchange).** Whatever is learned from the world's answers on
what was met alone is the same in two worlds alike there, so where the two differ it is wrong in one of them. -/
theorem unmet_not_mended {X Y : Type*} (met : Set X) (learned : (X → Y) → X → Y)
    (only : ∀ one other : X → Y, (∀ m ∈ met, one m = other m) → learned one = learned other)
    (one other : X → Y) (alike : ∀ m ∈ met, one m = other m) (x : X) (differ : one x ≠ other x) :
    learned one x ≠ one x ∨ learned other x ≠ other x := by
  by_contra both
  have first : learned one x = one x := Classical.not_not.mp fun wrong => both (Or.inl wrong)
  have second : learned other x = other x := Classical.not_not.mp fun wrong => both (Or.inr wrong)
  exact differ (by rw [← first, ← second, only one other alike])

/-- **Proposition 82.5 (as many cases as values unmet).** Cases that show every value of a set show, between them,
one value each: there are at least as many of them as values. -/
theorem unmet_values_need_as_many_cases {X V : Type*} [DecidableEq V] (asked : Finset X) (value : X → V)
    (unmet : Finset V) (shown : unmet ⊆ asked.image value) : unmet.card ≤ asked.card :=
  (Finset.card_le_card shown).trans Finset.card_image_le

/-- **Proposition 82.6 (an amended rule is right on what is held and unchanged elsewhere).** A rule with the answers
of the held cases put over it gives each held case its answer, where the cases do not contradict one another, and
answers as the rule did on everything that is not a held case. -/
theorem amended_right_on_held {X Y : Type*} [DecidableEq X] (rule : X → Y) (held : List (X × Y))
    (agree : ∀ c ∈ held, ∀ d ∈ held, c.1 = d.1 → c.2 = d.2) :
    (∀ c ∈ held, ((held.find? fun d => d.1 = c.1).map Prod.snd).getD (rule c.1) = c.2) ∧
      ∀ x, (∀ c ∈ held, c.1 ≠ x) → ((held.find? fun d => d.1 = x).map Prod.snd).getD (rule x) = rule x := by
  constructor
  · intro c inside
    cases found : held.find? fun d => d.1 = c.1 with
    | none =>
      have none := List.find?_eq_none.mp found c inside
      simp at none
    | some d =>
      have here := List.mem_of_find?_eq_some found
      have same : d.1 = c.1 := by simpa using List.find?_some found
      simpa using agree d here c inside same
  · intro x apart
    cases found : held.find? fun d => d.1 = x with
    | none => rfl
    | some d =>
      have here := List.mem_of_find?_eq_some found
      have same : d.1 = x := by simpa using List.find?_some found
      exact absurd same (apart d here)

/-- **Proposition 82.7 (one rule for many places).** Where one rule serves `m` places and every item shows it once
at each, `k` showings are had from the least number of items whose `m`-fold is `k` or more: the items needed are
`k` over `m`, rounded up, and no more than `k`. -/
theorem shared_rule_shown_sooner (k m : ℕ) (some : 0 < m) :
    k ≤ m * ((k + m - 1) / m) ∧ (k + m - 1) / m ≤ k := by
  have split := Nat.div_add_mod (k + m - 1) m
  have under := Nat.mod_lt (k + m - 1) some
  have whole : (k + m - 1) / m ≤ k := by
    rw [Nat.div_le_iff_le_mul_add_pred some]
    have more : k ≤ m * k := Nat.le_mul_of_pos_left k some
    generalize m * k = times at more
    omega
  generalize m * ((k + m - 1) / m) = product at split
  generalize (k + m - 1) % m = rest at split under
  omega

/-- **Proposition 82.8 (a peer found wrong is believed less).** Believing a peer by the share of its parts that were
right on what was held, one right and one wrong counted beforehand, one more part found wrong lowers the belief
and one more found right raises it. -/
theorem belief_follows_record (right wrong : ℕ) :
    ((right : ℚ) + 1) / (right + (wrong + 1) + 2) < (right + 1) / (right + wrong + 2) ∧
      ((right : ℚ) + 1) / (right + wrong + 2) < (right + 1 + 1) / (right + 1 + wrong + 2) := by
  have r : (0 : ℚ) ≤ right := Nat.cast_nonneg right
  have w : (0 : ℚ) ≤ wrong := Nat.cast_nonneg wrong
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Proposition 82.9 (credit shared is one a case).** The ways that wrote a case's value, each believed more than
nothing, sharing one unit in proportion to belief, share exactly one. -/
theorem shared_credit_is_one {W : Type*} (right : Finset W) (believed : W → ℚ)
    (pos : ∀ w ∈ right, 0 < believed w) (some : right.Nonempty) :
    ∑ w ∈ right, believed w / ∑ v ∈ right, believed v = 1 := by
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos pos some))

/-- **Proposition 82.9, second part (the more believed takes the larger share).** -/
theorem more_believed_larger_share (more less total : ℚ) (order : less < more) (pos : 0 < total) :
    less / total < more / total :=
  div_lt_div_of_pos_right order pos

/-- **Proposition 82.10 (a table taken by place keeps what was right).** Taking what is offered place after place,
each only if every held case is then still written right and passing it by otherwise, leaves every held case
written right, if they were at the start. -/
theorem taken_by_place_right_on_held {T X Y : Type*} (writes : T → X → Y) (own : T) (offers : List (T → T))
    (held : List (X × Y)) (fits : ∀ c ∈ held, writes own c.1 = c.2)
    [∀ t, Decidable (∀ c ∈ held, writes t c.1 = c.2)] :
    ∀ c ∈ held, writes (offers.foldl
      (fun (t : T) (step : T → T) => if ∀ c ∈ held, writes (step t) c.1 = c.2 then step t else t) own) c.1 = c.2 := by
  induction offers generalizing own with
  | nil => simpa using fits
  | cons step rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs with right
    · exact right
    · exact fits

/-- **Proposition 82.11 (borne out less, believed less at first).** With a chance below one that a way not meant
passes a test, the way that passed fewer tests than another (so stands more tests short of the most) has the
smaller first guess. -/
theorem borne_out_less_believed_less (first chance : ℚ) (pos : 0 < first) (low : 0 < chance) (high : chance < 1)
    (short shorter : ℕ) (order : short < shorter) :
    first * chance ^ shorter < first * chance ^ short :=
  mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ low high order) pos

/-- **Proposition 82.11, second part.** A way no test short of the most keeps its first guess. -/
theorem borne_out_as_most_unchanged (first chance : ℚ) : first * chance ^ 0 = first := by simp

/-- **Proposition 82.12 (a place unseen passes belief on).** With no case seen at a place, belief there is the
belief of the wider place. -/
theorem unseen_place_passes_belief (weight wider : ℚ) (pos : 0 < weight) :
    (0 + weight * wider) / (0 + weight) = wider := by
  rw [zero_add, zero_add, mul_div_cancel_left₀ wider (ne_of_gt pos)]

/-- **Proposition 82.12, second part (a place seen moves belief towards its record).** Where the record at a
place is no less than the wider belief, belief there is no less than the wider one. -/
theorem seen_place_draws_belief (credit seen weight wider : ℚ) (some : 0 < seen) (pos : 0 < weight)
    (record : wider ≤ credit / seen) :
    wider ≤ (credit + weight * wider) / (seen + weight) := by
  have held : wider * seen ≤ credit := (le_div_iff₀ some).mp record
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Proposition 82.13 (rows taken stand alone no worse than the first guess).** Of the rows offered, those
taken are the ones that by themselves write right at least as many of the receiver's cases as the first guess
does; so none that is taken writes fewer. -/
theorem taken_alone_no_worse {R : Type*} (right : R → ℕ) (first : ℕ) (offered : List R) :
    ∀ rows ∈ offered.filter (fun rows => decide (first ≤ right rows)), first ≤ right rows := by
  intro rows taken
  exact of_decide_eq_true (List.mem_filter.mp taken).2

/-- **82.13, the record within a table.** With a chance under a half that an honest table's rows fail at a
place and over a half that a wrong table's do, the expected failures of the two among the places judged lie on
opposite sides of half of them. -/
theorem record_within_table_separates (places honest wrong : ℚ) (some : 0 < places)
    (low : honest < 1 / 2) (high : 1 / 2 < wrong) :
    honest * places < places / 2 ∧ places / 2 < wrong * places := by
  constructor <;> nlinarith

/-- **Proposition 82.14 (one vote, whatever the cases).** A place whose credit sums to the cases seen there
votes one in all. -/
theorem place_votes_one (credit seen : ℚ) (some : 0 < seen) (shared : credit = seen) : credit / seen = 1 := by
  rw [shared, div_self (ne_of_gt some)]

/-- **Proposition 82.14 (one vote, whatever the cases), second half.** A place that sees every case `k` times
over votes for a way as before. -/
theorem vote_unchanged_by_more_of_the_same (credit seen k : ℚ) (more : 0 < k) :
    k * credit / (k * seen) = credit / seen :=
  mul_div_mul_left credit seen (ne_of_gt more)

/-- **Proposition 82.14, second part (trust decides between the two).** Belief anywhere differs from the first
guess by the votes less the places' worth of guess, over places and trust together. -/
theorem trust_sets_distance_from_guess (votes places trust guess : ℚ) (pos : 0 < places + trust) :
    (votes + trust * guess) / (places + trust) - guess = (votes - places * guess) / (places + trust) := by
  rw [eq_div_iff (ne_of_gt pos), sub_mul, div_mul_cancel₀ _ (ne_of_gt pos)]
  linarith [mul_add guess places trust, mul_comm guess places, mul_comm guess trust]

/-- **Proposition 82.14, second part.** With the share of votes no less than the first guess, belief anywhere
lies between the two. -/
theorem belief_anywhere_between (votes places trust guess : ℚ) (some : 0 < places) (held : 0 ≤ trust)
    (over : guess ≤ votes / places) :
    guess ≤ (votes + trust * guess) / (places + trust) ∧ (votes + trust * guess) / (places + trust) ≤ votes / places := by
  have enough : guess * places ≤ votes := (le_div_iff₀ some).mp over
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_div_iff₀ (by linarith) some]
    nlinarith

/-- **Proposition 82.14, third part (fitted trust is no worse on what was met).** The trust kept, being one
that none of those offered beats on the groups left out, does no worse there than any of them. -/
theorem fitted_trust_no_worse {T : Type*} (foretold : T → ℚ) (offered : List T) (kept : T)
    (best : ∀ other ∈ offered, foretold other ≤ foretold kept) (fixed : T) (among : fixed ∈ offered) :
    foretold fixed ≤ foretold kept :=
  best fixed among

/-- **Proposition 82.15 (the start, until credit says otherwise).** A part with no credit in a slot with none
keeps its start as its share. -/
theorem uncredited_part_keeps_start (hold start : ℚ) (pos : 0 < hold) :
    (0 + hold * start) / (0 + hold) = start := by
  rw [zero_add, zero_add, mul_div_cancel_left₀ start (ne_of_gt pos)]

/-- **Proposition 82.15, second half.** Of two parts of a slot the one with more credit has the greater
share. -/
theorem credited_part_shares_more (less more slot hold start : ℚ) (pos : 0 < slot + hold) (order : less < more) :
    (less + hold * start) / (slot + hold) < (more + hold * start) / (slot + hold) :=
  div_lt_div_of_pos_right (by linarith) pos

/-- **Proposition 82.15, second part (what a misleading past can cost).** A part's share is no less than its
start times the hold's share of the slot. -/
theorem part_share_floor (credit slot hold start : ℚ) (some : 0 ≤ credit) (met : 0 ≤ slot) (pos : 0 < hold) :
    start * (hold / (slot + hold)) ≤ (credit + hold * start) / (slot + hold) := by
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- **Proposition 82.16 (a sign apart leaves belief as it was).** A part whose credit lies in the cases
showing a sign in the same share as all cases do has that sign's factor at one. -/
theorem sign_apart_leaves_belief (credit often hold : ℚ) (some : 0 < credit + hold) (shown : 0 < often) :
    (credit * often + hold * often) / ((credit + hold) * often) = 1 := by
  rw [← add_mul, div_self (ne_of_gt (mul_pos some shown))]

/-- **Proposition 82.16, second half (a sign that goes with a part raises it).** The factor is over one exactly
when the part's credit in the cases showing the sign is over its share of them. -/
theorem sign_with_part_raises_belief (credit with_sign often hold : ℚ) (some : 0 < credit + hold)
    (shown : 0 < often) :
    1 < (with_sign + hold * often) / ((credit + hold) * often) ↔ credit * often < with_sign := by
  rw [lt_div_iff₀ (mul_pos some shown)]
  constructor <;> intro held <;> nlinarith

/-- **Proposition 82.17 (what decides nothing counts for nothing).** How much a sign decides lies between
nought and one. -/
theorem sign_weight_bounded (spread credit hold : ℚ) (low : 0 ≤ spread) (high : spread ≤ 1) (some : 0 ≤ credit)
    (pos : 0 < hold) :
    0 ≤ (1 - spread) * (credit / (credit + hold)) ∧ (1 - spread) * (credit / (credit + hold)) ≤ 1 := by
  have share : 0 ≤ credit / (credit + hold) := div_nonneg some (by linarith)
  have under : credit / (credit + hold) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  constructor
  · exact mul_nonneg (by linarith) share
  · nlinarith

/-- **Proposition 82.17, second half.** A sign under which the slot is as open as it can be decides nothing,
and a factor raised to nothing leaves belief as it was. -/
theorem sign_that_decides_nothing_counts_nothing (credit hold belief factor : ℚ) :
    (1 - 1) * (credit / (credit + hold)) = 0 ∧ belief * factor ^ 0 = belief := by
  constructor <;> simp

/-- **Proposition 82.18 (i) (a case multiplies the odds).** The odds between two readings after a case are
their odds before times the ratio of the shares they gave its answer. -/
theorem held_case_multiplies (belief other share lesser : ℚ) :
    (belief * share) / (other * lesser) = (belief / other) * (share / lesser) :=
  mul_div_mul_comm belief share other lesser

/-- **Proposition 82.18 (ii) (a lead is overcome).** A reading that gives every answer a share of at most
`worse`, against one that gives at least `better`, loses any lead after enough cases. -/
theorem held_lead_overcome (lead worse better : ℚ) (ahead : 0 < lead) (some : 0 ≤ worse) (apart : worse < better) :
    ∃ cases : ℕ, lead * worse ^ cases < better ^ cases := by
  have pos : 0 < better := lt_of_le_of_lt some apart
  obtain ⟨cases, small⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr ahead) ((div_lt_one pos).mpr apart)
  refine ⟨cases, ?_⟩
  rw [div_pow, div_lt_iff₀ (pow_pos pos cases)] at small
  calc lead * worse ^ cases < lead * (lead⁻¹ * better ^ cases) := mul_lt_mul_of_pos_left small ahead
    _ = better ^ cases := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ahead), one_mul]

/-- **Proposition 82.18 (iii) (a part that recurs is foretold better).** Under a reading, a part that gave
the answer has a larger share of the parts offered the next time than it had. -/
theorem held_part_foretold_better (count all : ℚ) (some : 0 < all) (under : count < all) :
    count / all < (count + 1) / (all + 1) := by
  rw [div_lt_div_iff₀ some (by linarith)]
  nlinarith

/-- **Proposition 82.18 (iv) (added credit keeps a lead).** Two ways that gather the same credit stand in the
order of their starts after any number of cases. -/
theorem added_credit_keeps_lead (credit slot hold start lesser : ℚ) (some : 0 < slot + hold) (pos : 0 < hold)
    (ahead : lesser < start) :
    (credit + hold * lesser) / (slot + hold) < (credit + hold * start) / (slot + hold) :=
  div_lt_div_of_pos_right (by nlinarith) some

/-- **Proposition 82.19 (a factor between leaning and holding).** A sign's factor, mixed by the chance that
it holds a part, lies between the factor of a sign that leans and that of one that holds. -/
theorem sign_factor_between (chance leans held : ℚ) (low : 0 ≤ chance) (high : chance ≤ 1) (order : leans ≤ held) :
    leans ≤ (1 - chance) * leans + chance * held ∧ (1 - chance) * leans + chance * held ≤ held := by
  constructor <;> nlinarith

/-- **Proposition 82.19, second part.** A sign that surely holds nothing only leans. -/
theorem sign_holding_nothing_leans (leans held : ℚ) : (1 - 0) * leans + 0 * held = leans := by simp

/-- **Proposition 82.19, third part (evidence moves the chance).** The chance that a sign holds a part is
over what it was beforehand exactly when its cases are better foretold by one part than by the shares. -/
theorem hold_chance_rises_with_evidence (prior evidence : ℚ) (low : 0 < prior) (high : prior < 1)
    (pos : 0 < evidence) :
    prior < prior * evidence / ((1 - prior) + prior * evidence) ↔ 1 < evidence := by
  have under : 0 < (1 - prior) + prior * evidence := by nlinarith [mul_pos low pos]
  have room : 0 < prior * (1 - prior) := mul_pos low (by linarith)
  rw [lt_div_iff₀ under]
  constructor <;> intro more <;> nlinarith

/-- **Proposition 82.20 (the share found to hold is a chance).** The first chance that a sign holds a part,
taken as the share of signs found to hold one with one sign counted either way, lies strictly between nought
and one whatever was found. -/
theorem share_found_is_a_chance (found signs : ℚ) (some : 0 ≤ found) (most : found ≤ signs) :
    0 < (found + 1) / (signs + 2) ∧ (found + 1) / (signs + 2) < 1 := by
  have pos : 0 < signs + 2 := by linarith
  constructor
  · exact div_pos (by linarith) pos
  · rw [div_lt_one pos]
    linarith

/-- **Proposition 82.21 (counted whatever the belief).** A part's share among the right ways of its context
is unchanged when the beliefs of all ways of that context are multiplied by one positive factor. -/
theorem counted_under_context_free_of_belief (factor given among : ℚ) (pos : 0 < factor) :
    (factor * given) / (factor * among) = given / among :=
  mul_div_mul_left given among (ne_of_gt pos)

/-- **Proposition 82.22 (the ways of an expert share its belief).** An expert believed `belief` gives each of its
ways the share of that way's weight in the weights of all its ways: together they are believed `belief`,
whatever their number. -/
theorem expert_shares_sum_to_its_belief {ι : Type*} (ways : Finset ι) (weight : ι → ℚ) (belief : ℚ)
    (some : ∑ way ∈ ways, weight way ≠ 0) :
    ∑ way ∈ ways, belief * (weight way / ∑ other ∈ ways, weight other) = belief := by
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self some, mul_one]

/-- **Proposition 82.22 (offered for every answer alike, an expert favours none).** An expert with `each` ways
of weight `weight` for every one of `answers` answers gives every answer `belief / answers`, whatever `each`. -/
theorem offered_for_every_answer_favours_none (belief weight each answers : ℚ) (heavy : 0 < weight)
    (some : 0 < each) (several : 0 < answers) :
    belief * (each * weight / (answers * (each * weight))) = belief / answers := by
  have first : weight ≠ 0 := ne_of_gt heavy
  have second : each ≠ 0 := ne_of_gt some
  have third : answers ≠ 0 := ne_of_gt several
  field_simp

/-- **Proposition 82.22 (an expert is credited by the share it gave the right answer).** Of two experts equally
believed, one giving the right answer the share `first` of its belief and the other the share `second`, the
first takes `first / (first + second)` of the credit: one offered for both of two answers alike takes a third
where one that gave the right answer alone takes two thirds. -/
theorem expert_credited_by_share_on_the_answer (belief first second : ℚ) (believed : 0 < belief) :
    belief * first / (belief * first + belief * second) = first / (first + second) := by
  rw [← mul_add, mul_div_mul_left _ _ (ne_of_gt believed)]

/-- **Proposition 82.22 (a lone part's belief is its chance).** Where every answer has one way of an expert, one
answer's way holds a part of belief `belief` and the ways of the `others` other answers hold together a part of
belief `1 - belief`, the expert's share on the one answer is `belief`. -/
theorem lone_part_belief_is_its_chance (belief others : ℚ) (some : 0 < others) :
    belief / (belief + others * ((1 - belief) / others)) = belief := by
  rw [← mul_div_assoc, mul_div_cancel_left₀ (1 - belief) (ne_of_gt some)]
  have whole : belief + (1 - belief) = 1 := by ring
  rw [whole, div_one]

/-- **Proposition 82.22 (what a part that does not lead foretells is free of its own belief).** Among the ways of
an expert that hold a part of belief `own`, one weighing `own * mine` beside others weighing `own * others`
together has the share `mine / (mine + others)`, whatever `own`. -/
theorem sure_part_share_free_of_its_belief (own mine others : ℚ) (believed : own ≠ 0) :
    own * mine / (own * mine + own * others) = mine / (mine + others) := by
  rw [← mul_add, mul_div_mul_left _ _ believed]

/-- **Proposition 82.22 (a way's belief over that of a part every way holds has no bound).** Where every way of an
expert holds a part, a way's belief `belief * share` does not fall with the part's belief `own`; over `own` it
passes any `bound`. -/
theorem belief_over_shared_part_unbounded (belief share bound : ℚ) (believed : 0 < belief) (some : 0 < share)
    (high : 0 < bound) : ∃ own : ℚ, 0 < own ∧ bound < belief * share / own := by
  refine ⟨belief * share / (2 * bound), by positivity, ?_⟩
  have whole : belief * share / (belief * share / (2 * bound)) = 2 * bound := by
    field_simp
  rw [whole]
  linarith

/-- **Proposition 82.23 (a rival shrinks by the rate at which it is right).** In one slot, beside a part right in
every one of `cases` cases, a rival right in `shared` of them: a case where both are right splits its credit by
their shares, `rival` and `1 - rival`, and the other cases give the rival nothing. After the round the rival's
share of the slot's credit is `shared / cases` of what it was. -/
theorem rival_shrinks_by_its_rate (shared cases rival : ℚ) :
    shared * (rival / (rival + (1 - rival))) / cases = shared / cases * rival := by
  have whole : rival + (1 - rival) = 1 := by ring
  rw [whole, div_one]
  ring

/-- **Proposition 82.23 (after so many rounds).** A share that every round multiplies by `rate` is `rate ^ rounds`
of what it was after `rounds` rounds. -/
theorem rival_after_rounds (rate : ℚ) (share : ℕ → ℚ) (round : ∀ turn, share (turn + 1) = rate * share turn)
    (rounds : ℕ) : share rounds = rate ^ rounds * share 0 := by
  induction rounds with
  | zero => simp
  | succ more step => rw [round, step, pow_succ]; ring

/-- **Proposition 82.23 (no number of rounds is enough).** Whatever number of rounds is fixed, and whatever a
rival's share is to be brought under, there is a rate short of one at which that many rounds leave it more. -/
theorem no_number_of_rounds_is_enough (rounds : ℕ) (first under : ℚ) (some : 0 < under) (less : under < first) :
    ∃ rate : ℚ, 0 ≤ rate ∧ rate < 1 ∧ under < rate ^ rounds * first := by
  have pos : 0 < first := lt_trans some less
  have count : (0 : ℚ) ≤ rounds := Nat.cast_nonneg rounds
  have many : (0 : ℚ) < 2 * (rounds + 1) * first := by positivity
  have gap : 0 < first - under := by linarith
  have step : 0 < (first - under) / (2 * (rounds + 1) * first) := div_pos gap many
  have whole : (first - under) / (2 * (rounds + 1) * first) * (2 * (rounds + 1) * first) = first - under :=
    div_mul_cancel₀ _ (ne_of_gt many)
  have held : 0 ≤ (first - under) / (2 * (rounds + 1) * first) * first := by positivity
  have again : 0 ≤ rounds * ((first - under) / (2 * (rounds + 1) * first) * first) := mul_nonneg count held
  refine ⟨1 - (first - under) / (2 * (rounds + 1) * first), ?_, by linarith, ?_⟩
  · nlinarith
  · have bernoulli := one_add_mul_le_pow
      (show (-2 : ℚ) ≤ -((first - under) / (2 * (rounds + 1) * first)) by nlinarith) rounds
    have same : (1 : ℚ) + -((first - under) / (2 * (rounds + 1) * first))
        = 1 - (first - under) / (2 * (rounds + 1) * first) := by ring
    rw [same] at bernoulli
    have grown := mul_le_mul_of_nonneg_right bernoulli (le_of_lt pos)
    nlinarith

/-- **Proposition 82.23 (what settled rounds leave).** A rival shrinking by the rate `shared / cases`, short of
one, that a round moves by no more than `moved`, has no more left than `moved * cases / (cases - shared)`. -/
theorem settled_rounds_leave_little (shared cases rival moved : ℚ) (fewer : shared < cases) (some : 0 < cases)
    (still : rival - shared / cases * rival ≤ moved) : rival ≤ moved * cases / (cases - shared) := by
  have room : 0 < cases - shared := by linarith
  have same : rival - shared / cases * rival = rival * (cases - shared) / cases := by
    field_simp
  rw [same, div_le_iff₀ some] at still
  rw [le_div_iff₀ room]
  exact still

/-- **Proposition 82.23 (a start is kept, multiplied by the odds of being right).** Where the rival starts from
`start` held at `hold` cases and the starts of the slot sum to `starts`, the rounds rest with the rival's credit
at `shared * (hold * start) / (cases - shared + hold * starts)`: sharing once more leaves it there. -/
theorem rival_keeps_its_start (shared cases hold start starts : ℚ) (fewer : shared < cases) (some : 0 ≤ shared)
    (held : 0 ≤ hold) (room : 0 ≤ starts) :
    shared * (shared * (hold * start) / (cases - shared + hold * starts) + hold * start) / (cases + hold * starts)
      = shared * (hold * start) / (cases - shared + hold * starts) := by
  have more : 0 ≤ hold * starts := mul_nonneg held room
  have first : cases - shared + hold * starts ≠ 0 := by
    have : 0 < cases - shared + hold * starts := by linarith
    exact ne_of_gt this
  have second : cases + hold * starts ≠ 0 := by
    have : 0 < cases + hold * starts := by linarith
    exact ne_of_gt this
  field_simp
  ring

/-- **Proposition 82.23 (a round that takes share from a rival foretells better).** A case that the rival fails is
given its answer by what the rival does not hold; a round at a rate short of one leaves a rival that held
anything less, and such a case likelier. -/
theorem round_foretells_better (shared cases rival : ℚ) (fewer : shared < cases) (some : 0 < cases)
    (held : 0 < rival) : 1 - rival < 1 - shared / cases * rival := by
  have rate : shared / cases < 1 := by rw [div_lt_one some]; exact fewer
  nlinarith

/-- **Proposition 82.23 (what the cases do not tell apart stays).** A rival right in every case is left by a round
exactly where it was. -/
theorem untold_apart_stays (cases rival : ℚ) (some : cases ≠ 0) :
    cases * (rival / (rival + (1 - rival))) / cases = rival := by
  have whole : rival + (1 - rival) = 1 := by ring
  rw [whole, div_one, mul_div_cancel_left₀ rival some]

end NCA
