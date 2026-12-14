/-!
# Manifests carried by expert libraries

An expert library describes itself by an encoded manifest (THEORY §93). A
`Codec` reads values from the front of a stream of symbols. It is *lawful*
when decoding reads back exactly what was encoded (`Lawful.read`) and every
stream it decodes is an encoding followed by the rest (`Lawful.only`). Words,
count-prefixed lists, options, pairs and bijective images of lawful codecs
are lawful, so the manifest codec built from them is (`manifest_lawful`).

A whole stream holds one manifest exactly when it is that manifest's encoding
(`read_eq_some_iff`): two readers that implement the same lawful codec agree
on every stream, and the encoding of a manifest is unique. A stream tagged
with another format version is refused (`versioned_refuses`).

Symbols model fixed-width fields: the implementation writes a count as four
little-endian bytes, a text byte as one byte and a number as eight. Which
width a symbol has is fixed by its position in the format, so the model holds
for the bytes as long as every count and number fits its width.
-/

namespace NCA.Manifest

/-- Reads a value from the front of a stream of symbols. -/
structure Codec (α : Type) where
  encode : α → List Nat
  decode : List Nat → Option (α × List Nat)

/-- Decoding reads back what was encoded, and only encodings decode. -/
structure Codec.Lawful {α : Type} (c : Codec α) : Prop where
  read : ∀ a rest, c.decode (c.encode a ++ rest) = some (a, rest)
  only : ∀ stream a rest, c.decode stream = some (a, rest) → stream = c.encode a ++ rest

/-- One symbol. -/
def word : Codec Nat where
  encode n := [n]
  decode
    | n :: rest => some (n, rest)
    | [] => none

theorem word_lawful : word.Lawful where
  read _ _ := rfl
  only stream a rest h := by
    cases stream with
    | nil => cases h
    | cons n tail =>
      simp only [word, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- One value and then another. -/
def Codec.pair {α β : Type} (first : Codec α) (second : Codec β) : Codec (α × β) where
  encode p := first.encode p.1 ++ second.encode p.2
  decode stream :=
    match first.decode stream with
    | none => none
    | some (a, rest) =>
      match second.decode rest with
      | none => none
      | some (b, remaining) => some ((a, b), remaining)

theorem Codec.pair_lawful {α β : Type} {first : Codec α} {second : Codec β}
    (hf : first.Lawful) (hs : second.Lawful) : (first.pair second).Lawful where
  read p rest := by
    obtain ⟨a, b⟩ := p
    simp [Codec.pair, List.append_assoc, hf.read, hs.read]
  only stream p rest h := by
    obtain ⟨a, b⟩ := p
    simp only [Codec.pair] at h
    cases h1 : first.decode stream with
    | none => simp [h1] at h
    | some q =>
      obtain ⟨a', middle⟩ := q
      cases h2 : second.decode middle with
      | none => simp [h1, h2] at h
      | some q' =>
        obtain ⟨b', remaining⟩ := q'
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        simp [Codec.pair, hf.only _ _ _ h1, hs.only _ _ _ h2, List.append_assoc]

/-- `count` values in turn. -/
def Codec.many {α : Type} (c : Codec α) : Nat → List Nat → Option (List α × List Nat)
  | 0, stream => some ([], stream)
  | count + 1, stream =>
    match c.decode stream with
    | none => none
    | some (a, rest) =>
      match c.many count rest with
      | none => none
      | some (values, remaining) => some (a :: values, remaining)

theorem Codec.many_read {α : Type} {c : Codec α} (h : c.Lawful) :
    ∀ (values : List α) rest,
      c.many values.length (values.flatMap c.encode ++ rest) = some (values, rest)
  | [], _ => rfl
  | a :: values, rest => by
    simp [Codec.many, List.flatMap_cons, List.append_assoc, h.read, Codec.many_read h values rest]

theorem Codec.many_only {α : Type} {c : Codec α} (h : c.Lawful) :
    ∀ count stream (values : List α) rest, c.many count stream = some (values, rest) →
      values.length = count ∧ stream = values.flatMap c.encode ++ rest
  | 0, stream, values, rest, hm => by
    simp only [Codec.many, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp
  | count + 1, stream, values, rest, hm => by
    simp only [Codec.many] at hm
    cases h1 : c.decode stream with
    | none => simp [h1] at hm
    | some q =>
      obtain ⟨a, middle⟩ := q
      cases h2 : c.many count middle with
      | none => simp [h1, h2] at hm
      | some q' =>
        obtain ⟨tail, remaining⟩ := q'
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨hl, hs⟩ := Codec.many_only h count middle tail remaining h2
        refine ⟨by simp [hl], ?_⟩
        rw [h.only _ _ _ h1, hs]
        simp [List.flatMap_cons, List.append_assoc]

/-- A count and then that many values. -/
def Codec.list {α : Type} (c : Codec α) : Codec (List α) where
  encode values := values.length :: values.flatMap c.encode
  decode
    | count :: rest => c.many count rest
    | [] => none

theorem Codec.list_lawful {α : Type} {c : Codec α} (h : c.Lawful) : c.list.Lawful where
  read values rest := by
    simp only [Codec.list, List.cons_append]
    exact Codec.many_read h values rest
  only stream values rest hd := by
    cases stream with
    | nil => cases hd
    | cons count tail =>
      obtain ⟨hl, hs⟩ := Codec.many_only h count tail values rest hd
      simp [Codec.list, hl, hs]

/-- A flag, nought for nothing and one for a value, and then the value. -/
def Codec.option {α : Type} (c : Codec α) : Codec (Option α) where
  encode
    | none => [0]
    | some a => 1 :: c.encode a
  decode
    | 0 :: rest => some (none, rest)
    | 1 :: rest =>
      match c.decode rest with
      | none => none
      | some (a, remaining) => some (some a, remaining)
    | _ => none

theorem Codec.option_lawful {α : Type} {c : Codec α} (h : c.Lawful) : c.option.Lawful where
  read value rest := by
    cases value with
    | none => rfl
    | some a => simp [Codec.option, h.read]
  only stream value rest hd := by
    match stream, hd with
    | 0 :: tail, hd =>
      simp only [Codec.option, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      rfl
    | 1 :: tail, hd =>
      simp only [Codec.option] at hd
      cases h1 : c.decode tail with
      | none => simp [h1] at hd
      | some q =>
        obtain ⟨a, remaining⟩ := q
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        simp [Codec.option, h.only _ _ _ h1]
    | [], hd => cases hd
    | (n + 2) :: tail, hd => cases hd

/-- The codec of `α` carried over to `β` by a bijection. -/
def Codec.map {α β : Type} (c : Codec α) (into : α → β) (back : β → α) : Codec β where
  encode b := c.encode (back b)
  decode stream :=
    match c.decode stream with
    | none => none
    | some (a, rest) => some (into a, rest)

theorem Codec.map_lawful {α β : Type} {c : Codec α} {into : α → β} {back : β → α}
    (h : c.Lawful) (left : ∀ a, back (into a) = a) (right : ∀ b, into (back b) = b) :
    (c.map into back).Lawful where
  read b rest := by simp [Codec.map, h.read, right]
  only stream b rest hd := by
    simp only [Codec.map] at hd
    cases h1 : c.decode stream with
    | none => simp [h1] at hd
    | some q =>
      obtain ⟨a, remaining⟩ := q
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp [Codec.map, h.only _ _ _ h1, left]

/-- A value behind a tag naming its format and version. -/
def Codec.versioned {α : Type} (tag : Nat) (c : Codec α) : Codec α where
  encode a := tag :: c.encode a
  decode
    | found :: rest => if found = tag then c.decode rest else none
    | [] => none

theorem Codec.versioned_lawful {α : Type} {c : Codec α} (tag : Nat) (h : c.Lawful) :
    (c.versioned tag).Lawful where
  read a rest := by simp [Codec.versioned, h.read]
  only stream a rest hd := by
    cases stream with
    | nil => cases hd
    | cons found tail =>
      simp only [Codec.versioned] at hd
      split at hd
      · subst found
        simp [Codec.versioned, h.only _ _ _ hd]
      · cases hd

/-- A reader refuses a stream tagged with any other format or version. -/
theorem versioned_refuses {α : Type} (c : Codec α) {tag found : Nat} (rest : List Nat)
    (h : found ≠ tag) : (c.versioned tag).decode (found :: rest) = none := by
  simp [Codec.versioned, h]

/-- A whole stream read as one value: nothing may follow it. -/
def Codec.whole {α : Type} (c : Codec α) (stream : List Nat) : Option α :=
  match c.decode stream with
  | some (a, []) => some a
  | _ => none

/-- A stream holds a value exactly when it is that value's encoding. -/
theorem read_eq_some_iff {α : Type} {c : Codec α} (h : c.Lawful) (stream : List Nat) (a : α) :
    c.whole stream = some a ↔ stream = c.encode a := by
  constructor
  · intro hw
    simp only [Codec.whole] at hw
    split at hw
    · rename_i a' heq
      cases hw
      simpa using h.only _ _ _ heq
    · cases hw
  · rintro rfl
    have := h.read a []
    simp only [List.append_nil] at this
    simp [Codec.whole, this]

/-- Bytes of text, one symbol each. -/
abbrev Text := List Nat

/-- A slot: the sub-goal from its input types to its output type. -/
structure SlotType where
  inputs : List Text
  output : Text
deriving DecidableEq

/-- Calls a slot gets per invocation, fixed and per element, as number bits. -/
structure Calls where
  fixed : Nat
  perElement : Nat
deriving DecidableEq

/-- What an expert library says about itself. Numbers are their bit patterns. -/
structure ExpertManifest where
  identity : Text
  version : Text
  inputs : List Text
  output : Text
  slots : List SlotType
  cost : Nat
  calls : List Calls
  expected : Option (List Calls)
  effects : Option (List Text)
  entries : List Text
deriving DecidableEq

def text : Codec Text := word.list

theorem text_lawful : text.Lawful := Codec.list_lawful word_lawful

def slotType : Codec SlotType :=
  (text.list.pair text).map (fun p => ⟨p.1, p.2⟩) (fun s => (s.inputs, s.output))

theorem slotType_lawful : slotType.Lawful :=
  Codec.map_lawful (Codec.pair_lawful (Codec.list_lawful text_lawful) text_lawful)
    (fun _ => rfl) (fun _ => rfl)

def calls : Codec Calls :=
  (word.pair word).map (fun p => ⟨p.1, p.2⟩) (fun c => (c.fixed, c.perElement))

theorem calls_lawful : calls.Lawful :=
  Codec.map_lawful (Codec.pair_lawful word_lawful word_lawful) (fun _ => rfl) (fun _ => rfl)

/-- The fields of a manifest in their order in the format. -/
abbrev Fields :=
  Text × Text × List Text × Text × List SlotType × Nat × List Calls ×
    Option (List Calls) × Option (List Text) × List Text

def fields : Codec Fields :=
  text.pair <| text.pair <| text.list.pair <| text.pair <| slotType.list.pair <|
    word.pair <| calls.list.pair <| calls.list.option.pair <| text.list.option.pair text.list

theorem fields_lawful : fields.Lawful :=
  Codec.pair_lawful text_lawful <| Codec.pair_lawful text_lawful <|
    Codec.pair_lawful (Codec.list_lawful text_lawful) <| Codec.pair_lawful text_lawful <|
    Codec.pair_lawful (Codec.list_lawful slotType_lawful) <| Codec.pair_lawful word_lawful <|
    Codec.pair_lawful (Codec.list_lawful calls_lawful) <|
    Codec.pair_lawful (Codec.option_lawful (Codec.list_lawful calls_lawful)) <|
    Codec.pair_lawful (Codec.option_lawful (Codec.list_lawful text_lawful))
      (Codec.list_lawful text_lawful)

/-- The manifest format: a magic word, the format version, then the fields. -/
def manifest (magic version : Nat) : Codec ExpertManifest :=
  ((fields.map
    (fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1,
      f.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2⟩)
    (fun m => (m.identity, m.version, m.inputs, m.output, m.slots, m.cost, m.calls, m.expected,
      m.effects, m.entries))).versioned version).versioned magic

theorem manifest_lawful (magic version : Nat) : (manifest magic version).Lawful :=
  Codec.versioned_lawful magic <| Codec.versioned_lawful version <|
    Codec.map_lawful fields_lawful (fun _ => rfl) (fun _ => rfl)

/-- Theorem 93.1: a whole stream holds a manifest exactly when it is that manifest's
encoding, so readers of the format agree on every stream. -/
theorem manifest_read_iff (magic version : Nat) (stream : List Nat) (m : ExpertManifest) :
    (manifest magic version).whole stream = some m ↔ stream = (manifest magic version).encode m :=
  read_eq_some_iff (manifest_lawful magic version) stream m

/-- Theorem 93.1, refusal: a stream of another format version holds no manifest. -/
theorem manifest_refuses_version (magic version found : Nat) (rest : List Nat)
    (h : found ≠ version) : (manifest magic version).whole (magic :: found :: rest) = none := by
  simp [Codec.whole, manifest, Codec.versioned, h]

/-! ## Experts the host steps (§93.5)

A batch moves a state through its observations; `next` takes one observation,
asking experts through their steps, and fails where a step fails. Whether a step
is a library's or the host's is invisible to `next`, which sees only the replies. -/

/-- A batch run: each observation moves the state by `next`, and one failure fails
the run, so nothing of it is published. -/
def batch {σ α : Type} (next : σ → α → Option σ) (start : σ) (observations : List α) : Option σ :=
  observations.foldlM next start

/-- Theorem 93.5, substitution: steps that agree on every observation of the batch,
in every state, give the same run, so a step the host provides may stand for a
library's that replies the same. -/
theorem batch_congr {σ α : Type} {first second : σ → α → Option σ} (start : σ)
    (observations : List α) (agree : ∀ state, ∀ observation ∈ observations,
      first state observation = second state observation) :
    batch first start observations = batch second start observations := by
  induction observations generalizing start with
  | nil => rfl
  | cons head tail hypothesis =>
    simp only [batch, List.foldlM_cons]
    rw [agree start head (List.mem_cons_self ..)]
    cases second start head with
    | none => rfl
    | some state =>
      exact hypothesis state (fun state observation member =>
        agree state observation (List.mem_cons_of_mem _ member))

/-- Theorem 93.5, failure: a step that fails at one observation fails the whole
batch, whatever the observations after it are. -/
theorem batch_fails {σ α : Type} (next : σ → α → Option σ) (start reached : σ)
    (before after : List α) (failing : α) (arrived : batch next start before = some reached)
    (fails : next reached failing = none) :
    batch next start (before ++ failing :: after) = none := by
  simp only [batch] at arrived ⊢
  rw [List.foldlM_append, arrived]
  simp [List.foldlM_cons, fails]

end NCA.Manifest
