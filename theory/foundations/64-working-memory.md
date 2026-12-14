# 64. Working memory: what looking back is served

Chapter 43 treats durable records. This chapter treats the history of what a system took in and what
it did while its working memory is live. It covers both age-limited holding and addressed history
without an age limit, and asks how far back each serves and when an entry can still be kept.

## 64.1 Model

Time is a count of **steps**. A **channel** is a stream that is written at steps, an entry being named by
the step it was written at; the frame gives a channel a name and no meaning. A channel has a **capacity**
`c`: at step `n` it **holds** the entry written at step `i` when `i ≤ n < i + c`. The **age** of an entry
is `n - i`.

Apart from what a channel holds, an entry may be **kept**: pinned in the holding, which a paged
channel (64.10) carries to the durable store, or copied into an independent record (chapter 43). An entry is **available** at a step when it is held or kept.

What a channel holds is given by its own capacity and its own entries and by no other channel. So a
channel may be **opened** at any step, by whoever writes it: from then on it holds what a channel of
that capacity there from the first step, and written nothing before, would hold, and every other
channel holds what it held. An expert that is to hold something of its own for a while (what it means
to do next, as in 73.12) opens a channel for it and reads it back as it reads what it was shown.

## 64.2 How far back

**Proposition 64.1 (served by age).** An entry of age `d` is held if and only if `d < c`.

So an expert that looks back `d` steps is served at every step exactly when the capacity exceeds `d`,
and what an expert needs of a channel is one number, which it can state before it is loaded. A kernel
that knows the capacities can refuse, at loading, an expert it could not serve.

**Proposition 64.2 (a larger holding serves all a smaller one does).** If `c ≤ c'`, every entry held at
capacity `c` is held at capacity `c'`.

Capacity is therefore a single dial: raising it never takes away what an expert could see.

## 64.3 Channels read together

An expert that asks what one channel held when another was written reads both at one step.

**Proposition 64.3 (the smaller capacity governs).** The entries of two channels written at step `i` are
both held at step `n` if and only if a channel of the smaller capacity would hold an entry of step `i`.

Looking back across channels is as short as the shortest channel read. Capacities that are meant to be
read together should be set together, in steps, whatever their entries cost to hold.

## 64.4 Keeping, and what is gone

Often what makes an entry worth keeping is learned after it was written: a payment that follows a press
by some steps, an answer shown after the question.

**Proposition 64.4 (kept in time).** A decision made `d` steps after an entry was written can keep it if
and only if `d < c`.

The capacity a system needs is thus the longest delay between seeing a thing and knowing it mattered,
and no more. Past that delay an entry that was not kept cannot be:

**Proposition 64.5 (gone when unkept).** An entry that is not kept is available at no step `n ≥ i + c`,
and an entry that is kept is available at every step from its own on.

What a holding costs is the sum over channels of capacity times the size of an entry. By 64.4 the
capacity is fixed by a delay in steps, so the cost is brought down by what an entry is, not by holding
fewer of them: which form of an entry serves the experts that read it is a matter of measurement, not
of this chapter.

## 64.5 Slots

A reader may keep a few entries by pinning them, in `k` **slots** filled first in first out: an entry
kept when the slots are full takes the place of the one kept longest, which is released. Count the keeps
as they are made; the entry of keep number `q` is in a slot, when `m` keeps have been made, if `q ≤ m`
and fewer than `k` keeps came after it.

**Proposition 64.6 (a slot is held by keeps, not by steps).** The entry of keep `q` is in a slot after
`m ≥ q` keeps if and only if `m - q < k`; and with more slots, every entry that was in a slot still is.

No step appears in the condition. By 64.5 an entry in a slot is available at every step while it is
there, so a reader with `k` slots can look back at what it kept over any number of steps in which it
keeps fewer than `k` more; and at every step it reads at most the entries its channels hold and `k`
others, whatever their age. What the proposition does not give is which entries to keep: by 64.4 that
must be decided while an entry is still held, and how it is decided is a matter of learning and of
measurement, not of this chapter.

## 64.6 Kept at random

What a reader should keep it can only learn from entries it had when a choice of its was judged, and an
entry further back than its channels hold is not among them unless it was kept. Before anything is
learned of what to keep, then, the entries kept must be chosen without knowing which matter. Let `r` slots
be given to this, and count the steps `1, 2, …` from a **mark**, an event after which what came before
is taken to matter no longer (for a reader taught by judgements, the last judgement). The entry of step
`n` is kept surely while `n ≤ r`, and otherwise with chance `r / n`, taking the place of one of the `r`
entries held, each as likely as another.

**Proposition 64.7 (no step is favoured).** After `n` steps since the mark, the entry of every one of
them is in a slot with the same chance: surely if `n ≤ r`, and with chance `r / n` otherwise.

For an entry held with chance `r / n` stays, at step `n + 1`, unless that step is kept and takes its
place, which has chance `(r / (n + 1)) · (1 / r)`; so it is held with chance
`(r / n) · (n / (n + 1)) = r / (n + 1)`, which is also the chance with which the new entry is kept. This
is reservoir sampling (Vitter, 1985). So whichever entry since the mark a later judgement turns on, it
is in a slot at that judgement with chance at least `r / n`, at a cost of `r` entries read whatever `n`
is; a reader that keeps nothing until it knows what to keep never has it. The proposition takes `r` as
fixed between marks and says nothing of entries from before the mark, nor of slots a reader fills by
choice, which are those of 64.5.

## 64.7 Kept by rank

Once a reader gives each entry, as it comes, a value for how much it is worth keeping, first in first
out is the wrong way to fill its slots: the most valued entry is let go for the `k` that come after it,
whatever they are worth. Let the slots be filled **by rank** since a mark: while a slot is free an
entry that comes is kept; when all `k` are full it takes the place of the least valued entry held if
its own value is at least that, and is otherwise not kept.

**Proposition 64.8 (the slots hold the highest).** At every time since the mark, every entry in a slot
is valued at least as high as every entry that came since the mark and is not in one. So an entry is in
a slot for as long as fewer than `k` other entries valued at least as high have come since the mark,
however many steps or entries that is.

For the first claim holds while nothing has been let go or refused, and both ways an entry can leave
the slots keep it: one refused is valued below every entry held, and one let go was the least held and
is valued no higher than the one that took its place. And an entry not in a slot was let go or refused
when the slots were full, and they have stayed full; so the `k` entries held are others valued at least
as high as it. Where 64.6 holds an entry by how few were kept after it, this holds it by how few were
worth more, at the same cost of `k` entries read. What it does not give is that the values are right: a
value is given once, as the entry comes, and an entry wrongly valued low is gone for good. So keeping at
random (64.6) is not replaced by it; and the proposition says nothing of entries kept before the mark,
which a reader lets go first.

In Lean 64.1 is `NCA.held_iff_age`, 64.2 `NCA.held_mono`, 64.3 `NCA.held_together`, 64.4
`NCA.kept_in_time`, 64.5 `NCA.gone_when_unkept` with `NCA.kept_is_available`, and 64.6
`NCA.slotted_iff_few_since` with `NCA.slotted_mono`, and 64.7 `NCA.keptAtRandom_even`, over the
chance `NCA.keptAtRandom` that follows the rule step by step. 64.8 is `NCA.ranked_of_none_gone`,
`NCA.ranked_refused` and `NCA.ranked_replaced` for the first claim and `NCA.ranked_gone_below` for the
second, over lists of the values held and of those not.

## 64.9 Addressed history without an age limit

A channel may omit an age limit. Its holding is then a partial map from write steps to entries,
with a fresh address for each write. Time alone leaves this map unchanged. An address may be kept
as a named note in the scratchpad (§76.6), which can also omit its limit on the number of notes.

**Proposition 64.9 (any later number of writes preserves an address).** If the map returns an entry
at a given address, it returns the same entry after any finite sequence of inserts that preserve
existing addresses. Each insert preserves the entry, so induction over the sequence gives the
claim for every length. In Lean this is `NCA.memory_recall_after_writes`.

The reader can look up the address while processing only its current input. The number of intervening
writes is absent from the retention condition. The proposition assumes the entries fit in available
storage and that the reader has the address. It provides no guarantee about finding a relevant
address by content, the time needed to look up an address, or the size of physical memory.

## 64.10 One address, wherever the entry lies

Long-term memory is earlier working memory. Let a memory be two maps from addresses to entries: what is
**resident**, in RAM, and what is **stored**, on disk. A **read** looks in the first and otherwise in the
second. An entry is written to both. **Moving out** takes an entry from the resident map alone, and
**fetching** copies it back. **Forgetting** takes it from both, and is done only by a channel's limit (64.1).
The memory is **faithful** when every resident entry is the stored one.

**Proposition 64.10 (paging changes no read).** In a faithful memory, a read at any address after any run of
movings out and fetchings, in any order and number, is the read before it. A forgotten entry is read by
nobody, and a write or a forgetting leaves the read at every other address as it was.

So how much is resident, and the rule for what is moved out, bear on what a read costs and never on what it
gives. A rule for what to move out may therefore be learned without any risk to answers. The proposition takes
the store to return what it was given; it says nothing of the time a fetch takes, nor of finding an address
by content. Where a writer gives an entry a key, the newest entry of a key can be found by an index of the
store at a cost that grows with the logarithm of what is held, which is the read of chapter 73 with a match
that says yes or no. In Lean this is `NCA.Paged.read_after_paging`, with
`NCA.Paged.moved_out_differs_from_forgotten` and `NCA.Paged.read_after_write`.

### Durable journal accounting

A journal groups updates by frame and channel. At each frame let `u` be
the current logical bytes, `e` the bytes released by expiry, and `a`
the new charge for admitted page encodings and keys. Only unpinned pages
below their channel cutoff contribute to `e`. Typed records and their
charges are included in the shared balance. Admit a frame when its
clock does not rewind, `e ≤ u`, and `u − e + a` fits the capacity.
Apply the next frame to the tentative balance. A rejected frame rejects
the journal. `NCA.chargePageFrame_spec` and `NCA.chargePageJournal_safe`
prove exact accounting for a frame and the capacity and clock invariants
of a successful journal in this model. Determining charges from actual
rows and committing all updates together depend on the storage engine.

A range read selects the pages of one channel at addresses between its
endpoints, including both endpoints. In an address-ordered snapshot
selection preserves address order. A batch repeats that selection
against the same committed snapshot for each requested range.
`NCA.readPageRange_spec` and `NCA.readPageRange_order` cover the range
selection in this model. The single-snapshot property of the native
reader depends on the database transaction.

For a working-memory read at clock `t`, a finite retention limit `L > 0`
admits addresses `t − L < a ≤ t`, equivalently ages `0 ≤ t − a < L`.
An unbounded channel omits the lower address cutoff. A pin also admits
the stored page. A pending write overrides the value at `a = t` and
leaves every other address alone. These rules assume a single snapshot
whose clock agrees with the working memory.

**Private page histories.** Fix an immutable base map $B$. Node zero
reads from $B$. A positive node $i$ holds a key $k_i$, a value $v_i$
and a parent $p_i<i$. Its read at $k$ returns $v_i$ when $k=k_i$ and
otherwise reads at $p_i$. An empty body is a value distinct from absence.
Appending nodes leaves every old read unchanged because the path from
an old node visits only smaller indices.

Let $L$ be the closure of all live tips under parent links. Compaction
uses a map $r$ with $r(0)=0$. For each positive $i$ in $L$, the copy
at $r(i)$ has the same key and value and parent $r(p_i)<r(i)$. By
induction on $i$, every read at $r(i)$ equals the old read at $i$.
No condition on a discarded sibling is needed. This assumes the live
tips include all outstanding users of the history.

A successful publication at tip $i$ chooses a set of edited keys $S$.
The resulting map reads from $i$ on $S$ and from $B$ elsewhere.
Compacting before publication therefore yields the same map, provided
the same selection is admitted against the same base.
