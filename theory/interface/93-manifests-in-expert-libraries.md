# 93. Manifests carried by expert libraries

An expert is known to the system by its manifest (§28.1): its identity and
version, its contract (§1.2, with slots §20.1), its cost and the calls it
makes to its slots (§20.3), and its effects (§28.5). When the manifest lives
only beside the library, in whatever registers it, two descriptions of one
expert can drift apart, and a program that loads the library without that
registration knows nothing about it. Here the library carries its manifest,
and every reader takes the expert's description from the same bytes.

## 93.1 What a library says about itself

A manifest is the tuple

    m = (identity, version, inputs, output, slots, cost, calls, expected, effects, entries)

where `inputs` and `output` are type identifiers in canonical form, `slots`
is a list of sub-goals `(inputs_k, output_k)`, `cost` is the declared cost of
one invocation, `calls` holds for each slot the worst-case calls per
invocation as a fixed count and a count per element, `expected` optionally
holds the expected calls in the same form, `effects` is either undeclared or
a set of effect identifiers, and `entries` names the entry points the library
exports (its step, its learner's fit and fitted step, its witnesses).

A library exports one more entry, `nca_manifest_v1(output) -> length`, which
writes the encoding `E(m)` at the start of `output`. As for a learner's fit
(§43.10) it returns the length written, or a length larger than `output` when
it needs that much room, and is called again with at least that much.

## 93.2 The format

`E` is built from five parts, each read from the front of a byte stream:

- a *number* is a fixed-width field: a count as four little-endian bytes, a
  byte of text as one byte, a real number as the eight bytes of its IEEE 754
  double, a flag as one byte;
- a *list* of a part is its count and then each item;
- an *option* of a part is the flag 0 for nothing, or the flag 1 and the item;
- a *record* is its fields in a fixed order;
- a *tag* is a fixed number in front of the rest.

Text is a list of bytes, UTF-8 encoded. The manifest is tagged first with the
magic number `NCAM` and then with the format version, 1, and its fields
follow in the order of the tuple above.

A part's codec is *lawful* when decoding the encoding of `a` followed by any
`rest` returns `a` and leaves `rest`, and whenever decoding a stream returns
`a` and leaves `rest`, the stream is the encoding of `a` followed by `rest`.

**Lemma 93.1.** Numbers are lawful; lists, options and records of lawful
parts, tags in front of a lawful part, and the image of a lawful part under a
bijection are lawful.

*Proof.* A number reads one field. A record reads its first field and then
the rest from what remains; lawfulness of each gives both directions, with
the streams reassociated. A list reads a count `n` and then `n` items: by
induction on `n`, reading `n` items reads back the items encoded and only
their encoding. An option reads a flag and, after 1, an item. A tag compares
one field and otherwise reads the part. A bijection maps the values read and
back. ∎

A reader reads a whole stream: it accepts the stream only if nothing is left
after the manifest.

**Theorem 93.1 (one manifest per stream).** For every manifest `m` and byte
stream `b`, a reader of format version 1 accepts `b` with result `m` if and
only if `b = E(m)`. A stream whose version field is any other number is
refused.

*Proof.* The manifest codec is a tag, a tag and a record of lawful parts, so
it is lawful by Lemma 93.1. If the whole stream reads as `m`, lawfulness says
`b = E(m)` followed by nothing; conversely `E(m)` reads back as `m` with
nothing left. A tag that differs makes the reader refuse at once. ∎

So the encoding of a manifest is unique, and any two readers that implement
the format exactly, such as the one that loads experts and the one that
reports them to a host language, agree on every stream: one accepts exactly
when the other does, with the same manifest. A change to the format changes
its version, and a reader refuses versions it does not know rather than
guessing at them. The theorem is proved for the format's model in
`lean/NCA/Execution/Manifest.lean`, where each field is one symbol. It holds
for the bytes when every count fits in four bytes, since the position of a
field in the format fixes its width; that the implementations encode and
decode as the model does is checked by round trips and by comparing the two
readers on the same bytes.

## 93.3 What a reader checks

Decoding says what the library claims; a reader then checks that the claim
can be used. A manifest is *well formed* when

1. its identity, its version and each effect are nonempty, and each type
   identifier is in canonical form (§1.2);
2. `cost` is finite and positive, and every call count is finite and not
   negative;
3. `calls` has one entry per slot, and so has `expected` when present;
4. among its entries is exactly one step: `nca_step_v1` or `nca_step_v2`
   (§20.27) for an expert without slots, `nca_step_v3` for one with slots, or
   for a learner `nca_fit_v1` together with `nca_fitted_step_v1` (§43.10);
5. the library exports every entry the manifest names.

A reader refuses a library whose manifest is not well formed, and says which
condition failed. Conditions 1 to 4 concern the bytes alone; condition 5 is
checked against the library when it is opened. A well-formed manifest's
contract is a contract in the sense of §1.2 and §20.1, so everything planned
from it rests on the same guarantees as for experts registered any other way.

## 93.4 Finding libraries in a folder

A reader that is given a folder considers each file whose name ends in a
shared-library suffix (`.so` or `.dylib`), reads its manifest and checks it
(§93.3). A library that fails is recorded with the condition it failed and the
reader goes on: one damaged library does not hide the others. Two libraries
that claim the same reference `identity@version` cannot both be meant, so the
second one read is refused as a duplicate.

The reference needs no decoding to compare. Since `E(m)` is the concatenation
`header · E(identity) · E(version) · …` of prefix-free words, two encodings
claim the same reference exactly when their prefixes up to the end of
`E(version)` are equal.

Reading a manifest opens the library. The folder's libraries are then held
open as any others are (§20.24): each is opened when it is first needed and
closed, least recently used first, once more than the stated number are open.
Finding the libraries in a folder therefore opens all of them once but keeps
no more of them open than that number.
