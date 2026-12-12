# 83. Which experts to ask

Chapter 76 asks the concepts it is given in the order it is given them. With a few installed that is
enough; with a thousand, most of what is spent goes on asking those that cannot help. This chapter
orders the experts by how well each suits the situation. It states what installing one more changes,
what a poor order can and cannot spoil, what it costs to be safe while the order is still being
learned, and why learning it need not cost more as experts are added. It gives situations, experts
and scores no meaning.

## 83.1 Model

A **library** is the experts installed, in the order they came. In a **situation** some of them
**fit**: their contracts allow them to be asked. Each expert has a **key**, given when it is
installed and kept, and the situation has a **description**. The **score** of an expert is read from
the description and its key, and from nothing else: not from the other experts, nor from how many
there are. The **order of asking** is the experts that fit, those of larger score first and those of
equal score as they came.

Any way of taking the experts that fit puts them in this order if each one taken comes before every one
left behind it: of larger score, or of equal score and installed earlier. The order is unique, so a
chooser that keeps the waiting experts in a heap ordered that way asks exactly the order of asking,
whichever heap it keeps.

An expert asked either **confirms** that it can help or does not. They are asked in order until one
confirms, so a rejection widens the search by itself. The **shortlist** of `m` is the first `m`.

## 83.2 What installing an expert changes

**Proposition 83.1 (one place at most).** Installing an expert that does not fit changes nothing.
Installing one that fits leaves the others in the order they had, with the new one among them. So
each of them is asked at most one place later, and a shortlist gains only the new expert.

A library may therefore grow without any routing that worked being learned again, so long as the new
expert's key does not put it in front of the one wanted. What can go wrong is that and nothing else.

**Proposition 83.2 (reached without lessons).** A new expert that fits is on the shortlist of `m` as
soon as fewer than `m` of those that fit score as much as it does.

This asks nothing of what the order was taught with, only of the key. An order that picks from a list
fixed when it was taught has no such property: a new expert has no place in it.

## 83.3 A poor order costs asking and no more

**Proposition 83.3 (found whatever the scores).** Some expert confirms under one order exactly where
some expert confirms under any other. Where only one expert that fits would confirm, every order finds
that one.

So a learned score can be wrong everywhere and the agent still finds what the plain order finds, as
long as it may go on asking. It also says what each situation teaches. Where only one expert would
confirm, the search ends at that one under any order, and the lesson is the same as if all had been
asked: nothing has to be tried for the sake of learning. Where several would confirm and some of them
are paid less, the order decides which is heard, and the experts' own records are needed (83.6).

**Proposition 83.4 (fewer asked, fewer wrongly heard).** If at no place of the order more than a share
`α` of the situations has an expert that confirms wrongly, the share of situations in which a wrong one
is heard among the first `k` is at most `k α`.

An expert's own check is never perfect, and each one asked is another chance to be taken in. Asking a
thousand experts that each confirm wrongly once in a thousand can be wrong every time. The bound shrinks
with the number asked, but a good order need not be wrong less often. The experts it asks first are those
most like the one wanted, and those are the likeliest to confirm wrongly, so it asks fewer at a larger
`α`. It is safer only against experts that confirm wrongly whatever the situation.

## 83.4 Safe while it is learned

**Proposition 83.5 (two orders in turn).** If two orders are taken in turn, an expert whose place in
one of them is `p`, counted from nought, is asked by place `2p + 1`.

So asking by a learned order and by the plain one in turn costs at most twice the better of the two,
however bad the other. This is dear insurance once the learned order is good, and 83.3 already
bounds what a bad one costs by the number that fit. Prefer it only where an expert is dear to ask.

## 83.5 Learning the score

Let a **lesson** be a situation in which the first expert asked was not the one wanted, taken as the
difference between what would raise the score of the one wanted and what would raise the score of the
one asked.

**Proposition 83.6 (mistakes do not grow with the library).** Suppose the score is linear in what is
learned, every lesson is at most `R` long, and some setting `u` of what is learned would have given the
expert wanted a score larger by `γ` in each lesson. If each lesson is added to what is learned, there
are at most `|u|² R² / γ²` lessons.

The number of experts does not appear, nor when they were installed. This holds because what is learned
is **shared**: how to describe a situation, not how good each expert is. What a larger library can do
is shrink `γ`, by holding experts that are harder to tell apart. A score with numbers of its own for
each expert has a weaker bound, since `|u|` then grows with the library.

## 83.6 Where keys and lessons come from

An expert comes with cases it was taught or tested on. They give two things at no cost in judgements.

- **Its key.** The mean description of its own cases. A description of `n` cases strays from their mean
  by the spread of one case over the square root of `n`, so a situation that shows more cases is told
  apart more surely.
- **Lessons.** Some of an expert's own cases, shown as if they were a situation, are a situation where
  that expert is wanted. The agent can set itself as many as it likes.

What is learned in this way is a description under which each expert's cases lie near each other and
away from other experts' cases. Whether it serves experts installed afterwards is not guaranteed by
83.6, which takes `u` to separate them too. It has to be measured on experts held out.

**Records.** Where an expert confirmed and was not paid, its check was wrong. An expert that has
confirmed `c` times and been paid `p` of them is believed `(p + 1) / (c + 1)`, which is one until it has
failed. An expert's chance is multiplied by that before it is held to the threshold of 76.1, so one that
confirms whatever it is asked is soon passed over. The price is 83.3: an expert passed over is no longer
heard where it is right, so a threshold too high for how well the experts can check loses answers.

## 83.7 What is assumed and what is left open

Assumed: an expert's check of whether it can help costs about as much as asking it, so the number asked
is the cost; and a key, once given, is kept. Where the description goes on being learned, keys are made
again from the experts' kept cases, and 83.2 holds between two makings. Left open: what a shortlist
costs where describing the situation is dear beside asking an expert; how to choose among experts that
all confirm, beyond their records; and routers that call routers, for which the same order serves at
each level but the errors of the levels multiply.

In Lean 83.1 is `NCA.unfitting_changes_nothing`, `NCA.installing_keeps_order` and
`NCA.shortlist_gains_only_newest`, 83.2 `NCA.shortlisted_if_few_score_more`, 83.3
`NCA.some_confirms_iff` and `NCA.only_confirmer_found`, 83.4 `NCA.wrong_confirmations_le`, 83.5
`NCA.in_turns_soon`, and 83.6 `NCA.mistakes_bounded`. That the order of asking is the one taken by
score and then by when the experts came is `NCA.native_order_is_asking_order`.

[Theory index](../../THEORY.md)
