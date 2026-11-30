# 82 (continued). Parts believed by signs

The sections of chapter 82 from 82.16 on: how the belief in a part of
[82.9](82-rules-learned-by-parts-and-exchanged.md) is made to follow the signs of the case, what a sign may
hold, how an expert's belief is shared among its answers, and how long credit is shared anew.

## 82.16 Parts believed by the signs of the case

In 82.15 a part has one share, the same in every case. But a case shows signs (the words of a
question, the marks of a figure), and a part that is right goes with some of them. Let a way be
a tuple of parts, one or more to a slot, and keep, for every sign, the credit each part earned in
the cases showing it. With credit `c` for a part, `c_s` of it in cases showing sign `s`, and the
sign shown in a share `o` of all cases, the sign's factor for the part is

    factor = (c_s + h o) / ((c + h) o),

the chance of the sign given the part over its chance at all, both drawn towards each other by a
hold `h`. A part's belief in a case is its share times the factors of the signs shown, and the
beliefs of a slot's parts are divided by their sum, with room left for a part not yet seen.

**Proposition 82.16 (a sign apart leaves belief as it was; one that goes with a part raises
it).** If a part's credit lies in the cases showing a sign in the same share as all cases do,
`c_s = c o`, the factor is one. The factor is over one exactly when `c_s > c o`.

No sign is given a meaning. A sign comes to stand with a part by the cases in which ways holding
the part gave the answer, so what is learned is which ways of answering go with which signs.
A whole way must be among the parts, as a way is at a place in 82.9: where it is only the bag of
its pieces, the many ways that give one case's answer by chance are never told apart, the known
trouble of programs learned from answers alone (Pasupat and Liang 2016; Guu et al. 2017). Such a
part starts from its pieces' shares (82.15), so that of the ways reaching an answer the one made
of what was right before is believed first.

## 82.17 A sign counts by what it decides

Multiplying the factors of every sign shown counts each as if it stood alone. A case shows many
signs that settle nothing in a slot, and each leans a little, by chance, towards parts that
happened to be right beside it; together they outweigh the one sign that settles the slot. So
within a slot a sign's factor is raised to a power `w` between nought and one, how much the sign
decides there: with `H` the spread (entropy) of the slot's parts over the cases showing the
sign, `H*` the greatest spread there could be, and `t` the credit in those cases,

    w = (1 - H / H*) · t / (t + h).

**Proposition 82.17 (what decides nothing counts for nothing).** `w` lies between nought and
one. A sign under which the slot is as open as it can be has `w = 0` and leaves every belief of
the slot as it was; a sign under which one part holds all has `w = t / (t + h)`, which rises
towards one with the cases.

Which signs to look at, and which to look past, is thereby learned slot by slot from the cases
and their answers. The power is a rule of thumb for signs that are not independent, not a
derivation; with few cases every sign has a small `w` and the learner is slower than one that
counts all signs, which it overtakes as cases come.

## 82.18 A reading held to every case of its kind

In 82.9 a case's credit is shared among the ways that gave its value, and credit is added from
case to case. That fits places whose way may differ from case to case. It does not fit cases
that come in kinds, each kind answered by one reading throughout: there a wrong reading still
gives the answer in many cases, by some part or other, and gathers credit in each. Added
credit never refutes it. Two readings that gather alike keep the order of their starts for
ever, and a reading that starts well ahead, by what other kinds credited, is not caught up in
any number of cases worth having.

So let cases come in kinds, and let a reading offer in a case parts `j`, each giving a value.
Under reading `R` keep a count `n_R(j)` of the cases of the kind in which `j` gave the answer,
and let `s(j)` be the part's start (82.15) and `h` a hold. Before case `i` the reading gives
the answer `a_i` the share

    p_i(R) = Σ_{j gives a_i} (n_R(j) + h s(j)) / Σ_j (n_R(j) + h s(j)),

the counts taken from the cases before. Belief in the reading within the kind is

    B(R) ∝ s(R) · p_1(R) · p_2(R) ⋯ p_n(R):

what the reading, with its own table of parts, gave to the whole run of answers, times its
start. One reading is held to all the cases, where 82.9 lets each case choose anew.

**Proposition 82.18 (a lead is overcome; under added credit it is kept).**
(i) A case multiplies the odds between two readings by the ratio of the shares they gave its
answer.
(ii) If one reading gives every answer a share of at most `q` and another at least `r > q`,
then whatever lead `L` the first starts with there is a number of cases after which the second
is believed more: `L qⁿ < rⁿ` for some `n`.
(iii) Under a reading, a part that gave the answer has a larger share the next time than it
had, so a reading whose parts recur foretells better with each case, and one whose parts
scatter does not.
(iv) Under 82.9, two ways that gather the same credit stand in the order of their starts
after any number of cases.

The product is the likelihood a reading gives the answers when its table is learned along the
way, the evidence for a model with a Dirichlet start (the prequential reading of Dawid 1984;
Bayesian choice among models, MacKay 1992), and the wholes compared are programs with their
own tables, as in learning programs from answers alone (Liang, Jordan and Klein 2010). A reading
is compared only with readings proposed for the same case: a case in which a reading was not
proposed says nothing of it.

## 82.19 A sign that holds a part, and a hold judged by beliefs it has not shaped

A kind of case needs no name: what its cases share is a sign (82.16), and 82.18 is then a
second thing a sign may do in a slot. Either it leans, as in 82.16 and 82.17, or it holds one
part of the slot in every case showing it. For a slot, a sign `s` and a part `k`, let `L_i(k)`
be the chance of case `i`'s answer by the ways holding `k`, the other slots as believed, and
`π` the slot's shares. Then

    E_s(k) = π(k) · Π_i L_i(k) / Σ_j π(j) L_i(j),        E_s = Σ_k E_s(k),

the product over the cases showing `s` in which `k` was proposed; where `k` was proposed and no
way holding it gave the answer the term is a small `ε`. With a chance `ρ` beforehand that a
sign holds, the chance that `s` holds is `c = ρ E_s / (1 - ρ + ρ E_s)`, and the sign's factor
for `k` is

    (1 - c) · (the factor of 82.16 raised as in 82.17) + c · E_s(k) / (π(k) E_s).

**Proposition 82.19 (a factor between leaning and holding; evidence moves the chance).** The
factor lies between the leaning factor and the held one, is the leaning factor at `c = 0`, and
`c > ρ` exactly when `E_s > 1`: a sign is taken to hold when its cases are better foretold by
one part than by the slot's shares.

A whole reading with a table of its own (82.18) is a way of two parts, the second naming the
first; the sign shared by a kind's cases then holds the reading, and the reading's lead from
another kind is overcome as in 82.18 (ii).

A hold must not be judged by beliefs it has shaped. Let a sign used by two kinds of case be
held to the part of the kind met more. In the other kind the hold leaves the right ways
nothing; if credit is shared under it, the credit goes to ways that give the answer by chance,
and those, now believed, raise `L_i` of the held part, so the cases that should end the hold
support it. So credit (82.9) is shared with every sign leaning only; holds are judged with the
other slots' holds in place and each case's own term left out, and are used to answer. A case
whose right ways are all ruled out by a hold is then the strongest case against it, where a
table shaped by the hold would pass it over. Judging holds with no hold in place at all is not
enough either: where the added credit is itself what is stuck (the lead of 82.18 (iv)), only
the holds of the other slots tell the readings apart.

A sign that holds its part in most cases but not all is taken to lean; on a wording never
met, a slot whose holding sign is absent is left to the leaning ones.

## 82.20 The learner's own numbers taken from the cases

The hold `h` of 82.15 to 82.19 need not be given. Several are offered, and each is judged by
what it foretells: of the cases a sample is drawn evenly and cut in four; each quarter in turn
is set aside and the rest taught to a learner under each hold; a hold's score on a case set
aside is the log of the belief lying on the ways that give its answer, each slot's beliefs
summing to one. The middle hold is kept unless under another the scores are greater, case by
case, by more than one standard error of the differences; of those the one furthest past its
error is taken. The choice is made anew when the cases have grown by three tenths, as in 82.14.

The score is the held-out likelihood by which a smoothing weight is commonly set (Stone 1974).
A hold chosen as the best on one split varies much from sample to sample while the cases are
few; all folds in turn and the margin of one standard error (Breiman et al. 1984) keep the
choice still where the cases do not speak.

The chance `ρ` beforehand that a sign holds a part (82.19) is a mixing share and may be taken
as one: after each round, the share of the signs met, slot by slot, found to hold a part, with
one sign counted either way,

    ρ = (Σ c + 1) / (n + 2),

the sum over the `n` pairs of a slot and a sign of the chance `c` of 82.19.

**Proposition 82.20.** `ρ` so taken lies strictly between nought and one.

While few signs have been found to hold, a `ρ` so taken is low and delays the very holds that
would raise it; an even chance is the start to prefer with few cases. What is given still:
the holds offered, the size of the sample, and the number of rounds, which bound the work; a
learner with fewer cases than a handful keeps the middle hold.

## 82.21 A part counted under its context

In 82.18 a reading foretells by a table of its own, and 82.19 writes that table as parts of a
second slot naming the reading. If those parts are credited as all parts are (82.9), by the
share of the ways holding them, a reading's table is filled only as far as the reading is
believed. Where one family of readings is many times the more numerous it takes the credit by
number, its pieces then start each of its readings ahead (82.18 (iv)), and a true reading of
the smaller family is left with an empty table: the evidence by which it would be found
(82.19) is the belief in parts that are never credited.

So a part may be counted under a context, named by the caller: for the parts of a table, the
reading and the outcome it gave. In a case, with `g` the belief of a right way and `G` the
sum of `g` over the right ways of the same context, the part's count grows by `g / G`, and its
belief in a case is

    (n - own + h s) / (N - own + h),

`n` its count, `N` the context's, `own` what the case at hand added, `s` its start. No sign
bears on such a part; the signs bear on what it stands under.

**Proposition 82.21 (counted whatever the belief).** Multiply the beliefs of all ways of one
context by any positive factor: the counts under that context do not change. So how well a
reading foretold (82.18) does not hang on how much the reading was believed while it was
counted, and a reading never believed has a full table when a hold comes to judge it.

The price is at the very start: a table counted from nothing foretells little until an
outcome recurs, where credit shared across readings gave a first lean. And a context is the
caller's: a table counted under a reading is one table for every kind of case the reading is
proposed in, so a reading whose outcomes say one thing in one kind of case and another in the
next should be given a context that tells them apart.

## 82.22 An expert's belief shared among its answers

In 82.9 a way is believed by the product of its parts' beliefs, and the ways proposed in a
case were summed as they stand. But the ways of a case are not each a rival of every other.
Some of a way's parts say who answers (a reading of what was met: its leading parts), the
others say what that reader answers. The ways with the same leading parts are one
**expert**: one reader, written once for each answer it does not rule out. Summed as they
stand, an expert written into the ways of every answer is among the right ways of every
case, whatever the answer; where credit is shared by belief (82.9) it takes its share each
time, and comes to be believed for telling nothing. And the answers it is written for are
together believed several times what it is.

So an expert `e` is believed by the product `b(e)` of its leading parts' beliefs, and has
that much to give, however many ways it is written into. It gives it to its ways in
proportion to their other parts. Within the expert, a part held by the ways of `k`
different answers gives each of those ways `b / k` of its belief; a way's weight is the
product of those shares, and the way is believed by its share of the expert:

    s(w) = Π b(p) / k(p),   over the parts p of w that do not lead,
    g(w) = b(e) s(w) / Σ s(w'),   the sum over the ways w' of e.

The belief behind an answer is the sum of `g` over the ways giving it: a mixture, each
expert weighing in with its belief and its own shares of the answers. The same beliefs are
used wherever the ways of a case are weighed: in sharing its credit, in what a held part
foretold (82.18; for a part that does not lead see (v)), and in answering. Which parts lead is the caller's to say. Where it says
nothing every part leads: an expert is then one way, and all that is shared is a way
offered for several answers.

**Proposition 82.22.** (i) The ways of an expert are together believed its belief,
whatever their number. (ii) An expert with `m` ways of one weight for each of `k` answers
gives every answer `b / k`, whatever `m`: offered for every answer alike it favours none,
and by number it gains nothing. (iii) Within an expert where every answer has one way, and
the way of one answer holds a part of belief `c` while the ways of the other answers hold
together a part of belief `1 - c`, the expert's share on the one answer is `c`: the part's
belief is the chance that the answer holding it is right, which is what its share of the
credit (82.15) counts. (iv) Of two experts equally believed, one giving the right answer
the share `u` of its belief and the other the share `v`, the first takes `u / (u + v)` of
the case's credit: an expert offered for both of two answers alike takes a third where one
that gave the right answer alone takes two thirds.

(v) In 82.18 a held part is judged by how much likelier it made each answer: by the belief
on the right ways were the part sure. For a part that leads that is the ways' belief over
the part's own, an expert's belief being a product over its leading parts. For a part `q`
that does not lead it is not. Were `q` sure, the ways of an expert holding another part of
its slot would be believed nothing, and the expert's belief would be shared among its ways
holding `q`, by their other parts:

    f(w, q) = b(e) s_q(w) / Σ s_q(w'),   the sum over the ways w' of e holding q,

where `s_q` is `s` with the factor `b(q)` left out. So `f` does not turn on the belief in
`q`, and it is at most `b(e)`. The way's belief over the part's, `g(w) / b(q)`, is neither:
where every way of an expert holds `q`, `b(q)` cancels from `g(w)`, and `g(w) / b(q)` passes
any bound as `b(q)` falls. A sign that had come to hold one part of a slot then drove its
rival's belief towards nothing, the rival was foretold without bound by every expert all
of whose ways hold it, and the hold changed sides with every round.

By (iii) the shares of 82.15 need no other mending: a mark that one answer in five carries
and that is the right answer's twice in five is believed 2/5 against 3/5 for its absence,
and within an expert, 2/5 against 3/20 for each answer without it. By (iv) and 82.9 an
expert that tells is believed more with every case over one that is offered for every
answer; counting how many ways hold a part gives neither: counted by ways, experts that
agree are charged for agreeing, and counted by answers, a part that says nothing is still
credited once for every expert it is written with.

Summing the unnormed products of the ways is the fault known as label bias in models
normalised one step at a time (Bottou 1991; Lafferty, McCallum and Pereira 2001): what is
offered more ways on is believed more, whatever it says. The mending here is the mixture
of experts (Jacobs, Jordan, Nowlan and Hinton 1991): each expert a distribution over the
answers, weighed by its belief, and credited by what it gave the answer that came. An
expert that gives no answer in a case is, as a predictor that specialises and is asleep
(Freund, Schapire, Singer and Warmuth 1997), neither paid nor charged.

What is not mended: a part's pieces (82.15) are still credited by the credit of the parts
made of them, so a piece shared by many parts starts each of them ahead by their number.
A part that does not lead is believed by one share in every expert (82.15), so what the
other parts of one expert were found to be worth is believed of the next: that is how a
new expert starts ahead, and it is wrong where two experts use one such part differently.
A part that does not lead and is held by every way of an expert tells nothing there, and
by (v) is foretold nothing by it, yet takes its share of that expert's credit: where such
experts are more with one part of a slot than with another, the shares lean to it.
To weigh a case anew the ways of every expert that held a right way are kept, the wrong
ones too: as many times the right ways as answers are offered.

## 82.23 Rounds kept while the cases are foretold better

Credit is kept case by case and part by part: a part is among the right ways of a case
whenever some way holding it gave the answer, whoever its companions were there, and
nothing asks that they be the same companions in the next case. Yet the rounds of 82.9
find a reading that holds across cases. Where every joining of the parts proposed is a
way and the beliefs of a slot sum to one, sharing a case's credit among its right ways by
their belief and believing each part by its share of the credit is the climbing of one
quantity, the chance that readings drawn afresh for each case, part by part from the
shares, give the cases' answers (Dempster, Laird and Rubin 1977). That chance is greatest,
at one, where a reading right in every case holds all the belief. A part right only beside
companions that are themselves losing belief loses its credit with them, round by round.

What the rounds do not do is arrive in a number of rounds fixed beforehand.

**Proposition 82.23.** In one slot let a part be right in all `n` cases and a rival in
`m` of them, a case where both are right splitting its credit by their shares. (i) A
round leaves the rival `m / n` of its share. (ii) So `k` rounds leave it `(m / n)^k`.
(iii) Whatever number of rounds is fixed, and whatever share short of the rival's first
it is to be brought under, there is a rate `m / n < 1` at which that many rounds leave it
more. (iv) Once a round moves the rival by no more than `t`, no more than
`t n / (n - m)` of it is left. (v) Where the rival starts from `a` held at `h` cases
(82.15) and the starts of the slot sum to `A`, the rounds rest with the rival's credit at
`m h a / (n - m + h A)`: its start is kept, multiplied by nearly the odds `m / (n - m)`
that it is right where the other is. (vi) A round that takes share from a rival makes
every case the rival fails likelier, the chance of such a case being what the rival does
not hold. (vii) A rival right in every case, `m = n`, is left by a round exactly where it
was.

The rate `m / n` is the share of the cases in which the two parts are not told apart: the
fraction of the information that is missing, which sets the pace of such rounds in general
(Dempster, Laird and Rubin 1977) and differs from part to part (Meng and Rubin 1994). A
rival right in nineteen cases of twenty keeps two thirds of its share through eight
rounds. With several slots the rival is a reading whose parts are each right beside the
others, and a hold (82.18) judged on beliefs half way up takes that reading for the one
the sign holds.

So the rounds cannot simply be counted. Nor can they simply be gone on with until
nothing moves, and (vii) says why. Between two readings the cases do not tell apart, the
cases move nothing; the start (82.15) is all there is to choose by. But the beliefs credit
is shared by are not the shares alone: a sign leans by credit it has itself helped to
place (82.16), to the measure of what it decides (82.17), and a part starts from the
credit of other parts made of its pieces. With these the rounds climb no one quantity,
and where the cases are silent they move the credit all the same, away from the start and
for no reason the cases give.

By (vi) the two are told apart by the cases themselves. Rounds that are taking share
from a rival which fails somewhere make the answers of the cases held likelier; rounds
that only drift do not. So `rounds` rounds are shared as before, and stand. Where shares
are then still moving, the learner looks further: a later round is kept if, for it, the
answers of the cases held are foretold better than for the round before; the looking
ends at the first round that is not kept, when the shares move by no more than `settled`,
or at `most` rounds, and the learner is left as the last round kept left it. A round
that foretells worse is one in which a hold changed: what follows it is no longer the
same reading carried further but another, and the best of a sequence that wanders between
readings is chosen by chance among those the cases do not tell apart. How well a case
is foretold is the share of belief that lies, among all the ways proposed for it, on
those that gave its answer, which is what answering goes by; it is taken over at most
`sample` of the cases.

What is not mended: a round is paid for before it is known whether it is kept. A rival
left behind only past a round that foretells worse is not left behind. The
measure is of the cases held, not of cases set aside, so a round that only fits them
closer is kept as readily as one that finds the reading. The hold among several (82.20)
is still chosen by learners of `rounds` rounds. And the hold of a sign may form in the
first rounds, before the cases showing it have credited parts of their own, and live on
by the leave-one-out of 82.19: sharing all the credit first and judging the holds after
loses it, because a case's own credit is not left out of the shares that foretell that
case. The order of the rounds carries what that leave-one-out lacks.
