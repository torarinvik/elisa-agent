# 85. What to keep resident, learned in hindsight

Chapter 64.10 shows that which entries are resident bears on what a read costs and never on what it gives. This
chapter is about the cost. A rule that says what to move out may be learned, and it needs no payment to learn
from: what was read afterwards says which choice was right.

## 85.1 Reads, misses and the entry to move out

Let the reads to come be a list of addresses. Of the entries held, some are **resident**. A read of an entry
that is not resident is a **miss**, and costs a fetch. The **first miss** of a resident set is the place in the
list of the first read outside it. The **next use** of an entry is the place of its first read in the list, and
the length of the list where it is never read again.

**Proposition 85.1 (moving out one entry).** With one entry moved out of a resident set, the first miss is the
lesser of the set's first miss and the entry's next use. So of two entries, moving out the one used later puts
the first miss no earlier, and the entry whose next use is farthest puts it as late as any choice can.

Over a whole run with a fixed number of resident entries, always moving out the entry used farthest ahead has
the fewest misses of any rule (Belady 1966; Mattson and others 1970). That is not proved here; 85.1 is the step
it rests on. In Lean: `NCA.first_miss_without` and `NCA.later_used_misses_later`.

For two simultaneous limits, order the candidates once by decreasing predicted wait, breaking
ties by earliest last touch. Write their nonnegative sizes in this order as $s_1,\ldots,s_n$.
With byte budget $B$ and entry limit $E$, evict the least $k$ for which
$\sum_{i=k+1}^n s_i\le B$ and $n-k\le E$. Such a prefix exists since the empty remainder
fits. If the full list fits, zero removals suffice. Otherwise every feasible prefix must include
the first victim and the same argument applies to the tail. This proves minimality within
the chosen order, even for empty pages. It gives no optimality guarantee across orders.

## 85.2 Lessons from the log

A log of reads and writes gives, for each entry at each moment between two of its reads, how long it was until
the next. Where the log ends before the entry is read again the wait is only known to be at least what was
left, and the lesson says so. No judgement and no payment enter. A rule fitted to these lessons **foretells**,
for an entry, the wait until its next read, and the memory moves out the entry foretold to wait longest. A rule
that puts the entries in the order of their true waits moves out what 85.1 says.

For one entry, the first touch opens an interval. A later read closes one interval and opens the next.
A rewrite replaces the open interval without reporting a read. Thus a nonempty log for that entry yields
one row per read after the first touch and one final censored row, at most the number of touches.
An untouched entry yields no rows. Summing over entries gives the same bound for the whole log.
For an interval starting at $s$ with next read at $r$ beyond the log boundary $T$, $T-s\le r-s$.

For discrete training, assign each interval of duration $d$ a weight $w=\max(1,d)$.
If the weights sum to $W>0$, sample a uniform integer from $[0,W)$ and locate it in the
concatenation of the intervals of lengths $w$. The offset in the selected interval is
the elapsed time $e$. An instantaneous wait has only offset zero. Every position has
probability $1/W$, the same as choosing its interval with probability $w/W$ and then
its offset with probability $1/w$. For a prediction $y$ of the logarithmic remaining
wait, let $r=\log(1+d-e)-y$. An observed wait incurs $r^2$. A censored observation
incurs $\max(0,r)^2$ because the log gives only a lower bound.

The fixed rule this is compared with moves out the entry read longest ago. It is the rule that foretells, for
every entry, a wait equal to the time since its last read.

### Replay across byte budgets

Start empty, give each address a fixed nonnegative byte size, and let each read or write move its address to
the front of the recency order. A read checks residency before moving. After each touch, remove the oldest
resident entries until the resident bytes fit. In the total recency order of all entries seen, the resident
entries form the longest prefix whose byte sum fits. A touch can only increase the prefix bytes of entries
it passes, and leaves the prefix bytes of entries older than its old position unchanged. Thus a touch cannot
make another previously absent entry fit. This preserves the prefix invariant starting from the empty order.

A read with no earlier touch misses at every budget. Otherwise it hits exactly when the budget covers that entry and
all distinct entries touched more recently. The threshold includes the read entry's own bytes. A write can
change subsequent thresholds and contributes no read miss. This model assumes fixed sizes and no expiry,
prefetch, pending-write reads or extra headroom for eviction. Each touch trims separately. A bulk read
that trims only at the end follows a different residency transition. In Lean, `NCA.resident_prefix_iff`
relates a rank's membership in the greedy prefix to its inclusive byte threshold.

An entry budget also counts empty payloads. Taking at most that many entries
from the byte-bounded recency prefix satisfies both caps. In particular a
previously touched address of zero-based rank $r$ hits exactly when its
inclusive byte threshold fits and $r$ is strictly below the entry cap
(`NCA.bounded_resident_iff`). If the newest entry
exceeds the byte budget, the prefix is empty. In Lean,
`NCA.bounded_resident_entries`, `NCA.bounded_resident_bytes` and
`NCA.bounded_resident_oversized` prove these properties.

## 85.3 What a foretelling may turn on

A rule sees of an entry only its own past: when it was written, how often it was read, and when it was read the
last few times, all as lengths of time back from now. It sees no address, no count of entries held and no
budget. So a rule fitted at one size of history and one budget is defined, unchanged, at every other (64.9).
An entry's age since writing and its age since reading are apart: an old entry that is still read has a short
wait foretold, whatever its age.

## 85.4 Read together, fetched together

Two entries are **read together** when they are read in the same step. Count, for each entry, how often it was
read and how often with each other. On a miss of one entry, the entries read with it in at least a given share
of its reads are fetched with it, in one reading of the store. An entry may be so joined to many others, and
being joined is not symmetric. Where a fetch costs `c` whatever it brings and a partner is next read with the
entry with chance `p`, fetching the partner saves `p·c` and costs room for one entry otherwise idle with chance
`1 − p`; counts decide nothing about whether that pays, which is measured by misses and time.

What is fetched ahead is resident like any other entry and is moved out by the same rule.

## 85.5 A rule followed only while it does better

Compare a candidate and a fixed rule on two independent resident sets, called shadows.
Hold page sizes and histories in each shadow. Apply each read in order, counting a miss
before admission if a fetch is needed. A write costs no fetch. Use the same trimming
boundaries, capacity constraints, expiration and tie breaks as the corresponding rule
running alone. Under these conditions, for deterministic predictions based on the same
history, equality of states follows by induction over touches. This comparison assumes
the same external inputs. For example, prefetches triggered by the live policy may
differ from the prefetches either rule would have triggered on its own.

Let $m_t^r$ count the misses of rule $r$ on step $t$, $w$ be a positive integer window
and $f=1-1/w$. Start with $D_0^r=0$ and set
$D_{t+1}^r=fD_t^r+m_t^r$. At every decision on step $t$, use the candidate only if
$D_t^{\mathrm{candidate}}<D_t^{\mathrm{fixed}}$. All decisions within a step therefore
use the same comparison, independent of the current and later reads. Across $g$ idle
steps the counts are multiplied by $f^g$, including the case $w=1$ where a single
idle step restores a tie.

What the memory itself misses is not the lesser of the two counts: after a change of rule the resident entries
are those the other rule chose, and it takes about one filling of the memory for that to pass.
