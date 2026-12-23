# Which samenesses between composed numbers the judgements pay for (§59).
#
# `numbers` holds `width` numbers a judgement, row by row; NaN reads as nothing. Two
# numbers split judgements three ways: both read and equal, both read and different, and
# not both read. A split tells, in each part, the bits its verdicts carry beyond the share
# of good judgements in the whole (§59.2). From the queue of parts, starting with all
# judgements, the pair whose split tells most beyond what it costs is taken, if any pays,
# and the three parts it leaves join the queue; at most `most` pairs are taken. Number n has
# size `sizes[n]`, and a pair costs `costs[s]` where its sizes add up to s.

extern log2(x: f64) -> f64

module SamenessSearch:
    public:
        def well_formed(numbers: view[f64], width: usize, good: view[u8], sizes: view[i64], costs: view[f64], taken: view[i64]) -> bool can[Abort.Panic]:
            width >= 2 and good.len > 0 and numbers.len == good.len * width and sizes.len == width and taken.len % 2 == 0 and (all size in sizes where size >= 0 and 2 * size < costs.len.i64())

        # The pairs taken, written two to a pair into `taken`; how many were taken.
        def search(numbers: view[f64], width: usize, good: view[u8], sizes: view[i64], costs: view[f64], taken: mutable view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            rows: usize = good.len
            for _ in 0..<(3 * rows + 1) |taken, queue: darray[u8] = [1 for _ in 0..<rows], head: usize = 0, count: i64 = 0| -> count:
                break if head >= queue.count or count.usize() * 2 >= taken.len
                live: darray[u8] = [queue[head + row] for row in 0..<rows]
                head <- head + rows
                # A part whose verdicts all agree, or that is empty, has nothing to split.
                one, other, gain =
                    share: f64 =
                        kept: i64 = (total + (1 if live[row] == 1 and good[row] == 1 else 0) for row in 0..<rows with total: i64 = 0)
                        kept.f64() / (total + live[row].i64() for row in 0..<rows with total: i64 = 0).f64()
                    best_pair(numbers, width, good, live[0..<rows], share, sizes, costs) if share > 0.0 and share < 1.0 else (0, 1, 0.0)
                continue if not (gain > 0.0)
                # The pair goes in the next slot, which a pair taken before leaves to be overwritten.
                taken[2 * count.usize()] <- one.i64()
                taken[2 * count.usize() + 1] <- other.i64()
                count <- count + (0 if any index in 0..<count.usize() where taken[2 * index] == one.i64() and taken[2 * index + 1] == other.i64() else 1)
                queue <- with_parts(queue, live[0..<rows], numbers, width, one, other)

    # The pair, first in row order among the best, whose split tells most beyond what it costs.
    def best_pair(numbers: view[f64], width: usize, good: view[u8], live: view[u8], share: f64, sizes: view[i64], costs: view[f64]) -> (one: usize, other: usize, gain: f64) can[Abort.Panic]:
        for one in 0..<width |best: usize = 0, partner: usize = 1, most: f64 = log2(0.0)| -> (best, partner, most):
            for other in (one + 1)..<width |best, partner, most|:
                gain: f64 = told(numbers, width, good, live, share, one, other) - costs[sizes[one] + sizes[other]]
                best <- one if gain > most else best
                partner <- other if gain > most else partner
                most <- gain if gain > most else most

    # The bits the three parts of a split tell, summed in the order same, different, unread.
    def told(numbers: view[f64], width: usize, good: view[u8], live: view[u8], share: f64, one: usize, other: usize) -> f64 can[Abort.Panic]:
        for row in 0..<good.len |counts: mutable f64[6] = []| -> bits(counts[0], counts[1], share) + bits(counts[2], counts[3], share) + bits(counts[4], counts[5], share):
            continue if live[row] == 0
            part: usize = 2 * place_of(numbers[row * width + one], numbers[row * width + other])
            counts[part + 1 - good[row].usize()] <- counts[part + 1 - good[row].usize()] + 1.0

    # What `good` and `bad` judgements tell beyond `share` (§59.2).
    def bits(good: f64, bad: f64, share: f64) -> f64:
        held: f64 = good + bad
        lean: f64 = good / held if held > 0.0 else share
        held * ((lean * log2(lean / share) if lean > 0.0 else 0.0) + ((1.0 - lean) * log2((1.0 - lean) / (1.0 - share)) if lean < 1.0 else 0.0))

    # The queue with the three parts of `live` that the pair leaves added.
    def with_parts(queue: mutable darray[u8], live: view[u8], numbers: view[f64], width: usize, one: usize, other: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
        for part in 0..<3 |queue| -> queue:
            for row in 0..<live.len |queue|:
                queue.push(1 if live[row] == 1 and place_of(numbers[row * width + one], numbers[row * width + other]) == part else 0)

    # The part two numbers put a judgement in: 0 both read and equal, 1 both read and
    # different, 2 not both read.
    def place_of(first: f64, second: f64) -> usize:
        (0 if first == second else 1) if first == first and second == second else 2
