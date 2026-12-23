include "estimation/similarity.elisa"
include "estimation/softmax.elisa"

include "../abi/numeric_wire.elisa"

# Each observation asks its experts in the order their keys give (§83.1): the
# likeliest for its cost first, until one is believed enough. A router asked
# leads to the experts of another group in the situation it writes, and they
# wait among the others at no more than the router's own chance (§84.2).
struct Routing:
    input_type: i64
    output_type: i64
    budget: i64
    # A cap on what one observation may spend, or -1 for none.
    step_budget: i64
    confidence: f64
    capacity: i64
    # The most bytes a router may write for the situation it leads to.
    situation_capacity: i64
    sharpness: f64
    width: i64
    # The most experts of one group offered in one situation, or -1 for all.
    offered: i64

# The host's step for the experts that have no library (§93.5). It is given the expert's index, then
# what a library's `nca_step_v1` is given: the input, the answer before, room for the answer and a
# place for the confidence, and it returns what that step would.
struct Host:
    step: fn(i64, view[u8], view[u8], mutable view[u8], mutable view[f64]) -> i64

extend Native:
    private:
        struct RoutedExpert:
            # Empty for an expert the host steps.
            library: cstr
            input_type: i64
            output_type: i64
            cost: i64
            group: i64
            # The group a router leads to, or -1 for an expert that answers.
            leads_to: i64
            hosted: bool

        const RoutedColumns: usize = 6

        # Libraries are NUL-terminated paths laid end to end, an empty one for an expert the host
        # steps. Each expert has six columns: the end of its path, its input and output types, its
        # cost, its group and the group it leads to.
        def routed_experts(paths: view[u8], columns: view[i64]) -> darray[RoutedExpert] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if columns.len % RoutedColumns != 0
            for row in 0..<(columns.len / RoutedColumns) |first: mutable i64 = 0, experts: mutable darray[RoutedExpert] = []| -> experts:
                first <- |experts|
                    row_columns: view[i64] = columns[RoutedColumns * row:RoutedColumns * (row + 1)]
                    limit: i64 = row_columns[0]
                    raise EpisodeError.InvalidContract if:
                        limit <= first or limit.usize() > paths.len or paths[limit - 1] != 0 or (paths[first] == 0 and limit > first + 1)
                        row_columns[3] <= 0 or row_columns[4] < 0 or row_columns[5] < -1
                    expert: RoutedExpert =
                        library: cstr = (&paths[first]).cast[cstr] can Unsafe.PointerCast
                        RoutedExpert{library: library, input_type: row_columns[1], output_type: row_columns[2], cost: row_columns[3], group: row_columns[4], leads_to: row_columns[5], hosted: limit == first + 1}
                    experts.push(expert)
                    limit

        # An expert of a group fits a situation of its input type; one that answers must also give
        # the type asked for.
        def fits(expert: RoutedExpert, group: i64, situation_type: i64, output_type: i64) -> bool:
            expert.group == group and expert.input_type == situation_type and (expert.leads_to >= 0 or expert.output_type == output_type)

        struct Urgent:
            urgency: f64
            index: i64

        # Ties keep the earlier index, as a stable sort by urgency would.
        def ahead(left: Urgent, right: Urgent) -> bool:
            left.urgency > right.urgency or (left.urgency == right.urgency and left.index < right.index)

        # Restore the queue order below `start` among the first `size` entries.
        def sift(queue: mutable view[Urgent], start: usize, size: usize) -> void can[Abort.Panic]:
            requires start < size and size <= queue.len
            _ =
                while child < size |queue, place: mutable usize = start, child: mutable usize = 2 * start + 1| -> place:
                    larger: usize = child + 1 if child + 1 < size and ahead(queue[child + 1], queue[child]) else child
                    break if not ahead(queue[larger], queue[place])
                    moved: Urgent = queue[place]
                    queue[place] <- queue[larger]
                    queue[larger] <- moved
                    place <- larger
                    child <- 2 * larger + 1

        # Move an entry added at `start` up to where the queue order puts it.
        def rise(queue: mutable view[Urgent], start: usize) -> void can[Abort.Panic]:
            requires start < queue.len
            _ =
                while place > 0 and ahead(queue[place], queue[(place - 1) / 2]) |queue, place: mutable usize = start| -> place:
                    parent: usize = (place - 1) / 2
                    moved: Urgent = queue[place]
                    queue[place] <- queue[parent]
                    queue[parent] <- moved
                    place <- parent

        # Remove the first entry of a queue, keeping the rest in queue order.
        def remove_first(queue: lmut darray[Urgent]) -> void can[Abort.Panic, Memory.Allocate]:
            requires queue.count > 0
            queue[0] <- queue[queue.count - 1]
            queue <- queue.resize(queue.count - 1)
            if queue.count > 0:
                sift(queue[0:queue.count], 0, queue.count)

        def heapify(queue: mutable view[Urgent], size: usize) -> void can[Abort.Panic]:
            requires size <= queue.len
            for step in 0..<(size / 2) |queue|:
                sift(queue, size / 2 - 1 - step, size)

        def finite(value: f64) -> bool:
            value - value == 0.0

        # The keys of all experts, each as wide as a description, with the expert owning each, its
        # length, and which experts have any.
        struct Keyring:
            keys: view[f64]
            owners: view[i64]
            norms: view[f64]
            keyed: view[bool]
            sharpness: f64

        @inline(always)
        def key_similarity(keyring: Keyring, row: usize, description: view[f64], length: f64) -> f64 can[Abort.Panic]:
            key =
                first = row * description.len
                keyring.keys[first:first + description.len]
            assert(key.len == description.len)
            Similarity::cosine(key, description, keyring.norms[row], length) can Abort.Panic

        # The chance of each expert that fits: exp(sharpness (cos − 1)) summed over its keys, and
        # exp(−2 sharpness) for one without a key, over the same for all that fit (§83.1).
        # False, with the chances untouched, when the keyring or the chances do not fit the experts.
        def weigh(experts: darray[RoutedExpert]&, keyring: Keyring, group: i64, situation_type: i64, output_type: i64, description: view[f64], chances: mutable view[f64]) -> bool can[Abort.Panic]:
            return false if chances.len != experts.count or keyring.keyed.len != experts.count or keyring.norms.len != keyring.owners.len
            return false if description.len == 0 or keyring.keys.len % description.len != 0 or keyring.keys.len / description.len != keyring.owners.len
            _ = |chances|
                length = Similarity::norm_hint(description)
                # With cosines in [-1, 1], exp(-700) is still normal. Above
                # that range use the best eligible score as the common shift.
                shift =
                    if keyring.sharpness <= 350.0:
                        1.0
                    else:
                        for row, owner in keyring.owners.enumerate() |best: f64 = -1.0| -> best:
                            if fits(experts[owner], group, situation_type, output_type):
                                score = key_similarity(keyring, row, description, length) can Abort.Panic
                                best <- score if score > best else best
                _ = |chances|
                    unkeyed = Softmax::weight(-1.0, shift, keyring.sharpness)
                    for index, expert in experts.enumerate() |chances|:
                        chances[index] <- unkeyed if fits(expert, group, situation_type, output_type) and not keyring.keyed[index] else 0.0
                for row, owner in keyring.owners.enumerate() |chances|:
                    if fits(experts[owner], group, situation_type, output_type):
                        score = key_similarity(keyring, row, description, length) can Abort.Panic
                        chances[owner] += Softmax::weight(score, shift, keyring.sharpness)
            _ = |chances|
                total =
                    for chance in chances |total: f64 = 0.0| -> total:
                        total += chance
                if total > 0.0:
                    for index in 0..<chances.len |chances|:
                        chances[index] <- chances[index] / total
            true

        # What a router led to, or the observation itself: the chance of getting there, the type and
        # bytes of the situation, the group asked there, and the span of its ranked offers still to be asked.
        struct Branch:
            chance: f64
            situation_type: i64
            # A span of the search's situations, or the observation where `start` is -1.
            start: i64
            length: i64
            group: i64
            next: mutable i64
            stop: i64
            # The proposal waiting for the first offer to be asked, or -1.
            proposal: mutable i64
            # The last expert asked out of its turn on the way here, or -1.
            credit: i64

        # What one observation's search has spent and found so far.
        struct Progress:
            cost: mutable i64
            calls: mutable i64
            # The last expert asked, or -1 for none.
            choice: mutable i64
            # The length of the answer accepted, or 0 for none.
            length: mutable i64
            # The credit of the answer accepted.
            credit: mutable i64
            failure: mutable Failure

        # One observation's search, its storage reused from one observation to the next.
        struct Search:
            # Branch heads by urgency; an entry's index is the turn it was added in.
            queue: mutable darray[Urgent]
            turns: mutable darray[i64]
            branches: mutable darray[Branch]
            offers: mutable darray[i64]
            chances: mutable darray[f64]
            situations: mutable darray[u8]
            ranking: mutable darray[Urgent]
            # A group's experts in the order of asking, before offers are capped.
            order: mutable darray[i64]
            weights: mutable darray[f64]
            description: mutable darray[u8]
            values: mutable darray[f64]
            progress: mutable Progress
            promotions: mutable Promotions
            # What exploring has learned so far in the batch.
            explorer: mutable Explorer

        def search_for(experts: darray[RoutedExpert]&, routing: Routing, exploration: Exploration) -> Search can[Memory.Allocate, Abort.Panic]:
            Search{queue: [], turns: [], branches: [], offers: [], chances: [], situations: [], ranking: [Urgent{urgency: 0.0, index: 0} for _ in experts], order: [], weights: [0.0 for _ in experts], description: [0 for _ in 0..<(8 * routing.width)], values: [0.0 for _ in 0..<routing.width], progress: fresh_progress(), promotions: Promotions{proposals: [], shares: [], explored: [], credits: [], asked: []}, explorer: explorer_for(exploration)}

        def fresh_progress() -> Progress:
            Progress{cost: 0, calls: 0, choice: -1, length: 0, credit: -1, failure: Failure.None}

        # Let a branch wait for its next offer at its own chance times the offer's, for the offer's cost.
        def enqueue(search: lmut Search, experts: darray[RoutedExpert]&, branch: i64) -> void can[Memory.Allocate, Abort.Panic]:
            search.queue <- |search|
                entry: Urgent =
                    head: Branch = search.branches[branch]
                    Urgent{urgency: head.chance * search.chances[head.next] / experts[search.offers[head.next]].cost.f64(), index: search.turns.count.i64()}
                search.queue.push(entry)
            search.turns <- search.turns.push(branch)
            waiting: mutable view[Urgent] = search.queue[0:search.queue.count]
            if waiting.len > 0:
                rise(waiting, waiting.len - 1)

        # Read one binary64 for each value; false where the bytes do not hold exactly that many
        # or one of them is not finite.
        def decoded(bytes: view[u8], values: mutable view[f64]) -> bool can[Abort.Panic]:
            return false if bytes.len % 8 != 0 or bytes.len / 8 != values.len
            for place in 0..<values.len |values, described: mutable bool = true| -> described:
                values[place] <- Binary64::little_endian(bytes[8 * place:8 * place + 8])
                described <- described and finite(values[place])

        @inline(always)
        def valid_reply(reply: Reply) -> bool:
            reply.length >= 0 and reply.confidence >= 0.0 and reply.confidence <= 1.0

        # Describe a situation, rank the experts of the branch's group that fit it, likeliest for their
        # cost first, let an exploring group put one of them first, and let the first `offered` of them
        # wait as a new branch.
        def lead(search: lmut Search, experts: darray[RoutedExpert]&, describer: ExpertStep, keyring: Keyring, routing: Routing, exploration: Exploration, observation: view[u8], branch: Branch) -> void can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            # A description must fill its width with finite numbers.
            described: bool =
                width: usize = search.description.count
                filled: bool =
                    situation: view[u8] = observation if branch.start < 0 else search.situations[branch.start:branch.start + branch.length]
                    if width == 0 or situation.len == 0:
                        false
                    else:
                        reply: Reply = invoke(describer, situation[0:0], situation, search.description[0:width], 0, width, 0, 0)
                        valid_reply(reply) and reply.length == width.i64()
                filled and decoded(search.description[0:width], search.values[0:search.values.count])
            if described and weigh(experts, keyring, branch.group, branch.situation_type, routing.output_type, search.values[0:search.values.count], search.weights[0:search.weights.count]):
                first: i64 = search.offers.count.i64()
                proposals: i64 = search.promotions.proposals.count.i64()
                search <- rank(search, experts, routing, exploration, branch)
                for index in search.order |search|:
                    search.offers <- search.offers.push(index)
                    search.chances <- search.chances.push(search.weights[index])
                if search.order.count > 0:
                    search.branches <- search.branches.push(Branch{chance: branch.chance, situation_type: branch.situation_type, start: branch.start, length: branch.length, group: branch.group, next: first, stop: first + search.order.count.i64(), proposal: proposals if search.promotions.proposals.count.i64() > proposals else -1, credit: branch.credit})
                    search <- enqueue(search, experts, search.branches.count.i64() - 1)
            else:
                search.progress.failure <- Failure.InvalidResponse

        # The most experts of a group offered in a situation where `waiting` fit it.
        def capped(routing: Routing, waiting: usize) -> usize:
            ensure result <= waiting
            waiting if routing.offered < 0 or routing.offered.usize() > waiting else routing.offered.usize()

        # List in `ranking` the experts of the branch's group that fit its situation, each with its
        # chance for its cost, and count them; none where the ranking or the weights do not fit the experts.
        def listed(ranking: mutable view[Urgent], experts: darray[RoutedExpert]&, weights: view[f64], routing: Routing, branch: Branch) -> usize can[Abort.Panic]:
            ensure result <= ranking.len
            return 0 if ranking.len != experts.count or weights.len != experts.count
            for index, expert in experts.enumerate() |ranking, waiting: mutable usize = 0| -> waiting:
                invariant waiting <= index and waiting <= ranking.len
                if fits(expert, branch.group, branch.situation_type, routing.output_type):
                    ranking[waiting] <- Urgent{urgency: weights[index] / expert.cost.f64(), index: index.i64()}
                    waiting += 1

        # Heap the experts that fit, likeliest for their cost first, and count them.
        def heaped(ranking: mutable view[Urgent], experts: darray[RoutedExpert]&, weights: view[f64], routing: Routing, branch: Branch) -> usize can[Abort.Panic]:
            ensure result <= ranking.len
            waiting: usize = listed(ranking, experts, weights, routing, branch)
            heapify(ranking, waiting)
            waiting

        # Take the first of a heap of `size` entries and restore the heap over the rest.
        def take_first(ranking: mutable view[Urgent], size: usize) -> i64 can[Abort.Panic]:
            requires size > 0 and size <= ranking.len
            first: i64 = ranking[0].index
            ranking[0] <- ranking[size - 1]
            if size > 1:
                sift(ranking, 0, size - 1)
            first

        # Append to `order` the first `taken` of a heap of `size` entries, likeliest for their cost first.
        def drained(order: mutable darray[i64], ranking: mutable view[Urgent], size: usize, taken: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires taken <= size and size <= ranking.len
            for step in 0..<taken |ranking, order| -> order:
                order <- order.push(take_first(ranking, size - step))

        # Rank the experts of the branch's group that fit its situation, likeliest for their cost first,
        # let an exploring group put one of them first, and keep in `order` those offered.
        def rank(search: lmut Search, experts: darray[RoutedExpert]&, routing: Routing, exploration: Exploration, branch: Branch) -> void can[Memory.Allocate, Abort.Panic]:
            search.order <- search.order.clear()
            waiting: usize = heaped(search.ranking[0:search.ranking.count], experts, search.weights[0:search.weights.count], routing, branch)
            exploring: i64 = exploring_of(exploration, branch.group)
            # Exploring weighs the whole order, so all of it is ranked.
            search.order <- |search|
                taken: usize = waiting if exploring >= 0 and waiting >= 2 else capped(routing, waiting)
                drained(search.order, search.ranking[0:search.ranking.count], waiting, taken)
            if exploring >= 0 and waiting >= 2:
                search <- propose(search, experts, exploration, exploring, waiting)
                search.order <- search.order.resize(capped(routing, waiting))

        # Move the entry at `place` to the front, the ones before it one place on; a place past
        # the end names no entry and moves none.
        def to_front(order: lmut darray[i64], place: usize) -> void can[Abort.Panic]:
            return if place >= order.count
            for position in 0..<(place + 1) |order, carried: mutable i64 = order[place]|:
                swapped: i64 = order[position]
                order[position] <- carried
                carried <- swapped

        # Weigh what asking each expert of the order first would give up against the signals' bonus, and
        # put the one taken first (§87.5); its proposal becomes the search's last.
        def propose(search: lmut Search, experts: darray[RoutedExpert]&, exploration: Exploration, exploring: i64, size: usize) -> void can[Memory.Allocate, Abort.Panic]:
            # Fewer than two ranked leave nothing to weigh.
            return if size < 2 or size > search.order.count
            # The first of the greatest worth, and the greatest worth and bonus, the greater worth among ties.
            top, top_place, best_worth, best_place =
                for place, index in search.order[0:size].enumerate() |chance_ahead: mutable f64 = 0.0, cost_ahead: mutable f64 = 0.0, top: mutable f64 = 0.0, top_place: mutable usize = 0, best: mutable f64 = 0.0, best_worth: mutable f64 = 0.0, best_place: mutable usize = 0| -> (top, top_place, best_worth, best_place):
                    chance: f64 = search.weights[index]
                    cost: f64 = experts[index].cost.f64()
                    top, top_place, best, best_worth, best_place <-
                        worth: f64 = lesser(chance * cost_ahead - cost * chance_ahead, 0.0)
                        score: f64 = worth + bonus(exploration, search.explorer, exploring, index.usize())
                        higher: bool = place == 0 or worth > top
                        better: bool = place == 0 or score > best or (score == best and worth > best_worth)
                        (worth if higher else top, place if higher else top_place, score if better else best, worth if better else best_worth, place if better else best_place)
                    chance_ahead, cost_ahead <- (chance_ahead + chance, cost_ahead + cost)
            # Each signal's share of the best's bonus.
            _ = |search|
                expert: usize = search.order[best_place].usize()
                total: f64 = bonus(exploration, search.explorer, exploring, expert)
                for signal in 0..<exploration.kinds.len |search|:
                    search.promotions.shares <- search.promotions.shares.push(part(exploration, search.explorer, exploring, signal, expert) / total if total > 0.0 else 0.0)
            proposal: Proposal =
                # Where the allowance cannot cover the best, the first of the greatest worth is taken at no cost.
                place, worth = (top_place, top) if top - best_worth > grown(search.explorer, exploration, exploring) else (best_place, best_worth)
                saved: f64 =
                    for index in search.order[0:place] |saved: mutable f64 = 0.0| -> saved:
                        saved += experts[index].cost.f64()
                Proposal{exploring: exploring, worth: worth, gap: top - worth, saved: saved, cost: experts[search.order[place]].cost.f64(), place: place.i64(), shares: search.promotions.shares.count.i64() - exploration.kinds.len.i64()}
            search.order <- to_front(search.order, proposal.place.usize())
            search.promotions.proposals <- search.promotions.proposals.push(proposal)

        struct Asking:
            loaded: darray[ExpertStep?]
            describer: ExpertStep

    public:
        # A missing host returns null. A failed step returns a negative length.
        effect HostStep:
            def step(index: i64, message: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable view[f64]) -> i64?

    private:
        handler static LibrariesOnly() for HostStep:
            def step(index: i64, message: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable view[f64]) -> i64?:
                null

        handler static Hosted(host: Host) for HostStep:
            def step(index: i64, message: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable view[f64]) -> i64?:
                host.step(index, message, previous, output, confidence)

        # Step an expert with the host, as `invoke` steps a library.
        def stepped(index: i64, carry: view[u8], message: view[u8], storage: mutable view[u8], offset: usize, capacity: usize, prior: usize, prior_length: usize) -> Reply? can[Abort.Panic, HostStep]:
            requires message.len > 0
            requires capacity > 0
            requires offset <= storage.len and capacity <= storage.len - offset
            requires prior <= offset and prior_length <= offset - prior
            chance: mutable f64[1] = []
            length: i64 = get HostStep.step(index, message, storage[prior:prior + prior_length] if prior_length > 0 else carry, storage[offset:offset + capacity], chance[0:1]) else return null
            Reply{length: length if length >= 0 and length.usize() <= capacity else -1, confidence: chance[0]}

        # The reply of expert `index`, stepped by its library or the host, or nothing where neither is there.
        def reply_of(asking: Asking&, expert: RoutedExpert, index: i64, carry: view[u8], message: view[u8], storage: mutable view[u8], offset: usize, capacity: usize, prior: usize, prior_length: usize) -> Reply? can[HostStep, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires message.len > 0
            requires capacity > 0
            requires offset <= storage.len and capacity <= storage.len - offset
            requires prior <= offset and prior_length <= offset - prior
            if expert.hosted:
                return stepped(index, carry, message, storage, offset, capacity, prior, prior_length)
            elif asking.loaded[index] is library:
                return invoke(library, carry, message, storage, offset, capacity, prior, prior_length)
            null

        def emptied(search: lmut Search) -> void can[Memory.Allocate]:
            search.queue <- search.queue.clear()
            search.turns <- search.turns.clear()
            search.branches <- search.branches.clear()
            search.offers <- search.offers.clear()
            search.chances <- search.chances.clear()
            search.situations <- search.situations.clear()
            search.promotions.proposals <- search.promotions.proposals.clear()
            search.promotions.shares <- search.promotions.shares.clear()
            search.promotions.explored <- search.promotions.explored.clear()
            search.promotions.credits <- search.promotions.credits.clear()
            search.promotions.asked <- search.promotions.asked.clear()
            search.progress <- fresh_progress()

        # Grow the allowance and pay the gap of a branch's proposal as its first offer is asked, and give
        # the credit of the way to the expert asked.
        def admit(search: lmut Search, exploration: Exploration, branch: Branch) -> void can[Memory.Allocate, Abort.Panic]:
            if branch.proposal >= 0:
                proposal: Proposal = search.promotions.proposals[branch.proposal]
                search.explorer <- commit(search.explorer, exploration, proposal)
                if proposal.place > 0:
                    search.promotions.explored <- search.promotions.explored.push(branch.proposal)
                    search.promotions.credits <- search.promotions.credits.push(Credit{explored: search.promotions.explored.count.i64() - 1, parent: branch.credit})

        # Ask the waiting experts, likeliest for their cost first, following where routers lead, until
        # one is believed enough, none waits, or the next would pass a budget.
        def search_observation(search: lmut Search, asking: mutable Asking, experts: darray[RoutedExpert]&, keyring: Keyring, counts: view[i64], rewards: view[f64], routing: Routing, exploration: Exploration, remaining: i64, observation: view[u8], previous: usize, previous_length: usize, offset: usize, output: mutable view[u8], routed: mutable view[u8]) -> void can[HostStep, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            search <- emptied(search)
            # An observation needs bytes, room for a routed situation and its own window of the output.
            if observation.len == 0 or routed.len == 0 or routing.capacity <= 0 or offset > output.len or routing.capacity.usize() > output.len - offset or previous > offset or previous_length > offset - previous:
                search.progress.failure <- Failure.InvalidObservation
                return
            search <- lead(search, experts, asking.describer, keyring, routing, exploration, observation, Branch{chance: 1.0, situation_type: routing.input_type, start: -1, length: observation.len.i64(), group: 0, next: 0, stop: 0, proposal: -1, credit: -1})
            while search.queue.count > 0 and search.progress.failure == Failure.None |search, asking, output, routed|:
                branch_index: i64 = |search|
                    head: i64 = search.turns[search.queue[0].index]
                    search.queue <- remove_first(search.queue)
                    head
                branch: Branch = search.branches[branch_index]
                if branch.proposal >= 0 and not covers(search.explorer, exploration, search.promotions.proposals[branch.proposal]):
                    # Another branch spent a shared allowance while this one waited, so its offers are ranked anew.
                    search <- lead(search, experts, asking.describer, keyring, routing, exploration, observation, branch)
                else:
                    # The branch waits again for its next offer, if any.
                    search.branches[branch_index].proposal <- -1
                    search.branches[branch_index].next <- branch.next + 1
                    if branch.next + 1 < branch.stop:
                        search <- enqueue(search, experts, branch_index)
                    index: i64 = search.offers[branch.next]
                    expert: RoutedExpert = experts[index]
                    cost: i64 = search.progress.cost
                    break if expert.cost > remaining - cost or (routing.step_budget >= 0 and expert.cost > routing.step_budget - cost)
                    credit: i64 = |search|
                        search <- admit(search, exploration, branch)
                        search.promotions.credits.count.i64() - 1 if branch.proposal >= 0 and search.promotions.proposals[branch.proposal].place > 0 else branch.credit
                    search.promotions.asked <- search.promotions.asked.push(index)
                    if not expert.hosted and asking.loaded[index] == null:
                        asking.loaded[index] <- load_step(expert.library) can Global{Read,Write}
                    situation: view[u8] = observation if branch.start < 0 else search.situations[branch.start:branch.start + branch.length]
                    if situation.len == 0:
                        search.progress.failure <- Failure.InvalidObservation
                        break
                    answer: Reply? =
                        if expert.leads_to >= 0:
                            reply_of(&asking, expert, index, output[previous:previous + previous_length], situation, routed, 0, routed.len, 0, 0)
                        else:
                            reply_of(&asking, expert, index, situation[0:0], situation, output, offset, routing.capacity.usize(), previous, previous_length)
                    if answer is reply:
                        if not valid_reply(reply):
                            search.progress.failure <- Failure.InvalidResponse
                            break
                        search.progress.cost <- cost + expert.cost
                        search.progress.calls <- search.progress.calls + 1
                        search.progress.choice <- index
                        if expert.leads_to >= 0:
                            if reply.length > 0:
                                start: i64 = search.situations.count.i64()
                                for byte in routed[0:reply.length.usize()] |search|:
                                    search.situations <- search.situations.push(byte)
                                search <- lead(search, experts, asking.describer, keyring, routing, exploration, observation, Branch{chance: branch.chance * search.chances[branch.next], situation_type: expert.output_type, start: start, length: reply.length, group: expert.leads_to, next: 0, stop: 0, proposal: -1, credit: credit})
                        elif reply.length > 0 and reliability(counts[index], rewards[index]) * reply.confidence >= routing.confidence:
                            search.progress.length <- reply.length
                            search.progress.credit <- credit
                            break
                    else:
                        search.progress.failure <- Failure.Unavailable
                        break

        # Judge what was asked out of turn by an observation's feedback, unless it is -1 (§87.5), and count
        # every asking.
        def settle(search: mutable Search, exploration: Exploration, feedback: f64) -> Search can[Abort.Panic]:
            if feedback >= 0.0:
                accepted: bool = search.progress.length > 0
                for place, chosen in search.promotions.explored.enumerate() |search|:
                    proposal: Proposal = search.promotions.proposals[chosen]
                    payment: f64 =
                        share: f64 = feedback if accepted and credited(search.promotions.credits, search.progress.credit, place.i64()) else 0.0
                        share * proposal.saved - (1.0 - share) * proposal.cost + allowance_of(exploration, proposal.exploring.usize()).opportunities * greater(share - search.explorer.usual, 0.0)
                    search.explorer <- pay(search.explorer, exploration, proposal, search.promotions.shares[proposal.shares.usize():proposal.shares.usize() + exploration.kinds.len], payment)
                if accepted and exploring_of(exploration, 0) >= 0:
                    search.explorer.judged <- search.explorer.judged + 1
                    search.explorer.usual <- search.explorer.usual + (feedback - search.explorer.usual) / (search.explorer.judged if search.explorer.judged < UsualWindow else UsualWindow).f64()
            for index in search.promotions.asked |search|:
                search.explorer.step <- search.explorer.step + 1
                search.explorer.taken[index] <- search.explorer.taken[index] + 1
                search.explorer.last[index] <- search.explorer.step
            search

        def check_routing(experts: darray[RoutedExpert]&, keys: view[f64], owners: view[i64], confirmed: view[i64], paid: view[f64], routing: Routing, exploration: Exploration, payload: view[u8], ends: view[i64], feedback: view[f64], output: usize, lengths: usize, choices: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                routing.capacity <= 0 or routing.budget < 0 or routing.step_budget < -1 or routing.situation_capacity <= 0
                not (routing.confidence >= 0.0 and routing.confidence <= 1.0)
                not (routing.sharpness > 0.0 and finite(routing.sharpness))
            # A description of `width` doubles takes 8 bytes for each.
            raise EpisodeError.InvalidContract if:
                routing.width <= 0 or routing.width > 9223372036854775807 / 8 or (routing.offered < 1 and routing.offered != -1)
                keys.len % routing.width.usize() != 0 or keys.len / routing.width.usize() != owners.len
            for owner in owners:
                raise EpisodeError.InvalidContract if owner < 0 or owner.usize() >= experts.count
            for value in keys:
                raise EpisodeError.InvalidContract if not finite(value)
            try check_evidence(confirmed, paid, experts.count, feedback)
            try check_exploration(exploration, experts.count)
            try check_packed(payload, ends)
            raise EpisodeError.InvalidObservation if:
                feedback.len != ends.len or lengths != ends.len or choices != ends.len
                ends.len > output / routing.capacity.usize()

    public:
        # Resolve empty paths through the caller’s statically selected host.
        def run_routed_controlled(paths: view[u8], columns: view[i64], describer: view[u8], keys: view[f64], owners: view[i64], confirmed: mutable view[i64], paid: mutable view[f64], routing: Routing, exploration: Exploration, payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[HostStep, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if describer.len < 2 or describer[describer.len - 1] != 0 or describer[0] == 0
            experts: darray[RoutedExpert] = try routed_experts(paths, columns)
            try check_routing(experts, keys, owners, confirmed, paid, routing, exploration, payload, ends, feedback, output.len, lengths.len, choices.len)
            norms: darray[f64] = [Similarity::norm_hint(keys[row * routing.width.usize():(row + 1) * routing.width.usize()]) for row in 0..<owners.len]
            keyed: darray[bool] =
                for owner in owners |keyed: mutable darray[bool] = [false for _ in experts]| -> keyed:
                    keyed[owner] <- true
            keyring: Keyring = Keyring{keys: keys, owners: owners, norms: norms[0:norms.count], keyed: keyed[0:keyed.count], sharpness: routing.sharpness}
            # Publish evidence only after the whole batch succeeds.
            counts: mutable darray[i64] = confirmed.clone()
            rewards: mutable darray[f64] = paid.clone()
            outcome: Outcome = |counts, rewards, output, lengths, choices|
                asking: mutable Asking =
                    library: cstr = (&describer[0]).cast[cstr] can Unsafe.PointerCast
                    if (load_step(library) can Global{Read,Write}) is describing:
                        Asking{loaded: [null for _ in experts], describer: describing}
                    else:
                        raise EpisodeError.Unavailable
                spent, attempts, accepted, failed, explorer =
                    routed: mutable darray[u8] = [0 for _ in 0..<routing.situation_capacity]
                    for position in 0..<feedback.len |counts, rewards, asking, output, lengths, choices, routed, search: mutable Search = search_for(experts, routing, exploration), previous: mutable usize = 0, previous_length: mutable usize = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0, failed: mutable Failure = Failure.None| -> (spent, attempts, accepted, failed, search.explorer):
                        lengths[position] <- 0
                        choices[position] <- -1
                        observation: view[u8] =
                            start: usize = ends[position - 1].usize() if position > 0 else 0
                            payload[start:ends[position].usize()]
                        search <- search_observation(search, asking, experts, keyring, counts[0:counts.count], rewards[0:rewards.count], routing, exploration, routing.budget - spent, observation, previous, previous_length, position * routing.capacity.usize(), output, routed[0:routed.count]) can Global{Read,Write}
                        result: Progress = search.progress
                        failed <- result.failure
                        break if failed != Failure.None
                        search <- settle(search, exploration, feedback[position])
                        spent += result.cost
                        attempts += result.calls
                        choices[position] <- result.choice
                        if result.length > 0:
                            lengths[position] <- result.length
                            previous <- position * routing.capacity.usize()
                            previous_length <- result.length.usize()
                            accepted += 1
                            if feedback[position] >= 0.0:
                                counts[result.choice] <- counts[result.choice] + 1
                                rewards[result.choice] <- rewards[result.choice] + feedback[position]
                released: bool = settled() can Global{Read,Write}
                raise EpisodeError.Unavailable if failed == Failure.Unavailable
                raise EpisodeError.InvalidResponse if failed == Failure.InvalidResponse
                raise EpisodeError.InvalidObservation if failed == Failure.InvalidObservation
                if released:
                    publish(explorer, exploration)
                    Outcome{spent: spent, attempts: attempts, accepted: accepted}
                else:
                    raise EpisodeError.ReleaseFailed
            for index in 0..<experts.count |confirmed, paid|:
                confirmed[index] <- counts[index]
                paid[index] <- rewards[index]
            outcome

        # Choose and ask library experts for a batch of observations; an expert without a library is
        # unavailable.
        def run_routed(paths: view[u8], columns: view[i64], describer: view[u8], keys: view[f64], owners: view[i64], confirmed: mutable view[i64], paid: mutable view[f64], routing: Routing, exploration: Exploration, payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can HostStep with LibrariesOnly():
                return run_routed_controlled(paths, columns, describer, keys, owners, confirmed, paid, routing, exploration, payload, ends, feedback, output, lengths, choices) can Global{Read,Write}

        # As `run_routed`, with the experts that have no library stepped by `host` (§93.5) and
        # charged their cost as a library's are.
        def run_routed_hosted(paths: view[u8], columns: view[i64], describer: view[u8], keys: view[f64], owners: view[i64], confirmed: mutable view[i64], paid: mutable view[f64], routing: Routing, exploration: Exploration, payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], host: Host) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can HostStep with Hosted(host):
                return run_routed_controlled(paths, columns, describer, keys, owners, confirmed, paid, routing, exploration, payload, ends, feedback, output, lengths, choices) can Global{Read,Write}
