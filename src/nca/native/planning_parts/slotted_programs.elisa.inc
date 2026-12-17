"""
Compiles encoded plans (scoped_batch.elisa.inc) into programs of the slotted runner
(graphs/slots.elisa.inc of the episodes kernel, THEORY §20.27), so the plans of a batch run
without being decoded. `calls[r]` is the call that applies rule r, or -1 when the rule has
no implementation the runner can call.

Body 0 is the route over the request's givens. Each slot of an application opens a later
body over the slot's givens, which are the rule's slot input patterns under the
application's binding. A given is the argument at its position, or else the first of its
body's givens with the same type. A body's codes are its arguments' codes, then the call,
then the bodies filling the call's slots; the bodies are numbered in the order they are met.
"""

# The library's patterns a compilation reads, and the call that applies each rule.
struct SlottedLibrary:
    arities: view[i64]
    slots: SlotPatterns
    calls: view[i64]

# The plans of a batch, as ScopedBatch::shallow wrote them.
struct WrittenPlans:
    words: view[i64]
    ends: view[i64]
    statuses: view[i64]

# A program as it is compiled: each body's root node and end among the given ends; the
# givens' words and each one's end; the codes of the bodies compiled so far and each one's end.
struct ProgramParts:
    roots: mutable darray[i64]
    body_ends: mutable darray[i64]
    given_words: mutable darray[i64]
    given_ends: mutable darray[i64]
    codes: mutable darray[i64]
    limits: mutable darray[i64]

extend Specialize:
    public:
        # Where each term of `words`, spelled in prefix words, ends.
        def term_ends(arities: view[i64], words: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            while cursor < words.len.i64() |cursor: mutable i64 = 0, ends: mutable darray[i64] = []| -> ends:
                cursor <- try end_of(words, arities, cursor)
                ends.push(cursor)

        # How many slots rule `rule` declares.
        def slot_count(slots: SlotPatterns, rule: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if rule < 0 or rule.usize() >= slots.rule_slots.len
            slots.rule_slots[rule] - (slots.rule_slots[rule - 1] if rule > 0 else 0)

        # The givens slot `slot` of an instance of rule `rule` opens: the slot's input patterns
        # under the binding `record` spells, each variable's word count and then its words in
        # the rule's variable order; their words, and where each one ends.
        def slot_givens(arities: view[i64], slots: SlotPatterns, rule: i64, slot: i64, record: view[i64]) -> (words: darray[i64], ends: darray[i64]) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if slot < 0 or slot >= try slot_count(slots, rule)
            spans: darray[i64] = spans_between(record, 0, record.len.i64())
            patterns: view[i64] = span_of(slots.inputs, slots.input_ends, (slots.rule_slots[rule - 1] if rule > 0 else 0) + slot)
            while cursor < patterns.len.i64() |cursor: mutable i64 = 0, words: mutable darray[i64] = [], ends: mutable darray[i64] = []| -> (words, ends):
                stop: i64 = try end_of(patterns, arities, cursor)
                words.extend(try slot_key(patterns[cursor:stop], spans[0:spans.count], record))
                ends.push(words.count.i64())
                cursor <- stop

extend ScopedBatch:
    private:
        # The words a plan node takes: a given's, a map's or an application's (see
        # scoped_batch.elisa.inc).
        def node_size(plan: view[i64], at: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            requires at >= 0
            raise PlanningError.InvalidGraph if at + 4 > plan.len.i64()
            size: i64 =
                if plan[at] == -1:
                    3 + plan[at + 2]
                elif plan[at] == -2:
                    4 + plan[at + 3]
                else:
                    record: i64 = at + 3 + plan[at + 1] + plan[at + 2]
                    raise PlanningError.InvalidGraph if plan[at + 1] < 0 or plan[at + 2] < 0 or record >= plan.len.i64()
                    record + 1 + plan[record] - at
            raise PlanningError.InvalidGraph if size < 3 or at + size > plan.len.i64() - 1
            size

        # Where each node of an encoded plan starts; the plan's last word names its root.
        def node_starts(plan: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            while cursor < plan.len.i64() - 1 |cursor: mutable i64 = 0, starts: mutable darray[i64] = []| -> starts:
                starts.push(cursor)
                cursor <- cursor + try node_size(plan, cursor)

        # Adds one more body, the last, to the parts, rooted at `root` over the givens `words`,
        # each ending at `ends`.
        def add_body(parts: mutable ProgramParts&, root: i64, words: view[i64], ends: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            parts.given_ends.extend([parts.given_words.count.i64() + end for end in ends])
            parts.given_words.extend(words)
            parts.body_ends.push(parts.given_ends.count.i64())
            parts.roots.push(root)

        # Whether given `given` of the parts has the type `words`.
        def holds_type(parts: ProgramParts&, given: i64, words: view[i64]) -> bool can[Abort.Panic]:
            requires given >= 0 and given.usize() < parts.given_ends.count
            first: i64 = parts.given_ends[given - 1] if given > 0 else 0
            parts.given_ends[given] - first == words.len.i64() and not (any place in 0..<words.len where parts.given_words[first + place.i64()] != words[place])

        # The argument of body `body` a given of type `words` reads: the one at `position` if
        # it is not -1, otherwise the first with that type; none when that argument does not
        # have the type.
        def given_place(parts: ProgramParts&, body: i64, position: i64, words: view[i64]) -> i64? can[Abort.Panic]:
            requires body >= 0 and body.usize() < parts.body_ends.count
            first: i64 = parts.body_ends[body - 1] if body > 0 else 0
            count: i64 = parts.body_ends[body] - first
            place: i64 =
                if position >= 0:
                    position
                else:
                    while found < count and not holds_type(parts, first + found, words) |found: mutable i64 = 0| -> found:
                        found += 1
            place if place < count and holds_type(parts, first + place, words) else null

        enum Emission:
            Visit(node: i64)
            Call(at: i64)

        # Applications follow their arguments. Delay opening slot bodies until the
        # call is emitted, so the first body encountered still gets the first index.
        def emitted(plan: view[i64], starts: view[i64], library: SlottedLibrary, node: i64, body: i64, parts: mutable ProgramParts) -> ProgramParts error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if node < 0 or node.usize() >= starts.len
            while pending.count > 0 |pending: mutable darray[Emission] = [Emission.Visit(node)], parts| -> parts:
                action = pending.pop()
                if action is Emission.Visit(current):
                    at = starts[current]
                    if plan[at] == -1:
                        parts.codes.push(-1 - (get given_place(&parts, body, plan[at + 1], plan[at + 3:at + 3 + plan[at + 2]]) else raise PlanningError.InvalidGraph))
                        continue
                    slots: i64 =
                        rule = plan[at]
                        raise PlanningError.Unsupported if rule < 0 or rule.usize() >= library.calls.len or library.calls[rule] < 0
                        try Specialize::slot_count(library.slots, rule)
                    raise PlanningError.InvalidGraph if slots != plan[at + 1]
                    pending <- pending.push(Emission.Call(at))
                    pending <-
                        children = plan[at + 3:at + 3 + slots + plan[at + 2]]
                        # Both slot fillings and arguments must precede their parent.
                        raise PlanningError.InvalidGraph if any child in children where child < 0 or child >= current
                        while cursor > slots |cursor: mutable i64 = children.len.i64(), pending| -> pending:
                            cursor -= 1
                            pending <- pending.push(Emission.Visit(children[cursor]))
                elif action is Emission.Call(call_at):
                    called = plan[call_at]
                    count = plan[call_at + 1]
                    parts.codes.push(library.calls[called])
                    continue if count == 0
                    record: view[i64] =
                        record_at = call_at + 3 + count + plan[call_at + 2]
                        plan[record_at + 1:record_at + 1 + plan[record_at]]
                    parts <-
                        for slot, filling in plan[call_at + 3:call_at + 3 + count].enumerate() |assembled: mutable ProgramParts = parts| -> assembled:
                            words, ends = try Specialize::slot_givens(library.arities, library.slots, called, slot.i64(), record)
                            add_body(assembled, filling, words[0:words.count], ends[0:ends.count])
                            assembled.codes.push(assembled.roots.count.i64() - 1)

        # The program of one plan over the request's givens `givens`.
        def program_of(library: SlottedLibrary, givens: view[i64], plan: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            parts: ProgramParts =
                starts: darray[i64] = try node_starts(plan)
                opened: mutable ProgramParts = ProgramParts{roots: [], body_ends: [], given_words: [], given_ends: [], codes: [], limits: []}
                _ = |opened|
                    ends: darray[i64] = try Specialize::term_ends(library.arities, givens)
                    add_body(opened, plan[plan.len - 1], givens, ends[0:ends.count])
                while compiled < opened.roots.count.i64() |compiled: mutable i64 = 0, opened| -> opened:
                    opened <- try emitted(plan, starts[0:starts.count], library, opened.roots[compiled], compiled, opened)
                    opened.limits.push(opened.codes.count.i64())
                    compiled += 1
            framed: mutable darray[i64] =
                for framing in 0..<parts.roots.count |words: mutable darray[i64] = [parts.body_ends[0], 0, 0, 0, parts.roots.count.i64()]| -> words:
                    words.push(parts.limits[framing]).push(parts.body_ends[framing] - (parts.body_ends[framing - 1] if framing > 0 else 0))
            for code in parts.codes |framed| -> framed:
                framed.push(code)

    public:
        # Compiles the plans of requests from `first` on into slotted programs, writing each
        # one's words, end and status: a request without a plan gets no words and keeps its
        # status. Gives the first request it did not compile: the count when all fit, or the
        # one whose program did not fit in the words left.
        def slotted(library: SlottedLibrary, requests: ScopedRequests, plans: WrittenPlans, first: i64, programs: mutable PlanColumns) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            count: i64 = requests.given_ends.len.i64()
            raise PlanningError.InvalidWorkspace if plans.ends.len.i64() != count or plans.statuses.len.i64() != count or programs.ends.len.i64() != count or programs.statuses.len.i64() != count or first < 0 or first > count
            while request < count and not full |request: mutable i64 = first, written: mutable i64 = (programs.ends[first - 1] if first > 0 else 0), full: mutable bool = false, programs| -> request:
                outcome: (words: darray[i64], status: i64) =
                    plan: view[i64] = request_span(plans.words, plans.ends, request)
                    if plans.statuses[request] != 0 or plan.len == 0:
                        ([], plans.statuses[request])
                    else:
                        catch program_of(library, request_span(requests.givens, requests.given_ends, request), plan):
                            compiled:
                                (compiled, 0)
                            error failure:
                                ([], status_of(failure))
                full <- written + outcome.words.count.i64() > programs.words.len.i64()
                if not full:
                    for place, word in outcome.words.enumerate() |programs|:
                        programs.words[written + place.i64()] <- word
                    written <- written + outcome.words.count.i64()
                    programs.ends[request] <- written
                    programs.statuses[request] <- outcome.status
                    request += 1
