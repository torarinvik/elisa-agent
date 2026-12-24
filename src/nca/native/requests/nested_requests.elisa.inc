include "./foreign_requests.elisa.inc"

"""
Nested requests between independently loaded experts. The expert that serves a question may
ask in turn, to any depth. Serving is the recursive function `served`: each expert waiting for
a reply is one of its frames. Where no registered expert may answer, `served` performs
`Outside.ask`, which the caller handles at once or suspends, with every expert that waits.
The exchanges of an inquiry are recorded; they are enough to run any expert in it again
without the others.
"""

module NestedRequests:
    public:
        # What an expert may be asked, or may ask: the types of its ports and of its answer.
        struct Signature:
            inputs: darray[i64]
            output: i64

        # An expert that may ask: its open library, what it answers, what it asks and its price.
        struct Asker:
            library: RequestLibrary
            answers: Signature
            asks: darray[Signature]
            cost: i64

        struct Limits:
            # The most the invocations may cost together.
            budget: i64
            # How often one expert may wait in a chain of requests.
            occurrences: i64

        # One reply an expert was given: how many experts waited, who asked, what, and the reply.
        struct Exchange:
            depth: i64
            asker: i64
            request: i64
            ports: darray[darray[u8]]
            reply: RequestReply

        # What an inquiry has used and the replies given so far, in order.
        struct Ledger:
            spent: mutable i64
            exchanges: mutable darray[Exchange]

        struct Invocation:
            private:
                library: RequestLibrary
                selected: i64
                first: usize
                stop: usize
                depth: i64

        struct Served:
            reply: RequestReply
            ledger: mutable Ledger
            invocation: Invocation?

        # How an inquiry stands: what it came to, or the question it waits with, which no
        # registered expert may answer.
        linear struct Standing:
            served: Served
            output: i64
            ports: darray[darray[u8]]
            rest: Effects::Resume[RequestReply, Standing]?

        # Suspends an inquiry, with every expert waiting in it, at a question for outside.
        handler static Awaited() for Outside:
            def ask(output: i64, ports: darray[darray[u8]], rest: Effects::Resume[RequestReply, Standing]) -> Standing:
                Standing{served: Served{reply: ForeignRequests::refused(), ledger: unused(), invocation: null}, output: output, ports: ports, rest: move rest}

        # Starts an inquiry that stands still at each question for outside.
        def inquired(askers: darray[Asker], limits: Limits, signature: Signature, ports: darray[darray[u8]]) -> Standing can[RequestStorage]:
            can RequestStorage:
                can Outside with Awaited():
                    return concluding(askers, limits, signature, ports)

        def concluding(askers: darray[Asker], limits: Limits, signature: Signature, ports: darray[darray[u8]]) -> Standing can[Outside, RequestStorage]:
            outcome: Served = served(askers, limits, signature, ports, [], unused()) can RequestStorage
            Standing{served: outcome, output: 0, ports: [], rest: null}

        def unused() -> Ledger:
            Ledger{spent: 0, exchanges: []}

        struct Replayed:
            reply: RequestReply
            # Whether the expert completed after exactly the recorded questions in order.
            faithful: bool

        # Runs one expert again on PORTS from the replies it was given before: the exchanges of
        # EXCHANGES at DEPTH, in order. No other expert runs.
        def replayed(library: RequestLibrary, ports: darray[darray[u8]], exchanges: darray[Exchange]&, depth: i64) -> Replayed can[RequestStorage]:
            replay_rows(library, ports, exchanges[:], depth) can RequestStorage

        # Borrow just one invocation's exchanges, including its descendants.
        # The registration order must be the one used to record the inquiry.
        def replayed_by(askers: darray[Asker]&, selected: i64, ports: darray[darray[u8]], exchanges: view[Exchange], depth: i64) -> Replayed can[RequestStorage]:
            return Replayed{reply: ForeignRequests::refused(), faithful: false} if:
                selected < 0 or selected.usize() >= askers.count
                depth < 0
                ports.count != askers[selected].answers.inputs.count
                exchanges.len > 0 and exchanges[exchanges.len - 1].depth != depth
            for row in exchanges:
                return Replayed{reply: ForeignRequests::refused(), faithful: false} if:
                    row.depth < depth
                    row.depth == depth and row.asker != selected
                    row.depth == depth and not (declared(askers[selected], row.request, row.ports.count) can Abort.Panic)
            replay_rows(askers[selected].library, ports, exchanges, depth) can RequestStorage

        # Answers PORTS with the cheapest expert that gives SIGNATURE, is not already waiting as
        # often as it may, and can be paid, or else from outside. CHAIN names the waiting experts.
        # The history of LEDGER goes on in the same list. To continue one ledger twice, give each
        # inquiry a `clone()` of its exchanges.
        def served(askers: darray[Asker]&, limits: Limits, signature: Signature, ports: darray[darray[u8]], chain: darray[i64], ledger: mutable Ledger) -> Served can[Outside, RequestStorage]:
            return Served{reply: ForeignRequests::refused(), ledger: ledger, invocation: null} if:
                ports.count != signature.inputs.count
                ledger.spent < 0 or ledger.spent > limits.budget
                limits.occurrences < 0
            depth = chain.count.i64()
            first = ledger.exchanges.count
            selected, answer =
                counts: mutable darray[i64] =
                    for link in chain |counts: mutable darray[i64] = [0.i64() for _ in 0..<askers.count]| -> counts:
                        return Served{reply: ForeignRequests::refused(), ledger: ledger, invocation: null} if:
                            link < 0 or link.usize() >= askers.count
                            counts[link] >= limits.occurrences
                        counts[link] += 1
                serving(askers, limits, signature, ports, counts[:], depth, ledger) can RequestStorage
            if selected < 0:
                Served{reply: answer.reply, ledger: answer.ledger, invocation: null}
            else:
                call = Invocation{library: askers[selected].library, selected: selected, first: first, stop: answer.ledger.exchanges.count, depth: depth}
                Served{reply: answer.reply, ledger: answer.ledger, invocation: call}

        # Dispatch only through the live catalog. A stored address is never
        # sufficient authority to enter a library after an inquiry returns.
        def replayed_result(askers: darray[Asker]&, result: Served&, ports: darray[darray[u8]]) -> Replayed can[RequestStorage]:
            replay =
                call: Invocation = get result.invocation else return Replayed{reply: ForeignRequests::refused(), faithful: false}
                return Replayed{reply: ForeignRequests::refused(), faithful: false} if:
                    call.selected < 0 or call.selected.usize() >= askers.count
                    call.stop > result.ledger.exchanges.count
                    not same_library(askers[call.selected].library, call.library)
                replayed_by(askers, call.selected, ports, result.ledger.exchanges[call.first:call.stop], call.depth) can RequestStorage
            return Replayed{reply: ForeignRequests::refused(), faithful: false} if:
                replay.reply.answered != result.reply.answered
                replay.reply.confidence != result.reply.confidence
                not same_bytes(replay.reply.value, result.reply.value) can Abort.Panic
            replay

    private:
        # Recursive frames carry no replay descriptor.
        struct Response:
            reply: RequestReply
            ledger: mutable Ledger

        def same_library(left: RequestLibrary, right: RequestLibrary) -> bool:
            left.begin.address == right.begin.address and left.actions.resume.address == right.actions.resume.address and left.actions.cancel.address == right.actions.cancel.address

        def replay_rows(library: RequestLibrary, ports: darray[darray[u8]], exchanges: view[Exchange], depth: i64) -> Replayed can[RequestStorage]:
            can RequestStorage:
                heard: Heard =
                    for exchange in exchanges |current: mutable Heard = ForeignRequests::begun(library, ports)| -> current:
                        continue if exchange.depth != depth
                        return diverged(current) if:
                            current.state != TurnState.Asking
                            current.request != exchange.request
                            not same_ports(current.ports, exchange.ports)
                        current <- ForeignRequests::resumed(current, exchange.reply)
                return diverged(heard) if heard.state != TurnState.Answered and heard.state != TurnState.Abstained
                Replayed{reply: ForeignRequests::concluded(heard), faithful: true}

        # A prefix answer is not the result of the full recording. Release
        # any outstanding question before discarding the partial result.
        def diverged(heard: Heard&) -> Replayed:
            ForeignRequests::dropped(heard)
            Replayed{reply: ForeignRequests::refused(), faithful: false}

        # Each inquiry owns its counts. A sibling can use the same expert again
        # as soon as its previous invocation returns, including after suspension.
        def serving(askers: darray[Asker]&, limits: Limits, signature: Signature, ports: darray[darray[u8]], counts: mutable view[i64], depth: i64, ledger: mutable Ledger) -> (selected: i64, answer: Response) can[Outside, RequestStorage]:
            can RequestStorage:
                chosen: i64 = eligible(askers, limits, signature, counts, ledger.spent)
                answer: Response =
                    if chosen < 0:
                        Response{reply: Outside.ask(signature.output, ports), ledger: ledger}
                    else:
                        conversed(askers, limits, chosen, ports, counts, depth, ledger)
                (chosen, answer)

        def eligible(askers: darray[Asker]&, limits: Limits, signature: Signature&, counts: view[i64], spent: i64) -> i64 can[Abort.Panic]:
            remaining = limits.budget - spent
            for index, asker in askers.enumerate() |chosen: mutable i64 = -1| -> chosen:
                continue if asker.cost <= 0 or asker.cost > remaining or counts[index] >= limits.occurrences
                continue if chosen >= 0 and asker.cost >= askers[chosen].cost
                chosen <- index.i64() if (same_signature(asker.answers, signature) can Abort.Panic)

        def same_signature(left: Signature&, right: Signature&) -> bool can[Abort.Panic]:
            left.output == right.output and left.inputs.count == right.inputs.count and all index in 0..<left.inputs.count where left.inputs[index] == right.inputs[index]

        # Runs expert CHOSEN on PORTS, serving what it asks until it answers.
        def conversed(askers: darray[Asker]&, limits: Limits, chosen: i64, ports: darray[darray[u8]], counts: mutable view[i64], depth: i64, ledger: mutable Ledger) -> Response can[Outside, RequestStorage]:
            can RequestStorage:
                counts[chosen] <- counts[chosen] + 1
                defer block:
                    counts[chosen] <- counts[chosen] - 1
                # Take the child's history before appending the parent's exchange.
                # The loop owns the growing array and returns its final header.
                reply, spent, exchanges =
                    library: RequestLibrary = askers[chosen].library
                    while heard.state == TurnState.Asking |heard: mutable Heard = ForeignRequests::begun(library, ports), spent: i64 = ledger.spent + askers[chosen].cost, exchanges: mutable darray[Exchange] = ledger.exchanges| -> (ForeignRequests::concluded(heard), spent, exchanges):
                        if not declared(askers[chosen], heard.request, heard.ports.count):
                            ForeignRequests::dropped(heard)
                            return Response{reply: ForeignRequests::refused(), ledger: Ledger{spent: spent, exchanges: exchanges}}
                        answer: mutable Response = replied(askers, limits, chosen, heard, counts, depth + 1, Ledger{spent: spent, exchanges: exchanges})
                        spent <- answer.ledger.spent
                        exchanges <- answer.ledger.exchanges
                        exchanges <- exchanges.push(Exchange{depth: depth, asker: chosen, request: heard.request, ports: heard.ports, reply: answer.reply})
                        heard <- ForeignRequests::resumed(heard, answer.reply)
                Response{reply: reply, ledger: Ledger{spent: spent, exchanges: exchanges}}

        # Serves the question expert CHOSEN waits with. Where serving it is given up, so is the
        # expert's invocation.
        def replied(askers: darray[Asker]&, limits: Limits, chosen: i64, heard: Heard, counts: mutable view[i64], depth: i64, ledger: mutable Ledger) -> Response can[Outside, RequestStorage]:
            waits: mutable bool = true
            defer block:
                ForeignRequests::dropped(heard) if waits
            _, answer = serving(askers, limits, askers[chosen].asks[heard.request], heard.ports, counts, depth, ledger) can RequestStorage
            waits <- false
            answer

        # Whether the expert's contract has the request it put; no other is served.
        def declared(asker: Asker&, request: i64, ports: usize) -> bool can[Abort.Panic]:
            request >= 0 and request.usize() < asker.asks.count and ports == asker.asks[request].inputs.count

        def same_ports(left: darray[darray[u8]]&, right: darray[darray[u8]]&) -> bool can[Abort.Panic]:
            left.count == right.count and all port in 0..<left.count where same_bytes(left[port], right[port]) can Abort.Panic

        def same_bytes(left: darray[u8]&, right: darray[u8]&) -> bool can[Abort.Panic]:
            left.count == right.count and all index in 0..<left.count where left[index] == right[index]
