"""
The C interface of the search for a route by the suggestions of witnesses (THEORY §20.22, `searches/`). The experts and
their witnesses are the caller's: the search asks it through one function and owns everything else.

`proposals_open` reads experts whose contracts are the lines of `contracts`, written as for the planner:
`(?a -> ?b) seq[?a] -> seq[?b]`. `witnesses` has a byte for each: 0 without a witness, 2 for one that may ask questions
and 1 for another. `universe` has the types that free variables may stand for, a line each.

`proposals_search` looks for a route from the types before the arrow of `request` to the one after it, which uses the
inputs whose places are in `required` and answers the caller's examples. `counts` receives the length of the route, 0
where there is none, the expansions spent and the evaluations. If `route` is too small for it the call answers 87, and
`proposals_route` reads it again. A route is written in preorder: `-1 - p` for input p; an expert's number, the type of
each of its variables in the order of their names and then the routes of its inputs and slots; or the number of experts
and n more for the caller's own route n.

The function is `int64_t ask(void *context, int64_t question, const int64_t *words, size_t count, const uint8_t *names,
size_t size, int64_t *reply, size_t room)`. It must not unwind, nor use this library's `proposals` calls. An answer
below 0 ends the search, which then answers 202. The caller numbers its goals: 0 is the request, and the goals of a
suggestion are numbered from the number the question names, so those from there on are forgotten.

    question   words                                        answer
    0          evaluation or not                            whether one more unit may be spent; asked if `charged`
    1          goal, example, route                         whether the route answers the example
    2          goal, level, expert, types                   0; hints for the expert at these types begin
    3          level                                        whether there is another hint, now taken; asked if `hinted`
    4          level, number, goal, hint or not, expert,    how a new witness's first step went: 0 it ended, 1 it
               types                                        suggests goals, 2 it goes on, 3 it asks a question
    5          level, number, 1 answered or 2 refused or 0  how its next step went
    6          level, goal                                  whether its question is answered; asked if `questions`
    7          level                                        0; the witness, which has not ended, is needed no more
    8          goal, fuel                                   whether the caller has a route of its own; the reply has
                                                            whether it fits, how many inputs it uses and which
    9          first number                                 0; `names` has the types numbered from there on, each ended
                                                            by a space

The reply to a suggestion has for each input and then each slot of the expert how many examples the goal for it has, a
number that is the same for goals with the same examples or -1, how many inputs it must use and which.
"""
include "../../searches/proposals.elisa.inc"

struct ElisaAgentProposalRule layout(c):
    # How many examples the request has, and the number of these examples or -1.
    examples: i64
    key: i64
    # How deep suggestions may go, the most expansions, and how many goals may nest, each with about 2 KB of stack.
    depth: i64
    expansions: i64
    nested: i64
    charged: u32
    hinted: u32
    questions: u32
    reserved: u32

# The experts of a caller and the last route found for it.
struct ProposalDesk:
    memory: owned region
    experts: ProposalExperts @memory
    tables: mutable ProposalTables @memory
    route: mutable darray[i64] @memory

module ProposalInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Names: i64 = 9

        handler static CalledProposer(entry: void&, context: uintptr, reply: mutable view[i64], counts: mutable view[i64]) for ProposalCaller:
            def ask(question: i64, words: view[i64]) -> i64:
                empty: u8 = 0
                entry.call_as[fn(uintptr, i64, i64&, usize, u8&, usize, mutable i64&, usize) -> i64](context, question, &words[0], words.len, &empty, 0, &reply[0], reply.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def told(place: usize) -> i64:
                reply[place] if place < reply.len else -2

            def show(place: usize, count: i64) -> void:
                counts[1 + place] <- count if place < 2

            def named(first: i64, text: view[u8]) -> void:
                _ = entry.call_as[fn(uintptr, i64, i64&, usize, u8&, usize, mutable i64&, usize) -> i64](context, Names, &first, 1, &text[0], text.len, &reply[0], reply.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: ProposalError) -> i32:
            match reason:
                ProposalError.Malformed: 200
                ProposalError.Nested: 201
                ProposalError.Stopped: 202

        def at(handle: uintptr) -> mutable ProposalDesk& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable ProposalDesk&] can Unsafe.PointerCast

        def settled(desk: ProposalDesk, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(ProposalDesk))
                assert address != 0
                _ =
                    place: mutable ProposalDesk& = at(address)
                    place[0] <- move desk
                address
            Success

        def dropped(desk: ProposalDesk) -> void can[Memory.Release]:
            destroy desk

        def desk_of(contracts: view[u8], witnesses: view[u8], universe: view[u8]) -> ProposalDesk error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            experts, tables = try ProposalGoals::read_experts(contracts, witnesses, universe)
            ProposalDesk{memory: move memory, experts: experts, tables: tables, route: []}

        def searched(desk: ProposalDesk&, request: view[u8], required: view[i64], rule: ElisaAgentProposalRule&, ask: void&, context: uintptr, counts: mutable view[i64]) -> darray[i64] error[ProposalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            reply: mutable darray[i64] = [0 for _ in 0..<ProposalGoals::reply_room(&desk.experts, request.len)]
            can ProposalCaller with CalledProposer(ask, context, reply[:], counts):
                return try Proposals::proposed(&desk.experts, &desk.tables, request, required, rule.examples, rule.key, ProposalLimits{fuel: rule.depth, expansions: rule.expansions, nested: rule.nested, hinted: rule.hinted != 0, charged: rule.charged != 0, questions: rule.questions != 0})

        def copied(words: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Small if words.len > output.len
            for place, word in words.enumerate() |output| -> Success:
                output[place] <- word

    public:
        def open(contracts: view[u8], witnesses: view[u8], universe: view[u8], handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch desk_of(contracts, witnesses, universe):
                desk: settled(move desk, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable ProposalDesk& = at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def search(handle: uintptr, request: view[u8], required: view[i64], rule: ElisaAgentProposalRule&, ask: uintptr, context: uintptr, route: mutable view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or ask == 0 or counts.len != 3 or rule.reserved != 0
            for place in 0..<3 |counts|:
                counts[place] <- 0
            catch searched(at(handle), request, required, rule, (ask.cast[void&] can Unsafe.PointerCast), context, counts):
                found:
                    counts[0] <- found.count.i64()
                    _ =
                        desk: mutable ProposalDesk& = at(handle)
                        desk.route.resize(0)
                        desk.route.extend(found[:])
                    copied(found[:], route)
                error reason:
                    status(reason)

        def route(handle: uintptr, route: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0
            copied(at(handle).route[:], route)

export type ElisaAgentProposalRule
export fn elisa_agent_proposals_open(contracts: view[u8], witnesses: view[u8], universe: view[u8], proposals: mutable view[uintptr]) -> i32 = ProposalInterface::open
export fn elisa_agent_proposals_close(proposals: uintptr) -> void = ProposalInterface::close
export fn elisa_agent_proposals_search(proposals: uintptr, request: view[u8], required: view[i64], rule: ElisaAgentProposalRule&, ask: uintptr, context: uintptr, route: mutable view[i64], counts: mutable view[i64]) -> i32 = ProposalInterface::search
export fn elisa_agent_proposals_route(proposals: uintptr, route: mutable view[i64]) -> i32 = ProposalInterface::route
