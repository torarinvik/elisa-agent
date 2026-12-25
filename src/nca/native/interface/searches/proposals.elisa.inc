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

# The one function of a caller, and what it is given of its own.
struct ProposalLine:
    entry: void&
    context: uintptr

# The numbers of the questions.
const enum ProposalQuestion of i64:
    Charge = 0
    Evaluate = 1
    Hints = 2
    Hint = 3
    Suggest = 4
    Next = 5
    Answer = 6
    Leave = 7
    Fallback = 8
    Names = 9

module ProposalInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87

        # An answer below 0 stops.
        def ask(line: ProposalLine, reply: mutable view[i64], question: ProposalQuestion, words: view[i64]) -> i64 error[ProposalError] can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            empty: u8 = 0
            answer: i64 = line.entry.call_as[fn(uintptr, i64, i64&, usize, u8&, usize, mutable i64&, usize) -> i64](line.context, question.i64(), &words[0], words.len, &empty, 0, &reply[0], reply.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            raise ProposalError.Stopped if answer < 0
            answer

        def affirmed(line: ProposalLine, reply: mutable view[i64], question: ProposalQuestion, first: usize, second: usize) -> bool error[ProposalError] can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            words: i64[2] = [first.i64(), second.i64()]
            (try ask(line, reply, question, words[0:1 if question == ProposalQuestion.Charge or question == ProposalQuestion.Hint or question == ProposalQuestion.Leave else 2])) != 0

        # The numbers of a question about an expert at chosen types.
        def words_for(first: view[i64], chosen: ChosenExpert) -> darray[i64] can[Memory.Allocate]:
            [word for words in [first, [chosen.expert.i64()][:], chosen.types] for word in words]

        def number_at(reply: view[i64], place: usize) -> i64 error[ProposalError] can[Abort.Panic]:
            raise ProposalError.Stopped if place >= reply.len
            reply[place]

        # The places that the reply lists at `at`, after how many they are.
        def places_at(reply: view[i64], at: usize) -> darray[usize] error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            count: i64 = try number_at(reply, at)
            raise ProposalError.Stopped if count < 0 or at.i64() + 1 + count > reply.len.i64() or any place in reply[at + 1:at + 1 + count.usize()] where place < 0
            [place.usize() for place in reply[at + 1:at + 1 + count.usize()]]

        # What a witness did. The reply describes the goals of a suggestion, of which the expert has so many.
        def moved(reply: view[i64], answer: i64, wanted: usize, goals: mutable darray[SuggestedGoal]&) -> WitnessMove error[ProposalError] can[Memory.Allocate, Abort.Panic]:
            step: WitnessMove = get WitnessMove.from_value(answer) else raise ProposalError.Stopped
            for _ in 0..<(wanted if step == WitnessMove.Suggested else 0) |goals, at: usize = 0| -> step:
                examples: i64 = try number_at(reply, at)
                key: i64 = try number_at(reply, at + 1)
                raise ProposalError.Stopped if examples < 0 or key < -1
                required: darray[usize] = try places_at(reply, at + 2)
                at <- at + 3 + required.count
                goals.push(SuggestedGoal{examples: examples.usize(), key: key_of(key), required: required})

        def key_of(key: i64) -> usize?:
            return null if key < 0
            key.usize()

        # How many goals a suggestion for an expert has.
        def goals_of(experts: ProposalExperts&, expert: usize) -> usize can[Abort.Panic]:
            experts.contracts[expert].inputs.count + experts.contracts[expert].slots.targets.count

        def own(line: ProposalLine, reply: mutable view[i64], goal: usize, fuel: usize) -> OwnRoute? error[ProposalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return null if not try affirmed(line, reply, ProposalQuestion.Fallback, goal, fuel)
            OwnRoute{fits: (try number_at(reply, 0)) != 0, used: try places_at(reply, 1)}

        # `wanted` keeps, by the level of a witness, how many goals each of its suggestions has.
        handler static CalledProposer(line: ProposalLine, reply: mutable view[i64], counts: mutable view[i64], experts: ProposalExperts&, wanted: mutable darray[usize]&) for RouteProposer:
            def charge(evaluation: bool) -> bool error[ProposalError]:
                try affirmed(line, reply, ProposalQuestion.Charge, (1 if evaluation else 0), 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def evaluate(goal: usize, example: usize, route: view[i64]) -> bool error[ProposalError]:
                words: darray[i64] = [word for part in [[goal.i64(), example.i64()][:], route] for word in part]
                (try ask(line, reply, ProposalQuestion.Evaluate, words[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]) != 0

            def begin_hints(goal: usize, level: usize, chosen: ChosenExpert) -> void error[ProposalError]:
                words: darray[i64] = words_for([goal.i64(), level.i64()][:], chosen)
                _: i64 = try ask(line, reply, ProposalQuestion.Hints, words[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def hint(level: usize) -> bool error[ProposalError]:
                try affirmed(line, reply, ProposalQuestion.Hint, level, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def suggest(place: WitnessPlace, goal: usize, chosen: ChosenExpert, hinted: bool, goals: mutable darray[SuggestedGoal]&) -> WitnessMove error[ProposalError]:
                words: darray[i64] = words_for([place.level.i64(), place.first_goal.i64(), goal.i64(), 1 if hinted else 0][:], chosen)
                wanted.resize(place.level)
                wanted.push(goals_of(experts, chosen.expert))
                try moved(reply, (try ask(line, reply, ProposalQuestion.Suggest, words[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]), wanted[place.level], goals)

            def proceed(place: WitnessPlace, answered: WitnessReply, goals: mutable darray[SuggestedGoal]&) -> WitnessMove error[ProposalError]:
                words: i64[3] = [place.level.i64(), place.first_goal.i64(), answered.i64()]
                try moved(reply, (try ask(line, reply, ProposalQuestion.Next, words[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]), wanted[place.level], goals)

            def answer(level: usize, goal: usize) -> bool error[ProposalError]:
                try affirmed(line, reply, ProposalQuestion.Answer, level, goal) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def leave(level: usize) -> void error[ProposalError]:
                _: bool = try affirmed(line, reply, ProposalQuestion.Leave, level, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def own_route(goal: usize, fuel: usize) -> OwnRoute? error[ProposalError]:
                try own(line, reply, goal, fuel) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def show(progress: SearchProgress) -> void:
                match progress:
                    SearchProgress.Expansions(spent): counts[1] <- spent.i64()
                    SearchProgress.Evaluations(spent): counts[2] <- spent.i64()
                    _: pass

            def named(first: usize, names: view[u8]) -> void:
                number: i64 = first.i64()
                _: i64 = line.entry.call_as[fn(uintptr, i64, i64&, usize, u8&, usize, mutable i64&, usize) -> i64](line.context, ProposalQuestion.Names.i64(), &number, 1, &names[0], names.len, &reply[0], reply.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # The most numbers a reply takes for these experts and scopes of up to `width` inputs besides the slots'.
        def reply_room(experts: ProposalExperts&, width: usize) -> usize can[Abort.Panic]:
            widest: usize =
                for contract in experts.contracts |most: usize = width| -> most:
                    most <- (max(most, Rows::size(&contract.slots.inputs, slot.i64()).usize()) for slot in 0..<contract.slots.targets.count with most: usize = most)
            (max(most, (contract.inputs.count + contract.slots.targets.count) * (widest + 3)) for contract in experts.contracts with most: usize = widest + 2)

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
            raise ProposalError.Malformed if rule.examples < 0 or rule.key < -1 or rule.depth < 1 or rule.expansions < 1 or rule.nested < 1 or any place in required where place < 0
            places: darray[usize] = [place.usize() for place in required]
            goal: RouteGoal = RouteGoal{request: request, examples: rule.examples.usize(), key: key_of(rule.key), required: places[:]}
            limits: ProposalLimits =
                ProposalLimits{fuel: rule.depth.usize(), expansions: rule.expansions.usize(), nested: rule.nested.usize(), hinted: rule.hinted != 0, charged: rule.charged != 0, questions: rule.questions != 0}
            reply: mutable darray[i64] = [0 for _ in 0..<reply_room(&desk.experts, request.len)]
            wanted: mutable darray[usize] = []
            can RouteProposer with CalledProposer(ProposalLine{entry: ask, context: context}, reply[:], counts, &desk.experts, &wanted):
                return try ProposalSearch::proposed(&desk.experts, &desk.tables, goal, limits)

        def copied(words: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Small if words.len > output.len
            output[0:words.len] <- words
            Success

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
            counts[0:3] <- [0 for _ in 0..<3]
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
