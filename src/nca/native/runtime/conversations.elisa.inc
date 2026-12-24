"""
Experts in libraries that ask others while they work (`abi/expert_requests.elisa`), within a run on bytes. A library is entered
for each turn and has returned before its question is answered, so a run keeps the experts that wait in a list, the last of
them last. Which plan answers a question was settled when the plan was found.
"""
include "../requests/foreign_requests.elisa.inc"
include "./byte_messages.elisa.inc"

# What a run needs to know of the questions of a plan's experts. A question has the types of its inputs, by the kernel's numbers.
struct QuestionTable:
    # The library of each expert that asks, or null.
    libraries: darray[RequestLibrary?]
    # Where the questions of each expert begin, and one end more.
    first: darray[i64]
    inputs: NumberRows
    # The node that ends the plan which answers each question, or -1.
    answers: darray[i64]

# An expert that waits.
struct Conversation:
    place: i64
    heard: Heard
    # The run's numbers of what the expert was given and then told, if the run keeps a trail.
    messages: darray[i64]
    # The least that an expert had held its answer right with before the question.
    confidence: f64

struct ByteRun:
    run: mutable PlanRun
    experts: darray[ExpertNumber]
    by: darray[Answers]
    questions: QuestionTable
    waiting: mutable darray[Conversation]

extend Native:
    private:
        def responsible_for(asking: ByteRun&, place: i64) -> ExpertNumber can[Abort.Panic]:
            HostedRuns::responsible(&asking.run, asking.experts[:], asking.experts[place])

        # What an expert did in its turn: it answered, gave up, or asks.
        def turn_taken(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&, place: i64, heard: Heard, messages: darray[i64]) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            match heard.state:
                TurnState.Asking:
                    asking.waiting.push(Conversation{place: place, heard: heard, messages: messages, confidence: store.confidence})
                    try HostedRuns::asked(&asking.run, following)
                TurnState.Answered:
                    raise HostedError.Failed(responsible_for(asking, place)) if heard.ports.count != 1 or heard.ports[0].count == 0
                    store.confidence <- min(store.confidence, heard.confidence)
                    message: ValueNumber = message_kept(&store.values, heard.ports[0][:])
                    try HostedRuns::answered(&asking.run, following, message, messages[:])
                TurnState.Abstained: raise HostedError.Abstained(responsible_for(asking, place))
                TurnState.Failed: raise HostedError.Failed(responsible_for(asking, place))

        # Starts the work of an expert that asks.
        def conversation_begun(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&, place: i64, library: RequestLibrary) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            heard: Heard =
                ports: darray[darray[u8]] = [message_bytes(store, input) for input in HostedRuns::inputs(&asking.run, following)]
                ForeignRequests::begun(library, ports) can Memory.Release
            try turn_taken(asking, following, store, place, heard, HostedRuns::trailed_inputs(&asking.run, following))

        def message_bytes(store: ByteMessages&, value: ValueNumber) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            store.values.bytes[store.values.bounds[value.number]:store.values.bounds[value.number + 1]].clone()

        # Has the question of the expert that waits last answered by its plan, or by nobody.
        def question_put(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            asker: Conversation = asking.waiting[asking.waiting.count - 1]
            question: i64 = asking.questions.first[asker.place] + asker.heard.request
            raise HostedError.Undeclared(responsible_for(asking, asker.place)) if:
                asker.heard.request < 0 or question >= asking.questions.first[asker.place + 1]
                Rows::size(&asking.questions.inputs, question) != asker.heard.ports.count.i64()
            if asking.questions.answers[question] < 0:
                try HostedRuns::unanswered(&asking.run, following)
            else:
                store.confidence <- 1.0
                given: darray[ValueNumber] =
                    for port in asker.heard.ports |store, given: darray[ValueNumber] = []| -> given:
                        given.push(message_kept(&store.values, port[:]))
                types: darray[i64] = Rows::row(&asking.questions.inputs, question).clone()
                try HostedRuns::supplied(&asking.run, following, asking.questions.answers[question], types[:], given[:], asker.place, asker.messages[:])

        # Lets the expert that waits last go on.
        def conversation_resumed(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[Memory.Allocate, Abort.Panic]:
            asker: Conversation = asking.waiting[asking.waiting.count - 1]
            _ = |asking|
                _ = asking.waiting.pop()
            heard: Heard =
                reply: RequestReply =
                    if HostedRuns::answer(&asking.run, following) is answer:
                        RequestReply{answered: true, value: message_bytes(store, answer), confidence: store.confidence}
                    else:
                        ForeignRequests::refused()
                ForeignRequests::resumed(asker.heard, reply) can Memory.Release
            store.confidence <- asker.confidence
            messages: darray[i64] = HostedRuns::with_answer(&asking.run, following, asker.messages)
            try turn_taken(asking, following, store, asker.place, heard, messages)

        # Does what the run wants of an expert that its host does not answer for.
        def follower_turn(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            match HostedRuns::turn(following):
                ExpertTurn.Question: try question_put(asking, following, store)
                ExpertTurn.Delivery: try HostedRuns::delivered(&asking.run, following)
                ExpertTurn.Resumption: try conversation_resumed(asking, following, store)
                ExpertTurn.None:
                    place: i64 = get HostedRuns::wanted(&asking.run, following) else return
                    if asking.questions.libraries[place] is library:
                        try conversation_begun(asking, following, store, place, library)
                    else:
                        message: ValueNumber = |store|
                            inputs: darray[ValueNumber] = HostedRuns::inputs(&asking.run, following)
                            try own_answer(store, asking.experts[place], responsible_for(asking, place), inputs[:])
                        nothing: i64[1] = [0]
                        try HostedRuns::answered(&asking.run, following, message, nothing[0:0])

        # Goes on by one turn of an expert. Where somebody abstains while an expert waits, that one goes on without an answer.
        def went_further(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            catch further(asking, following, store):
                _: return
                error reason:
                    raise reason if asking.waiting.count == 0 or not (reason is HostedError.Abstained(_))
                    try HostedRuns::unanswered(&asking.run, following)

        def further(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try followed_in_libraries(&asking.run, asking.experts[:], asking.by[:], following, store)
            if not HostedRuns::has_ended(following):
                try follower_turn(asking, following, store)

        def last_message(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> ValueNumber error[HostedError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            while not HostedRuns::has_ended(following) |asking, store, following| -> HostedRuns::last(&asking.run, following):
                try went_further(asking, following, store)

        # Has every expert that still waits let go of its work.
        def conversations_dropped(asking: mutable ByteRun&) -> void can[Memory.Allocate, Abort.Panic]:
            for asker in asking.waiting:
                ForeignRequests::dropped(asker.heard)
            asking.waiting.clear()

    public:
        # The library of an expert that asks, which stays open until `let_go`.
        def request_library(ports: PortTable&, expert: ExpertNumber) -> RequestLibrary? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
            path: cstr = (&ports.paths[ports.path_starts[expert.number]]).cast[cstr] can Unsafe.PointerCast
            ForeignRequests::entries(get (ResidentLibraries::opened(path) can Global{Read,Write}) else return null)

        # Begins to follow a run on the messages in `store`.
        def followed_from(run: mutable PlanRun&, store: ByteMessages&, trailed: bool) -> Following error[HostedError] can[Memory.Allocate, Abort.Panic]:
            given: darray[ValueNumber] = [ValueNumber{number: number} for number in 0..<value_count(&store.values)]
            try HostedRuns::begun(run, given[:], trailed)

        # The bytes that a run ends with.
        def ended_with(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> darray[u8] error[HostedError] can[OwnExperts, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            catch last_message(asking, following, store):
                last: message_bytes(store, last)
                error reason:
                    conversations_dropped(asking)
                    raise reason
