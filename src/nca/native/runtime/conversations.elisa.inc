"""
Experts in libraries that ask others while they work (`abi/expert_requests.elisa`), within a run on bytes. A library is entered
for each turn and has returned before its question is answered, so a run keeps the experts that wait in a list, the last of
them last. Which plan answers a question was settled when the plan was found.
"""
include "../requests/foreign_requests.elisa.inc"
include "./byte_messages.elisa.inc"
include "./plan_programs.elisa.inc"
include "./answer_store.elisa.inc"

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
    messages: mutable darray[i64]
    # The least that an expert had held its answer right with before the question.
    confidence: f64

struct ByteRun:
    run: mutable PlanRun
    experts: darray[ExpertNumber]
    by: darray[Answers]
    questions: QuestionTable
    waiting: mutable darray[Conversation]
    # Whether the host keeps results of each expert.
    stored: darray[bool]
    slots: SlotInputs
    # What was said in the slots that libraries called, if the run keeps a trail and has such libraries.
    filled: mutable SlotRecord&?
    # Within how many others this run is, each in a slot of the one before.
    level: usize

include "./slot_calls.elisa.inc"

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
                    message: ValueNumber = message_kept(&store.values, heard.ports[0][:])
                    sure_of(store, message, heard.confidence)
                    try HostedRuns::answered(&asking.run, following, message, messages[:])
                TurnState.Abstained: raise HostedError.Abstained(responsible_for(asking, place))
                TurnState.Failed: raise HostedError.Failed(responsible_for(asking, place))
                TurnState.LacksLibrary: raise HostedError.Untried(responsible_for(asking, place), Shortage.Library)
                TurnState.LacksFile: raise HostedError.Untried(responsible_for(asking, place), Shortage.File)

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
            asker: mutable Conversation = asking.waiting[asking.waiting.count - 1]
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

        # Uses the result that the host has of an expert and what it is given, or has the expert asked.
        def looked_up(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[AnswerStore, Memory.Allocate, Abort.Panic]:
            match stored_answer(asking, following, store, HostedRuns::looked_for(&asking.run)):
                StoredAnswer.None: try HostedRuns::not_found(&asking.run, following)
                StoredAnswer.Kept(bytes, confidence):
                    message: ValueNumber = message_kept(&store.values, bytes[:])
                    sure_of(store, message, confidence)
                    try HostedRuns::found(&asking.run, following, message)

        def stored_answer(asking: ByteRun&, following: Following&, store: ByteMessages&, place: i64) -> StoredAnswer can[AnswerStore, Memory.Allocate, Abort.Panic]:
            return StoredAnswer.None if not asking.stored[place]
            inputs: darray[ValueNumber] = HostedRuns::looked_inputs(&asking.run, following)
            given: darray[view[u8]] = given_bytes(store, inputs[:])
            AnswerStore.find(asking.experts[place], given[:])

        # Has an expert answer that asks nobody, and the host take in what it says.
        def expert_asked(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&, place: i64) -> void error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            message: ValueNumber = |store|
                inputs: darray[ValueNumber] = HostedRuns::inputs(&asking.run, following)
                try (answer_taken_in(asking, store, place, inputs[:], store.confidence) can Global{Read,Write})
            nothing: i64[1] = [0]
            try HostedRuns::answered(&asking.run, following, message, nothing[0:0])

        # What an expert says, which the host takes in with how sure that expert alone is. The answers before it were sure to `before`.
        def answer_taken_in(asking: ByteRun&, store: mutable ByteMessages&, place: i64, inputs: view[ValueNumber], before: f64) -> ValueNumber error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            store.confidence <- 1.0
            answer: ValueNumber = |store|
                try answer_to(asking, store, place, inputs)
            if asking.stored[place]:
                given: darray[view[u8]] = given_bytes(store, inputs)
                AnswerStore.keep(asking.experts[place], given[:], bytes_of(store, answer), store.confidence) can Global{Read,Write}
            store.confidence <- min(before, store.confidence)
            answer

        def answer_to(asking: ByteRun&, store: mutable ByteMessages&, place: i64, inputs: view[ValueNumber]) -> ValueNumber error[HostedError] can[AskedExperts, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return try own_answer(store, asking.experts[place], responsible_for(asking, place), inputs) if store.steps[place] == null
            match library_answer(store, asking.experts[place], inputs):
                Asked.Answered(message): message
                Asked.Abstained: raise HostedError.Abstained(responsible_for(asking, place))
                Asked.Failed: raise HostedError.Failed(responsible_for(asking, place))
                Asked.Untried(shortage): raise HostedError.Untried(responsible_for(asking, place), shortage)

        # Does what the run wants of an expert that its host does not answer for.
        def follower_turn(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            match HostedRuns::turn(following):
                ExpertTurn.Question: try question_put(asking, following, store)
                ExpertTurn.Delivery: try HostedRuns::delivered(&asking.run, following)
                ExpertTurn.Lookup: try looked_up(asking, following, store)
                ExpertTurn.Resumption: try conversation_resumed(asking, following, store)
                ExpertTurn.None:
                    place: i64 = get HostedRuns::wanted(&asking.run, following) else return
                    if asking.questions.libraries[place] is library:
                        try conversation_begun(asking, following, store, place, library)
                    elif store.steps[place] is BoundStep.Slots(entry):
                        try slots_served(asking, following, store, place, entry)
                    else:
                        try (expert_asked(asking, following, store, place) can Global{Read,Write})

        # Goes on by one turn of an expert. Where somebody abstains while an expert waits, that one goes on without an answer.
        def went_further(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            catch (further(asking, following, store) can Global{Read,Write}):
                _: return
                error reason:
                    raise reason if asking.waiting.count == 0 or not (reason is HostedError.Abstained(_))
                    try HostedRuns::unanswered(&asking.run, following)

        def further(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> void error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            try followed_in_libraries(&asking.run, asking.experts[:], asking.by[:], following, store)
            if not HostedRuns::has_ended(following):
                try (follower_turn(asking, following, store) can Global{Read,Write})

        def last_message(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> ValueNumber error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            while not HostedRuns::has_ended(following) |asking, store, following| -> HostedRuns::last(&asking.run, following):
                try (went_further(asking, following, store) can Global{Read,Write})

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
        def ended_with(asking: mutable ByteRun&, following: mutable Following&, store: mutable ByteMessages&) -> darray[u8] error[HostedError] can[AskedExperts, AnswerStore, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            catch (last_message(asking, following, store) can Global{Read,Write}):
                last: message_bytes(store, last)
                error reason:
                    conversations_dropped(asking)
                    raise reason
