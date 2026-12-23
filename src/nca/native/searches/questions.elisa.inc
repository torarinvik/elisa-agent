"""
The account of the questions that a search by suggestions puts to someone who answers them for the caller. A batch of
questions is begun as a whole or refused as a whole: those not answered before, each counted once, must fit within the
limit together with what other batches still hold. A question is charged when it is about to be asked, so also if the
asking fails, and one answered before costs nothing. Questions have the caller's numbers, -1 for one without, which is
asked every time. Answers stay with the caller, who numbers them.
"""
include "../planner/rows.elisa.inc"

struct QuestionAccount:
    memory: owned region
    limit: i64
    labels: mutable i64
    # What batches under way have still to ask.
    reserved: mutable i64
    # The caller's number of the answer to each question with a number.
    answers: mutable NumberMap @memory

struct QuestionBatch:
    memory: owned region
    questions: darray[i64] @memory
    fresh: darray[bool] @memory
    answers: mutable darray[i64] @memory
    held: mutable i64
    # The place of the question being asked, or the first yet to be looked at.
    place: mutable usize

module QuestionAccounts:
    public:
        def opened(limit: i64) -> QuestionAccount can[Memory.Allocate, Abort.Panic]:
            region memory(1024)
            QuestionAccount{memory: move memory, limit: limit, labels: 0, reserved: 0, answers: NumberMaps::empty()}

        def labels(account: QuestionAccount&) -> i64:
            account.labels

        def reserved(account: QuestionAccount&) -> i64:
            account.reserved

        # Whether the questions not answered before fit within the limit.
        def fits(account: QuestionAccount&, questions: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            wanted: darray[bool] = fresh(account, questions)
            counted(wanted[:]) <= account.limit - account.labels - account.reserved

        def begun(account: mutable QuestionAccount&, questions: view[i64]) -> QuestionBatch can[Memory.Allocate, Abort.Panic]:
            region memory(1024)
            wanted: darray[bool] @memory = fresh(account, questions)
            held: i64 = counted(wanted[:])
            account.reserved <- account.reserved + held
            QuestionBatch{memory: move memory, questions: questions.clone(), fresh: wanted, answers: [-1 for _ in questions], held: held, place: 0}

        # The place of the next question to ask, which is charged, or -1 where all are answered.
        def next(account: mutable QuestionAccount&, batch: mutable QuestionBatch&) -> i64 can[Abort.Panic]:
            while batch.place < batch.fresh.count and not batch.fresh[batch.place] |batch|:
                batch.answers[batch.place] <- NumberMaps::found(&account.answers, batch.questions[batch.place], -1)
                batch.place <- batch.place + 1
            return -1 if batch.place == batch.fresh.count
            batch.held <- batch.held - 1
            account.reserved <- account.reserved - 1
            account.labels <- account.labels + 1
            batch.place.i64()

        # Keeps the caller's number of the answer to the question that `next` gave.
        def answered(account: mutable QuestionAccount&, batch: mutable QuestionBatch&, answer: i64) -> void can[Memory.Allocate, Abort.Panic]:
            NumberMaps::put(&account.answers, batch.questions[batch.place], answer) if batch.questions[batch.place] >= 0
            batch.answers[batch.place] <- answer
            batch.place <- batch.place + 1

        # Whether `next` gave a question that has no answer yet.
        def asking(batch: QuestionBatch&) -> bool can[Abort.Panic]:
            batch.place < batch.fresh.count and batch.fresh[batch.place]

        def answers(batch: QuestionBatch&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            batch.answers[:].clone()

        # Gives back what the batch holds and will not ask.
        def released(account: mutable QuestionAccount&, batch: mutable QuestionBatch&) -> void:
            account.reserved <- account.reserved - batch.held
            batch.held <- 0

    private:
        # Whether each question has to be asked: no answer is known and it does not come before in the batch.
        def fresh(account: QuestionAccount&, questions: view[i64]) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            for question in questions |seen: mutable NumberMap = NumberMaps::empty(), wanted: darray[bool] = []| -> wanted:
                wanted.push(question < 0 or not (NumberMaps::holds(&account.answers, question) or NumberMaps::holds(&seen, question)))
                NumberMaps::put(&seen, question, 0) if question >= 0

        def counted(wanted: view[bool]) -> i64:
            (count + (1 if new else 0) for new in wanted with count: i64 = 0)
