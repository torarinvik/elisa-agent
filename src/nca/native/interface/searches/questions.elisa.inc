"""
The C interface of an account of questions that someone answers for the caller, each new one at the price of a label
(`searches/questions.elisa.inc`). The caller numbers its questions, equal ones alike and -1 for one that is asked every
time, and its answers.

`questions_begin` reserves labels for all the questions of a batch that were not answered before, or answers 203 and
nothing changes where they do not fit within the limit. `questions_next` gives the place of the next question to ask
and charges it, or -1 where all have an answer; `questions_keep` keeps the number of its answer. `questions_end` gives
the answers' numbers, -1 for those not reached, frees the batch and gives back what it did not ask. End every batch.
`questions_labels` tells how many were asked.
"""
include "../../searches/questions.elisa.inc"

module QuestionInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Refused: i32 = 203

        def account_at(handle: uintptr) -> mutable QuestionAccount& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable QuestionAccount&] can Unsafe.PointerCast

        def batch_at(handle: uintptr) -> mutable QuestionBatch& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable QuestionBatch&] can Unsafe.PointerCast

        def dropped[T](value: T) -> void can[Memory.Release]:
            destroy value

    public:
        def open(limit: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1 or limit < 0
            handle[0] <-
                address = calloc(1, size_of(QuestionAccount))
                assert address != 0
                _ =
                    place: mutable QuestionAccount& = account_at(address)
                    place[0] <- QuestionAccounts::opened(limit)
                address
            Success

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable QuestionAccount& = account_at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def begin(handle: uintptr, questions: view[i64], batch: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or batch.len != 1 or any question in questions where question < -1
            return Refused if not QuestionAccounts::fits(account_at(handle), questions)
            batch[0] <-
                address = calloc(1, size_of(QuestionBatch))
                assert address != 0
                _ =
                    place: mutable QuestionBatch& = batch_at(address)
                    place[0] <- QuestionAccounts::begun(account_at(handle), questions)
                address
            Success

        def next(handle: uintptr, batch: uintptr, place: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or batch == 0 or place.len != 1
            place[0] <- QuestionAccounts::next(account_at(handle), batch_at(batch))
            Success

        def keep(handle: uintptr, batch: uintptr, answer: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or batch == 0 or answer < 0 or not QuestionAccounts::asking(batch_at(batch))
            QuestionAccounts::answered(account_at(handle), batch_at(batch), answer)
            Success

        def end(handle: uintptr, batch: uintptr, answers: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or batch == 0
            _ = |answers|
                given: darray[i64] = QuestionAccounts::answers(batch_at(batch))
                return Shape if given.count != answers.len
                for place, answer in given.enumerate() |answers|:
                    answers[place] <- answer
            QuestionAccounts::released(account_at(handle), batch_at(batch))
            region place_scope:
                place: mutable QuestionBatch& = batch_at(batch)
                dropped(move place[0])
            free(batch.cast[heap void&] can Unsafe.PointerCast)
            Success

        def labels(handle: uintptr) -> i64 can[Unsafe.PointerCast]:
            return 0 if handle == 0
            QuestionAccounts::labels(account_at(handle))

export fn elisa_agent_questions_open(limit: i64, questions: mutable view[uintptr]) -> i32 = QuestionInterface::open
export fn elisa_agent_questions_close(questions: uintptr) -> void = QuestionInterface::close
export fn elisa_agent_questions_begin(questions: uintptr, numbers: view[i64], batch: mutable view[uintptr]) -> i32 = QuestionInterface::begin
export fn elisa_agent_questions_next(questions: uintptr, batch: uintptr, place: mutable view[i64]) -> i32 = QuestionInterface::next
export fn elisa_agent_questions_keep(questions: uintptr, batch: uintptr, answer: i64) -> i32 = QuestionInterface::keep
export fn elisa_agent_questions_end(questions: uintptr, batch: uintptr, answers: mutable view[i64]) -> i32 = QuestionInterface::end
export fn elisa_agent_questions_labels(questions: uintptr) -> i64 = QuestionInterface::labels
