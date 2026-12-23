"""The Python reference of the native accounts of questions and numbers for values.

Its functions take what those of the ``searches`` kernel take and answer the same."""

from collections.abc import Sequence
from dataclasses import dataclass, field
from math import isfinite
from typing import Any


def value_key(value: Any) -> tuple[Any, ...]:
    """Preserve scalar and container types; refuse values without a safe key."""
    if type(value) in (type(None), bool, int, str, bytes):
        return (type(value).__name__, value)
    if type(value) is float:
        if not isfinite(value):
            raise TypeError("nonfinite float is not safely memoizable")
        return ("float", value.hex())
    if type(value) in (tuple, list):
        return (type(value).__name__, tuple(value_key(item) for item in value))
    if type(value) is dict and all(type(key) is str for key in value):
        return ("dict", tuple((key, value_key(value[key])) for key in sorted(value)))
    raise TypeError("value is not safely memoizable")


def value_table() -> dict[tuple[Any, ...], int]:
    return {}


def value_number(table: dict[tuple[Any, ...], int], value: Any, kinds: Sequence[type]) -> int:
    try:
        return table.setdefault(value_key(value), len(table))
    except (TypeError, RecursionError):
        return -1


@dataclass
class QuestionAccount:
    limit: int
    labels: int = 0
    reserved: int = 0
    answers: dict[int, int] = field(default_factory=dict)


@dataclass
class QuestionBatch:
    questions: list[int]
    fresh: list[bool]
    answers: list[int]
    held: int
    place: int = 0


def question_account(limit: int) -> QuestionAccount:
    return QuestionAccount(limit)


def question_labels(account: QuestionAccount) -> int:
    return account.labels


def questions_reserved(account: QuestionAccount) -> int:
    return account.reserved


def _fresh(account: QuestionAccount, questions: Sequence[int]) -> list[bool]:
    return [question < 0 or question not in account.answers and question not in questions[:place]
            for place, question in enumerate(questions)]


def questions_fit(account: QuestionAccount, questions: Sequence[int]) -> bool:
    return sum(_fresh(account, questions)) <= account.limit - account.labels - account.reserved


def begin_questions(account: QuestionAccount, questions: Sequence[int]) -> QuestionBatch:
    fresh = _fresh(account, questions)
    account.reserved += sum(fresh)
    return QuestionBatch(list(questions), fresh, [-1] * len(questions), sum(fresh))


def next_question(account: QuestionAccount, batch: QuestionBatch) -> int:
    while batch.place < len(batch.fresh) and not batch.fresh[batch.place]:
        batch.answers[batch.place] = account.answers[batch.questions[batch.place]]
        batch.place += 1
    if batch.place == len(batch.fresh):
        return -1
    batch.held -= 1
    account.reserved -= 1
    account.labels += 1
    return batch.place


def keep_answer(account: QuestionAccount, batch: QuestionBatch, answer: int) -> None:
    if batch.questions[batch.place] >= 0:
        account.answers[batch.questions[batch.place]] = answer
    batch.answers[batch.place] = answer
    batch.place += 1


def question_answers(batch: QuestionBatch) -> list[int]:
    return list(batch.answers)


def release_questions(account: QuestionAccount, batch: QuestionBatch) -> None:
    account.reserved -= batch.held
    batch.held = 0
