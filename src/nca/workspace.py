"""Append-only workspace with provenance and rollback.

Elisa keeps which messages there are and what each came from (``native/runtime/message_logs.elisa.inc``). This side holds the
messages themselves, by their numbers there.
"""

from __future__ import annotations

from nca import native
from nca.abi import Message


class Workspace:
    def __init__(self) -> None:
        self._kernel = native.required("execution")
        self._log = self._kernel.open_log()
        self._messages: list[Message] = []

    @property
    def spent(self) -> float:
        """Total declared cost of the module invocations executed against this workspace."""
        return self._kernel.spent_in(self._log)  # type: ignore[no-any-return]

    def spend(self, cost: float) -> None:
        self._kernel.spend_in(self._log, cost)

    def post(self, message: Message) -> None:
        """Admit a fresh message or reuse the exact previously admitted object.

        Identifiers never change their message binding. Parents must already
        exist; payloads must be immutable or treated as immutable by callers.
        """
        kernel, log = self._kernel, self._log
        parents = kernel.message_numbers(log, message.parents) if message.parents else ()
        try:
            kernel.post_message(log, message.message_id, parents)
        except kernel.LogError as error:
            if error.variant == "Unknown":
                missing = [name for name, number in zip(message.parents, parents) if number < 0]
                raise ValueError(f"unknown parent messages: {missing}") from None
            if self.get(message.message_id) is not message:
                raise ValueError("message identifier already names a different message") from None
        else:
            self._messages.append(message)

    def _number(self, message_id: str) -> int:
        number: int = self._kernel.message_number(self._log, message_id)
        if number < 0:
            raise KeyError(message_id)
        return number

    def get(self, message_id: str) -> Message:
        return self._messages[self._number(message_id)]

    def provenance(self, message_id: str) -> list[Message]:
        """All ancestors of ``message_id``, including itself, in posting order, so parents first."""
        numbers = self._kernel.message_provenance(self._log, self._number(message_id))
        return list(map(self._messages.__getitem__, numbers))

    def messages(self) -> list[Message]:
        """All messages in posting order."""
        return list(self._messages)

    def snapshot(self) -> int:
        return len(self._messages)

    def rollback(self, snapshot: int) -> None:
        if isinstance(snapshot, bool) or not isinstance(snapshot, int):
            raise ValueError("snapshot must be a valid workspace position")
        try:
            self._kernel.cut_log(self._log, snapshot)
        except self._kernel.LogError as error:
            raise ValueError("snapshot must be a valid workspace position") from error
        del self._messages[snapshot:]

    def __contains__(self, message_id: object) -> bool:
        return isinstance(message_id, str) and self._kernel.message_number(self._log, message_id) >= 0

    def __len__(self) -> int:
        return len(self._messages)
