"""The messages of a run and what each came from (`NCA.Workspace`)."""

import random

import pytest

from nca.abi import Message
from nca.workspace import Workspace


def test_the_log_agrees_with_a_plain_one_over_random_calls() -> None:
    """Posting, reposting, unknown parents, taken names, ancestors and cuts, against lists of names."""
    rng = random.Random(4)
    cuts = 0
    for _ in range(40):
        workspace, posted = Workspace(), list[Message]()
        for step in range(80):
            names = [message.message_id for message in posted]
            draw = rng.random()
            if draw < 0.08:
                kept = rng.randint(0, len(posted))
                cuts += kept < len(posted)
                workspace.rollback(kept)
                del posted[kept:]
            elif draw < 0.15 and posted:
                workspace.post(rng.choice(posted))
            elif draw < 0.22 and posted:
                with pytest.raises(ValueError, match="already names"):
                    workspace.post(Message("t", step, "input", (), rng.choice(names)))
            elif draw < 0.29:
                with pytest.raises(ValueError, match=r"unknown parent messages: \['absent'\]"):
                    workspace.post(Message("t", step, "input", (*names[:2], "absent")))
            else:
                parents = tuple(rng.choices(names, k=rng.randint(0, 3))) if names else ()
                # A name may come back once its message is gone.
                name = rng.choice([f"n{rng.randrange(200)}", f"ø\n{step}"])
                if name not in names:
                    posted.append(Message("t", step, "input", parents, name))
                    workspace.post(posted[-1])
            assert workspace.messages() == posted and len(workspace) == workspace.snapshot() == len(posted)
            assert all((name in workspace) == any(name == message.message_id for message in posted)
                       for name in ("n1", "n2", "absent"))
            if posted:
                asked = rng.choice(posted)
                assert workspace.get(asked.message_id) is asked
                needed = {asked.message_id}
                for message in reversed(posted):
                    needed.update(message.parents if message.message_id in needed else ())
                assert workspace.provenance(asked.message_id) == [
                    message for message in posted if message.message_id in needed]
    assert cuts > 50


def test_a_log_refuses_what_is_not_there() -> None:
    workspace = Workspace()
    workspace.post(Message("t", 1, "input", (), "first"))
    for position in (-1, 2, True, "1"):
        with pytest.raises(ValueError, match="valid workspace position"):
            workspace.rollback(position)  # type: ignore[arg-type]
    for ask in (workspace.get, workspace.provenance):
        with pytest.raises(KeyError):
            ask("second")
    assert 1 not in workspace and "first" in workspace
    workspace.spend(0.25)
    workspace.spend(0.5)
    assert workspace.spent == 0.75
