"""What a rung answers as tensors of PyTorch, with the slopes that Elisa gives as their gradients: how a caller learns through a reading."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import numpy as np
import torch


def tensor(numbers: Any) -> torch.Tensor:
    return torch.from_numpy(np.array(numbers if isinstance(numbers, list) else np.asarray(numbers)))


class _Asked(torch.autograd.Function):
    @staticmethod
    def forward(ctx: Any, log: torch.Tensor, method: Callable[..., Any], decision: Any, further: dict[str, Any]) -> torch.Tensor:
        ctx.save_for_backward(log)
        ctx.terms = method.__self__, method.__name__, decision, further
        return tensor(method(log.detach(), *decision, **further))

    @staticmethod
    def backward(ctx: Any, *wanted: Any) -> Any:
        (log,), (rung, name, decision, further) = ctx.saved_tensors, ctx.terms
        asked = wanted[0].detach().cpu().double()
        if name == "risk_batch":
            weights = further.get("ordering", further.get("reading"))
            slopes = rung.risk_slopes(log.detach(), asked, *decision, ordering=weights)
        else:
            slopes = rung.slopes(log.detach(), asked, *decision, logarithmic=name == "log_distribution")
        return tensor(slopes).to(log), None, None, None


def asked(method: Callable[..., Any], log: Any, *decision: Any, **further: Any) -> torch.Tensor:
    """What a method of a rung answers to log weights, or for ``observe`` to a value."""
    if isinstance(log, torch.Tensor) and log.requires_grad and torch.is_grad_enabled():
        tracked: torch.Tensor = _Asked.apply(log, method, decision, further)
        return tracked
    return tensor(method(log, *decision, **further))
