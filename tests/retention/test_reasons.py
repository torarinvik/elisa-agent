"""Why an expert surprises, and when a new one is due (§86.3, §86.4)."""
from random import Random

import pytest

from nca.retention.reasons import NEW, Cases, Due, Evidence, Levels, Reason, reason


@pytest.mark.parametrize("evidence, why", [
    (Evidence(200, 0.05, 50, 0.1), Reason.NONE),
    (Evidence(200, 0.15, 50, 0.3), Reason.NOISE),
    (Evidence(200, 0.6, 50, 0.7), Reason.WRONG),
    (Evidence(0, 0.0, 50, 0.7), Reason.WRONG),
    (Evidence(200, 0.05, 50, 0.9, 1.0, 0.1), Reason.KNOWN_CONTEXT),
    (Evidence(200, 0.05, 50, 0.6, 0.2, 0.9), Reason.UNFAMILIAR),
    (Evidence(200, 0.05, 50, 0.5, 0.9, 0.9), Reason.UNKNOWN_CONTEXT),
    (Evidence(200, 0.05, 50, 0.95, 0.9), Reason.LASTING_CHANGE),
    (Evidence(200, 0.05, 0, 0.0), Reason.NONE),
])
def test_each_reason_is_told_by_its_row_of_the_table(evidence: Evidence, why: Reason) -> None:
    assert reason(evidence) is why


def test_noise_is_seldom_taken_for_change() -> None:
    """Proposition 86.3, by trial: one chance of failing throughout."""
    random, taken, trials = Random(0), 0, 400
    for _ in range(trials):
        cases = Cases(latest=40)
        for _ in range(300):
            cases.note("key", random.random() < 0.3)
        taken += reason(cases.evidence("key")) not in (Reason.NONE, Reason.NOISE, Reason.WRONG)
    assert taken <= 0.05 * trials


def test_a_change_is_not_taken_into_the_record_it_is_measured_against() -> None:
    cases = Cases(latest=40)
    for _ in range(200):
        cases.note("key", False)
    assert reason(cases.evidence("key")) is Reason.NONE
    for step in range(600):
        cases.note("key", True, familiar=step % 10 != 0)
        if step >= 12:
            assert reason(cases.evidence("key")) is (Reason.LASTING_CHANGE if step >= 31 else Reason.UNKNOWN_CONTEXT)
            assert reason(cases.evidence("key", elsewhere=0.0)) is Reason.KNOWN_CONTEXT
    assert {Reason.LASTING_CHANGE, Reason.UNKNOWN_CONTEXT} == NEW
    shown = cases.evidence("key")
    assert shown.before == 0 and shown.recent == 1 and shown.familiar == 0.9 and shown.latest == 40
    cases.settle("key")
    assert cases.evidence("key") == Evidence(0, 0.0, 0, 0.0)


def test_a_new_expert_is_due_only_after_its_reason_has_held() -> None:
    due = Due(windows=3)
    said = [due.note("key", why) for why in (
        Reason.UNKNOWN_CONTEXT, Reason.LASTING_CHANGE, Reason.NOISE, Reason.UNKNOWN_CONTEXT, Reason.UNKNOWN_CONTEXT,
        Reason.UNKNOWN_CONTEXT, Reason.UNKNOWN_CONTEXT)]
    assert said == [False, False, False, False, False, True, True]
    due.settle("key")
    assert not due.note("key", Reason.LASTING_CHANGE) and not due.note("other", Reason.WRONG)


def test_what_is_not_a_share_or_a_count_is_refused() -> None:
    for bad in (lambda: Evidence(-1, 0.0, 1, 0.0), lambda: Evidence(1, 1.5, 1, 0.0), lambda: Cases(0), lambda: Due(0)):
        with pytest.raises(ValueError):
            bad()
    assert Levels().allowance(0, 10) == float("inf")


def test_window_controls_and_case_counts_are_validated() -> None:
    for invalid in (0.0, 1.0, float("nan")):
        with pytest.raises(ValueError):
            Levels(delta=invalid)
    with pytest.raises(ValueError):
        Levels(low=0.8, nearly=0.2)
    with pytest.raises(ValueError):
        Levels(half=-0.1)
    with pytest.raises(ValueError):
        Evidence(True, 0, 1, 0)
    with pytest.raises(ValueError):
        Levels().allowance(-1, 2)
