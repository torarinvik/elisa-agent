"""The native decisions from evidence give exactly the answers of their Python references."""

import math
from dataclasses import replace
from random import Random

import pytest

import nca.evidence as evidence
import nca.router as router
from nca.evidence import verification
from nca.evidence.trust import Trust, verified
from nca.native import load
from nca.objects import Attestation

STATS = load("stats")
pytestmark = pytest.mark.skipif(STATS is None, reason="Elisa statistics kernel is not built")


def _without_native(monkeypatch: pytest.MonkeyPatch) -> None:
    for module in (evidence, router, verification):
        monkeypatch.setattr(module, "_STATS", None)


def _flags(random: Random, count: int, rate: float) -> list[bool]:
    return [random.random() < rate for _ in range(count)]


def test_sign_test_is_exact_at_every_level(monkeypatch: pytest.MonkeyPatch) -> None:
    random = Random(3)
    cases = [(_flags(random, count, 0.5), _flags(random, count, random.random()),
              random.choice([0.05, 0.5, 2.0 ** -random.randrange(1, 60), 5e-324]))
             for count in (0, 1, 5, 64, 65, 200) for _ in range(20)]
    # A chance equal to the level does not accept; the next larger level does.
    for wins in (1, 40, 53, 54, 1022, 1074):
        level = 2.0 ** -wins
        cases += [([False] * wins, [True] * wins, level),
                  ([False] * wins, [True] * wins, math.nextafter(level, 1.0))]
    # Chances below the range of a float.
    cases += [([False] * wins + [True], [True] * wins + [False], 0.05) for wins in (1075, 1100, 2000)]
    found = [router.sign_test(*case) for case in cases]
    _without_native(monkeypatch)
    assert found == [router.sign_test(*case) for case in cases]


def test_promotion_picks_the_references_challenger(monkeypatch: pytest.MonkeyPatch) -> None:
    random = Random(4)
    families = [(_flags(random, count, 0.5),
                 [_flags(random, count, random.uniform(0.4, 1.0)) for _ in range(random.randrange(1, 6))])
                for count in (1, 12, 40) for _ in range(30)]
    # The first of equal challengers wins.
    families.append(([False] * 12, [[False] * 12, [True] * 12, [True] * 12]))
    found = [evidence._supported(base, challengers, 0.05) for base, challengers in families]
    assert any(best is None for best in found) and found[-1] is not None and found[-1][0] == 1
    _without_native(monkeypatch)
    assert found == [evidence._supported(base, challengers, 0.05) for base, challengers in families]


def test_audits_and_verifiers_match(monkeypatch: pytest.MonkeyPatch) -> None:
    random = Random(5)
    rounds = [([random.choice([0.0, 1.0, random.random(), random.random() * 1e-3]) for _ in range(count)],
               _flags(random, count, 0.3), _flags(random, count, 0.5), random.uniform(1e-6, 0.2))
              for count in range(60)]
    risks = [tuple(random.choice([0.0, 1.0, random.random()]) for _ in range(3)) for _ in range(200)]

    def answers() -> list[object]:
        return [(evidence.audit(reports, failures), evidence.audit(reports, failures, independent=False),
                 verification.verifier_rates(accepted, failures, level))
                for reports, failures, accepted, level in rounds] + [
            verification.verified_bound(*risk) for risk in risks]

    found = answers()
    _without_native(monkeypatch)
    assert found == answers()


def test_signed_claims_are_checked_without_the_cryptography_package() -> None:
    issuer = "ed25519:fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"  # RFC 8032's third key
    signature = ("8916ccb5ebdb82455d5d1ab311098ae781e66fa64c0f422fb11335d85c387b13"
                 "9ea319995dcff8f6c375773fb3d6ea94a4ef0889f81595542d067ff7b30f2705")
    claim = Attestation("sha256:" + "0" * 64, "claim", {"value": 1}, issuer, signature)
    assert verified(claim) and Trust([issuer]).accepts(claim) and not Trust([]).accepts(claim)
    # The same signature with the group's order added to its second half.
    order = 2 ** 252 + 27742317777372353535851937790883648493
    raised = int.from_bytes(bytes.fromhex(signature[64:]), "little") + order
    wrong = [signature[:64] + raised.to_bytes(32, "little").hex(), signature[:-2], "00" * 64, "not hexadecimal"]
    wrong += [f"{int(signature, 16) ^ 1 << place:0128x}" for place in range(0, 512, 37)]
    assert not any(verified(replace(claim, signature=other)) for other in wrong)
    assert not verified(replace(claim, claim={"value": 2}))
    assert not verified(replace(claim, issuer=issuer[:-2] + "26"))
