"""An Elisa program's kernel gets what it lacks, is asked what it can do and carries states on (§20.9, §31.6)."""

from __future__ import annotations

import ctypes
import random
from pathlib import Path
from typing import Any

import pytest
from test_native_kernel import built, run_program

from nca.abi import Contract, Manifest, Module, Request
from nca.kernel import Kernel
from nca.planner import RoutePlanner
from nca.planner.gaps import medium, repair
from nca.planner.terms import Apply, plan_postorder

HERE = Path(__file__).parent
TYPES = ("a", "b", "c", "d", "e", "f")


class Named:
    """An expert that is never asked."""

    def __init__(self, identity: str, contract: Contract) -> None:
        self.manifest = Manifest(identity, "1", contract, effects=frozenset())

    def invoke(self, *values: Any) -> Any:
        raise AssertionError("no plan is run here")


def line(contract: Contract) -> str:
    return " ".join((*contract.inputs, "->", contract.output, ""))


def packed(lines: list[str]) -> tuple[bytes, ctypes.c_size_t]:
    text = "".join(f"{each}\n" for each in lines).encode()
    return text, ctypes.c_size_t(len(text))


def numbers(values: list[int]) -> tuple[Any, ctypes.c_size_t]:
    return (ctypes.c_int64 * max(len(values), 1))(*values), ctypes.c_size_t(len(values))


@pytest.fixture(scope="module")
def lacking(tmp_path_factory: pytest.TempPathFactory) -> Any:
    target = tmp_path_factory.mktemp("lacking") / "lacking.so"
    built(HERE / "lacking.elisa", target)
    library = ctypes.CDLL(str(target))
    library.repairs.restype = library.offers.restype = ctypes.c_int64
    return library


def worth(contract: Contract) -> float:
    total = 7
    for byte in line(contract).encode():
        total = (total * 31 + byte) % 1009
    return float(total)


def test_a_kernel_asks_for_what_the_python_repair_asks_for(lacking: Any) -> None:
    generator, output = random.Random(20), (ctypes.c_uint8 * 65536)()
    seen = {"found": 0, "lost": 0, "founded": 0, "ranked": 0, "several": 0, "required": 0, "supplied": 0}
    for _ in range(600):
        contracts = [Contract(tuple(generator.choices(TYPES, k=generator.choice([1, 1, 2]))), generator.choice(TYPES)) for _ in range(generator.randrange(5))]
        given, goal = generator.choices(TYPES, k=generator.randint(1, 2)), generator.choice(TYPES)
        hub = medium(goal)[0].type()
        makes = {Contract((generator.choice(TYPES),), generator.choice([*TYPES, hub])) for _ in range(generator.randrange(8))}
        makes |= {Contract(tuple(generator.choices(TYPES, k=2)), generator.choice(TYPES)) for _ in range(generator.randrange(8))}
        media = generator.choice([None, None, generator.sample(TYPES, 3)])
        required = [0] if media is None and generator.random() < 0.3 else []
        missing, inputs = 1 if required else generator.randint(1, 3), generator.randint(1, 2)
        ranked, attempts = generator.random() < 0.4, generator.choice([2, 10, 60])
        asked: list[str] = []

        def acquire(contract: Contract) -> Module | None:
            asked.append(line(contract))
            return Named(f"made.e{sum(each in map(line, makes) for each in asked) - 1}", contract) if contract in makes else None

        modules: list[Module] = [Named(f"example.e{number}", contract) for number, contract in enumerate(contracts)]
        repaired = repair(modules, given, goal, acquire, attempts, missing, arity=inputs, media=media, required=frozenset(required),
                          priority=worth if ranked else None)
        expected = "".join(f"{each}\n" for each in asked)
        if repaired is None:
            expected += "none"
        else:
            plan = Kernel([*modules, *repaired.acquired]).plan(Request(goal, [(name, None) for name in given], required=frozenset(required)))
            assert plan is not None
            expected += "".join(f"{node.module.manifest.module_id} " for node in plan_postorder(plan) if isinstance(node, Apply))
        length = lacking.repairs(
            *packed([line(contract) for contract in contracts]), *packed([line(contract) for contract in makes]), *packed(given), goal.encode(),
            *packed(media or []), *numbers([attempts, missing, inputs, ranked, media is not None]), *numbers(required), output, ctypes.c_size_t(len(output)))
        assert bytes(output[:max(length, 0)]).decode() == expected, (contracts, given, goal, makes, media, required, missing, inputs, ranked)
        seen["found" if repaired else "lost"] += 1
        seen["founded"] += "medium/" in expected
        seen["ranked"] += ranked and len(asked) > 1
        seen["several"] += repaired is not None and len(repaired.acquired) > 1
        seen["required"] += bool(required) and len(asked) > 0
        seen["supplied"] += "made.e" in expected
    assert min(seen.values()) > 10, seen


def test_a_kernel_offers_what_the_python_planner_offers(lacking: Any) -> None:
    generator, output, seen = random.Random(21), (ctypes.c_uint8 * 1000000)(), 0
    names = ("a", "b", "seq[a]", "seq[b]", "?x", "seq[?x]", "?y")
    for _ in range(400):
        contracts = []
        for _ in range(generator.randrange(6)):
            inputs = tuple(generator.choices(names, k=generator.randrange(4)))
            variables = [name for name in names[4:] if any(name[-2:].strip("]")[-1] in given and "?" in given for given in inputs)]
            contracts.append(Contract(inputs, generator.choice([*names[:4], *variables])))
        given, tries = generator.choices(("a", "b", "seq[a]", "seq[seq[b]]"), k=generator.randrange(4)), generator.choice([-1, -1, generator.randrange(12)])
        planner = RoutePlanner.available([Named(f"example.e{number}", contract) for number, contract in enumerate(contracts)])
        expected = "".join(" ".join(map(str, (expert, *places, kind))) + "\n" for expert, kind, places in planner.offered(given, tries))
        length = lacking.offers(*packed([line(contract) for contract in contracts]), *packed(given), ctypes.c_int64(tries), output, ctypes.c_size_t(len(output)))
        assert bytes(output[:max(length, 0)]).decode() == expected, (contracts, given, tries)
        seen += expected.count("\n") > 1
    assert seen > 100


@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_a_program_whose_kernel_grows(tmp_path: Path, level: str) -> None:
    run_program("growing", tmp_path, level)
