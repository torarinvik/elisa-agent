"""The native Kernel plans and runs as the Python one does, and answers a program that has no Python (§20, §31.6)."""

from __future__ import annotations

import ctypes
import json
import os
import random
import subprocess
from array import array
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Message, Request
from nca.kernel import Kernel
from nca.planner import Map
from nca.planner.terms import plan_postorder
from nca.runtime import BudgetExceeded, RiskLedger, execute
from nca.workspace import Workspace

HERE = Path(__file__).parent
TYPES = ("a", "b", "c", "d", "e", "seq[a]", "seq[b]", "seq[d]")
CALLED = ("f", "g", "seq[f]")
UNREACHABLE, CALLS, FUNDS, ABSTAINED = -1, -2, -3, -4

LIBRARY = '''
include "expert_abi.elisa"

def word(value: i64, output: mutable view[u8], first: usize) -> void can[Abort.Panic]:
    for place in 0..<8 |output|:
        output[first + place] <- ((value >> (8 * place.i64())) & 255).u8()

def mark(sum: i64, output: mutable view[u8], first: usize) -> void can[Abort.Panic]:
    output[first] <- (sum % 256).u8()
    output[first + 1] <- {number}

def sequence(sum: i64, output: mutable view[u8]) -> i64 can[Abort.Panic]:
    word(sum % 4, output, 0)
    for place in 0..<(sum % 4).usize() |output|:
        word(2, output, 8 + 10 * place)
        mark(sum + place.i64(), output, 16 + 10 * place)
    8 + 10 * (sum % 4)

def atom(sum: i64, output: mutable view[u8]) -> i64 can[Abort.Panic]:
    mark(sum, output, 0)
    2

def answered(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Abort.Panic]:
    sum: i64 =
        for port, start in starts.enumerate() |sum: i64 = {number}| -> sum:
            sum <- ((total * 31 + byte.i64()) % 65521 for byte in storage[start:stops[port]] with total: i64 = sum)
    confidence[0] <- 1.0 - (sum % {doubts}).f64() / 64.0
    return 0 if sum % {abstains} == 0
    {shape}(sum, output)

def described(output: mutable view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
    contract: ManifestContract = ManifestContract{{inputs: [{inputs}], output: "{output}", slots: []}}
    Manifests::written(ExpertManifest{{identity: "example.e{number}", version: "1", contract: contract, costs: ManifestCosts{{cost: {cost}, calls: [], expected: null}}, effects: {effects}, entries: ["nca_step_v2"]}}, output)

export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = answered
export fn nca_manifest_v1(output: mutable view[u8]) -> i64 = described
'''

# An expert that calls each of its slots on some of its own inputs, once or twice, and goes on from what came of it.
CALLING = LIBRARY.split("def answered(")[0] + '''
def folded(sum: i64, bytes: view[u8]) -> i64:
    ((total * 31 + byte.i64()) % 65521 for byte in bytes with total: i64 = sum)

# What the sum is after calling a slot, or -1 where the expert gives up.
def called(slots: SlotCalls&, slot: i64, sum: i64, storage: view[u8], starts: view[i64], stops: view[i64]) -> i64 can[Abort.Panic, Memory.Allocate, Global{{Read,Write}}]:
    output: mutable darray[u8] = [0 for _ in 0..<4096]
    catch (Slots::call(slots, slot, storage, starts, stops, output[:]) can Global{{Read,Write}}):
        answer: folded(sum, output[0:answer.length])
        SlotError.Abstained: (sum * 31 + 7) % 65521 if {forgives} else -1
        SlotError.Stopped: -1

def slots_called(slots: SlotCalls&, start: i64, storage: view[u8], starts: view[i64], stops: view[i64]) -> i64 can[Abort.Panic, Memory.Allocate, Global{{Read,Write}}]:
    given: usize[{slots}] = [{given}]
    for slot, count in given.enumerate() |sum: i64 = start| -> sum:
        for _ in 0..<(1 + (sum % 2).usize()) |sum|:
            sum <- called(slots, slot.i64(), sum, storage, starts[0:count], stops[0:count]) can Global{{Read,Write}}
            return -1 if sum < 0

def answered(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&, slots: SlotCalls&) -> i64 can[Abort.Panic, Memory.Allocate, Global{{Read,Write}}]:
    start: i64 = (folded(sum, storage[start:stops[port]]) for port, start in starts.enumerate() with sum: i64 = {number})
    sum: i64 = slots_called(slots, start, storage, starts, stops) can Global{{Read,Write}}
    return 0 if sum < 0
    confidence[0] <- 1.0 - (sum % {doubts}).f64() / 64.0
    {shape}(sum, output)

def described(output: mutable view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
    contract: ManifestContract = ManifestContract{{inputs: [{inputs}], output: "{output}", slots: [{contracts}]}}
    calls: darray[ManifestCalls] = [ManifestCalls{{fixed: 2.0, per_element: 0.0}} for _ in contract.slots]
    Manifests::written(ExpertManifest{{identity: "example.e{number}", version: "1", contract: contract, costs: ManifestCosts{{cost: {cost}, calls: calls, expected: null}}, effects: {effects}, entries: ["nca_step_v3"]}}, output)

export fn nca_step_v3(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&, slots: SlotCalls&) -> i64 = answered
export fn nca_manifest_v1(output: mutable view[u8]) -> i64 = described
'''


# An expert that asks two others about the number it is given. 0 it knows, for 200 it asks what it may not, for 202 it gives two
# inputs for one, and 201 it leaves.
ASKING = '''
include "expert_requests.elisa"
include "expert_abi.elisa"

def told(number: u8) -> Requested::Progress can[Requests, Abort.Panic, Memory.Allocate]:
    return Requested::answered([0], 1.0) if number == 0
    return Requested::abstained() if number == 201
    first: RequestReply = Requests.ask(0 if number != 200 else 7, [[number]] if number != 202 else [[number], [number]])
    second: RequestReply = Requests.ask(1, [[number]])
    answer: u8 = 1 + (first.value[0] if first.answered else 50) + (second.value[0] if second.answered else 100)
    return Requested::answered([answer], 1.0) if number == 6
    Requested::answered([answer], 0.5 * first.confidence if first.answered else 0.5)

def started(number: u8) -> Requested::Progress can[Abort.Panic, Memory.Allocate]:
    can Requests with Requested::Suspended():
        return told(number)

def begin(storage: view[u8], starts: view[i64], stops: view[i64], turn: mutable RequestTurn&, receiver: TurnReceiver&) -> i64 can[Abort.Panic, Memory.Allocate]:
    progress: Requested::Progress = started(storage[starts[0].usize()])
    Requested::given(move progress, turn, receiver) can Global{{Read,Write}}

# Who cannot answer its questions gets nothing from it.
def silent(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64:
    -1

def described(output: mutable view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
    contract: ManifestContract = ManifestContract{{inputs: ["example.n"], output: "example.{name}", slots: []}}
    entries: darray[sview] = ["nca_step_v2", "nca_request_begin_v1"]
    Manifests::written(ExpertManifest{{identity: "example.{name}", version: "1", contract: contract, costs: ManifestCosts{{cost: 1.0, calls: [], expected: null}}, effects: [], entries: entries}}, output)

export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = silent
export fn nca_request_begin_v1(storage: view[u8], starts: view[i64], stops: view[i64], turn: mutable RequestTurn&, receiver: TurnReceiver&) -> i64 = begin
export fn nca_request_resume_v1(cell: u64, generation: u64, reply: view[u8], outcome: i64, confidence: f64, turn: mutable RequestTurn&, receiver: TurnReceiver&) -> i64 = Requested::resumed
export fn nca_request_cancel_v1(cell: u64, generation: u64) -> i64 = Requested::cancelled
export fn nca_manifest_v1(output: mutable view[u8]) -> i64 = described
'''


class Abstained(Exception):
    pass


@dataclass
class Expert:
    """The same expert for the Python Kernel: a sequence is a list, and other values are bytes."""

    number: int
    contract: Contract
    cost: float
    abstains: int
    asked: list[int] = field(default_factory=list)
    doubts: int = 1
    """It holds its answer wrong with one of so many chances, or never where there is one."""
    reported: float = 0.0

    @property
    def manifest(self) -> Manifest:
        return Manifest(f"example.e{self.number}", "1", self.contract, cost=self.cost, effects=frozenset())

    def invoke(self, *inputs: Any) -> Any:
        self.asked.append(self.number)
        total = self.number
        for value in inputs:
            total = folded(total, encoded(value))
        if total % self.abstains == 0:
            raise Abstained(self.number)
        return self.shaped(total)

    def risk(self, output: Any, *inputs: Any) -> float:
        """What it said of the answer that it gave last."""
        return self.reported

    def shaped(self, total: int) -> Any:
        self.reported = total % self.doubts / 64
        if self.contract.output.startswith("seq["):
            return [bytes([(total + place) % 256, self.number]) for place in range(total % 4)]
        return bytes([total % 256, self.number])

    def source(self, effects: str = "[]") -> str:
        return LIBRARY.format(number=self.number, abstains=self.abstains, doubts=self.doubts, cost=self.cost, effects=effects, output=self.contract.output,
                              shape="sequence" if self.contract.output.startswith("seq[") else "atom",
                              inputs=", ".join(f'"{name}"' for name in self.contract.inputs))


@dataclass
class Caller(Expert):
    """An expert whose slots each take some of its first inputs."""

    forgives: bool = False

    @property
    def manifest(self) -> Manifest:
        return Manifest(f"example.e{self.number}", "1", self.contract, cost=self.cost, calls=tuple(Calls(2.0) for _ in self.contract.slots), effects=frozenset())

    def invoke(self, *values: Any) -> Any:
        self.asked.append(self.number)
        count = len(self.contract.slots)
        fillings, inputs, total = values[:count], values[count:], self.number
        for value in inputs:
            total = folded(total, encoded(value))
        for (names, _), filling in zip(self.contract.slots, fillings, strict=True):
            for _ in range(1 + total % 2):
                try:
                    total = folded(total, encoded(filling(*inputs[:len(names)])))
                except Abstained as error:
                    if not self.forgives:
                        raise Abstained(self.number) from error
                    total = (total * 31 + 7) % 65521
        return self.shaped(total)

    def source(self, effects: str = "[]") -> str:
        slots = self.contract.slots
        contracts = [f'ManifestSlot{{inputs: [{", ".join(json.dumps(name) for name in names)}], output: "{output}"}}' for names, output in slots]
        return CALLING.format(number=self.number, doubts=self.doubts, cost=self.cost, effects=effects, output=self.contract.output, slots=len(slots),
                              shape="sequence" if self.contract.output.startswith("seq[") else "atom", contracts=", ".join(contracts),
                              given=", ".join(str(len(names)) for names, _ in slots), forgives=str(self.forgives).lower(),
                              inputs=", ".join(f'"{name}"' for name in self.contract.inputs))


def folded(total: int, encoding: bytes) -> int:
    for byte in encoding:
        total = (total * 31 + byte) % 65521
    return total


def encoded(value: Any) -> bytes:
    if isinstance(value, bytes):
        return value
    parts = [encoded(element) for element in value]
    return len(parts).to_bytes(8, "little") + b"".join(len(part).to_bytes(8, "little") + part for part in parts)


def tools() -> tuple[Path, Path]:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build experts and programs without Python")
    return Path(compiler), Path(runtime)


def built(source: Path, target: Path) -> None:
    compiler, runtime = tools()
    native.build_expert(compiler, source, runtime, target)


@pytest.fixture(scope="module")
def answers(tmp_path_factory: pytest.TempPathFactory) -> Any:
    target = tmp_path_factory.mktemp("answers") / "answers.so"
    built(HERE / "answers.elisa", target)
    library = ctypes.CDLL(str(target))
    library.kernel_answers.restype = ctypes.c_int64
    library.kernel_risk.restype = ctypes.c_double
    return library


def drawn_value(generator: random.Random, name: str) -> Any:
    if name.startswith("seq["):
        return [drawn_value(generator, name[4:-1]) for _ in range(generator.randrange(4))]
    return bytes(generator.randrange(256) for _ in range(generator.randint(1, 3)))


def drawn_experts(generator: random.Random) -> list[Expert]:
    return [Expert(number, Contract(tuple(generator.choices(TYPES, k=generator.choice([1, 1, 1, 2, 2, 3]))),
                                    generator.choice(TYPES)), generator.choice([0.5, 1.0, 2.25]),
                   generator.choice([7, 65521]), doubts=8) for number in range(10, 22)]


def drawn_callers(generator: random.Random, experts: list[Expert]) -> list[Expert]:
    """Experts whose slots others can fill, also earlier ones of these. No other expert gives what they give."""
    callers: list[Expert] = []
    for number in range(22, 28):
        fits = [expert.contract for expert in [*experts, *callers]]
        filled = generator.choice(fits)
        inputs = (*filled.inputs, *generator.choices(TYPES, k=generator.randrange(2)))
        slots = tuple((filled.inputs, filled.output) for _ in range(generator.choice([1, 1, 2])))
        callers.append(Caller(number, Contract(inputs, generator.choice(CALLED), slots), generator.choice([0.5, 1.0]), 1, doubts=8, forgives=generator.random() < 0.5))
    return callers


@pytest.fixture(scope="module", params=range(3))
def installed(request: pytest.FixtureRequest, tmp_path_factory: pytest.TempPathFactory) -> Iterator[tuple[Path, list[Expert]]]:
    folder = tmp_path_factory.mktemp("installed")
    experts = drawn_experts(random.Random(request.param))
    experts += drawn_callers(random.Random(100 + request.param), experts)
    for expert in experts:
        source = folder / f"e{expert.number}.elisa"
        source.write_text(expert.source())
        built(source, source.with_suffix(".so"))
    yield folder, experts


def referred(experts: list[Expert], given: list[tuple[str, Any]], wanted: str, calls: int | None,
             funds: float | None, ledger: RiskLedger) -> tuple[Any, int, float, bool]:
    """What the Python Kernel answers, or why it has no answer, what was asked and spent, and whether the plan maps. ``ledger``
    gets what the experts reported."""
    for expert in experts:
        expert.asked.clear()
    plan, workspace = Kernel(experts).plan(Request(wanted, given)), Workspace()
    if plan is None:
        return UNREACHABLE, 0, 0.0, False
    try:
        answer = execute(plan, [Message(name, value, "given") for name, value in given], workspace,
                         10**6 if calls is None else calls, cost_budget=funds, ledger=ledger)
    except BudgetExceeded as error:
        return (FUNDS if "cost" in str(error) else CALLS), 0, 0.0, False
    except Abstained as error:
        return ABSTAINED - 100 * (error.args[0] - experts[0].number + 1), 0, 0.0, False
    return encoded(answer.payload), sum(len(expert.asked) for expert in experts), workspace.spent, any(
        isinstance(node, Map) for node in plan_postorder(plan))


def test_answers_as_the_python_kernel(answers: Any, installed: tuple[Path, list[Expert]]) -> None:
    folder, experts = installed
    generator, seen = random.Random(str([expert.contract for expert in experts])), {"answers": 0, "joined": 0, "mapped": 0, "filled": 0, "doubted": 0, "refusals": 0}
    output, spent = (ctypes.c_uint8 * 65536)(), (ctypes.c_double * 2)()
    for _ in range(200):
        given = [(name, drawn_value(generator, name)) for name in generator.choices(TYPES, k=generator.randint(1, 3))]
        wanted, each = generator.choice([*TYPES, *CALLED, "seq[c]", "seq[e]"]), None
        if generator.random() < 0.4:
            # What an expert makes of an element, wanted of each element of a sequence.
            each = generator.choice(experts).contract
        elif generator.random() < 0.5:
            asked_for = generator.choice([expert.contract for expert in experts if expert.contract.slots])
            wanted, given = asked_for.output, [(name, drawn_value(generator, name)) for name in asked_for.inputs]
        if each is not None:
            wanted = f"seq[{each.output}]"
            given = [(name, drawn_value(generator, name)) for name in (f"seq[{each.inputs[0]}]", *each.inputs[1:])]
        calls = generator.choice([None, None, generator.randrange(6)])
        funds = generator.choice([None, None, generator.randrange(8) * 0.75])
        ledger = RiskLedger()
        expected, asked, cost, mapped = referred(experts, given, wanted, calls, funds, ledger)
        types = "".join(f"{name}\n" for name in [*(name for name, _ in given), wanted]).encode()
        payload, ends = b"", array("q")
        for _, value in given:
            payload += encoded(value)
            ends.append(len(payload))
        length = answers.kernel_answers(
            str(folder).encode(), types, ctypes.c_size_t(len(types)), payload, ctypes.c_size_t(len(payload)),
            (ctypes.c_int64 * len(ends))(*ends), ctypes.c_size_t(len(ends)), ctypes.c_int64(-1 if calls is None else calls),
            ctypes.c_double(-1.0 if funds is None else funds), output, ctypes.c_size_t(len(output)), spent,
            ctypes.c_size_t(2))
        if isinstance(expected, bytes):
            assert (bytes(output[:max(length, 0)]), *spent) == (expected, asked, cost), (given, wanted, length)
            risk = answers.kernel_risk(str(folder).encode(), types, ctypes.c_size_t(len(types)), payload, ctypes.c_size_t(len(payload)),
                                       (ctypes.c_int64 * len(ends))(*ends), ctypes.c_size_t(len(ends)))
            assert ledger.certified and risk == ledger.charge, (given, wanted)
            seen["answers"] += 1
            seen["doubted"] += risk > 0 and any(expert.asked for expert in experts if expert.contract.slots)
            seen["joined"] += sum(bool(expert.asked) for expert in experts) > 1
            seen["mapped"] += mapped and asked > 1
            seen["filled"] += any(expert.asked for expert in experts if expert.contract.slots)
        else:
            assert length == expected, (given, wanted)
            seen["refusals"] += expected != UNREACHABLE
    assert seen["answers"] > 50 and min(seen.values()) > 0, seen


def run_program(name: str, folder: Path, level: str = "-O2") -> None:
    compiler, runtime = tools()
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "obj", "-o", folder / f"{name}.o", HERE / f"{name}.elisa"],
                   check=True, timeout=120, env=native.object_environment())
    subprocess.run(["cc", folder / f"{name}.o", runtime, "-ldl", "-lm", "-o", folder / name], check=True, timeout=30)
    subprocess.run([folder / name], cwd=folder, check=True, timeout=20)


def test_a_program_without_python(tmp_path: Path) -> None:
    (tmp_path / "experts").mkdir()
    for name in ("codec", "described", "refused"):
        built(HERE.parents[1] / "interface" / f"{name}.elisa", tmp_path / "experts" / f"{name}.so")
    for number, effects in ((30, '["io"]'), (31, "null")):
        source = tmp_path / "experts" / f"e{number}.elisa"
        source.write_text(Expert(number, Contract(("example.value",), f"example.e{number}"), 1.0, 65521).source(effects))
        built(source, source.with_suffix(".so"))
    run_program("kernel", tmp_path)


def test_values_of_a_program_never_become_bytes(tmp_path: Path) -> None:
    run_program("hosted", tmp_path)


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_a_kernel_that_changes_places_with_its_experts(tmp_path: Path, level: str) -> None:
    run_program("moved", tmp_path, level)


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_a_run_is_asked_for_an_expert_that_it_has_not(tmp_path: Path, level: str) -> None:
    run_program("unknown_experts", tmp_path, level)


def test_a_program_has_experts_loaded_within_a_budget(tmp_path: Path) -> None:
    run_program("loaded", tmp_path)


def test_a_program_reads_what_its_runs_said(tmp_path: Path) -> None:
    run_program("history", tmp_path)


def test_a_run_uses_results_that_were_kept(tmp_path: Path) -> None:
    run_program("cached", tmp_path)


def test_experts_that_are_plans_of_the_kernel(tmp_path: Path) -> None:
    run_program("exported", tmp_path)


@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_experts_that_leave_a_part_to_their_users(tmp_path: Path, level: str) -> None:
    run_program("required", tmp_path, level)


def test_plans_spelled_out_with_parts_that_fill_slots(tmp_path: Path) -> None:
    run_program("slotted_steps", tmp_path)


def test_plans_that_pass_on_what_fills_their_slots(tmp_path: Path) -> None:
    run_program("passed_on", tmp_path)


def test_a_plan_over_many_cases(tmp_path: Path) -> None:
    run_program("cases", tmp_path)


def test_a_library_that_calls_its_slot(tmp_path: Path) -> None:
    caller = Caller(40, Contract(("example.n",), "example.out", ((("example.n",), "example.total"),)), 1.0, 1, forgives=True)
    sources = {"e40": caller.source(), **{name: ASKING.format(name=name) for name in ("total", "square")}}
    for name, text in sources.items():
        source = tmp_path / f"{name}.elisa"
        source.write_text(text)
        built(source, source.with_suffix(".so"))
    run_program("calling", tmp_path)
    run_program("slotted_pieces", tmp_path)


def test_libraries_that_cannot_be_opened_again(tmp_path: Path) -> None:
    for name, text in (("step", Expert(30, Contract(("example.value",), "example.e30"), 1.0, 65521).source('[]')), ("asker", ASKING.format(name="total"))):
        source = tmp_path / f"{name}.elisa"
        source.write_text(text)
        built(source, source.with_suffix(".so"))
    whole = (tmp_path / "step.so").read_bytes()
    (tmp_path / "step.cut").write_bytes(whole[:len(whole) // 2])
    run_program("lost", tmp_path)


def test_libraries_that_ask_others(tmp_path: Path) -> None:
    built(HERE.parents[1] / "interface" / "described.elisa", tmp_path / "described.so")
    for name in ("total", "square"):
        source = tmp_path / f"{name}.elisa"
        source.write_text(ASKING.format(name=name))
        built(source, source.with_suffix(".so"))
    run_program("asking", tmp_path)
