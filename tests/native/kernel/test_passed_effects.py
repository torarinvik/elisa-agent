"""What fills an expert's slots and who answers its questions may do no more than it declares, as in the Python Kernel (§28.5).

Random experts call slots within slots, ask others and declare what they do or nothing. Each goal is run by both kernels, without a
policy and under one."""

from __future__ import annotations

import ctypes
import json
import random
from array import array
from collections.abc import Callable, Generator, Iterator
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

import pytest
from test_native_kernel import HERE, Caller, Expert, built, drawn_value, encoded, folded

from nca.abi import Contract, Manifest, Message, Request
from nca.compile import NotCompilable, compile_route
from nca.effects import EffectDenied, effect_scope
from nca.kernel import Kernel
from nca.runtime import RiskLedger, execute
from nca.workspace import Workspace

GIVEN = ("a", "b", "seq[a]")
BASIC, ASKED, CALLED, ASKING_CALLERS = ("b", "c", "seq[b]"), ("d", "e"), ("f", "g"), ("h",)
EFFECTS = ("read", "sample")
UNREACHABLE, DENIED, UNDESCRIBED, EXCEEDS = -1, -3, -4, -5

# An expert that asks one question about some of its inputs and goes on from the answer.
QUESTION = '''
include "expert_requests.elisa"
include "expert_abi.elisa"

def folded(sum: i64, bytes: view[u8]) -> i64:
    ((total * 31 + byte.i64()) % 65521 for byte in bytes with total: i64 = sum)

def told(ports: darray[darray[u8]]) -> Requested::Progress can[Requests, Abort.Panic, Memory.Allocate]:
    start: i64 = (folded(sum, port[:]) for port in ports with sum: i64 = {number})
    reply: RequestReply = Requests.ask(0, [port.clone() for port in ports[0:{asks}]])
    sum: i64 = folded(start, reply.value[:]) if reply.answered else (start * 31 + 7) % 65521
    Requested::answered([(sum % 256).u8(), {number}], 1.0 - (sum % {doubts}).f64() / 64.0)

def started(storage: view[u8], starts: view[i64], stops: view[i64]) -> Requested::Progress can[Abort.Panic, Memory.Allocate]:
    ports: darray[darray[u8]] = [storage[start:stops[port]].clone() for port, start in starts.enumerate()]
    can Requests with Requested::Suspended():
        return told(ports)

def begin(storage: view[u8], starts: view[i64], stops: view[i64], turn: mutable RequestTurn&, receiver: TurnReceiver&) -> i64 can[Abort.Panic, Memory.Allocate]:
    progress: Requested::Progress = started(storage, starts, stops)
    Requested::given(move progress, turn, receiver) can Global{{Read,Write}}

def silent(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64:
    -1

def described(output: mutable view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
    contract: ManifestContract = ManifestContract{{inputs: [{inputs}], output: "{output}", slots: []}}
    entries: darray[sview] = ["nca_step_v2", "nca_request_begin_v1"]
    Manifests::written(ExpertManifest{{identity: "example.e{number}", version: "1", contract: contract, costs: ManifestCosts{{cost: {cost}, calls: [], expected: null}}, effects: {effects}, entries: entries}}, output)

export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = silent
export fn nca_request_begin_v1(storage: view[u8], starts: view[i64], stops: view[i64], turn: mutable RequestTurn&, receiver: TurnReceiver&) -> i64 = begin
export fn nca_request_resume_v1(cell: u64, generation: u64, reply: view[u8], outcome: i64, confidence: f64, turn: mutable RequestTurn&, receiver: TurnReceiver&) -> i64 = Requested::resumed
export fn nca_request_cancel_v1(cell: u64, generation: u64) -> i64 = Requested::cancelled
export fn nca_manifest_v1(output: mutable view[u8]) -> i64 = described
'''


@dataclass
class Asker(Expert):
    """An expert that asks for what another gives, from the first of its own inputs."""

    asks: tuple[tuple[str, ...], str] = ((), "")

    def invoke(self, *inputs: Any) -> Generator[Request, Any, Any]:
        self.asked.append(self.number)
        names, output = self.asks
        total = self.number
        for value in inputs:
            total = folded(total, encoded(value))
        answer = yield Request(output, tuple(zip(names, inputs, strict=False)))
        return self.shaped((total * 31 + 7) % 65521 if answer is None else folded(total, encoded(answer)))

    def source(self, effects: str = "[]") -> str:
        return QUESTION.format(number=self.number, doubts=self.doubts, cost=self.cost, effects=effects, output=self.contract.output,
                               asks=len(self.asks[0]), inputs=", ".join(json.dumps(name) for name in self.contract.inputs))


@dataclass
class Declaring:
    """An expert of the Python Kernel with the effects that it declares."""

    expert: Expert
    effects: frozenset[str] | None
    manifest: Manifest = field(init=False)
    invoke: Callable[..., Any] = field(init=False)
    risk: Callable[..., float] = field(init=False)

    def __post_init__(self) -> None:
        self.manifest = replace(self.expert.manifest, effects=self.effects)
        self.invoke, self.risk = self.expert.invoke, self.expert.risk

    def line(self, folder: Path) -> str:
        question = [self.expert.asks[1], *self.expert.asks[0]] if isinstance(self.expert, Asker) else []
        return " ".join([str(folder / f"e{self.expert.number}.so"), *question]) + " \n"

    def source(self) -> str:
        return self.expert.source("null" if self.effects is None else json.dumps(sorted(self.effects)))


def drawn_experts(generator: random.Random) -> list[Declaring]:
    """Plain experts, some that ask for what those give, some that have them all fill their slots, and some that ask for that."""
    experts: list[Expert] = [Expert(number, Contract(tuple(generator.choices(GIVEN, k=generator.choice([1, 1, 2]))), output), 1.0, 65521, doubts=8)
                             for number, output in enumerate((*BASIC, *generator.choices(BASIC, k=2)), 10)]
    for outputs, asking in ((ASKED, True), (CALLED, False), (CALLED, False), (ASKING_CALLERS, True)):
        fits = [expert.contract for expert in experts]
        for output in outputs:
            filled, number = generator.choice(fits[-4:]), experts[-1].number + 1
            inputs = (*filled.inputs, *generator.choices(GIVEN, k=generator.randrange(2)))
            if asking:
                experts.append(Asker(number, Contract(inputs, output), 1.0, 1, doubts=8, asks=(filled.inputs, filled.output)))
            else:
                slots = tuple((filled.inputs, filled.output) for _ in range(generator.choice([1, 2])))
                experts.append(Caller(number, Contract(inputs, output, slots), 1.0, 1, doubts=8, forgives=True))
    kinds: list[frozenset[str] | None] = [frozenset(), frozenset(), frozenset({"sample"}), frozenset({"read"}), frozenset(EFFECTS), frozenset(EFFECTS), None]
    return [Declaring(expert, generator.choice(kinds)) for expert in experts]


@pytest.fixture(scope="module")
def tried(tmp_path_factory: pytest.TempPathFactory) -> Any:
    target = tmp_path_factory.mktemp("passing") / "passing.so"
    built(HERE / "passing.elisa", target)
    library = ctypes.CDLL(str(target))
    library.kernel_tried.restype = ctypes.c_int64
    return library


@pytest.fixture(scope="module", params=range(2))
def installed(request: pytest.FixtureRequest, tmp_path_factory: pytest.TempPathFactory) -> Iterator[tuple[Path, list[Declaring]]]:
    folder = tmp_path_factory.mktemp("declaring")
    experts = drawn_experts(random.Random(request.param))
    for each in experts:
        source = folder / f"e{each.expert.number}.elisa"
        source.write_text(each.source())
        built(source, source.with_suffix(".so"))
    yield folder, experts


def native_run(tried: Any, folder: Path, experts: list[Declaring], given: list[tuple[str, Any]], wanted: str,
               policy: frozenset[str] | None) -> tuple[int, bytes, list[float]]:
    libraries = "".join(each.line(folder) for each in experts).encode()
    types = "".join(f"{name}\n" for name in [*(name for name, _ in given), wanted]).encode()
    payload, ends = b"", array("q")
    for _, value in given:
        payload += encoded(value)
        ends.append(len(payload))
    effects = "".join(f"{effect}\n" for effect in sorted(policy or ())).encode()
    output, measures = (ctypes.c_uint8 * 65536)(), (ctypes.c_double * 3)()
    length = tried.kernel_tried(
        libraries, ctypes.c_size_t(len(libraries)), types, ctypes.c_size_t(len(types)), payload, ctypes.c_size_t(len(payload)),
        (ctypes.c_int64 * len(ends))(*ends), ctypes.c_size_t(len(ends)), ctypes.c_int64(policy is not None),
        effects, ctypes.c_size_t(len(effects)), output, ctypes.c_size_t(len(output)), measures, ctypes.c_size_t(3))
    return length, bytes(output[:max(length, 0)]), list(measures)


def python_run(experts: list[Declaring], given: list[tuple[str, Any]], wanted: str,
               policy: frozenset[str] | None) -> tuple[bytes | None, list[float]] | None:
    """The answer with its calls, cost and risk, no answer where the policy refuses, or null where there is no plan."""
    for each in experts:
        each.expert.asked.clear()
    kernel, workspace, ledger = Kernel(experts), Workspace(), RiskLedger()
    plan = kernel.plan(Request(wanted, given))
    if plan is None:
        return None
    try:
        with effect_scope(policy):
            answer = execute(plan, [Message(name, value, "given") for name, value in given], workspace, 10**6, kernel, ledger=ledger)
    except EffectDenied:
        return None, []
    return encoded(answer.payload), [sum(len(each.expert.asked) for each in experts), workspace.spent, ledger.charge]


def compiled_refuses(experts: list[Declaring], given: list[tuple[str, Any]], wanted: str, policy: frozenset[str] | None) -> bool | None:
    """Whether the policy refuses the compiled route, or null where a route with slots or questions cannot be compiled."""
    try:
        route = compile_route(Kernel(experts).plan(Request(wanted, given)), tuple(name for name, _ in given))
    except NotCompilable:
        return None
    try:
        with effect_scope(policy):
            route([tuple(value for _, value in given)])
    except EffectDenied:
        return True
    return False


def is_right(refusal: int, expert: Declaring, helper: Declaring, policy: frozenset[str]) -> bool:
    if refusal == UNDESCRIBED:
        return expert.effects is None
    if expert.effects is None or helper.effects is None:
        return False
    return not (expert.effects <= policy) if refusal == DENIED else helper.effects <= policy and not helper.effects <= expert.effects


def test_passes_on_what_the_python_kernel_does(tried: Any, installed: tuple[Path, list[Declaring]]) -> None:
    folder, experts = installed
    generator = random.Random(len(experts))
    seen = dict.fromkeys(("answered", "filled", "asked", "denied", "undescribed", "exceeds", "passed", "compiled"), 0)
    for _ in range(240):
        goal = generator.choice(experts[3:]).expert
        given = [(name, drawn_value(generator, name) or [b"x"]) for name in goal.contract.inputs]
        policy = generator.choice([None, frozenset(), frozenset({"sample"}), frozenset(EFFECTS), frozenset(EFFECTS), frozenset(EFFECTS)])
        expected = python_run(experts, given, goal.contract.output, policy)
        length, output, measures = native_run(tried, folder, experts, given, goal.contract.output, policy)
        if expected is None:
            assert length == UNREACHABLE
            continue
        ran = [each.expert for each in experts if each.expert.asked]
        if length >= 0:
            assert expected == (output, measures), (goal, policy)
            seen["answered"] += 1
            seen["filled"] += any(isinstance(expert, Caller) for expert in ran)
            seen["asked"] += any(isinstance(expert, Asker) for expert in ran)
            seen["passed"] += policy is not None and any(isinstance(expert, Asker | Caller) for expert in ran)
        else:
            assert policy is not None and length in (DENIED, UNDESCRIBED, EXCEEDS), (goal, length)
            expert, helper = (experts[int(number)] for number in measures[:2])
            assert is_right(length, expert, helper, policy), (goal, expert, helper, policy)
            # Python looks only when an expert is about to run, so it may have answered without one that native code refuses.
            if expected[0] is not None:
                assert helper.expert not in ran, (goal, expert, helper, policy)
            seen["denied"] += length == DENIED
            seen["undescribed"] += length == UNDESCRIBED
            seen["exceeds"] += length == EXCEEDS
        if not any(isinstance(expert, Asker) for expert in ran):
            refuses = compiled_refuses(experts, given, goal.contract.output, policy)
            if refuses is not None:
                assert refuses == (length < 0), (goal, policy)
                seen["compiled"] += 1
    assert min(seen.values()) > 0, seen
