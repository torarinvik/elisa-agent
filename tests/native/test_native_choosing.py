"""Choose native experts in Elisa as the Python chooser would (§83.1, §83.6, §84.2, §87.5)."""

import os
import pickle
import random
import subprocess
import sys
from array import array
from dataclasses import dataclass
from pathlib import Path

import numpy as np
import pytest
from test_episodes import compile_object

from nca import objects
from nca.choosing import Chooser, Keys, NativeChooser, Records, Routed
from nca.choosing.native import ChooserState
from nca.episodes import Expert, HostedExpert, Packed, Step, Workspace
from nca.exploring import Counts, Exploring, Weighing
from nca.memory.working import WorkingMemory
from nca.thinking import Opinion, Thresholds, think

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
WIDTH = 3


@pytest.fixture(scope="module")
def libraries(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    directory = tmp_path_factory.mktemp("choosing")
    built = {}
    for source in ("expert", "hesitant", "router", "describer", "description_confidence"):
        target = directory / (source + ".so")
        subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                        compile_object(source, directory), "-o", target], check=True, timeout=10)
        built[source] = target
    return built


def describe(observation: bytes) -> np.ndarray:
    return np.array([(observation[place] if place < len(observation) else 128) - 128.0
                     for place in range(WIDTH)])


@dataclass
class Answering:
    """A Python twin of a test library: ``expert`` echoes, ``hesitant`` inverts as sure as its second byte."""

    kind: str
    cost: int
    situations: dict[int, bytes]
    previous: list[bytes]

    def think(self, memory: WorkingMemory) -> Opinion:
        situation = self.situations[id(memory)]
        if self.kind == "expert":
            out = bytes([situation[0] if not self.previous else self.previous[-1][0] ^ situation[0]])
            return Opinion(chances=[1.0], hypotheses=[out])
        if situation[1] == 0:
            return Opinion()
        return Opinion(chances=[situation[1] / 255.0], hypotheses=[bytes([situation[0] ^ 255])])


@dataclass
class Leading:
    """A Python twin of the ``router`` test library, which leads on with its situation reversed."""

    cost: int
    situations: dict[int, bytes]
    kept: list[WorkingMemory]
    chooser: Chooser | None = None

    def route(self, memory: WorkingMemory) -> Routed | None:
        situation = self.situations[id(memory)]
        if situation[-1] < 64 or self.chooser is None:
            return None
        routed = WorkingMemory({})
        self.kept.append(routed)
        self.situations[id(routed)] = situation[::-1]
        return Routed(self.chooser, routed)


def packed(rows: list[bytes]) -> Packed:
    return Packed(b"".join(rows), array("q", np.cumsum([len(row) for row in rows]).tolist()))


@dataclass
class Exploration:
    """The explorings of a seed: one ``Exploring`` for each, the exploring of each group, and the record the
    count-based signals read."""

    explorings: list[Exploring]
    groups: list[int]
    counts: Counts


def explorations(generator: random.Random, native: NativeChooser, groups: int, doubts: list[list[float]],
                 counts: Counts) -> Exploration:
    signals = {f"{kind} {place}": (lambda name, place=place: doubts[int(name)][place]) if kind == "given"
               else getattr(counts, kind) for place, kind in enumerate(native.signals)}
    explorings: list[Exploring] = []
    assigned = [generator.randrange(-1, 2) for _ in range(groups)]
    assigned[0] = generator.choice([0, 0, -1])
    for index in range(max(assigned) + 1):
        rate, cap = generator.uniform(0.05, 0.6), generator.uniform(0.5, 2.0)
        terms = dict(rate=rate, cap=cap, start=generator.uniform(0.0, cap), trust=generator.uniform(0.5, 3.0),
                     floor=generator.uniform(0.0, 0.2), pace=generator.uniform(0.05, 0.5))
        opportunities = generator.uniform(0.0, 5.0)
        native.explore([group for group, chosen in enumerate(assigned) if chosen == index], **terms,
                       opportunities=opportunities)
        explorings.append(Exploring(Weighing(opportunities=opportunities), signals, **terms))
    return Exploration(explorings, assigned, counts)


@pytest.mark.parametrize("seed", range(24))
def test_matches_the_python_chooser(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    routers, exploring = seed % 12 >= 4, seed >= 12
    situations: dict[int, bytes] = {}
    previous: list[bytes] = []
    kept: list[WorkingMemory] = []
    native = NativeChooser(libraries["describer"], width=WIDTH, sharpness=3.0,
                           signals=("given", "seldom", "stale", "given") if exploring else (), lasting=4.0)
    groups = 3 if routers else 1
    keys = [Keys(lambda memory: describe(situations[id(memory)]), sharpness=3.0) for _ in range(groups)]
    members: list[dict[str, Answering | Leading]] = [{} for _ in range(groups)]
    fitting: list[list[str]] = [[] for _ in range(groups)]
    leading: list[tuple[Leading, int]] = []
    doubts: list[list[float]] = []
    for index in range(9 if routers else 7):
        group = 0 if index < 2 else generator.randrange(groups)
        kind = generator.choice(["expert", "hesitant", "router"] if routers and index else ["expert", "hesitant"])
        cost = generator.randint(1, 4)
        doubts.append([generator.uniform(-0.5, 1.5) for _ in range(4)] if exploring else [])
        given = (doubts[-1][0], doubts[-1][3]) if exploring else ()
        if kind == "router":
            target = generator.randrange(groups)
            native.install(Expert(libraries["router"], "source", "source", cost), group=group, leads_to=target,
                           doubts=given)
            members[group][str(index)] = router = Leading(cost, situations, kept)
            leading.append((router, target))
            fitting[group].append(str(index))
        else:
            output = "sink" if index != 3 else "elsewhere"
            native.install(Expert(libraries[kind], "source", output, cost), group=group, doubts=given)
            members[group][str(index)] = Answering(kind, cost, situations, previous)
            if output == "sink":
                fitting[group].append(str(index))
        for _ in range(generator.choice([0, 1, 1, 2])):
            key = [generator.uniform(-1.0, 1.0) for _ in range(WIDTH)]
            native.add_key(index, key)
            keys[group].add(str(index), np.array(key))
    explored = explorations(generator, native, groups, doubts, Counts(lasting=4.0)) if exploring else None
    offered, step_budget = (None, 2, 4)[seed % 3], (None, 5, 9)[seed % 3 if routers else seed % 2]
    records = Records()
    choosers = [Chooser(members[group], keys[group], fits=lambda memory, group=group: fitting[group],
                        count=offered, records=records,
                        exploring=None if explored is None or explored.groups[group] < 0
                        else explored.explorings[explored.groups[group]]) for group in range(groups)]
    for router, target in leading:
        router.chooser = choosers[target]
    observations = [bytes(generator.randrange(256) for _ in range(WIDTH)) for _ in range(60)]
    feedback = [generator.choice([-1.0, 0.0, 0.0, 0.5, 1.0]) for _ in observations]
    budget = 300
    spent = attempts = 0
    expected: list[tuple[int, bytes | None]] = []
    for observation, paid in zip(observations, feedback, strict=True):
        memory = WorkingMemory({})
        kept.append(memory)
        situations[id(memory)] = observation
        choice = choosers[0].at(memory)
        limit = budget - spent if step_budget is None else min(budget - spent, step_budget)
        thought = think(choice, memory, Thresholds(prob=0.6), budget=limit)
        spent, attempts = spent + int(thought.cost), attempts + thought.asked
        expected.append((int(choice.asked[-1][-1]) if choice.asked else -1, thought.out))
        if thought.out is not None:
            previous.append(thought.out)
        if paid >= 0:
            choosers[0].judge(choice, thought, paid)
        if explored is not None:
            for path in choice.asked:
                explored.counts.note(path[-1])
    workspace = Workspace(len(observations), WIDTH)
    result = native.run(packed(observations), input_type="source", output_type="sink", budget=budget,
                        confidence=0.6, workspace=workspace, feedback=array("d", feedback),
                        step_budget=step_budget, offered=offered)
    assert [(choice, result.value(row) and bytes(result.value(row)))
            for row, choice in enumerate(result.choices)] == expected
    assert (result.spent, result.attempts, result.accepted) == (spent, attempts, len(previous))
    for index in range(len(native)):
        assert native.belief(index) == records.belief(str(index))
    if explored is not None:
        # Python weighs keys in single precision, Elisa in double.
        for index, exploring_python in enumerate(explored.explorings):
            assert native.allowance(index) == pytest.approx(exploring_python.allowance, rel=1e-6, abs=1e-9)
            assert native.given_up(index) == pytest.approx(exploring_python.given_up, rel=1e-6, abs=1e-9)
            assert native.trust(index) == pytest.approx(tuple(exploring_python.trust.values()), rel=1e-6, abs=1e-9)
        assert [native.asked(index) for index in range(len(native))] == [
            explored.counts.times.get(str(index), 0) for index in range(len(native))]


def test_chooses_and_explores_without_python(libraries: dict[str, Path]) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    directory = libraries["expert"].parent
    program = directory / "choosing"
    subprocess.run(["cc", compile_object("choosing", directory), runtime, "-ldl", "-lm", "-o", program],
                   check=True, timeout=10)
    subprocess.run([program], cwd=directory, check=True, timeout=5)


def test_a_router_leads_to_its_group(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    native.install(Expert(libraries["router"], "source", "source"), [1.0, 0.0, 0.0], leads_to=1)
    native.install(Expert(libraries["hesitant"], "source", "sink"))
    native.install(Expert(libraries["expert"], "source", "sink"), group=1)
    # The router leads on where the last byte is at least 64, and its group's expert answers the reversal.
    rows = [bytes([255, 10, 200]), bytes([255, 10, 20])]
    result = native.run(packed(rows), input_type="source", output_type="sink", budget=10, confidence=0.6,
                        workspace=Workspace(2, WIDTH))
    assert list(result.choices) == [2, 1]
    assert [result.value(0) and bytes(result.value(0)), result.value(1)] == [b"\xc8", None]
    assert (result.spent, result.attempts, result.accepted) == (4, 4, 1)


@pytest.mark.parametrize("magnitude", [1.0, 1e308, 1e-300, 5e-324])
def test_keys_put_the_likeliest_first(libraries: dict[str, Path], magnitude: float) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    for direction in ([magnitude, 0.0, 0.0], [0.0, magnitude, 0.0]):
        native.install(Expert(libraries["expert"], "source", "sink"), direction)
    rows = [bytes([255, 128, 128]), bytes([128, 255, 128])]
    result = native.run(packed(rows), input_type="source", output_type="sink", budget=10, confidence=0.5,
                        workspace=Workspace(2, WIDTH))
    assert list(result.choices) == [0, 1]
    assert (result.spent, result.attempts, result.accepted) == (2, 2, 2)


@pytest.mark.parametrize("sharpness", [1000.0, 1.7e308])
def test_sharp_routing_centers_on_the_best_eligible_key(libraries: dict[str, Path], sharpness: float) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH, sharpness=sharpness)
    expert = Expert(libraries["expert"], "source", "sink")
    native.install(expert, [-1.0, 0.0, 0.0])
    native.install(expert, [0.0, 1.0, 0.0])
    native.install(expert, [1.0, 0.0, 0.0], group=1)
    result = native.run(packed([bytes([255, 128, 128])]), input_type="source", output_type="sink",
                        budget=1, confidence=0.5, workspace=Workspace(1, WIDTH))
    assert list(result.choices) == [1]


def test_rejected_install_keeps_existing_experts_and_next_slot(libraries: dict[str, Path]) -> None:
    chooser = NativeChooser(libraries["describer"], width=WIDTH)
    expert = Expert(libraries["expert"], "source", "sink")
    chooser.install(expert, [1.0, 0.0, 0.0])
    before = chooser.snapshot()
    for key in ([1.0], [0.0, float("nan"), 0.0]):
        with pytest.raises(ValueError):
            chooser.install(expert, key)
        assert chooser.snapshot() == before
    with pytest.raises(ValueError):
        chooser.install(Expert(libraries["hesitant"], "source", ""))
    with pytest.raises(OverflowError):
        chooser.install(expert, group=2**63)
    assert chooser.install(expert, [0.0, 1.0, 0.0]) == 1
    result = chooser.run(packed([bytes([128, 255, 128])]), input_type="source", output_type="sink",
                         budget=1, confidence=0.5, workspace=Workspace(1, WIDTH))
    assert list(result.choices) == [1]
    assert result.accepted == 1


def test_records_pass_over_an_expert_that_is_not_paid(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    native.install(Expert(libraries["expert"], "source", "sink"), [1.0, 0.0, 0.0])
    native.install(Expert(libraries["hesitant"], "source", "sink", 2))
    rows = [bytes([255, 255, 128])] * 3
    result = native.run(packed(rows), input_type="source", output_type="sink", budget=20, confidence=0.6,
                        workspace=Workspace(3, WIDTH), feedback=array("d", [0.0, 1.0, 1.0]))
    # Unpaid once, the first expert's belief falls to a half, below what is asked, and the second answers.
    assert list(result.choices) == [0, 1, 1]
    assert (result.spent, result.attempts, result.accepted) == (7, 5, 3)
    assert native.evidence(0) == (1, 0.0) and native.evidence(1) == (2, 2.0)


def test_budgets_and_offers_stop_the_asking(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    for cost in (1, 1, 3):
        native.install(Expert(libraries["hesitant"], "source", "sink", cost))
    unsure = [bytes([7, 25, 128])] * 2
    stopped = native.run(packed(unsure), input_type="source", output_type="sink", budget=6, confidence=0.5,
                         workspace=Workspace(2, WIDTH), step_budget=4)
    assert list(stopped.choices) == [1, 1] and stopped.accepted == 0
    assert (stopped.spent, stopped.attempts) == (4, 4)
    offered = native.run(packed(unsure), input_type="source", output_type="sink", budget=20, confidence=0.5,
                         workspace=Workspace(2, WIDTH), offered=1)
    assert list(offered.choices) == [0, 0] and offered.spent == 2


@pytest.mark.parametrize("invalid", [2, 3, 4])
def test_malformed_description_confidence_rolls_back_batch(libraries: dict[str, Path], invalid: int) -> None:
    native = NativeChooser(libraries["description_confidence"], width=WIDTH)
    native.install(Expert(libraries["expert"], "source", "sink"))

    def run(last: int) -> None:
        native.run(packed([bytes([0]), bytes([last])]), input_type="source", output_type="sink",
                   budget=5, confidence=0.5, workspace=Workspace(2, WIDTH), feedback=array("d", [1.0, 1.0]))

    run(1)
    assert native.evidence(0) == (2, 2.0)
    with pytest.raises(RuntimeError) as error:
        run(invalid)
    assert error.value.code == 4
    assert native.evidence(0) == (2, 2.0)


def test_invalid_descriptions_and_contracts_publish_nothing(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["expert"], width=WIDTH)
    native.install(Expert(libraries["expert"], "source", "sink"))
    rows = [bytes([1, 2, 3])]
    with pytest.raises(RuntimeError) as invalid:
        native.run(packed(rows), input_type="source", output_type="sink", budget=5, confidence=0.5,
                   workspace=Workspace(1, WIDTH), feedback=array("d", [1.0]))
    assert invalid.value.code == 4
    assert native.evidence(0) == (0, 0.0)
    valid = NativeChooser(libraries["describer"], width=WIDTH)
    valid.install(Expert(libraries["expert"], "source", "sink"))
    with pytest.raises(RuntimeError) as contract:
        valid.run(packed(rows), input_type="source", output_type="sink", budget=5, confidence=1.5,
                  workspace=Workspace(1, WIDTH))
    assert contract.value.code == 1
    with pytest.raises(ValueError, match="width"):
        valid.add_key(0, [1.0, 0.0])


def test_a_failed_batch_leaves_exploring_as_it_was(libraries: dict[str, Path]) -> None:
    # The hesitant expert costs more, so it is asked out of its turn, which its given doubt pays for.
    native = NativeChooser(libraries["describer"], width=WIDTH, signals=("given", "stale"), lasting=2.0)
    native.install(Expert(libraries["hesitant"], "source", "sink", 2), doubts=[1.0])
    native.install(Expert(libraries["expert"], "source", "sink"), doubts=[0.0])
    native.explore([0], rate=1.0, cap=1.0, trust=5.0)
    rows = [bytes([7, 0, 9]), bytes([7, 200, 9])]
    result = native.run(packed(rows), input_type="source", output_type="sink", budget=20, confidence=0.5,
                        workspace=Workspace(2, WIDTH), feedback=array("d", [1.0, 0.0]))
    assert list(result.choices) == [1, 0] and (native.asked(0), native.asked(1)) == (2, 1)
    assert native.given_up(0) == pytest.approx(1.0) and native.trust(0)[0] < 5.0
    before = native.snapshot()
    # An observation without a second byte makes the hesitant expert fail after the first was answered.
    with pytest.raises(RuntimeError) as failed:
        native.run(packed([bytes([7, 200, 9]), bytes([7])]), input_type="source", output_type="sink", budget=20,
                   confidence=0.5, workspace=Workspace(2, WIDTH), feedback=array("d", [1.0, 1.0]))
    assert failed.value.code == 4
    assert native.snapshot() == before
    native.run(packed(rows), input_type="source", output_type="sink", budget=20, confidence=0.5,
               workspace=Workspace(2, WIDTH), feedback=array("d", [1.0, 0.0]))
    assert native.snapshot() != before
    native.restore(before)
    assert native.snapshot() == before
    with pytest.raises(ValueError, match="one exploring"):
        native.explore([0], rate=1.0, cap=1.0)


def test_a_type_installed_after_a_run_is_routed_to(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    native.install(Expert(libraries["expert"], "source", "sink"))
    rows = [bytes([1, 2, 3])]
    unknown = native.run(packed(rows), input_type="source", output_type="other", budget=10, confidence=0.5,
                         workspace=Workspace(1, WIDTH))
    assert list(unknown.choices) == [-1]
    # The same terms again, now that an expert gives the type asked for, must not reuse what the first run knew.
    native.install(Expert(libraries["expert"], "source", "other"))
    known = native.run(packed(rows), input_type="source", output_type="other", budget=10, confidence=0.5,
                       workspace=Workspace(1, WIDTH))
    assert list(known.choices) == [1] and known.accepted == 1


def test_restore_checks_route_identity_before_copying_evidence(libraries: dict[str, Path]) -> None:
    def make(first: str = "expert", second: str = "hesitant", rate: float = 0.25,
             source: str = "source", sharpness: float = 14.0) -> NativeChooser:
        chooser = NativeChooser(libraries["describer"], width=WIDTH, signals=("seldom",), sharpness=sharpness)
        chooser.install(Expert(libraries[first], source, "sink"), [1.0, 0.0, 0.0])
        chooser.install(Expert(libraries[second], source, "sink"), [0.0, 1.0, 0.0])
        chooser.explore([0], rate=rate, cap=2.0)
        return chooser

    original = make()
    original.run(packed([bytes([255, 128, 128])]), input_type="source", output_type="sink",
                 budget=10, confidence=0.5, workspace=Workspace(1, WIDTH), feedback=array("d", [1.0]))
    state = pickle.loads(pickle.dumps(original.snapshot()))
    same = make()
    same.restore(state)
    assert same.snapshot() == state
    for other in (make("hesitant", "expert"), make(rate=0.5), make(source="different"), make(sharpness=7.0)):
        before = other.snapshot()
        assert before != state
        with pytest.raises(ValueError):
            other.restore(state)
        assert other.snapshot() == before
    original.add_key(0, [0.0, 0.0, 1.0])
    with pytest.raises(ValueError):
        original.restore(state)


@pytest.mark.parametrize("changed", ["describer", "expert"])
def test_restore_checks_registered_library_contents(tmp_path: Path, libraries: dict[str, Path],
                                                   changed: str) -> None:
    paths = {name: tmp_path / f"{name}.so" for name in ("describer", "expert")}
    for name, path in paths.items():
        path.write_bytes(libraries[name].read_bytes())

    def create() -> NativeChooser:
        chooser = NativeChooser(paths["describer"], width=WIDTH)
        chooser.install(Expert(paths["expert"], "source", "sink"))
        return chooser

    original = create()
    path = paths[changed]
    initial = path.read_bytes()
    # Replacement precedes the first snapshot. Registration fixes the identity.
    path.write_bytes(libraries["hesitant"].read_bytes())
    state = original.snapshot()
    updated = create()
    with pytest.raises(ValueError, match="routing configuration"):
        updated.restore(state)
    path.write_bytes(initial)
    create().restore(state)


def test_library_reads_stay_in_registration(tmp_path: Path, libraries: dict[str, Path],
                                             monkeypatch: pytest.MonkeyPatch) -> None:
    reads: list[Path] = []
    digest = objects.file_digest

    def record(path: Path) -> str:
        reads.append(path)
        return digest(path)

    monkeypatch.setattr(objects, "file_digest", record)
    chooser = NativeChooser(libraries["describer"], width=WIDTH)
    expert = Expert(libraries["expert"], "source", "sink")
    chooser.install(expert)
    state = chooser.snapshot()
    missing = tmp_path / "missing.so"
    with pytest.raises(FileNotFoundError):
        chooser.install(Expert(missing, "source", "sink"))
    chooser.restore(state)
    assert chooser.install(expert) == 1
    start = chooser.snapshot()
    for _ in range(2):
        chooser.restore(start)
        result = chooser.run(packed([bytes([1, 2, 3])]), input_type="source", output_type="sink",
                             budget=1, confidence=0.5, workspace=Workspace(1, WIDTH))
        assert result.accepted == 1
    assert reads == [libraries["describer"], libraries["expert"], missing]


def test_restore_rejects_unbound_or_foreign_hosted_state(libraries: dict[str, Path]) -> None:
    first = NativeChooser(libraries["describer"], width=WIDTH)
    second = NativeChooser(libraries["describer"], width=WIDTH)
    for chooser in (first, second):
        chooser.install(HostedExpert(python_step("expert"), "source", "sink"))
    state = pickle.loads(pickle.dumps(first.snapshot()))
    first.restore(state)
    with pytest.raises(ValueError):
        second.restore(state)
    for damaged in (b"", state.image[:-1], state.image[:40] + bytes([state.image[40] ^ 1]) + state.image[41:]):
        with pytest.raises(ValueError, match="damaged"):
            first.restore(type(state)(damaged))


def test_a_state_fits_only_its_chooser(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    native.install(Expert(libraries["expert"], "source", "sink"))
    state = native.snapshot()
    assert pickle.loads(pickle.dumps(state)) == state
    native.install(Expert(libraries["expert"], "source", "sink"))
    with pytest.raises(ValueError, match="not taken from a chooser"):
        native.restore(state)
    larger = native.snapshot()
    native.run(packed([bytes([1, 2, 3])]), input_type="source", output_type="sink", budget=10, confidence=0.5,
               workspace=Workspace(1, WIDTH), feedback=array("d", [1.0]))
    assert native.snapshot() != larger
    native.restore(larger)
    assert native.snapshot() == larger


def python_step(kind: str) -> Step:
    """The step of a test library written in Python, as Elisa calls a hosted expert's."""
    def expert(given: memoryview, previous: memoryview, output: memoryview, confidence: memoryview) -> int:
        if len(given) < 1 or len(output) < 1:
            return -1
        if len(given) > len(output):
            return len(output) + 1
        confidence[0] = 1.0
        output[0] = given[0] if len(previous) == 0 else previous[0] ^ given[0]
        return 1

    def hesitant(given: memoryview, previous: memoryview, output: memoryview, confidence: memoryview) -> int:
        if len(given) < 2 or len(output) < 1:
            return -1
        if given[1] == 0:
            return 0
        confidence[0] = given[1] / 255.0
        output[0] = given[0] ^ 255
        return 1

    def router(given: memoryview, previous: memoryview, output: memoryview, confidence: memoryview) -> int:
        if len(given) == 0 or len(given) > len(output):
            return -1
        if given[-1] < 64:
            return 0
        confidence[0] = 1.0
        output[:len(given)] = bytes(given)[::-1]
        return len(given)

    return {"expert": expert, "hesitant": hesitant, "router": router}[kind]


@pytest.mark.parametrize("seed", range(8))
def test_python_experts_are_asked_as_their_libraries_are(libraries: dict[str, Path], seed: int) -> None:
    """Experts that Elisa steps through Python give the choices, spending and records of their libraries (§93.5)."""
    generator = random.Random(seed)
    choosers = [NativeChooser(libraries["describer"], width=WIDTH, signals=("seldom", "stale"), lasting=4.0)
                for _ in range(2)]
    hosted = []
    for index in range(8):
        kind = "router" if index == 2 else generator.choice(["expert", "hesitant"])
        cost, key = generator.randint(1, 4), [generator.uniform(-1.0, 1.0) for _ in range(WIDTH)]
        output = "source" if kind == "router" else "sink"
        terms = dict(group=1 if index >= 5 else 0, leads_to=1 if kind == "router" else None)
        choosers[0].install(Expert(libraries[kind], "source", output, cost), key, **terms)
        if generator.random() < 0.6:
            hosted.append(choosers[1].install(HostedExpert(python_step(kind), "source", output, cost), key, **terms))
        else:
            choosers[1].install(Expert(libraries[kind], "source", output, cost), key, **terms)
    for chooser in choosers:
        chooser.explore([0, 1], rate=0.3, cap=1.0, opportunities=2.0)
    batches = [[bytes(generator.randrange(256) for _ in range(WIDTH)) for _ in range(30)] for _ in range(2)]
    feedback = [array("d", [generator.choice([-1.0, 0.0, 0.5, 1.0]) for _ in rows]) for rows in batches]
    results = []
    for chooser in choosers:
        for rows, paid in zip(batches, feedback, strict=True):
            result = chooser.run(packed(rows), input_type="source", output_type="sink", budget=150, confidence=0.6,
                                 workspace=Workspace(len(rows), WIDTH), feedback=paid, step_budget=6)
            results.append((list(result.choices), [result.value(row) and bytes(result.value(row))
                                                   for row in range(len(rows))],
                            result.spent, result.attempts, result.accepted))
    assert results[:2] == results[2:]
    assert choosers[0].snapshot() == choosers[1].snapshot()
    assert hosted and any(choosers[1].asked(index) > 0 for index in hosted)


def test_a_python_expert_that_fails_publishes_nothing(libraries: dict[str, Path]) -> None:
    def failing(given: memoryview, previous: memoryview, output: memoryview, confidence: memoryview) -> int:
        raise LookupError("no answer")

    def unanswered(given: memoryview, previous: memoryview, output: memoryview, confidence: memoryview) -> int:
        return None  # type: ignore[return-value]

    for step, raised in ((failing, LookupError), (unanswered, TypeError)):
        native = NativeChooser(libraries["describer"], width=WIDTH, signals=("seldom",))
        native.install(Expert(libraries["expert"], "source", "sink"))
        native.install(HostedExpert(step, "source", "sink"), [1.0, 0.0, 0.0])
        native.explore([0], rate=0.3, cap=1.0)
        before = native.snapshot()
        with pytest.raises(raised):
            native.run(packed([bytes([255, 128, 128])] * 3), input_type="source", output_type="sink", budget=10,
                       confidence=0.5, workspace=Workspace(3, WIDTH), feedback=array("d", [1.0, 1.0, 1.0]))
        assert native.snapshot() == before
    with pytest.raises(TypeError):
        native.install(HostedExpert(None, "source", "sink"))  # type: ignore[arg-type]


def test_a_python_expert_is_charged_its_cost(libraries: dict[str, Path]) -> None:
    native = NativeChooser(libraries["describer"], width=WIDTH)
    native.install(HostedExpert(python_step("hesitant"), "source", "sink", 3))
    unsure = [bytes([7, 25, 128])] * 3
    result = native.run(packed(unsure), input_type="source", output_type="sink", budget=7, confidence=0.5,
                        workspace=Workspace(3, WIDTH))
    # Each asking costs three, so the budget of seven allows two.
    assert (result.spent, result.attempts, result.accepted) == (6, 2, 0)


class _Earlier:
    """Pickles as a state did when it was nine arrays and the identity of a configuration."""

    def __init__(self, *arguments: object) -> None:
        self.arguments = arguments

    def __reduce__(self) -> tuple[type[ChooserState], tuple[object, ...]]:
        return ChooserState, self.arguments


def test_an_earlier_state_says_that_the_form_has_changed() -> None:
    arrays = [array(kind) for kind in "qddddqqqd"]
    for arguments in (arrays, [*arrays, None]):
        with pytest.raises(ValueError, match="earlier form.*new snapshot"):
            pickle.loads(pickle.dumps(_Earlier(*arguments)))
    # The identity's class is looked up first.
    with pytest.raises(ValueError, match="earlier form.*new snapshot"):
        pickle.loads(b"cnca.choosing.native\n_RoutingIdentity\n.")


@pytest.mark.parametrize(("name", "value"), [("width", 4), ("sharpness", 7.0), ("signals", ())])
def test_a_choosers_settings_cannot_be_changed(libraries: dict[str, Path], name: str, value: object) -> None:
    chooser = NativeChooser(libraries["describer"], width=WIDTH, signals=("seldom",))
    before = getattr(chooser, name)
    with pytest.raises(AttributeError, match="make a new chooser"):
        setattr(chooser, name, value)
    assert getattr(chooser, name) == before


@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_an_elisa_program_chooses_and_takes_up_what_it_learned(tmp_path: Path, libraries: dict[str, Path],
                                                                    level: str) -> None:
    learn = os.getenv("ELISA_LEARN_SOURCES")
    if not learn:
        pytest.skip("set ELISA_LEARN_SOURCES to build the program")
    source, program = Path(__file__).with_name("routed_choosing.elisa"), tmp_path / "choosing"
    subprocess.run([os.environ["ELISA_STAGE1"], level, "-Wnever-leak=strict", "-I", learn, "-emit", "exe", "-o", program,
                    source], check=True, timeout=120)
    (tmp_path / "describer.so").write_bytes(libraries["describer"].read_bytes())
    assert subprocess.run([program], cwd=tmp_path, check=False, timeout=30).returncode == 0
