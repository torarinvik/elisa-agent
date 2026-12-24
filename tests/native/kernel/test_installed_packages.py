"""Packages of a folder that a program without Python installs in its Kernel, against Python's installation (§28.3, §29.3)."""

from __future__ import annotations

import hashlib
import random
import subprocess
from dataclasses import dataclass
from pathlib import Path

import pytest
from test_native_kernel import Expert, built, tools

from nca import agents, native
from nca.abi import Contract, Message, Module, Request
from nca.kernel import Kernel
from nca.objects import Attestation, Composite, Constructor, Primitive, Store
from nca.packages import Export, Requirement, Upcast, install_scopes
from nca.runtime import execute
from nca.workspace import Workspace

HERE = Path(__file__).parent
GIVEN = bytes([7, 8, 9])
CLAIM, SLOTS, UNREACHABLE, MISSING, CHANGED, LIBRARY, REFUSED, UNANSWERED = 10, 20, 21, 30, 32, 33, 40, 50
CONTRACTS = (("a", "b"), ("b", "c"), ("c", "d"), ("a", "c"), ("d", "a"), ("b", "d"))


@dataclass
class Program:
    """The program, and a library for each of a few experts."""

    path: Path
    experts: list[Expert]
    libraries: list[Path]

    def run(self, folder: Path, *arguments: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([self.path, folder, *arguments], check=False, timeout=30, capture_output=True, text=True)

    def installed(self, folder: Path, *references: str) -> list[str]:
        done = self.run(folder, "install", *references)
        assert done.returncode == 0, done
        return done.stdout.splitlines()

    def answer(self, folder: Path, name: str, output: str, reference: str) -> bytes | int:
        done = self.run(folder, "answer", name, output, reference)
        return bytes(map(int, done.stdout.split())) if done.returncode == 0 else done.returncode

    def put(self, store: Store, place: int) -> str:
        weights = "sha256:" + hashlib.sha256(self.libraries[place].read_bytes()).hexdigest()
        return store.put(Primitive(self.experts[place].manifest, "m:x", weights=weights))


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Program:
    folder = tmp_path_factory.mktemp("packages")
    compiler, runtime = tools()
    experts = [Expert(40 + place, Contract((given,), output), 1.5, 65521) for place, (given, output) in enumerate(CONTRACTS)]
    for expert in experts:
        source = folder / f"e{expert.number}.elisa"
        source.write_text(expert.source())
        built(source, source.with_suffix(".so"))
    for name in ("packages", "packaged_experts"):
        subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "obj", "-o", folder / f"{name}.o", HERE / f"{name}.elisa"],
                       check=True, timeout=180, env=native.object_environment())
        subprocess.run(["cc", folder / f"{name}.o", runtime, "-ldl", "-lm", "-o", folder / name], check=True, timeout=30)
    return Program(folder / "packages", experts, [folder / f"e{expert.number}.so" for expert in experts])


def saved(program: Program, folder: Path, store: Store) -> Path:
    agents.write_package_folder(folder, store, [], program.libraries)
    return folder


def names(modules: list[Module]) -> list[str]:
    """What the modules are called, each once: an export that is offered twice is one expert to a kernel."""
    return list(dict.fromkeys(f"{module.manifest.module_id}@{module.manifest.version}" for module in modules))


def reference_answer(program: Program, store: Store, root: str, given: str, output: str) -> bytes | int:
    """What Python answers with the same experts, whose objects name no implementation of their own."""
    def of(reference: str) -> list[Module]:
        one = store.get(reference)
        if isinstance(one, Primitive):
            return [next(expert for expert in program.experts if expert.manifest == one.manifest)]
        if isinstance(one, Constructor):
            return [Upcast(one, place) for place in range(len(one.refines))]
        assert isinstance(one, Composite)
        inner = list({id(expert): expert for member in one.members for expert in of(member)}.values())
        return inner if one.exports is None else [Export(one, place, inner) for place in range(len(one.exports))]

    kernel = Kernel(of(root))
    plan = kernel.plan(Request(output, [(given, GIVEN)]))
    return UNANSWERED if plan is None else bytes(execute(plan, [Message(given, GIVEN, "given")], Workspace(), 1000, kernel).payload)


def drawn(program: Program, seed: int) -> tuple[Store, list[str]]:
    """Composites of experts and of each other. An export is a way from one type to another that Python finds inside."""
    source, store = random.Random(seed), Store()
    made = [program.put(store, place) for place in range(len(program.experts))]
    for place in range(source.randint(3, 8)):
        members = tuple(source.sample(made, source.randint(1, 4)))
        [inside] = install_scopes(store, [store.put(Composite("inside", str(place), members))])
        requires = tuple(((given,), output) for given, output in [source.sample("abcd", 2) for _ in range(source.choice([0, 0, 1, 2]))])
        inside = [*inside, *(Requirement("inside", str(place), number, slot) for number, slot in enumerate(requires))]
        reached = [contract for contract in (Contract((given,), output) for given in "abcd" for output in "abcd" if given != output)
                   if Kernel(inside).plan(Request(contract.output, [(contract.inputs[0], GIVEN)])) is not None]
        exports = tuple(source.sample(reached, source.randint(1, min(3, len(reached))))) if source.random() < 0.6 else None
        made.append(store.put(Composite(f"composite {place}", "1", members, requires=requires if exports is not None else (), exports=exports)))
    return store, made


def test_random_packages_are_installed_as_python_does(program: Program, tmp_path: Path) -> None:
    exports = answers = filled = 0
    for seed in range(40):
        source = random.Random(seed)
        store, made = drawn(program, seed)
        folder = saved(program, tmp_path / str(seed), store)
        roots = source.sample(made, 2)
        offered = [module for scope in install_scopes(store, roots) for module in scope]
        assert program.installed(folder, *roots) == names(offered)
        exports += any("#" in name for name in names(offered))
        filled += any(module.manifest.contract.slots for module in offered)
        for _ in range(4):
            given, output = source.sample("abcd", 2)
            expected = reference_answer(program, store, made[-1], given, output)
            assert program.answer(folder, given, output, made[-1]) == expected, (seed, given, output)
            answers += isinstance(expected, bytes)
    assert exports > 10 and answers > 20 and filled > 5


def test_what_a_composite_requires_is_filled_where_it_is_used(program: Program, tmp_path: Path) -> None:
    store = Store()
    first, second, third = (program.put(store, place) for place in range(3))
    needs = ((("b",), "c"),)
    inner = store.put(Composite("inner", "1", (first,), requires=needs, exports=(Contract(("a",), "c"),)))
    # Its own requirement fills the one of its member.
    outer = store.put(Composite("outer", "1", (inner, third), requires=needs, exports=(Contract(("a",), "d"),)))
    used = store.put(Composite("used", "1", (outer, second)))
    folder = saved(program, tmp_path, store)
    assert program.installed(folder, used) == ["outer#0@1", "example.e41@1"]
    assert program.answer(folder, "a", "d", used) == reference_answer(program, store, used, "a", "d") != UNANSWERED
    assert program.answer(folder, "a", "d", outer) == reference_answer(program, store, outer, "a", "d") == UNANSWERED


def test_members_of_an_export_stay_private(program: Program, tmp_path: Path) -> None:
    store = Store()
    first, second = program.put(store, 0), program.put(store, 1)
    whole = store.put(Composite("whole", "2", (first, second), exports=(Contract(("a",), "c"),)))
    folder = saved(program, tmp_path, store)
    assert program.installed(folder, whole) == ["whole#0@2"]
    assert program.answer(folder, "a", "c", whole) == reference_answer(program, store, whole, "a", "c") != UNANSWERED
    assert program.answer(folder, "a", "b", whole) == UNANSWERED
    # What stands inside may also be offered itself, and is one expert then.
    assert program.installed(folder, whole, first) == ["whole#0@2", "example.e40@1"]


def test_a_value_counts_as_one_of_the_wider_type(program: Program, tmp_path: Path) -> None:
    store = Store()
    wide = store.put(Constructor("wide", "1", 1, ""))
    narrow = store.put(Constructor("narrow", "1", 1, "", (wide,)))
    folder = saved(program, tmp_path, store)
    assert program.installed(folder, narrow, wide) == ["narrow/refines/0@1"]
    assert program.answer(folder, f"{narrow}[a]", f"{wide}[a]", narrow) == GIVEN
    assert program.answer(folder, f"{wide}[a]", f"{narrow}[a]", narrow) == UNANSWERED


def test_refusals(program: Program, tmp_path: Path) -> None:
    store = Store()
    expert = program.put(store, 0)
    bare = store.put(Primitive(program.experts[1].manifest, "m:x"))
    absent = store.put(Primitive(program.experts[1].manifest, "m:x", weights="sha256:" + "0" * 64))
    manifest = program.experts[1].manifest
    weights = "sha256:" + hashlib.sha256(program.libraries[0].read_bytes()).hexdigest()
    other = store.put(Primitive(manifest, "m:x", weights=weights))
    again = store.put(Primitive(program.experts[0].manifest, "m:y", weights=weights))
    claim = store.put(Attestation(expert, "example.audit", {}))
    lost = store.put(Composite("lost", "1", (expert,), exports=(Contract(("b",), "a"),)))
    slotted = store.put(Composite("slotted", "1", (expert,), exports=(Contract(("a",), "b", ((("b",), "a"),)),)))
    folder = saved(program, tmp_path, store)
    for references, status in (((claim,), CLAIM), ((slotted,), SLOTS), ((lost,), UNREACHABLE), ((bare,), LIBRARY),
                               ((other,), LIBRARY), ((expert, again), REFUSED)):
        assert program.run(folder, "install", *references).returncode == status, (references, status)
    assert program.run(folder, "install", absent).returncode in (MISSING, MISSING + 1)
    blob = folder / "blobs" / "sha256" / weights.removeprefix("sha256:")
    blob.chmod(0o644)
    blob.write_bytes(b"changed")
    assert program.run(folder, "install", expert).returncode == CHANGED


def test_tells_an_expert_by_its_library(program: Program, tmp_path: Path) -> None:
    store = Store()
    asked = program.put(store, 0), program.put(store, 1)
    folder, changed = saved(program, tmp_path / "first", store), saved(program, tmp_path / "second", store)

    def told(other: Path) -> list[str]:
        done = subprocess.run([program.path.with_name("packaged_experts"), folder, other, *asked], check=True, timeout=30,
                              capture_output=True, text=True)
        return done.stdout.splitlines()

    assert told(folder) == [*asked, "example.whole@1"]
    [library] = [path for path in changed.rglob("*") if path.is_file() and path.read_bytes() == program.libraries[1].read_bytes()]
    library.chmod(0o644)
    library.write_bytes(program.libraries[0].read_bytes())
    assert told(changed) == [asked[0], "", "example.whole@1"]
