"""What installing objects takes, as an Elisa program finds it, against Python's installation."""

import os
import random
import subprocess
from pathlib import Path

import pytest

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.loader import LazyExpert
from nca.objects import Attestation, Composite, Constructor, Primitive, Store
from nca.packages import Export, Upcast, install_scopes

Part = tuple[str, ...]


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("scopes") / "scopes"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", built,
                    Path(__file__).with_name("scopes.elisa")], check=True, timeout=180)
    return built


def shown(module: Module) -> Part:
    if isinstance(module, Export):
        return "export", module.composite.ref, str(module.export_index)
    if isinstance(module, Upcast):
        contract = module.manifest.contract
        return "refinement", module.manifest.module_id, module.manifest.version, contract.inputs[0], contract.output
    assert isinstance(module, LazyExpert)
    return "expert", module.identity


def alike(modules: list[Module]) -> list[Part]:
    """The parts of a scope, which stand there once."""
    parts = list(map(shown, modules))
    assert len(set(parts)) == len(parts)
    return parts


def installed(program: Path, folder: Path, roots: list[str]) -> tuple[list[Part], dict[str, tuple[list[Part], list[Part]]]]:
    lines = [line.split("\t") for line in subprocess.run(
        [program, folder, *roots], check=True, timeout=30, capture_output=True, text=True).stdout.splitlines()]
    parts = [tuple(line) for line in lines if line[0] in ("expert", "refinement", "export")]
    scopes = lines[len(parts):]
    chosen = [[parts[int(number)] for number in numbers.split()] for _, numbers in scopes]
    return parts, {scopes[place][0]: (chosen[place], chosen[place + 1]) for place in range(0, len(scopes), 2)}


def filled(seed: int) -> tuple[Store, list[str]]:
    """Objects that refer to earlier ones, where each export is a contract that something inside has."""
    source, store = random.Random(seed), Store()
    pair = store.put(Constructor("pair", "1", source.randrange(12), ""))
    made = [pair]
    for place in range(source.randint(3, 14)):
        chosen = tuple(source.choices(made, k=source.randrange(5)))
        turn = source.randrange(5)
        if turn == 0:
            refined = [store.get(reference) for reference in made]
            arity = source.choice([one.arity for one in refined if isinstance(one, Constructor)])
            same = [one.ref for one in refined if isinstance(one, Constructor) and one.arity == arity]
            made.append(store.put(Constructor(f"constructor {place}", "2", arity, "", tuple(source.sample(same, source.randint(1, len(same)))))))
        elif turn < 3:
            made.append(store.put(Primitive(Manifest(f"expert {place}", "1", Contract((f"in{place % 3}",), f"out{place % 4}")), "m:x", dependencies=chosen)))
        else:
            inside = [module.manifest.contract for scope in install_scopes(store, chosen) for module in scope if not isinstance(module, Upcast)]
            exports = tuple(source.choices(inside, k=source.randint(1, 3))) if inside and turn == 3 else source.choice((None, None, ()))
            made.append(store.put(Composite(f"composite {place}", "1", chosen, exports=exports)))
    return store, made


def test_random_scopes_are_those_of_python(program: Path, tmp_path: Path) -> None:
    exports = 0
    for seed in range(200):
        store, made = filled(seed)
        store.save(tmp_path / str(seed))
        roots = random.Random(seed).choices(made, k=3)
        parts, scopes = installed(program, tmp_path / str(seed), roots)
        assert len(set(parts)) == len(parts)
        for root, scope in zip(roots, install_scopes(store, roots), strict=True):
            assert scopes[root][1] == alike(scope)
        # Everything stands after what it needs, and nothing is there that no root needs.
        place = {part: number for number, part in enumerate(parts)}
        for reference, (inner, offered) in scopes.items():
            [scope] = install_scopes(store, [reference])
            assert offered == alike(scope)
            for module in scope:
                needed = list(module.members) if isinstance(module, Export) else []
                assert not isinstance(module, Export) or module.composite.ref != reference or inner == alike(needed)
                assert all(place[shown(one)] < place[shown(module)] for one in needed)
        assert set(scopes) == {reference for root in roots for reference in reached(store, root)}
        exports += sum(part[0] == "export" for part in parts)
    assert exports > 40


def reached(store: Store, reference: str) -> set[str]:
    one = store.get(reference)
    below = one.members if isinstance(one, Composite) else one.dependencies if isinstance(one, Primitive) else ()
    return {reference}.union(*(reached(store, other) for other in below))


def test_shared_exports_are_installed_once(program: Path, tmp_path: Path) -> None:
    """Thirty layers that each name the one below twice would be 2**30 exports if each had its own."""
    store, contract = Store(), Contract(("in",), "out")
    reference = store.put(Primitive(Manifest("expert", "1", contract), "m:x"))
    for layer in range(30):
        reference = store.put(Composite(str(layer), "1", (reference, reference), exports=(contract,)))
    store.save(tmp_path)
    parts, scopes = installed(program, tmp_path, [reference])
    assert len(parts) == 31 and len(scopes) == 31
    assert installed(program, tmp_path, []) == ([], {})
    [[module]] = install_scopes(store, [reference])
    for layer in reversed(range(30)):
        assert isinstance(module, Export) and module.composite.name == str(layer) and len(module.members) == 1
        module = module.members[0]


def test_a_claim_is_not_installed(program: Path, tmp_path: Path) -> None:
    store = Store()
    claim = store.put(Attestation(store.put(Composite("empty", "1", ())), "example.audit", {}))
    store.save(tmp_path)
    assert subprocess.run([program, tmp_path, claim], check=False, timeout=30).returncode == 3
