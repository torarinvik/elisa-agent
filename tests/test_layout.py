"""The kernel has no built-in task packages or undeclared package imports."""

from __future__ import annotations

import ast
import re
import sys
import tomllib
from importlib import metadata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "src" / "nca"


def imported_modules(path: Path) -> set[str]:
    """Absolute imports, including literal dynamic imports, at any depth."""
    names: set[str] = set()
    loaders = {"import_module", "__import__"}
    calls: list[ast.Call] = []
    for node in ast.walk(ast.parse(path.read_text(), str(path))):
        if isinstance(node, ast.Import):
            names.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module and not node.level:
            names.add(node.module)
            if node.module in {"importlib", "builtins"}:
                loaders.update(alias.asname for alias in node.names
                               if alias.asname and alias.name in {"import_module", "__import__"})
        elif isinstance(node, ast.Call):
            calls.append(node)
    for call in calls:
        function = call.func
        if not ((isinstance(function, ast.Name) and function.id in loaders)
                or (isinstance(function, ast.Attribute) and function.attr in {"import_module", "__import__"})):
            continue
        module = call.args[0] if call.args else next((kw.value for kw in call.keywords if kw.arg == "name"), None)
        if isinstance(module, ast.Constant) and isinstance(module.value, str):
            names.add(module.value)
    return names


def test_core_and_its_tests_import_only_declared_dependencies() -> None:
    config = tomllib.loads((ROOT / "pyproject.toml").read_text())
    project = config["project"]
    requirements = [*project.get("dependencies", []),
                    *(r for group in project.get("optional-dependencies", {}).values() for r in group),
                    *(r for group in config.get("dependency-groups", {}).values() for r in group)]

    def distribution(requirement: str) -> str:
        name = re.split(r"[<>=!~\[;@\s]", requirement.strip(), maxsplit=1)[0]
        return re.sub(r"[-_.]+", "_", name.lower())

    declared = {distribution(r) for r in requirements if isinstance(r, str)}
    build = {distribution(r) for r in config.get("build-system", {}).get("requires", [])}
    assert "elisa_learn" not in declared | build, "Agent consumes Learn through native sources"
    for script in (ROOT / "benchmarks").rglob("*.py"):
        assert all(name.split(".")[0] != "elisa_learn" for name in imported_modules(script)), script
    owners = metadata.packages_distributions()
    allowed = set(sys.stdlib_module_names) | {"nca"} | declared
    # `reference` is the folder of the former Python versions that tests compare the native code with.
    test_modules = {p.stem for p in (ROOT / "tests").rglob("*.py")} | {"reference"}
    offending = {}
    for path in [*PACKAGE.rglob("*.py"), *(ROOT / "tests").rglob("*.py")]:
        local = test_modules if path.is_relative_to(ROOT / "tests") else set()
        unexpected = []
        for module in imported_modules(path):
            name = module.split(".")[0]
            assert name != "elisa_learn", (path, module)
            distributions = {d.lower().replace("-", "_") for d in owners.get(name, ())}
            if name not in allowed | local and not distributions & declared:
                unexpected.append(module)
        if unexpected:
            offending[str(path.relative_to(ROOT))] = sorted(unexpected)
    assert offending == {}


def test_only_tests_import_the_former_python_versions() -> None:
    assert not [path for path in PACKAGE.rglob("*.py") for module in imported_modules(path) if module.split(".")[0] in ("reference", "tests")]


def test_core_contains_no_bundled_expert_packages_or_catalog() -> None:
    project = tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]
    assert not (PACKAGE / "domains").exists()
    assert not (PACKAGE / "modules").exists()
    assert not project.get("entry-points", {}).get("nca.packages")
    assert not [entry for entry in metadata.distribution("nca").entry_points
                if entry.group == "nca.packages"]


def test_import_scanner_checks_nested_and_dynamic_imports(tmp_path: Path) -> None:
    source = tmp_path / "sample.py"
    source.write_text('def f():\n    import hypothetical_plugin\n'
                      '    from another_plugin import Expert\n'
                      '    importlib.import_module("dynamic_plugin.impl")\n'
                      '    from importlib import import_module as load\n'
                      '    load(name="aliased_plugin")\n'
                      '    builtins.__import__("qualified_plugin")\n'
                      '    __import__("direct_plugin")\n'
                      '    import_module("another_plugin.impl")\n')
    assert imported_modules(source) == {"hypothetical_plugin", "another_plugin", "dynamic_plugin.impl",
                                        "direct_plugin", "another_plugin.impl", "importlib",
                                        "aliased_plugin", "qualified_plugin"}


def native_includes(source: str) -> set[str]:
    """Recognize Elisa's ordinary, hash-prefixed and Pascal include directives."""
    names = set(re.findall(r'^\s*#?\s*include\s*"([^"\n]+)"', source, re.MULTILINE))
    for argument in re.findall(r"^\s*\{\$\s*(?:include|i)\s+([^}\n]+)\}", source, re.I | re.M):
        name = argument.strip()
        if len(name) >= 2 and name[0] in ("'", '"') and name[-1] == name[0]:
            name = name[1:-1]
        names.add(name)
    return names


def private_includes(source: str) -> set[str]:
    """The files that a source includes inside the private part of a module."""
    names, private = set(), False
    for line in source.splitlines():
        if re.match(r"\S|\s+(public|private):\s*$", line):
            private = line.strip() == "private:"
        elif private:
            names |= native_includes(line)
    return names


def test_private_includes() -> None:
    source = """
include "top.elisa"
module Kept:
    private:
        include "private.elisa"

    public:
        include "public.elisa"

    private:
        const Two: usize = 2
        include "last.elisa"
include "after.elisa"
"""
    assert private_includes(source) == {"private.elisa", "last.elisa"}


def test_native_include_spellings() -> None:
    source = """
include "plain.elisa"
    #include "hash.elisa"
# include "spaced.elisa"
{$I bare.elisa}
{$ include 'with spaces.elisa'}
{$INCLUDE "quoted.elisa"}
"""
    expected = {"plain.elisa", "hash.elisa", "spaced.elisa", "bare.elisa", "with spaces.elisa", "quoted.elisa"}
    assert native_includes(source) == expected


def test_folders_of_the_public_interface_stay_small() -> None:
    from nca.native import PUBLIC

    for folder in (PUBLIC, *(path for path in PUBLIC.rglob("*") if path.is_dir())):
        files = sorted(path.name for path in folder.iterdir() if path.is_file())
        assert len(files) <= 35, (folder, len(files), "group files that belong together in a folder")


def names_at_file_level(source: str) -> set[str]:
    """The aliases, constants and functions that a source declares outside a module, which every file after it sees."""
    code = re.sub(r'"""[\s\S]*?"""', "", source)
    return set(re.findall(r"^(?:type|const(?! enum)|def)\s+(\w+)", code, re.MULTILINE))


def test_names_at_file_level() -> None:
    source = '''"""
def told in a text
"""
type Short = Long::Name
const Two: usize = 2
const enum Kind of u8:
    One
def loose() -> void:
    return
module Kept:
    public:
        const Three: usize = 3
'''
    assert names_at_file_level(source) == {"Short", "Two", "loose"}


# These still declare functions and constants outside a module.
LOOSE = {"caching/kept_results.elisa.inc", "decoding_parts/calibration.elisa.inc", "decoding_parts/log_weights.elisa.inc",
         "learning/bounds.elisa.inc", "public/memory/uses.elisa"}


def reached_by_programs() -> dict[str, str]:
    """The sources that `public` reaches, by their places."""
    from nca.native import PUBLIC

    pending, seen = set(PUBLIC.rglob("*.elisa")), dict[Path, str]()
    while pending:
        path = pending.pop()
        seen[path] = path.read_text()
        names = {name for name in native_includes(seen[path]) if name.startswith(("./", "../"))}
        pending |= {(path.parent / name).resolve() for name in names} - seen.keys()
    return {path.relative_to(PUBLIC.parent).as_posix(): source for path, source in seen.items()}


def test_programs_see_no_loose_names() -> None:
    """A name outside a module comes before a program's own, so nothing that `public` reaches may declare one."""
    loose = {path: names for path, source in reached_by_programs().items() if (names := names_at_file_level(source))}
    assert {path: names for path, names in loose.items() if path not in LOOSE} == {}
    assert LOOSE <= loose.keys(), "a file without loose names needs no exception"


def types_and_modules(source: str) -> set[str]:
    """The names of the types, effects, handlers and modules that a source declares at file level."""
    code = re.sub(r'"""[\s\S]*?"""', "", source)
    return set(re.findall(r"^(?:struct|error|enum|const enum|module|effect|handler(?: static)?|permission)\s+(\w+)", code, re.MULTILINE))


def test_types_and_modules() -> None:
    source = """
struct Pair layout(c):
    left: i64
handler static Told(count: i64) for Teller:
const enum Kind of u8:
    One
module Kept:
    public:
        struct Inner:
"""
    assert types_and_modules(source) == {"Pair", "Told", "Kind", "Kept"}


def test_programs_may_include_every_public_file() -> None:
    """A program that includes two public files gets the names of both, and those of the sources that they reach."""
    places: dict[str, set[str]] = {}
    for path, source in reached_by_programs().items():
        for name in types_and_modules(source):
            places.setdefault(name, set()).add(path)
    assert {name: where for name, where in places.items() if len(where) > 1} == {}


def test_native_dependencies_stay_within_core_and_declared_learn_interfaces() -> None:
    from nca.native import ABI, PUBLIC

    offered_by_learn = set(re.findall(r'^            "(\S+)"', (PACKAGE / "native/building/tools.elisa.inc").read_text(), re.MULTILINE))
    external = set()
    # A folder of `public` holds public modules that belong together, and `internal` and its folders what is no interface.
    internal = {PUBLIC / "internal", *(folder for folder in (PUBLIC / "internal").rglob("*") if folder.is_dir())}
    public = {PUBLIC, *(folder for folder in PUBLIC.rglob("*") if folder.is_dir())} - internal
    owners: dict[Path, Path] = {}
    roots = (PACKAGE, ROOT / "tests", ROOT / "benchmarks")
    pending = {p for root in roots for p in root.rglob("*.elisa*") if p.name.endswith((".elisa", ".elisa.inc"))}
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        root = next(folder for folder in roots if path.is_relative_to(folder))
        for name in native_includes(path.read_text()):
            if name.startswith(("std:", "@std/")):
                relative = Path(name[4:] if name.startswith("std:") else name[5:])
                assert relative.parts and not relative.is_absolute() and ".." not in relative.parts, (path, name)
                continue
            if name.startswith(("./", "../")):
                target = (path.parent / name).resolve()
                assert target.is_file() and (target.is_relative_to(PACKAGE) or target.is_relative_to(root)), (path, name)
                assert target.parent not in internal or path.parent in public | internal, (path, name, "is no interface")
                # What packages include keeps the internals it needs in the private part of its module. Those that
                # several public modules need stand in one file of `internal`, which says that they are no interface.
                if path.parent in {ABI, *public, *internal} and target.parent not in {ABI, *public, *internal}:
                    assert path.parent != ABI, (path, name)
                    if path.parent in internal:
                        assert path.read_text().startswith('"""\nNot an interface: '), path
                    else:
                        assert name in private_includes(path.read_text()), (path, name, "not in a private part")
                    assert owners.setdefault(target, path) == path, (path, name, "belongs to", owners[target])
                pending.add(target)
            else:
                assert not name.startswith("internal/"), (path, name, "is no interface")
                offered = [folder / name for folder in (ABI, PUBLIC) if (folder / name).is_file()]
                if root != PACKAGE and offered:
                    assert len(offered) == 1 and not (path.parent / name).exists(), (path, name)
                    continue
                assert name in offered_by_learn, (path, name)
                # These search locations precede the public Learn source directory.
                for folder in (path.parent, ABI, PUBLIC):
                    assert not (folder / name).exists(), (path, "shadows Learn", folder / name)
                if root == PACKAGE:
                    external.add(name)
    assert external == offered_by_learn
