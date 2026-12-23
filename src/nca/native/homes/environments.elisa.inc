"""
A Python environment into which packages are installed. What it holds is asked of its own interpreter, so nothing here needs
Python, and `uv` installs into it, or `pip` where there is no `uv`.
"""
include "./programs.elisa.inc"

# Whether a package stands in an environment as a working checkout, and all that it holds as `NAME==VERSION`, a line each.
struct EnvironmentHoldings:
    checkout: bool
    held: darray[u8]

module PythonEnvironments:
    private:
        # Writes `checkout` or `other`, and then what the environment holds.
        const Holdings: sview = "import json, sys\nfrom importlib import metadata\ntry:\n    direct = metadata.distribution(sys.argv[1]).read_text('direct_url.json')\nexcept metadata.PackageNotFoundError:\n    direct = None\nprint('checkout' if direct and json.loads(direct).get('dir_info', {}).get('editable') is True else 'other')\nfor held in sorted({f\"{held.metadata['Name']}=={held.version}\" for held in metadata.distributions() if held.metadata['Name']}):\n    print(held)\n"
        const Contributions: sview = "import sys\nfrom importlib import metadata\nfor entry in metadata.entry_points(group=sys.argv[1]):\n    print(entry.name)\n"

        def answered(said: mutable darray[u8]&, python: sview, question: sview, about: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            catch HomePrograms::needed(said, [python, "-I", "-c", question, about][:], ["listing what the environment of ", python, " holds failed: "][:]):
                text: text
                error reason:
                    if reason == HomeError.Program:
                        try HomePrograms::refuse(said, [python, " cannot be started, and it is the interpreter to install for"][:])
                    raise reason

        # Whether a program of this name can be started.
        def startable(name: sview) -> bool can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            catch HomePrograms::told([name, "--version"][:]):
                done: done.status == 0
                error _: false

        # The command that installs into an environment, up to what to install.
        def installer(python: sview) -> darray[sview] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            ["uv", "pip", "install", "--python", python] if startable("uv") else [python, "-m", "pip", "install"]

        # Runs an installer, whose words go where this program's own go. Answers whether it succeeded.
        def installs(installer: darray[sview], what: view[sview]) -> bool error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            words: mutable darray[sview] = installer.clone()
            words.extend(what)
            unchanged: darray[EnvironmentChange] = []
            (try AgentHosts::ran(words[:], unchanged[:], "", "", AgentHosts::unlimited())) == 0

        # A path as an address. Whatever is not a letter, a digit or one of `/._-~` is written as two hexadecimal digits.
        def address(path: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for byte in path[:] |text: darray[u8] = "file://"[:].clone()| -> text:
                if (byte >= 45 and byte <= 57) or (byte >= 65 and byte <= 90) or (byte >= 97 and byte <= 122) or byte == 95 or byte == 126:
                    text.push(byte)
                else:
                    text.extend("%"[:])
                    text.push(capital(HomeFiles::digit(byte.u32() >> 4)))
                    text.push(capital(HomeFiles::digit(byte.u32() & 15)))

        def capital(letter: u8) -> u8:
            letter - 32 if letter >= 97 else letter

    public:
        def holdings(said: mutable darray[u8]&, python: sview, name: sview) -> EnvironmentHoldings error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            text: darray[u8] = try answered(said, python, Holdings, name)
            checkout: bool = text.count >= 8 and text[:8].sview() == "checkout"
            start: usize = 9 if checkout else 6
            EnvironmentHoldings{checkout: checkout, held: text[start:].clone() if text.count > start else []}

        # The names of the entry points that an environment has in a group, a line each.
        def contributions(said: mutable darray[u8]&, python: sview, group: sview) -> darray[u8] error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            try answered(said, python, Contributions, group)

        # Installs the code at a commit, with whatever versions of what it needs.
        def install(said: mutable darray[u8]&, python: sview, git: sview, commit: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            requirement: darray[u8] =
                place: darray[u8] = address(git) if git.len > 0 and git[0] == 47 else git[:].clone()
                HomePrograms::joined(["git+", place[:].sview(), "@", commit][:])
            if not (try installs(installer(python), [requirement[:].sview()][:])):
                try HomePrograms::refuse(said, ["installing ", requirement[:].sview(), " failed"][:])

        # Installs what a lock pins: every file must match a digest in it, nothing is built from source, and whatever the
        # environment holds already keeps its version. Then it builds the package from its source with what the environment
        # holds by then, and fetches nothing.
        def install_pinned(said: mutable darray[u8]&, python: sview, name: sview, held: sview, lock: sview, source: sview) -> void error[HomeError] can[Memory{Allocate,Release}, Blocking.IO, Thread.Sleep, Abort.Panic, Unsafe.PointerCast]:
            command: darray[sview] = installer(python)
            if not (try installs(command, ["--require-hashes", "--only-binary", ":all:", "--constraint", held, "--requirement", lock][:])):
                try HomePrograms::refuse(said, ["the pinned dependencies of ", name, " were not installed: a file that differs from its hash is refused, and so is a pin that would change a version this environment already holds"][:])
            words: darray[sview] = ["--offline", "--no-sources", "--no-deps", "--no-build-isolation", source] if command[0] == "uv" else ["--no-index", "--no-deps", "--no-build-isolation", source]
            if not (try installs(command, words[:])):
                try HomePrograms::refuse(said, ["building ", name, " from its fetched files failed; what builds it must already be installed, as it is where the core was installed from its own lock"][:])
