"""Stand-ins for the programs that adding a package starts, so that no test reaches a real environment or the network."""

from __future__ import annotations

from pathlib import Path


class Installers:
    """A folder with an interpreter that tells what it is given here, a ``uv`` or none, and a ``curl`` that gives one file.
    ``installs`` has what the installers were asked, a line each."""

    def __init__(self, folder: Path, *, uv: bool = True) -> None:
        self.folder = folder
        folder.mkdir()
        self.python = folder / "python"
        self.program("python", f"""case "$3" in
*entry_points*) exec /bin/cat "{folder}/offers" ;;
*distributions*) exec /bin/cat "{folder}/holdings" ;;
*) echo "$*" >> "{folder}/installs" ;;
esac""")
        if uv:
            self.program("uv", f'[ "$1" = --version ] || echo "$*" >> "{folder}/installs"')
        self.program("curl", f"""while [ "$1" != --output ]; do shift; done
exec /bin/cat "{folder}/served" > "$2\"""")
        self.holds()
        self.offers()
        self.serve(b"")

    def program(self, name: str, text: str) -> None:
        (self.folder / name).write_text(f"#!/bin/sh\n{text}\n")
        (self.folder / name).chmod(0o700)

    def holds(self, *distributions: str, checkout: bool = False) -> None:
        (self.folder / "holdings").write_text("\n".join(("checkout" if checkout else "other", *distributions)) + "\n")

    def offers(self, *names: str) -> None:
        (self.folder / "offers").write_text("".join(f"{name}\n" for name in names))

    def serve(self, content: bytes) -> None:
        (self.folder / "served").write_bytes(content)

    @property
    def path(self) -> str:
        """The programs here, and ``git`` where the system keeps it."""
        return f"{self.folder}:/usr/bin:/bin"

    @property
    def installs(self) -> list[str]:
        asked = self.folder / "installs"
        return asked.read_text().splitlines() if asked.exists() else []
