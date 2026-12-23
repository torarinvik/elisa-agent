"""Files fetched by curl from a server on this machine: what differs from its record, or comes another way, leaves nothing."""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import ssl
import subprocess
import threading
from collections.abc import Callable, Iterator
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

from nca import native

CONTENT = b"weights" * 5000
DIGITS = hashlib.sha256(CONTENT).hexdigest()
PLAIN = b"=http"
pytestmark = pytest.mark.skipif(shutil.which("curl") is None, reason="curl is not installed")


class Answers(BaseHTTPRequestHandler):
    """Answers by path. The server counts what was asked and keeps the last program's name."""

    def log_message(self, format: str, *arguments: object) -> None:
        pass

    def send(self, content: bytes, status: int = 200, length: int | None = None, **headers: str) -> None:
        self.send_response(status)
        self.send_header("Content-Length", str(len(content) if length is None else length))
        for name, value in headers.items():
            self.send_header(name.replace("_", "-"), value)
        self.end_headers()
        self.wfile.write(content)

    def do_GET(self) -> None:
        asked: list[str] = self.server.asked  # type: ignore[attr-defined]
        asked.append(self.path)
        self.server.program = self.headers["User-Agent"]  # type: ignore[attr-defined]
        match self.path:
            case "/good" | "/{a,b}[1-2]":
                self.send(CONTENT)
            case "/short":
                self.send(CONTENT[:-1])
            case "/wrong":
                self.send(CONTENT[:-1] + b"X")
            case "/long":
                self.send(CONTENT + b"x")
            case "/cut":
                self.send(CONTENT[:-1], length=len(CONTENT))
            case "/endless":
                self.send_response(200)
                self.end_headers()
                try:
                    for _ in range(20000):
                        self.wfile.write(CONTENT)
                except OSError:
                    pass
            case "/busy":
                self.send(b"", 503, Retry_After="0") if asked.count("/busy") < 3 else self.send(CONTENT)
            case "/moved":
                self.send(b"", 302, Location="/good")
            case "/around":
                self.send(b"", 302, Location="/around")
            case "/inside":
                self.send(b"", 302, Location=self.server.inside)  # type: ignore[attr-defined]
            case _:
                self.send(b"nothing", 404)


@pytest.fixture
def server() -> Iterator[ThreadingHTTPServer]:
    serving = ThreadingHTTPServer(("127.0.0.1", 0), Answers)
    serving.asked, serving.program, serving.inside = [], "", ""  # type: ignore[attr-defined]
    thread = threading.Thread(target=serving.serve_forever, daemon=True)
    thread.start()
    yield serving
    serving.shutdown()
    serving.server_close()
    thread.join()


@pytest.fixture
def fetch(server: ThreadingHTTPServer, tmp_path: Path) -> Callable[..., str]:
    def fetched(*paths: str, protocols: bytes = PLAIN, scheme: str = "http") -> str:
        addresses = b"".join(f"{scheme}://127.0.0.1:{server.server_port}{path}".encode() + b"\0" for path in paths)
        return native.required("homes").fetch_blob(os.fsencode(tmp_path / "home"), DIGITS.encode(), len(CONTENT),
                                                   addresses, protocols).decode()
    return fetched


def kept(root: Path) -> list[str]:
    folder = root / "home/blobs/sha256"
    return sorted(path.name for path in folder.iterdir()) if folder.is_dir() else []


@pytest.mark.parametrize("path", ["/good", "/moved", "/busy", "/{a,b}[1-2]"])
def test_a_file_that_is_as_its_record_says_is_kept(path: str, fetch: Callable[..., str], server: ThreadingHTTPServer,
                                                   tmp_path: Path) -> None:
    assert fetch(path) == ""
    assert kept(tmp_path) == [DIGITS]
    blob = tmp_path / "home/blobs/sha256" / DIGITS
    assert blob.read_bytes() == CONTENT and blob.stat().st_mode & 0o777 == 0o400
    asked = len(server.asked)  # type: ignore[attr-defined]
    assert fetch("/good") == "" and len(server.asked) == asked  # type: ignore[attr-defined]


@pytest.mark.parametrize("path, problem", [
    ("/short", "do not match the record"), ("/wrong", "do not match the record"), ("/long", "exceed|larger"),
    ("/cut", r"curl: \(18\)"), ("/endless", "exceed|larger"), ("/absent", "404"), ("/around", "redirects")])
def test_any_other_file_is_refused_and_leaves_nothing(path: str, problem: str, fetch: Callable[..., str],
                                                      tmp_path: Path) -> None:
    said = fetch(path)
    assert re.search(problem, said, re.IGNORECASE) and said.startswith("http://127.0.0.1:") and said.count("\n") == 1
    assert kept(tmp_path) == []


def test_the_next_address_is_asked_where_one_fails(fetch: Callable[..., str], server: ThreadingHTTPServer,
                                                   tmp_path: Path) -> None:
    assert fetch("/absent", "/wrong", "/good", "/short") == ""
    assert kept(tmp_path) == [DIGITS] and server.asked == ["/absent", "/wrong", "/good"]  # type: ignore[attr-defined]


def test_no_other_protocol_is_used(fetch: Callable[..., str], server: ThreadingHTTPServer, tmp_path: Path) -> None:
    assert "http" in fetch("/good", protocols=b"=https") and not server.asked  # type: ignore[attr-defined]
    inside = tmp_path / "inside"
    inside.write_bytes(CONTENT)
    server.inside = inside.as_uri()  # type: ignore[attr-defined]
    assert "file" in fetch("/inside")
    assert kept(tmp_path) == []


def test_the_settings_of_the_user_are_not_read(fetch: Callable[..., str], server: ThreadingHTTPServer, tmp_path: Path,
                                               monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / ".curlrc").write_text('user-agent = "another"\ninsecure\n')
    monkeypatch.setenv("CURL_HOME", str(tmp_path))
    monkeypatch.setenv("HOME", str(tmp_path))
    assert fetch("/good") == "" and server.program == "elisa-agent"  # type: ignore[attr-defined]


def test_a_certificate_that_nobody_vouches_for_is_refused(fetch: Callable[..., str], server: ThreadingHTTPServer,
                                                          tmp_path: Path) -> None:
    if shutil.which("openssl") is None:
        pytest.skip("openssl is not installed")
    key, certificate = tmp_path / "key.pem", tmp_path / "certificate.pem"
    subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1", "-subj", "/CN=127.0.0.1",
                    "-keyout", str(key), "-out", str(certificate)], check=True, capture_output=True)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(certificate, key)
    server.socket = context.wrap_socket(server.socket, server_side=True)
    assert "certificate" in fetch("/good", scheme="https", protocols=b"=https").lower()
    assert kept(tmp_path) == [] and not server.asked  # type: ignore[attr-defined]


def test_a_missing_curl_is_named(fetch: Callable[..., str], tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("PATH", str(tmp_path))
    assert "curl, which fetches files, is not installed or cannot be started" in fetch("/good")
    assert kept(tmp_path) == []


def test_a_curl_that_keeps_to_no_size_is_stopped(fetch: Callable[..., str], tmp_path: Path,
                                                 monkeypatch: pytest.MonkeyPatch) -> None:
    programs = tmp_path / "programs"
    programs.mkdir()
    (programs / "curl").write_text(
        '#!/bin/sh\nwhile [ "$1" != --output ]; do shift; done\nexec /usr/bin/yes > "$2"\n')
    (programs / "curl").chmod(0o700)
    monkeypatch.setenv("PATH", str(programs))
    assert f"larger than the {len(CONTENT)} bytes in the record" in fetch("/good")
    assert kept(tmp_path) == []
