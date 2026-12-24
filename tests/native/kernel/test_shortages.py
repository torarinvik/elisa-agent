"""What an expert lacks says nothing about it (`Shortage`): the run stops and names the expert, and nobody counts it as wrong."""

from __future__ import annotations

from pathlib import Path

from test_native_kernel import ASKING, Caller, built, run_program

from nca.abi import Contract

# An expert that answers with what a file holds.
READER = '''
include "expert_abi.elisa"
include "step_errors.elisa"

def answer(output: mutable view[u8]) -> i64 error[WholeFileError] can[Blocking.IO, Memory{Allocate,Release}, Abort.Panic]:
    bytes: darray[u8] = try WholeFiles::read("known.txt", output.len)
    output[0:bytes.count] <- bytes[:]
    bytes.count.i64()

def answered(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Blocking.IO, Memory{Allocate,Release}, Abort.Panic]:
    confidence[0] <- 1.0
    catch answer(output):
        length: length
        WholeFileError reason: StepErrors::told(reason)

def described(output: mutable view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
    contract: ManifestContract = ManifestContract{inputs: ["example.n"], output: "example.read", slots: []}
    Manifests::written(ExpertManifest{identity: "example.reader", version: "1", contract: contract, costs: ManifestCosts{cost: 1.0, calls: [], expected: null}, effects: [], entries: ["nca_step_v2"]}, output)

export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = answered
export fn nca_manifest_v1(output: mutable view[u8]) -> i64 = described
'''


def test_an_expert_that_lacks_something(tmp_path: Path) -> None:
    calling = Caller(31, Contract(("example.n",), "example.e31", ((("example.n",), "example.read"),)), 1.0, 65521)
    asking = ASKING.format(name="total")
    lacking = ASKING.format(name="lacking").replace("    first: RequestReply", "    return Requested::untried(Shortage.Library) if number == 4\n    first: RequestReply")
    for name, text in (("reader", READER), ("caller", calling.source("[]")), ("total", asking), ("lacking", lacking)):
        source = tmp_path / f"{name}.elisa"
        source.write_text(text)
        built(source, source.with_suffix(".so"))
    (tmp_path / "known.kept").write_bytes(b"\x09")
    run_program("shortages", tmp_path)
