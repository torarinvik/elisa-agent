"""Run the native test programs of what evidence decides about experts, without Python in the process."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent


@pytest.mark.parametrize("level", ("-O0", "-O2"))
@pytest.mark.parametrize("source", ("alternative_plans", "attestations", "calibrated_readers", "calibrations", "plan_replays", "plan_risks", "plan_routes",
                                    "promotions", "recorded_routes", "refined_answers", "refinement_rounds", "replay_gates", "risk_ledger",
                                    "route_consolidation", "route_votes", "sampled_gates"))
def test_program(tmp_path: Path, source: str, level: str) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", tmp_path / source, HERE / f"{source}.elisa"],
                   check=True, timeout=120)
    assert subprocess.run([tmp_path / source, tmp_path / "store"], timeout=20).returncode == 0
