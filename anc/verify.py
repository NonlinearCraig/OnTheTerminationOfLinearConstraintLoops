"""Run each independent set of finite checks and compare parsed JSON."""
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    ("checks", "expected"),
    ("solver_checks", "expected_solver"),
    ("extensions", "expected_extensions"),
    ("orbit_checks", "expected_orbit"),
    ("support_checks", "expected_support"),
    ("cover_checks", "expected_cover"),
    ("gap_checks", "expected_gap"),
    ("revision_checks", "expected_revision"),
)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions before running the checks.")
    for script, reference in SCRIPTS:
        path = ROOT / (script + ".py")
        result = subprocess.run([sys.executable, "-B", str(path)], cwd=ROOT,
                                text=True, stdout=subprocess.PIPE, check=True)
        observed = json.loads(result.stdout)
        expected = json.loads((ROOT / (reference + ".json")).read_text())
        if observed != expected:
            raise AssertionError((script, observed, expected))
        print("PASS", script, flush=True)


if __name__ == "__main__":
    main()
