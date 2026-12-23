"""Compare the two finite experiments against the saved JSON records."""
from pathlib import Path
import json
import subprocess
import sys

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    here = Path(__file__).resolve().parent
    for name in ("one_bit", "periodic"):
        output = subprocess.check_output(
            [sys.executable, "-B", "-X", "utf8", str(here / (name + ".py"))], cwd=here
        )
        expected = json.loads((here / (name + ".json")).read_text(encoding="utf-8"))
        if json.loads(output) != expected:
            raise AssertionError(name)
        print("PASS", name)
