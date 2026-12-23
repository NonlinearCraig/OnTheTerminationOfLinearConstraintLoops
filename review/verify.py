"""Re-run the four finite checks in this folder. Requires Python 3.10 or newer."""
import json
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions before running the checks.")
    root = Path(__file__).resolve().parent
    for name in ("rc3_hostile", "four_clock_referee", "rc_revision", "arithmetic"):
        trial = subprocess.run([sys.executable, "-B", "-X", "utf8", str(root / ("check_"+name+".py"))],
                               cwd=root, check=True, stdout=subprocess.PIPE)
        reference = root / (name.replace("_", "-") + ".json")
        if json.loads(trial.stdout) != json.loads(reference.read_text("utf-8-sig")):
            raise AssertionError(name)
        print("PASS", name, flush=True)
