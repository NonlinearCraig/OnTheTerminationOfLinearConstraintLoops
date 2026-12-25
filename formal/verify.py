"""Build exactly this Lean project, check its dependency closure and audit its axioms."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)\s*$", re.M)
FORBIDDEN = re.compile(
    r"\b(sorry|admit|sorryAx|native_decide|implemented_by|unsafe|axiom|extern)\b"
    r"|^\s*set_option\s+(?:debug\.skipKernelTC|warningAsError)\b", re.M
)


def sources() -> tuple[int, list[str]]:
    files = {p.stem: p for p in ROOT.glob("SLC.lean")}
    files.update({".".join(p.relative_to(ROOT).with_suffix("").parts): p
                  for p in (ROOT / "SLC").rglob("*.lean")})
    pending, visited, deps = ["SLC"], set(), set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        if name not in files:
            raise SystemExit(f"Missing project module {name}")
        visited.add(name)
        code = files[name].read_text(encoding="utf-8-sig")
        # A quick source check. The compiled-declaration check lives in Audit.lean.
        for line, s in enumerate(code.splitlines(), 1):
            match = FORBIDDEN.search(s.partition("--")[0])
            if match:
                raise SystemExit(f"{name}:{line} review disallowed token {match[0]!r}")
        for imp in IMPORT.findall(code):
            if imp.startswith("SLC."):
                pending.append(imp)
            elif imp.startswith("Mathlib."):
                deps.add(imp)
            elif imp.startswith(("Matveev.", "Complexity.")):
                pass
            elif imp in ("Mathlib", "Matveev", "Complexity"):
                raise SystemExit(f"{name} must import only the specific modules it needs")
    missing = set(files) - visited
    if missing:
        raise SystemExit(f"Unimported Lean sources: {sorted(missing)}")
    # Matveev and the Cook-Levin library are local packages. Include their
    # Mathlib imports when populating the cache on a clean checkout.
    libraries = ROOT.parent / "ext_libs"
    for package in ("lean-matveev-theorem", "NPCompleteness-Lean4"):
        base = libraries / package
        if not (base / "lakefile.toml").is_file():
            raise SystemExit(f"Missing bundled Lean dependency: {base}")
        for path in base.rglob("*.lean"):
            if ".lake" not in path.parts:
                deps.update(m for m in IMPORT.findall(path.read_text(encoding="utf-8-sig"))
                            if m.startswith("Mathlib."))
    return len(files), sorted(deps)


def run(*args: str, capture: bool = False) -> str:
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=ROOT, check=True, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout or ""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="fetch only imported Mathlib caches")
    parser.add_argument("--replay", action="store_true", help="replay the full environment from scratch")
    parser.add_argument("--types", action="store_true", help="display the audited entry-point types")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    if os.name == "nt":
        for key, value in (("core.longpaths", "true"), ("core.autocrlf", "false")):
            n = int(os.environ.get("GIT_CONFIG_COUNT", 0))
            os.environ[f"GIT_CONFIG_KEY_{n}"] = key
            os.environ[f"GIT_CONFIG_VALUE_{n}"] = value
            os.environ["GIT_CONFIG_COUNT"] = str(n + 1)
    count, deps = sources()
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    info = run("lean", "--version", capture=True).strip()
    print(info, flush=True)
    if f"version {version}," not in info:
        raise SystemExit(f"Use the pinned Lean {version} from lean-toolchain")
    if args.fetch:
        run("lake", "exe", "cache", "get", *deps)
    run("lake", "--wfail", "build", "SLC")
    output = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", capture=True)
    report = next((line for line in output.splitlines() if line.startswith("Checked ")), "")
    print(output if args.types else report, flush=True)
    if not report.startswith(f"Checked {count} SLC modules."):
        raise SystemExit("Mismatch between source files and imported modules")
    run("lake", "env", "lean", "-DwarningAsError=true", "Smoke.lean")
    if args.replay:
        run("lake", "env", "leanchecker", "--fresh", "-v", "SLC")
    print("PASS. The scope and outstanding assumptions are listed in COVERAGE.md.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr)
        raise SystemExit(exc.returncode) from exc
    except FileNotFoundError as exc:
        raise SystemExit(f"Missing file or program. Install Lean with elan and use Git. {exc}") from exc
