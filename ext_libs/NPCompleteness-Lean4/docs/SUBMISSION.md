# Palomar submission standard

This page records how the repository meets the
[Palomar](https://palomar-registry.org/how-to-submit) submission standard.

| Requirement (Palomar submission standard) | Here |
| --- | --- |
| `lean-toolchain` pins a supported Lean release | `leanprover/lean4:v4.35.0-rc2` |
| Exactly one Lakefile, committed `lake-manifest.json` | `lakefile.toml`; no dependencies |
| Every Lean file uses `module`, at most 10,000 lines | checked by `scripts/check_submission.py` |
| Challenge at most 1,000 lines and 100 KiB (warning above 300 lines or 32 KiB) | 464 lines, about 19 KiB: within the limits, above the 300-line warning level |
| Challenge imports resolve to Lean core or the allowlisted Mathlib or Tau Ceti | `Init` only |
| `comparator.json` with the accepted keys and axioms | eight theorems; `propext`, `Quot.sound`, `Classical.choice` |
| Exactly one license file, matching `project.license` | `LICENSE`, Apache-2.0 |
| `formalization.yaml` (v0.4) with Palomar's mandatory fields | validated against the v0.4 schema and by the preflight |
| Narrative account: theorems, sources, limitations, AI use, review, license | `README.md`, `formalization.yaml`, docstrings in `Challenge.lean` |
| Comparator accepts with NanoDa | `scripts/palomar_dryrun.sh`; see `docs/VERIFICATION.md` |
