# Lean verification of the 61-page manuscript

[Manuscript](../paper.pdf) · [Index of all 74 statements](STATEMENTS.md) · [Coverage and hypotheses](COVERAGE.md) · [Reproduce the check](#reproduce-the-check)

**Theorems 6 and 9, Theorem 1(i), and Corollary 16 have proofs with no remaining hypotheses about a compiler, simulator or hardness result.** **Theorem 65 is complete for two successors.** The proof for one successor reaches a finite label search with a periodic guard obligation. The general PSPACE result and parts of the other sections remain open. The [coverage table](COVERAGE.md) lists the scope by number, including the exact spectra and selected field results.

| Start here | What to inspect |
| --- | --- |
| [Theorem 6](SLC/Theorem6.lean) | `SLC.theorem6` rules out a decision procedure even under the promise of at most two successors. The reduction identifies machine halting with existence of a positive-length integer cycle. |
| [Theorem 9 and Theorem 1(i)](SLC/Theorem9.lean) | `SLC.Repeated.realization` proves the simulation equivalence for **one** family of finite matrices. `SLC.theorem9` and `SLC.theorem1_integer` give the restricted and general classifications. |
| [Full statements](SLC/IntegerResults.lean) | `SLC.theorem6_explicit` and `SLC.theorem9_explicit` expose the quantifiers, matrix entries, grid fixed points and branching bound. |
| [Corollary 16](SLC/Corollary16.lean) | `SLC.corollary16` proves Π⁰₂-completeness of termination without a finite-depth ranking. `SLC.no_certificates` concerns effective certificates for termination and nontermination. |
| [Spectra over fields](SLC/SpectrumFields.lean), [field matrices](SLC/SpectrumFieldsData.lean) and [integer matrices](SLC/SpectrumData.lean) | `SLC.SpectrumFields.theorem37`, `SLC.SpectrumFields.theorem37_fields_data` and `SLC.theorem37_integer_data` give the exact pairs and small witnesses. |
| [Theorem 65](SLC/Branching/Boundary.lean) | `SLC.Branching.boundary65` provides the common matrix and dimension, literal interval endpoints, and a computable reduction on encoded inputs. [PromisedInput](SLC/Concise/PromisedInput.lean) proves Π⁰₂-completeness under the two-successor promise. |
| [Theorem 56](SLC/Routes/OutputComplete.lean) and [Corollaries 60–61](SLC/Paper/SignalHardness.lean) | Fixed terminating families, computable input parameters, coefficient growth and the certificate obstruction. |
| [Appendices A and B](SLC/Concise/Appendices.lean) | The bridge to statements 69–71 uses the numbering of this edition. The earlier source identifiers remain available. |

## Reviewing the branching theorem

1. [Successor tests](SLC/Branching/Test.lean) decide whether one integer source has two or three distinct successors. [Matrix recovery and labels](SLC/Concise/LabelsInput.lean) take the rows alone. With the stated promises, nontermination is equivalent to a finite label cycle together with an eventual guard condition. The [countdown example](SLC/Branching/Countdown.lean) illustrates why checking the cycle alone fails.
2. [GuardChecked](SLC/Concise/GuardChecked.lean) gives a verified partial decision procedure. For a row system `P` and natural numbers `p,m`, `SLC.Concise.GuardOrbit.checked P p m` returns `some true` for termination, `some false` for nontermination or `none` if it abstains. The theorem `reports` proves correctness whenever it answers, without an external promise. It answers on the promised one-successor class when the recovered matrix satisfies `(M^p − I)^m M^m = 0` and `p > 0`. This implementation enumerates very large finite sets and is intended for verifying the construction. It gives no general space bound.
3. For the general guard problem see [leading terms](SLC/Concise/SpectralJordan.lean), [integer shifts](SLC/Concise/PeriodMatrices.lean), [periodic heights](SLC/Concise/HeightBound.lean) and [one shared integer candidate](SLC/Branching/Phases.lean). The [coverage notes](COVERAGE.md) identify the missing hypotheses.

The common-matrix construction puts the single-bit block first to keep the parameter at row and column zero. Its bounded tape block uses a zero comparison matrix. This changes the order of the two blocks and replaces the identity on the bounded block in the paper. [CommonMatrix](SLC/Concise/CommonMatrix.lean) proves the deviation estimate directly for that choice.

[StackConsequences.finite_machine](SLC/Paper/MachineConsequences.lean) links the fixed four-coordinate model to the prescribed-length and reachable-ranking constructions in the later sections. The model and row templates are fixed before the initial tape. Its [properties](SLC/Paper/StackConsequences.lean) and [fourteen-coordinate formulation](SLC/Paper/SingleStart.lean) separate the semantic conclusions from the complexity claims.

### Proof choices for the two reductions

The classification uses the five-natural encoding of integer rows. [rational_code](SLC/RowMatrices.lean) proves equality of the step relations before and after clearing rational denominators.

* For Theorem 6, [DirectRows](SLC/DirectRows.lean) verifies the manuscript's variable-length initialization from arbitrary counter values. The computability proof instead fixes a universal program and uses [a fixed-size input loader](SLC/Load.lean). An initial edge and two guarded slots prepare capacity `4 + 2a`. [Prime.compile](SLC/Prime.lean) supplies the two-counter program. [Load.input_pr](SLC/Theorem6.lean) proves primitive recursiveness of the entire output code for that fixed program. A cycle and nontermination coincide on the reduction outputs. No such equivalence is asserted for arbitrary loops.
* For Theorem 9, [Universal.exists_pair](SLC/UniversalPair.lean) uses a fixed register program searching the bounded evaluator for Mathlib program codes. [OneTrial](SLC/OneTrial.lean) verifies the exact length and guards of a trial. [TrialReport](SLC/TrialReport.lean) reads one from any admissible tour. [TrialBuild](SLC/TrialBuild.lean) chooses a single pair of reserves and an initial position valid through every prefix. The return argument permits the selected input to vary between trials. [Extend](SLC/Extend.lean) uses two separate waiting vertices, two new budgets and a homogenizing coordinate for the auxiliary properties.
* The [matrix family](SLC/Family.lean) is constructed in Lean using finite types and equivalences. The proof fixes a numbering once, proves the parameter map primitive recursive, and does not print a concrete table of universal-machine constants. The auxiliary results named `Family.theorem9` and `PhysicalRows.theorem9` take premises. The top-level `SLC.theorem9` discharges them.
* [The clock bounds](SLC/TrialClockBounds.lean) distinguish strict prefixes of the eight warm-up steps from their endpoint. At the endpoint the second clock position is 33, exceeding `2·4²`. Lean proves the full warm-up bound with 5 and uses the larger final capacity of the actual trial. This leaves the manuscript's bound in terms of the final capacity intact.

## Reproduce the check

Install [elan](https://leanprover-community.github.io/install/project), Git, Python 3.10 or newer, curl and tar. Use a short checkout path on Windows. The first run needs network access for the pinned toolchain, packages and [Mathlib cache](https://github.com/leanprover-community/mathlib4/blob/v4.28.0/Cache/README.md). No Python packages are required for the Lean checks. Use `python` or `py -3` if your system uses that command for Python 3.

From the repository root, run

```sh
cd formal
python3 -B verify.py --fetch
```

For later runs in `formal/`, use one of these commands.

| Command | Checks |
| --- | --- |
| `python3 -B verify.py` | Build all proof modules, audit axioms and run 15 executable regression tests. |
| `python3 -B verify.py --types` | Also print the Lean types of the selected results, including all hypotheses. |
| `python3 -B verify.py --replay` | Also ask Lean to replay the full imported environment from an empty environment. |

For a release check with types and full replay, use `python3 -B verify.py --fetch --types --replay`. For a clean project build, start from an extracted source archive. A repeat run can reuse the local `.lake` directory. Set `LEAN_NUM_THREADS=2` on a memory-constrained machine.

[Lean 4.28.0](lean-toolchain) and [the exact dependency commits](lake-manifest.json) are pinned. Mathlib is at [8f9d9cf](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365). Keep the lock file under version control. Dependency upgrades should be reviewed separately.

## Review a proof

Start with [the definitions](SLC/Paths.lean), [rational rows](SLC/Rational.lean) and [the audited entry points](Audit.lean). For example, `SLC.fixed_start` states

```lean
RunFrom (rationalStep A B h) z ↔ ∀ n : ℕ, PathFrom (rationalStep A B h) z n
```

Here `z` is one fixed integer vector. Moving its quantifier inside the length quantifier invalidates the implication. The relation `3*y = x+1` in [Paths.lean](SLC/Paths.lean) has arbitrarily long paths and terminates from every integer start.

[Compactness.lean](SLC/Compactness.lean) uses Mathlib's [well-quasi-order results](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/WellQuasiOrder.html) and [Noetherian modules](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Noetherian/Defs.html). [Source.lean](SLC/Source.lean) builds on [Mathlib's partial recursive codes](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/PartrecCode.html). These dependencies are imported directly. The proof developments for the main results and the branching theorem are integrated in `SLC/Paper` and `SLC/Branching`. The modules in `SLC/Concise` and `SLC/Routes` extend those arguments. All project source files needed by Lean are in this release.

## What a successful run establishes

1. [verify.py](verify.py) checks that [SLC.lean](SLC.lean) reaches every project proof source. It scans for common proof bypasses, then runs `lake --wfail build SLC`.
2. [Audit.lean](Audit.lean) traverses the dependencies of all declarations in the imported `SLC` modules, including private helpers. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit checks names and restates key theorem types so that changed hypotheses can break the build.
3. [Smoke.lean](Smoke.lean) evaluates finite cases for denominator clearing, both successor signs, zero horizon, empty dimensions, finite differences, reflections and constant guards. The proof of correctness is in [FinitePath.lean](SLC/FinitePath.lean).
4. Optional `lake env leanchecker --fresh -v SLC` replays the declarations with Lean's own kernel, including dependencies. This still trusts the Lean implementation. The [CI workflow](../.github/workflows/lean.yml) runs the standard checks on relevant pushes and pull requests and adds replay on manual dispatch.

A proof of an implication can depend on a substantial hypothesis without using any extra axioms. Check the theorem types and [coverage notes](COVERAGE.md) together. The match between the manuscript and the definitions requires human review. The [arithmetic checks](../review/README.md) and [solver experiments](../anc/README.md) are separate reproducibility aids and supply no axioms to Lean.
