# Documentation map

Start with the top-level [`README.md`](../README.md). The files below are the notes written
while formalizing, grouped by what they are good for now.

Looking for one particular statement? [`RESULTS.md`](RESULTS.md) lists the results that can be used on
their own.

## Reference: checking the statements

| File | Contents |
|---|---|
| [`STATUS.md`](STATUS.md) | What is proved, piece by piece (moved from the README) |
| [`related-work.md`](related-work.md) | Earlier and related formalizations by other people |
| [`blueprint/statement-review.md`](blueprint/statement-review.md) | **A short guide for checking the main statement against its source**, for number theorists |
| [`palomar.md`](palomar.md) | The entry in the Palomar registry, how it was prepared, and how to submit a later version |
| [`blueprint/recheck.md`](blueprint/recheck.md) | The proofs rechecked with other proof checkers |
| [`blueprint/release-review.md`](blueprint/release-review.md) | Pre-release review: third-party content, credit, whether the statements match the sources, the §3 missing case in [M] |
| [`blueprint/cited-audit.md`](blueprint/cited-audit.md) | The results that were cited (all proved now), one by one: source, and why each was believed true |
| [`blueprint/remaining.md`](blueprint/remaining.md) | How (5.1), (5.3) and (21.5) were proved, and the sources |
| [`blueprint/zero-estimate.md`](blueprint/zero-estimate.md) | The proof of the last cited result, the zero estimate [M] Prop. 19.2 |
| [`blueprint/pdf-transcriptions.md`](blueprint/pdf-transcriptions.md) | The formulas of Matveev 2000 (§§1–21), transcribed from the page images, for checking Lean statements against the paper |

## Proof notes: how individual parts are proved

| File | Contents |
|---|---|
| [`blueprint/baker-ch2.md`](blueprint/baker-ch2.md) | Baker's theorem (*Transcendental Number Theory*, Ch. 2): design decisions and the plan for `Matveev.Baker.baker` |
| [`blueprint/baker-ch3.md`](blueprint/baker-ch3.md) | A fixed-field form of Baker's Theorem 3.1 (Ch. 3): `Matveev.Baker.baker_effective` |
| [`blueprint/small-circle.md`](blueprint/small-circle.md) | Our proof of [M] Lemma 16.1 (16.3), which [M] quotes from [1] (it is proved there in another way) |
| [`blueprint/rosser-schoenfeld.md`](blueprint/rosser-schoenfeld.md) | How the Rosser–Schoenfeld bound `ψ(n) ≤ 1.03883 n` is proved, what came from others, what failed |
| [`blueprint/siegel-131.md`](blueprint/siegel-131.md) | Our proof of the Siegel lemma with weights, [M] Lemma 13.1 |
| [`blueprint/height-base-change.md`](blueprint/height-base-change.md) | Heights and weighted lengths under field extension |

## Working log

| File | Contents |
|---|---|
| [`ROADMAP.md`](ROADMAP.md) | The original plan and milestones (M0–M6), what Mathlib provides, prior art |
| [`blueprint/m6c.md`](blueprint/m6c.md) | The detailed plan and log for [M] §§6–20, the bulk of the proof: every step with its Lean file, the numeric audit of the constants, the risks found (including the §3 gap) |
| [`blueprint/m6c0_audit.py`](blueprint/m6c0_audit.py), [`blueprint/m6c7_reduction_audit.py`](blueprint/m6c7_reduction_audit.py) | Floating-point checks of [M]'s numerical inequalities, run before the Lean proofs (see `m6c.md`, M6c0 and 7b6). Run from the repository root. |

## Archive

Superseded plans, kept for the record.

| File | Contents |
|---|---|
| [`archive/matveev.md`](archive/matveev.md) | The first plan for Matveev's theorem (phases M6a–M6c), replaced by `m6c.md` |
| [`archive/wuestholz.md`](archive/wuestholz.md) | The decision to cite [M] Prop. 19.2 rather than Wüstholz's zero estimate; the formulas are now in `pdf-transcriptions.md` §19 |
