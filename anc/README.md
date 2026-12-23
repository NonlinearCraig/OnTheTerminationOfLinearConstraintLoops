# On the Termination of Linear Constraint Loops

Yuxiang Zhao, Tianqi Zhao, Ting Gan

[Manuscript](../paper.pdf) · [Repository guide](../README.md) · [Integer construction checks](../review/README.md)

These eight programs run independently of the TeX build. The script `extensions.py` clears the denominator of each rational reset bound before querying the integer solver.

## Reading the proofs

The default build includes the infinite-run appendix and all results needed for the paper. To include a second independent proof of decidability for the two field finiteness tests, replace the line `\geometricfalse` near the start of main.tex by `\geometrictrue`.

- Sections 2 and 3 prove the integer results. The first proof uses halting. The second proves the fixed-start compactness implication and gives the sharp arithmetical lower bound with one varying entry. The additional clock checks are supplied in the review folder.
- Section 4 and Appendix A give the field results, including sign stabilization. Section 5 gives a comparison of six decision problems.
- Section 6 relates the two path problems and proves the ranking cover theorem. Section 7 uses a uniform grid for the polynomial solutions. Sections 8 and 10 share a bound on the number of point generators. Section 9 studies sharpness.
- Sections 11 and 13 share the mass inequality. Sections 11 and 12 treat binary thresholds. Appendix B proves a second integer reduction using three clocks.
- [Section 14 and Appendix C](../checks/README.md) treat the change from one to two integer successors. Their finite examples have a separate driver.

## Scope of the claims

- Each runtime counts transitions, including the final one from a source satisfying the guard. All ranking components have rational affine coefficients. The deterministic comparison results use rational or real states.
- The general deterministic result characterizes membership in NP by the sign of a determinant whose entries are given by binary powers of integer matrices. The manuscript leaves that arithmetic membership open. The oracle upper bound alone gives no matching hardness result.
- In the initial-state section only the first state must satisfy the precondition. A ranking must work on every edge of every finite execution from such a state. The hardness proof uses an unbounded initial set, a single nondeterministic rational polyhedron and runs that terminate from every allowed start. At a single deterministic start the separate Positivity result applies.
- The computability reductions choose different witnesses for different finite lengths. In particular, a mass distribution optimal for a specified time is allowed to depend on that time. For integer paths the common scale is chosen before the additive clock drops.
- The example with a plane rotation and a decreasing clock separates reachable rankings from those supported by finite unions of convex sets. It concerns rational and real states. The decision problem for existence of a polyhedral support together with a ranking is a separate question.

## Reproduce the finite checks

Use Python 3.10 or newer, with assertions enabled. The solver checks use the Python package `z3-solver` or the system Z3 shared library through ctypes. The checks use no network services.

~~~sh
python3 verify.py
~~~

The runner starts eight independent scripts and compares their JSON outputs with the included reference files. To inspect individual counts, run the corresponding script directly.

| Script | Reference output | Coverage |
| --- | --- | --- |
| `checks.py` | `expected.json` | Exact identities, explicit phases, Bernstein coefficients, finite spectra, stack shifts and periodic guards. |
| `solver_checks.py` | `expected_solver.json` | 180 ordinary or scaled path queries, 72 tiling queries and 96 residue graph comparisons. |
| `extensions.py` | `expected_extensions.json` | 192 affine clock and normalization queries, 60 determinant queries, 48 short radical queries and 120 alternating path queries. |
| `orbit_checks.py` | `expected_orbit.json` | Eight affine instances transformed to dense Markov matrices and 16 reverse instances. All 77 forward orbit terms are checked with exact fractions. |
| `support_checks.py` | `expected_support.json` | Exact planar rotations, clock inequalities and contraction of midpoints in the example on inductive invariants. |
| `cover_checks.py` | `expected_cover.json` | 2,812 scalar inputs and 96 two-filter chains checked using exact rational linear algebra. |
| `gap_checks.py` | `expected_gap.json` | Individual and combined path queries, denominator tests, first-scale witnesses, conjugate traces and eventual signs. |
| `revision_checks.py` | `expected_revision.json` | Denominator clearing, projection identities, averaged Bernstein coefficients, two-dimensional formulas and bounded graph thresholds. |

The graph test uses seven edges for a family with a first coordinate in the seven-element set from −3 to 3. An integer repetition allows the second coordinate to be solved backwards for any finite length. The tiling test uses small enumerated grids. On side four the clock and division consequences are checked separately and used to shorten the search.

The determinant checks compare the linear trace construction with expansion over permutations. The radical checks compare exact ratios at the theoretical exponent with integer square-root intervals after removing square factors. The short clock checks test the corresponding finite ratios. The reachable-edge checks use a four-coordinate map with one two-action row and an explicit elimination of the mass weights. They test attainability, strict improvement and two-step clock descent in both rational and integer arithmetic. The code also evaluates 152 coefficient inequalities.

The scalar test enumerates all length-four sequences over the integers from −2 to 2 and all length-seven sequences over −1, 0 and 1. It constructs the filters including the degenerate cone cases. The two-filter check reconstructs the final adversarial edge directly as the initial edge plus a nonnegative combination of the original recession edges.

The composition test compares path and displacement feasibility over the reals on seven relations and all unordered pairs with repetition, for lengths or depth parameters from 1 through 6. It independently encodes the product and the frozen-scale sum. The trace test uses multiplication matrices modulo X^m − p for m from 2 through 7 and p in {2,3,5}. It checks equal-modulus conjugates, a separate two-root recurrence, and a free polynomial projection with both an identically zero test and a test acquiring a strict sign.

The eighth script checks denominator clearing on 11 rational pencils at five points each. It also checks that rescaling the left inverse breaks the projection identities in all 55 samples. It uses exact rational arithmetic on 120 pencil instances, checking 18 choices of row/column pairs at five parameter values per instance (10,800 minor evaluations, including vanishing minors). It checks 79 Bernstein coefficients by two power-basis conversions, 650 depth or runtime values by direct iteration and 1,060 threshold choices on all directed graphs with one to three vertices, including loops.

These are finite regression checks. They do not simulate every machine, implement the full kernel algorithm or the infinite-run verifier, or formally verify the general proofs.
