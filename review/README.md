# Finite checks for the integer constructions and arithmetic estimates

[Manuscript](../paper.pdf) · [Repository guide](../README.md) · [Ranking and runtime checks](../anc/README.md)

From the source root, run `python -B review/verify.py` with Python 3.10 or newer and assertions enabled. The driver compares the parsed output of four programs to their accompanying JSON files. These programs need only the Python standard library. The separate checks for ranking and runtime in `anc/` additionally use Z3.

| Program | What it checks | Limits |
|---|---|---|
| `check_four_clock_referee.py` | Reconstructs the four-clock graph of Section 2. Compares exact arrivals with direct simulation on 589 small programs. Checks the false return in Example 5 and a cycle of length 565,791. | The search stops at depth 110. It found 241 exact arrivals, with 348 searches reaching the cutoff. |
| `check_rc3_hostile.py` | Reconstructs the three-clock schedule of Appendix B, explores 589 programs and exhibits a spurious return. Verifies a concrete cycle for an earlier budget encoding. | Depth 441. There were 267 exact arrivals and 322 searches reaching the cutoff. The earlier encoding has 54 budget inequalities. |
| `check_rc_revision.py` | Uses the three-clock base graph with the two deterministic budget equations of Appendix B. Verifies a 95,670-step cycle, checking endpoints of repeated waits by linearity. Also tests slots, capacity changes, parameter loading, the two equal simulations and false returns in Section 3. | Checks finite instances. The universal machine is treated mathematically in the paper. |
| `check_arithmetic.py` | Checks 1,584 integer clock drops, 189 scaled prefixes, 59 parameter values for the two piecewise rational optima and 1,440 instances of the trial estimates. | The scalar tests use sample signals. They do not simulate the full data relation or prove the general estimates. |

The search cutoffs give no verdict on paths extending beyond them. In particular, the control vertex at the end of a finite prefix does not determine a machine's halting behavior. The proof uses exact numerical endpoints or an infinite continuation.
