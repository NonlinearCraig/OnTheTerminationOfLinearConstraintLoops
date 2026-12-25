# On the Termination of Linear Constraint Loops

**Yuxiang Zhao · Tianqi Zhao · Ting Gan**

[arXiv:2612.20477](https://arxiv.org/abs/2612.20477) · [Paper PDF](paper.pdf) · [LaTeX](main.tex) · [Lean 4](formal/README.md) · [Statement index](formal/STATEMENTS.md) · [Proof coverage](formal/COVERAGE.md) · [BibTeX](CITATION.bib)

We prove that termination of single-path linear-constraint loops is **$\Pi^0_2$-complete over the integers and coNP-complete over the rationals and the reals**. The same rational inequalities define the loop in all three domains.

How much choice does the integer lower bound need? [Theorem 65](branching.tex#L14) gives a sharp answer when the deviation $x'-Mx$ is bounded over the entire real transition polyhedron for some integral matrix $M$. The input consists of the inequalities alone.

| Integer successors per state | Termination from all integer starts | Lean coverage |
| --- | --- | --- |
| At most one | PSPACE-complete | [PSPACE membership and hardness](formal/SLC/Unconditional/MasterUnconditional.lean#L485) are verified, including the fixed-matrix case. |
| At most two | $\Pi^0_2$-complete | [Completeness under the promise](formal/SLC/Concise/PromisedInput.lean) and the [common matrix construction](formal/SLC/Branching/Boundary.lean) are verified. |

Both lower bounds hold in the same fixed dimension with the same fixed matrix $M$. In the second family a single source coefficient varies, and the next state has only one free bit. See [Section 14](paper.pdf#page=42) and [Appendix C](paper.pdf#page=58).

**Lean 4.** All 73 numbered results have been verified, including both cases of [Theorem 65](formal/SLC/Unconditional/MasterUnconditional.lean#L485). Item 15 is a definition. The [statement index](formal/STATEMENTS.md) and [coverage table](formal/COVERAGE.md) map the paper to the proofs.

## Responses to Open Problems 2–16

Our [companion notes](survey-responses/) give a question-by-question response to [Ben-Amram, Genaim, Ouaknine and Worrell’s survey](https://arxiv.org/abs/2509.06752v3). They link results in [the paper](https://arxiv.org/abs/2612.20477) and related work to the corresponding questions, with supplementary proofs for the remaining cases.

[Question index](survey-responses/README.md) · [Responses and proofs (PDF)](survey-responses/responses.pdf) · [LaTeX](survey-responses/tex/responses.tex) · [Finite checks](survey-responses/checks/)

## The problem and its significance

A single-path linear-constraint loop (SLC loop) uses the same conjunction at every step.

$$
A x + B x' \ge c.
$$

The coefficients are rational. Every state in the chosen domain is an allowed start. A step may choose any successor satisfying the constraints. A loop terminates if **every run from every start is finite**. Here “single path” describes the syntax of the loop body. It still allows a choice of successors.

[Theorem 1](introduction.tex#L42) answers [Open Problem 2 in §3.2 of the survey by Ben-Amram, Genaim, Ouaknine and Worrell](https://arxiv.org/pdf/2509.06752v3#page=40) for all three state domains.

| State domain | Every execution terminates | Some execution is infinite |
| --- | --- | --- |
| Integers | $\Pi^0_2$-complete | $\Sigma^0_2$-complete |
| Rationals | coNP-complete | NP-complete |
| Reals | coNP-complete | NP-complete |

The integer results use computable many-one reductions. The field results use polynomial-time many-one reductions.

[Hosseini, Ouaknine and Worrell](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2019.118) proved decidability for explicit integer affine assignments with linear guards and arbitrary starts. [Karimov, Ouaknine and Worrell](https://arxiv.org/abs/2612.11770) proved decidability over the reals. See also [Wang and Tan, Theorems 1 and 3](https://arxiv.org/pdf/2612.23692#page=3) for the nontermination upper bounds and an EXPSPACE lower bound over the integers.

Our integer lower bound matches the $\Sigma^0_2$ upper bound. **Neither integer termination nor integer nontermination admits a sound and complete system of effectively checkable finite certificates.** Otherwise, enumerating the certificates would enumerate all yes-instances on that side. The result concerns the general transition relation with arbitrary starts. It leaves the explicit affine assignment case intact.

## A one-line example

Consider $3x'=x+1$. The constant run at $1/2$ works over both fields. An infinite integer run would converge to $1/2$, which is impossible. Yet for every $N$ the loop has an integer path of length $N$. For $N=4$ the path is

$$
-40 \longrightarrow -13 \longrightarrow -4 \longrightarrow -1 \longrightarrow 0.
$$

In general, start at $(1-3^N)/2$. The starting state changes with the requested length. This distinction is central to the proof. Write $F(z,N)$ when an integer path of length $N$ starts at $z$.

| Question | Quantifiers |
| --- | --- |
| Are there arbitrarily long finite paths? | $\forall N\,\exists z\ F(z,N)$ |
| Is there an infinite execution? | $\exists z\,\forall N\ F(z,N)$ |

The second equivalence needs a proof because an integer state can have infinitely many successors. [Lemma 7](fixed-start.tex#L9) proves the qualitative compactness statement used here. [Wang and Tan, Theorem 44](https://arxiv.org/pdf/2612.23692#page=51) give a quantitative version. Each finite test is decidable by integer linear feasibility, giving the $\Sigma^0_2$ upper bound.

## How the integer proof works

### 1. Test an unbounded counter inside one conjunction

Integer edge indicators sum to one, so they select a single control edge. Linear equations link successive choices. To test a nonnegative counter $c$, keep a nonnegative complement $r$ with $c+r=n$. A claim that $c=0$ must pay one unit from $r$ on each of exactly $n$ steps. This is feasible precisely when $c=0$.

The difficulty is forcing the duration as $n$ grows. A [clock](integer-termination.tex#L66) starts at position $n^2$ and velocity $-n$. Unit acceleration gives position $(n-t)^2$ after $t$ steps. An early exit forces a missed acceleration and makes the position negative by step $n$. A quota rules out late exits. Four clocks prepare one another using linear updates.

### 2. Recover a genuine computation from an arbitrary start

An execution can begin halfway through a test with inconsistent data. [Two nonnegative budgets](integer-termination.tex#L54) force every infinite run to revisit two designated vertices with all simulation coordinates zero. [Example 5](integer-termination.tex#L208) shows why the numerical condition matters. A machine that never halts can still produce a finite path visiting both control labels.

[Theorem 6](integer-termination.tex#L243) gives a direct reduction from two-counter machine halting. The machine halts exactly when the constructed loop has a positive-length integer cycle, equivalently when it has an infinite integer run. **Sections 1–2 suffice for undecidability.**

### 3. Reach the exact complexity without cycles

[Theorem 9](integer-complexity.tex#L21) uses successive trials of a universal machine with code $p$. Each trial simulates a finite prefix on an input $e$. A bound fixed throughout the run limits the possible inputs to a finite set. A velocity drops by one each round. Two equal-length subroutines first raise it and then lower it. If all the simulated prefixes had bounded length, this temporary increase would also be bounded. Eventually the velocity would stay negative, forcing the position below zero.

Thus the simulated prefixes have unbounded length. Since the set of inputs is finite, one input must support arbitrarily long computations. Conversely, one nonhalting input supplies progressively longer prefixes that sustain an infinite execution. This realizes the quantifiers $\exists e\,\forall j$ with one varying coefficient. [Lemma 10](integer-complexity.tex#L218) proves both directions.

Every member of this family has arbitrarily long finite integer paths, **no positive-length integer cycle**, and a constant execution on every finer grid $q^{-1}\mathbb{Z}^n$ for integers $q\ge 2$. Even with all three properties guaranteed, integer termination remains undecidable.

## Why the rational and real cases are decidable

A [reduction from Subset Sum](field-termination.tex#L11) gives the lower bound for both fields. A solution produces an infinite integer execution by scaling a Boolean point. Without a solution, a bounded quantity increases by a uniform positive amount at each step, so even real executions have a common finite length bound.

For the upper bound, [Theorem 13](field-termination.tex#L61) and [Appendix A](field-certificates.tex#L63) give polynomially checkable certificates for an infinite execution. The proof separates the coordinates constrained by a recurrence from the part that can be adjusted freely. This separation lets us recover rational executions while respecting the arithmetic restrictions on the recurrence.

Whenever an infinite run exists, one can prescribe finitely many affine tests and choose an infinite run on which the signs of all those tests eventually stabilize. In a finite cover defined by such tests, one member must then contain an entire tail of that run. Hence a finite cover by terminating rational polyhedra implies termination over either field, as shown in [Corollary 14](field-termination.tex#L94).

## Further results

- **What remains decidable over the integers.** Existence of a finite-depth multiphase linear ranking function is coNP-complete. Existence of one uniform bound on the lengths of all runs is PSPACE-complete. [Theorem 17](classification.tex#L48) compares six decision problems, including binary bounds on depth and runtime.
- **Rankings and initial sets.** Over either field, a cover by $k$ affine rankings gives depth at most $3^k$ by [Theorem 19](finite-bounds.tex#L61). With a prescribed rational polyhedral initial set, existence of a rational affine ranking on reachable transitions is $\Sigma^0_2$-complete over each domain by [Theorem 56](initial-states.tex#L16).
- **Small coefficients.** [Appendix B, Theorem 71](three-clocks.tex#L7) gives a separate three-clock construction with matrix entries of absolute value at most three and right-hand sides of absolute value at most one. Here the dimension may grow with the machine.

<details>
<summary>All six complexity classifications from Theorem 17</summary>

Let $D$ be the minimum depth of a multiphase linear ranking function, or infinity if none exists. Let $T$ be the supremum of finite path lengths, measured in transitions. The threshold $k$ is given in binary. Each entry names the class for which the decision problem is complete.

| Decision problem | Integers | Rationals and reals |
| --- | --- | --- |
| Termination | $\Pi^0_2$ | coNP |
| Termination and $D=\infty$ | $\Pi^0_2$ | DP |
| $D<\infty$ | coNP | coNP |
| $T<\infty$ | PSPACE | coNP |
| $D\le k$ | EXPTIME | EXPTIME |
| $T\le k$ | coNEXPTIME | EXPTIME |

</details>

## Reading guide

| Pages in [the PDF](paper.pdf) | Contents |
| --- | --- |
| 1–3 | [Main theorem, example and survey questions](introduction.tex) |
| 4–7 | [Direct proof of integer undecidability](integer-termination.tex) |
| 7–13 | [Fixed-start compactness](fixed-start.tex) and [the matching lower bound](integer-complexity.tex) |
| 13–16 | [Rational and real termination](field-termination.tex) and [the complexity table](classification.tex) |
| 16–30 | [Finite bounds](finite-bounds.tex) and [separations](separations.tex) |
| 30–41 | [Binary thresholds](thresholds.tex) and [prescribed initial sets](initial-states.tex) |
| 42–44 | [One or two integer successors](branching.tex), including Theorem 65 and Proposition 68 |
| 45–47 | [Conclusions, verification and acknowledgments](conclusion.tex) and [references](references.tex) |
| 48–55 | [Appendix A. Short certificates for infinite runs](field-certificates.tex) |
| 56–57 | [Appendix B. The three-clock construction](three-clocks.tex) |
| 58–61 | [Appendix C. Periodic affine updates in polynomial space](periodic-guards.tex) |

## Reproducing the results

### Lean proofs

Install Git, elan and Python 3.10 or later. From the repository root, run the following commands in a shell.

```sh
cd formal
python -B verify.py --fetch
cd ..
```

The first run uses Lean 4.37.1 and the pinned Mathlib revision. Keep [both bundled Lean libraries](ext_libs/) next to `formal/`. On later runs, omit `--fetch`. Add `--types` to inspect the theorem statements and their hypotheses. The [verification guide](formal/README.md) describes the build, axiom audit, executable tests and optional kernel replay.

All 714 project modules built successfully and all 15 executable tests passed. The [axiom audit](formal/Audit.lean) found only `propext`, `Classical.choice` and `Quot.sound`. The audit covers the manuscript formalization. The [responses to Open Problems 2–16](survey-responses/) are separate mathematical notes.

### Paper

The supplied PDF is [paper.pdf](paper.pdf). Compile [main.tex](main.tex) from the repository root with `tectonic main.tex` or run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times. Either method writes `main.pdf`. The bibliography is in [references.tex](references.tex). The optional second geometric proof can be included by changing `\geometricfalse` to `\geometrictrue` in the preamble.

### Finite checks

Use Python 3.10 or later with assertions enabled. The first suite uses the standard library. The other two require the Z3 bindings.

```sh
python -B review/verify.py
python -m pip install -r requirements.txt
python -B anc/verify.py
python -B checks/verify.py
```

| Suite | What is tested |
| --- | --- |
| [Integer constructions](review/README.md) | Four checks of clock simulations and arithmetic estimates |
| [Rankings and runtime](anc/README.md) | Eight checks of examples, bounds and reductions |
| [Branching and periodic guards](checks/README.md) | Two checks of the bit selector and periodic examples |

Each driver compares computed values with the bundled JSON records. These finite experiments are independent of the Lean proofs.

## Version and citation

The paper is available on [arXiv](https://arxiv.org/abs/2612.20477). It extends [*Multiphase Ranking and Constant Runtime of Linear Constraint Loops*, arXiv:2612.20477v2](https://arxiv.org/abs/2612.20477v2). The integer reductions are in Sections 2–3 and Appendix B. Section 14 and Appendix C give the one-bit branching result. Use the [BibTeX entry](CITATION.bib) for this manuscript and include the commit identifier when citing a specific revision.
