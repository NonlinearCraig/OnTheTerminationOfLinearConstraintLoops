# Responses to Open Problems 2–16 on linear-constraint programs

[Main repository](../) · [Paper on arXiv](https://arxiv.org/abs/2612.20477) · [**Responses and proofs (PDF)**](responses.pdf) · [LaTeX sources](tex/responses.tex) · [Finite checks](checks)

These notes follow the numbering of [Ben-Amram, Genaim, Ouaknine and Worrell, *Termination Analysis of Linear-Constraint Programs*](https://arxiv.org/abs/2509.06752v3). They accompany Zhao, Zhao and Gan, [*On the Termination of Linear Constraint Loops*](https://arxiv.org/abs/2612.20477). Theorem and section numbers refer to [arXiv v3](https://arxiv.org/abs/2612.20477v3). The links below distinguish results proved in v3, results available in other work and supplementary arguments in this repository. The supplementary proofs are working notes open to review.

**Scope.** A single-path linear-constraint (SLC) loop is one conjunction of weak rational linear inequalities in the current and next states. Unless a question specifies an initial set, any state may start. The state domain and the allowed coefficients of a witness are stated separately when they matter.

## Termination and rankings

| Survey | Response | Proof or source |
|---|---|---|
| [2](https://arxiv.org/pdf/2509.06752v3#page=40) | Termination is $\Pi^0_2$-complete over $\mathbb Z$ and coNP-complete over $\mathbb Q$ and $\mathbb R$. | [v3, Thm. 1](https://arxiv.org/html/2612.20477v3#S1) · [Notes, p. 2](responses.pdf#page=2) |
| [3](https://arxiv.org/pdf/2509.06752v3#page=53) | For a prescribed initial polyhedron, existence of a rational affine ranking on reachable transitions is $\Sigma^0_2$-complete. Checking a candidate is $\Pi^0_1$-complete. | [v3, Thm. 56](https://arxiv.org/html/2612.20477v3#S13) |
| [4](https://arxiv.org/pdf/2509.06752v3#page=53) | **Sufficiency** fails. **Existence** of a rational polyhedral inductive invariant supporting some affine ranking is $\Sigma^0_1$-complete over $\mathbb Q$, even under the promises of global termination and a supplied ranking on reachable edges. The supported ranking can differ from the supplied one. | [v3, Prop. 62](https://arxiv.org/html/2612.20477v3#S13.SS3) · [Reduction, p. 3](responses.pdf#page=3) |
| [5](https://arxiv.org/pdf/2509.06752v3#page=96) | With arbitrarily many finite rational pieces, existence of scalar or lexicographic rankings is $\Sigma^0_1$-complete. Deterministic multipath loops suffice for hardness. | [Proof, p. 7](responses.pdf#page=7) |
| [6](https://arxiv.org/pdf/2509.06752v3#page=96) | Terminating fan-in free $\delta$SCT programs over the natural numbers admit an effective global ranking. Take a finite lexicographic maximum of affine tuples at each location. | [Construction, p. 8](responses.pdf#page=8) |
| [7](https://arxiv.org/pdf/2509.06752v3#page=96) | Can a disjunctive transition invariant built from affine rankings prove more than a multiphase ranking? No over either field. Yes over the integers. | [v3, Thm. 19](https://arxiv.org/html/2612.20477v3#S6.SS2) · [Survey, §5.9](https://arxiv.org/pdf/2509.06752v3#page=96) |
| [8](https://arxiv.org/pdf/2509.06752v3#page=97) | Over either field, piecewise scalar rankings are strictly weaker than multiphase rankings, which are equivalent to the disjunctive method in OP7. Over the integers, the two kinds of rankings are incomparable and both are strictly weaker than that method. | [Proof and examples, p. 10](responses.pdf#page=10) |
| [9](https://arxiv.org/pdf/2509.06752v3#page=97) | **Yes.** A finite cover of the single edges by terminating rational SLC relations suffices. For Conjecture 5.11, a cover by $k\ge 1$ affine ranking relations gives multiphase depth at most $3^k$. | [v3, Cor. 14](https://arxiv.org/html/2612.20477v3#S4) · [v3, Thm. 19](https://arxiv.org/html/2612.20477v3#S6.SS2) |

## Nontermination and witnesses

A recurrent **state set** is nonempty and gives each member at least one successor in the set. OP12–14 concern **transition relations** in which every target is again a source. [Definition 6.5](https://arxiv.org/pdf/2509.06752v3#page=106) tests monotonicity against the source projection of the original loop. A fixed point of the iteration satisfies the stronger test against its own source projection.

| Survey | Response | Proof or source |
|---|---|---|
| [10(a)](https://arxiv.org/pdf/2509.06752v3#page=104) | **One polyhedron of arbitrary size.** Existence is NP-complete for rational polyhedra over either field and for real polyhedra over the reals. For integer states and rational polyhedra it is $\Sigma^0_1$-complete even when the witness must be bounded. | [Fields, p. 11](responses.pdf#page=11) · [Lattice, p. 15](responses.pdf#page=15) · [Karimov et al., Thm. 3](https://arxiv.org/pdf/2612.11770#page=4) |
| [10(b)](https://arxiv.org/pdf/2509.06752v3#page=104) | **Specified linear templates.** Decidable over $\mathbb R$, $\Sigma^0_1$-complete over $\mathbb Z$, and computably equivalent to Hilbert's tenth problem over $\mathbb Q$ for rational parameters and states. | [Both reductions, p. 19](responses.pdf#page=19) · [Template scope below](#template-scope) |
| [11](https://arxiv.org/pdf/2509.06752v3#page=104) | A single rational polyhedron can miss nontermination over the rationals or integers. Real coefficients suffice over the reals. Even a real convex set can fail on the integer lattice. | [Wang and Tan, Thm. 22](https://arxiv.org/pdf/2612.23692#page=27) · [Karimov et al., Thm. 3](https://arxiv.org/pdf/2612.11770#page=4) · [Examples, p. 21](responses.pdf#page=21) |
| [12](https://arxiv.org/pdf/2509.06752v3#page=106) | **No.** The strip in OP11 has an infinite rational run but no nonempty rational polyhedral recurrent subrelation, even without a monotonicity requirement. | [Projection argument, p. 21](responses.pdf#page=21) |
| [13](https://arxiv.org/pdf/2509.06752v3#page=106) | **No.** A monotone polyhedral witness can exist while every finite iteration strictly shrinks the relation. | [Diagonal example, p. 23](responses.pdf#page=23) |
| [14](https://arxiv.org/pdf/2509.06752v3#page=107) | For a strictly decreasing iteration, does empty intersection imply termination? Is a nonempty intersection monotone recurrent? **Yes to both over the reals, no to both over the rationals.** Each intersection is taken within its stated domain. | [Fibonacci example, pp. 22–23](responses.pdf#page=22) · [Real proof and second counterexample, pp. 23–24](responses.pdf#page=23) |
| [15](https://arxiv.org/pdf/2509.06752v3#page=110) | For geometric nontermination arguments (GNTAs), existence without a supplied size is NP-complete in all three domains. The bound of $n$ directions over either field is sharp. | [Field proofs, p. 24](responses.pdf#page=24) · [Short certificates, p. 27](responses.pdf#page=27) · [All three questions below](#geometric-arguments) |
| [16](https://arxiv.org/pdf/2509.06752v3#page=117) | A terminating loop can have paths of every finite length from **one fixed start** over $\mathbb Q$. This is impossible over $\mathbb Z$ and $\mathbb R$. | [Wang and Tan, Thm. 44 and §9.2](https://arxiv.org/pdf/2612.23692#page=51) · [v3, Lemma 7](https://arxiv.org/html/2612.20477v3#S3.SS1) · [Real case, p. 33](responses.pdf#page=33) |

**Why the two counterexamples differ.** In the Fibonacci loop of OP14, restricting sources to $y\ge x\ge 1$ gives a recurrent subrelation that is monotone in the sense of Definition 6.5. The rational intersection of the iterates is nevertheless empty. The strip in OP11 rules out every rational polyhedral recurrent subrelation and therefore answers OP12 under either convention.

### Template scope

OP10(b) allows the input to specify fixed entries and unknown coefficient positions. The lower bound uses at most one unknown per inequality and each unknown once. It does not establish the same lower bound when the input specifies only a facet count and leaves every coefficient free. For integer states the parameters may be integral or rational.

The equivalence with $\mathrm{H10}(\mathbb Q)$ is independent of its status. The additional undecidability conclusion over the rationals uses the main theorem reported in the [OpenAI preprint on Hilbert's tenth problem over the rational numbers](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf).

### Geometric arguments

All OP15 results use a free start. Every component of a GNTA, including every multiplier, belongs to the stated domain.

- **Decision and construction.** The size-free decision problem is NP-complete. Short explicit rational and integer certificates give search in $\mathsf{FP}^{\mathsf{NP}}$. For real arguments the decision result gives no general polynomial bound on explicit algebraic output length.
- **Size.** No size input is needed. Over the fields, $n$ directions suffice in dimension $n$ and can be necessary. The integer proof bounds total encoding length by a polynomial. The procedures need not return a smallest witness.
- **Sufficiency.** Every nonterminating real SLC loop has a real GNTA, using the [regular-run theorem of Karimov, Ouaknine and Worrell](https://arxiv.org/pdf/2612.11770#page=21). A deterministic Fibonacci update already separates nontermination from the existence of a rational or integer GNTA.

## Reproduce the notes

The PDF has a linked index and bookmarks. The page numbers in the tables also work in viewers that ignore page fragments. The source files are self-contained. Run the following from this directory with a current LaTeX distribution.

~~~sh
cd tex
pdflatex -halt-on-error -no-shell-escape responses.tex
pdflatex -halt-on-error -no-shell-escape responses.tex
pdflatex -halt-on-error -no-shell-escape responses.tex
~~~

Optional checks use Python 3.10 or later. The support and review scripts also need the [z3-solver package](https://pypi.org/project/z3-solver/). Run from the repository root with assertions enabled.

~~~sh
python checks/support.py
python checks/lattice_and_rates.py
python checks/review.py
~~~

The scripts check selected implications and finite instances for OP4, OP10, OP12, OP14 and OP15, including the distinction in Definition 6.5, the multiplication gate, the changes of rates and the bidiagonal construction. They do not verify the general reductions or complexity bounds.
