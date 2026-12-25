module

public import Matveev.PsiRecurrence
public import Matveev.PsiTable

/-!
# The Rosser–Schoenfeld bound for `ψ`

✅ **Formerly cited, now proved** (2026-11-30). J. B. Rosser, L. Schoenfeld, *Approximate formulas for
some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12: `ψ(x) < 1.03883 x` for
`x > 0` (the maximum of `ψ(x)/x` is at `x = 113`). Here `ψ` is Mathlib's `Chebyshev.psi`. We prove it at
the natural numbers, with `≤`.

* `n ≤ 524288`: `Matveev/PsiFinite.lean` and `Matveev/PsiTable.lean`, by kernel computation.
* All `n`: `Matveev/PsiRecurrence.lean`, with the weights of `Matveev/RS12Weights.lean`.

The bound was first proved in Lean in hakonlonmo's fork of PrimeNumberTheoremAnd, ported to
teorth/IEANTN (`RosserSchoenfeld1962.v1`) by Akula. The strategy and the weights are theirs; see
`docs/blueprint/rosser-schoenfeld.md` for what differs.

It is the analytic half of [M] Lemma 8.1 (8.2); the algebraic half is `Matveev/LcmHasse.lean`.
-/

@[expose] public section

namespace Matveev

/-- **Rosser–Schoenfeld**: `ψ(n) ≤ 1.03883 n`. -/
theorem rosser_schoenfeld_psi (n : ℕ) : Chebyshev.psi n ≤ 1.03883 * n :=
  RS12.psi_le_of_finite (fun m hm ↦ PsiFinite.psi_finite m (hm.trans (by norm_num))) n

end Matveev
