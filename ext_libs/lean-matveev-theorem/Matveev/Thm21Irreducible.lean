module

public import Matveev.MatveevConstants
public import Matveev.DiscBound
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Reducible linear forms ([M] §7)

Blueprint M6c (`docs/blueprint/m6c.md`). In [M] §7, the linear form `Λ = Σ b_j ln α_j` is
*reducible* if `b` lies in the `ℚ`-span of `r < n` independent vectors `Z_i ∈ ℤⁿ` whose
weighted sum-norms `‖Z_i‖_A = Σ_j |Z_{i,j}| A_j` satisfy
`∏ ‖Z_i‖_A ≤ ½ (4e²)^{n−r} A₁ ⋯ Aₙ` ((7.2), (7.3); `Reducible`). A reducible form is handled
by induction (Lemma 7.1, `Matveev/Thm21.lean`).

The irreducible case is `matveev_irreducible_core` (`Matveev/Core.lean`). Its hypotheses are
what the reductions of `Matveev/Thm21.lean` provide:

* Masser's discriminant bound (`DiscBound`, [M] Lemma 14.1), which holds for `K = ℚ(α)`
  (`Matveev/ReduceField.lean` reduces to it);
* real logarithms when `χ = 1` ([M] §3). Theorem 2.1 assumes them; when `σ(K) ⊄ ℝ` but
  `σ(ℚ(α)) ⊆ ℝ`, `Matveev/ReduceField.lean` works over `ℚ(α, i)` instead;
* `n ≥ 2` and `b_{j₀} ≠ 0`;
* the Liouville reduction `0.99·C(n) C₀ W₀ D² Ω ≤ n B A_{j₀}` ([M]'s (6.1); it gives (6.2) and
  (6.3), which fail with the factor `2n` in place of `n/0.99`);
* irreducibility.
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

/-- [M] (7.2)–(7.3): `b` lies in the `ℚ`-span of `r < n` independent integer vectors `Z_i`
with `∏_i ‖Z_i‖_A ≤ ½ (4e²)^{n−r} ∏_j A_j`. -/
def Reducible {ι : Type*} [Fintype ι] (b : ι → ℤ) (A : ι → ℝ) : Prop :=
  ∃ (r : ℕ) (Z : Fin r → ι → ℤ), r < Fintype.card ι ∧ LinearIndependent ℤ Z ∧
    (∃ (m₀ : ℤ) (m : Fin r → ℤ), m₀ ≠ 0 ∧ m₀ • b = ∑ i, m i • Z i) ∧
    ∏ i, (∑ j, |(Z i j : ℝ)| * A j) ≤ 1 / 2 * (4 * exp 1 ^ 2) ^ (Fintype.card ι - r) * ∏ j, A j

end Matveev
