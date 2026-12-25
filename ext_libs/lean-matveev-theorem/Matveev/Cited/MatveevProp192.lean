module

public import Matveev.ZeroFinal
set_option linter.unusedVariables false

/-!
# The zero estimate, [M] Proposition 19.2

✅ **Formerly cited, now proved** (`Matveev/Zero*.lean`, 2026-12-01; the proof is described in
`docs/blueprint/zero-estimate.md`, and the definitions are in `Matveev/ZeroStatement.lean`). [M] §19 (pp. 1256–1258) derives Proposition 19.2 from Wüstholz's
zero estimate ([19] Thm 1.1 = [M] Prop. 19.1) through geometry of numbers. We cite Prop. 19.2
directly (decided 2026-11-24, see `docs/archive/wuestholz.md`), since its conclusion is
purely arithmetic. The transcription is `docs/blueprint/pdf-transcriptions.md` §19.

Notation. The variables are `Y₀` and `Y_j`, `j ∈ ι` (`n = |ι|`); [M]'s `Yₙ` is `Y_{j₀}`,
`b_{j₀} ≠ 0`. The operators (3.1) are `∂₀ = ∂/∂Y₀` and `∂_j = b_{j₀}Y_j∂/∂Y_j − b_jY_{j₀}∂/∂Y_{j₀}`,
`j ≠ j₀`. The polynomial is `P = Σ_k c_k Y₀^{k₀} ∏_j Y_j^{k_j}`, with exponents `k` in the box
`k_i ≤ L'_i` (`deg_{Y_i} P ≤ L'_i`), and `P ≠ 0` means that some `c_k ≠ 0` on the box.
On a monomial, `∂_j Y^k = (b_{j₀}k_j − b_jk_{j₀})Y^k` and `∂₀^{μ₀}Y₀^{k₀} = k₀(k₀−1)⋯(k₀−μ₀+1)Y₀^{k₀−μ₀}`,
and the operators commute. So the value in (19.2),
`∂₀^{μ₀}∏_{j≠j₀}∂_j^{μ_j} P(x, ϑ₁^x, …, ϑₙ^x)`, is `zeroVal` below. (This is a rewriting of
(19.2), not part of the citation.)

The hypotheses:
* zeros `X'₀ ≥ ⋯ ≥ X'ₙ`, `Σ X'_i ≤ X'`, multiplicities `M'₀ ≥ ⋯ ≥ M'ₙ`, `Σ M'_i ≤ M'`;
* (19.1): `(X'_ν + 1)·binom(M'_ν + ν + 1 − δ_{ν,n}, ν + 1 − δ_{ν,n}) > (ν + 1)!·∏_{i∈S} L'_i` for
  `0 ≤ ν ≤ n` and all `S ⊆ {0} ∪ ι` with `|S| = ν + 1`;
* (19.2): the values vanish for `x = 0, …, X'` and `μ₀ + Σ_j μ_j ≤ M'`;
* the `ϑ_j` are nonzero algebraic numbers with fixed logarithms `θ_j`, linearly independent over
  `ℤ`, and `|Σ_j b_jθ_j| < 2π/(X' + 1)` (19.4); `M'₀ + 1 > L'_j` (19.5);
  `n(n + 1)L'₀ > M'ₙ + n` (19.6); `A_j > 0` arbitrary weights.

The conclusion: some `1 ≤ ν < n` and `ℤ`-independent `Z₁, …, Z_ν ∈ ℤⁿ` with `b ∈ ⟨Z⟩_ℚ`, such
that `A'_i = Σ_j A_j|Z_{i,j}|` satisfy (19.7) or (19.8). Their maximum over `m ∈ {0,1}ⁿ`, `‖m‖ = ν`,
of `∏_j (A_jL'_j)^{m_j}` is written as "for some `S ⊆ ι` with `|S| = ν`" (the maximum is attained).
`C(ν)` is (19.9), with `(ν/2)! = Γ(ν/2 + 1)`.

We also assume `n ≥ 2` (true in [M]; the conclusion `1 ≤ ν < n` presupposes it).
-/

@[expose] public section

open Finset

namespace Matveev

/-- ✅ **[M] Proposition 19.2** (the zero estimate; see the module docstring). -/
theorem matveev_prop192 {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    (b : ι → ℤ) (j₀ : ι) (hb : b j₀ ≠ 0) (ϑ θ : ι → ℂ) (hθ : ∀ j, Complex.exp (θ j) = ϑ j)
    (halg : ∀ j, IsAlgebraic ℚ (ϑ j)) (hθind : LinearIndependent ℤ θ)
    (L : Option ι → ℕ) (Xp Mp : ℕ) (Xs Ms : ℕ → ℕ)
    (hXs : ∀ i < Fintype.card ι, Xs (i + 1) ≤ Xs i)
    (hXsum : ∑ i ∈ range (Fintype.card ι + 1), Xs i ≤ Xp)
    (hMs : ∀ i < Fintype.card ι, Ms (i + 1) ≤ Ms i)
    (hMsum : ∑ i ∈ range (Fintype.card ι + 1), Ms i ≤ Mp)
    -- (19.1)
    (h191 : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, L i <
        (Xs ν + 1) * (Ms ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0)))
    -- (19.2)
    (c : (Option ι → ℕ) → ℂ) (hc : ∃ k ∈ expBox L, c k ≠ 0)
    (h192 : ∀ x ≤ Xp, ∀ (μ₀ : ℕ) (μ : ι → ℕ), μ j₀ = 0 → μ₀ + ∑ j, μ j ≤ Mp →
      zeroVal b j₀ ϑ L c μ₀ μ x = 0)
    -- (19.4)–(19.6)
    (h194 : ‖∑ j, (b j : ℂ) * θ j‖ < 2 * Real.pi / (Xp + 1))
    (h195 : ∀ j, L (some j) < Ms 0 + 1)
    (h196 : Ms (Fintype.card ι) + Fintype.card ι < Fintype.card ι * (Fintype.card ι + 1) * L none)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) :
    ∃ ν, 1 ≤ ν ∧ ν < Fintype.card ι ∧ ∃ Z : Fin ν → ι → ℤ, LinearIndependent ℤ Z ∧
      (∃ q : Fin ν → ℚ, ∀ j, (b j : ℚ) = ∑ i, q i * Z i j) ∧
      ∃ S : Finset ι, S.card = ν ∧
        (((Xs (ν - 1) + 1 : ℕ) : ℝ) * ((Ms (ν - 1) + ν - 1).choose (ν - 1) : ℕ) *
            ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * ∏ j ∈ S, (A j * L (some j)) ∨
        ((Xs ν + 1 : ℕ) : ℝ) * ((Ms ν + ν).choose ν : ℕ) * ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * (ν + 1) * L none * ∏ j ∈ S, (A j * L (some j))) :=
  Zero.prop192 hn b j₀ hb ϑ θ hθ hθind L Xp Mp Xs Ms hXs hXsum hMs hMsum h191 c hc h192 h194 h195 h196 A hA

end Matveev
