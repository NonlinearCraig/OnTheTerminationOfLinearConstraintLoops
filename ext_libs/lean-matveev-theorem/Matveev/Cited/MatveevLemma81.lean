module

public import Matveev.LcmHasse
public import Matveev.Cited.RosserSchoenfeld
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Denominators of generalized binomial polynomials ([M] Lemma 8.1)

✅ **Formerly cited, now proved.** With the Rosser–Schoenfeld bound `ψ(n) ≤ 1.03883 n` (also proved,
`Matveev/Cited/RosserSchoenfeld.lean`): `d = lcm(1, …, H)^{m₀}` clears the derivatives
(`Matveev/LcmHasse.lean`), and `log lcm(1, …, H) = ψ(H)`.
E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), Lemma 8.1, inequality
(8.2) (p. 1233), from [13]: E. M. Matveev, *On the arithmetic properties of the values of
generalized binomial polynomials*, Math. Notes 54 (1993), 1031–1034.

Statement in [M]: let `H, L₀ ∈ ℕ`, `m₀ ∈ ℕ₀`, and let `d₀(m₀)` be the lowest common denominator of
the numbers `(1/m!) Δ^{(m)}(x, l, H)`, `x ∈ ℤ`, `0 ≤ l ≤ L₀`, `0 ≤ m ≤ m₀`. Then
`d₀(m₀) ≤ exp(1.03883 H m₀)` (8.2). Since `d₀` is the lowest common denominator, it is the same
as asking for some positive integer `d` of this size that clears all these numbers.

Transcription notes.
* `(1/m!) Δ^{(m)}` is the Hasse derivative `hasseDeriv m`, and `Δ(z, l, H)` is `genBinom ℚ H l`.
  We use the representation `l = λH + h` with `h < H`; [M] notes that the polynomial does not
  depend on the representation.
* ✅ Statement checked against the page image, p. 1233 (2026-11-26).
* The sharper Feldman-type bound (8.1) is not used.
-/

@[expose] public section

open Polynomial Real

namespace Matveev

/-- **[M] Lemma 8.1, (8.2)** (proved; see the module docstring). -/
theorem matveev_lemma81 (H : ℕ) (hH : 1 ≤ H) (m₀ L₀ : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ exp (1.03883 * H * m₀) ∧
      ∀ (x : ℤ) (l : ℕ), l ≤ L₀ → ∀ m ≤ m₀,
        ∃ k : ℤ, (d : ℚ) * (hasseDeriv m (genBinom ℚ H l)).eval (x : ℚ) = k := by
  refine ⟨Nat.lcmUpto H ^ m₀, pow_pos (Nat.lcmUpto_pos H) _, ?_, fun x l _ m hm ↦ ?_⟩
  · have hL : (0 : ℝ) < Nat.lcmUpto H := Nat.cast_pos.mpr (Nat.lcmUpto_pos H)
    rw [Nat.cast_pow, ← exp_log (pow_pos hL m₀), log_pow, ← Chebyshev.psi_eq_log_lcmUpto,
      exp_le_exp, mul_comm (m₀ : ℝ)]
    exact mul_le_mul_of_nonneg_right (rosser_schoenfeld_psi H) (Nat.cast_nonneg m₀)
  · obtain ⟨k, hk⟩ := LcmHasse.lcm_pow_mul_hasseDeriv hH l m x
    refine ⟨(Nat.lcmUpto H : ℤ) ^ (m₀ - m) * k, ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, Nat.cast_pow, pow_add, Int.cast_mul, ← hk, Int.cast_pow,
      Int.cast_natCast]
    ring

end Matveev
