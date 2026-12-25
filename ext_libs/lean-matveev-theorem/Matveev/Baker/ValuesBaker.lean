module

public import Matveev.Baker.ValuesGen
public import Matveev.BinomialLcm

/-!
# Baker's polynomial factors `Δ(X + λ₋₁; h)^{λ₀+1}`

Blueprint C5, second part (Baker, *Transcendental Number Theory*, Ch. 3, proof of Lemma 4: the
quantities `q', q'', q'''`). Baker's auxiliary function uses the factor

`F = Δ(X + a; h)^l`        (`bakerF h a l`, with `a = λ₋₁`, `l = λ₀ + 1`).

* `eval_iterate_derivative_bakerF`: `F^{(μ)}(x) = μ! Δ(x + a; h, l, μ)`.
* `eval_QP_bakerF`: `Q_{c, F, m}(x) = Σ_{μ ≤ m} C(m, μ) c^{m−μ} μ! Δ(x + a; h, l, μ)`.
* `pow_mul_eval_QP_bakerF`: for `x ∈ ℕ` and a common multiple `V` of `x + a + 1, …, x + a + h`,
  `V^m Q_{c,F,m}(x) = Σ_μ n_μ c^{m−μ}` with natural numbers
  `n_μ = C(m, μ) μ! V^{m−μ} · binomNat h l μ (x + a) V`, and
  `n_μ ≤ m! V^m 2^{(x + a + h + 1) l}` (`bakerCoeff_le`).

So `V^{m₀}` clears all denominators of the proxies, which is Baker's multiplication by
`v(l; 2h)^{m₀}`. Its size is controlled by `log_binomCommonMultiple_le`.
-/

@[expose] public section

open Polynomial Finset

namespace Matveev.Baker

variable {R : Type*} [Field R] [CharZero R]

/-- Baker's polynomial factor `Δ(X + a; h)^l`. -/
noncomputable def bakerF (h a l : ℕ) : Polynomial R := taylor (a : R) (binomPoly R h ^ l)

omit [CharZero R] in
/-- `F^{(μ)}(x) = μ! Δ(x + a; h, l, μ)` for `F = Δ(X + a; h)^l`. -/
lemma eval_iterate_derivative_bakerF (h a l μ : ℕ) (x : R) :
    (derivative^[μ] (bakerF h a l : Polynomial R)).eval x =
      μ.factorial * binomDelta R h l μ (x + a) := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, bakerF,
    ← taylor_coeff, taylor_taylor, taylor_coeff, binomDelta]

omit [CharZero R] in
/-- `Q_{c, F, m}(x) = Σ_{μ ≤ m} C(m, μ) c^{m−μ} μ! Δ(x + a; h, l, μ)`. -/
lemma eval_QP_bakerF (c x : R) (h a l m : ℕ) :
    (QP c (bakerF h a l) m).eval x = ∑ μ ∈ range (m + 1),
      (m.choose μ : R) * c ^ (m - μ) * (μ.factorial * binomDelta R h l μ (x + a)) := by
  rw [QP_eq_sum, eval_finsetSum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [eval_mul, eval_C, eval_iterate_derivative_bakerF]

/-- The natural-number coefficients `n_μ = C(m, μ) μ! V^{m−μ} · binomNat h l μ (x + a) V`. -/
noncomputable def bakerCoeff (h a l m x V μ : ℕ) : ℕ :=
  m.choose μ * μ.factorial * V ^ (m - μ) * binomNat h l μ (x + a) V

/-- **Integrality.** For `x ∈ ℕ` and a common multiple `V` of `x + a + 1, …, x + a + h`,
`V^m Q_{c, F, m}(x) = Σ_μ n_μ c^{m−μ}` with natural `n_μ`. -/
theorem pow_mul_eval_QP_bakerF (c : R) (h a l m x V : ℕ) (hV : ∀ i < h, x + a + i + 1 ∣ V) :
    (V : R) ^ m * (QP c (bakerF h a l) m).eval (x : R) =
      ∑ μ ∈ range (m + 1), (bakerCoeff h a l m x V μ : R) * c ^ (m - μ) := by
  rw [eval_QP_bakerF, mul_sum]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hV' : ∀ i < h, (x + a) + i + 1 ∣ V := fun i hi ↦ hV i hi
  have hnat := pow_mul_binomDelta_eq_binomNat (R := R) h l μ (x + a) V hV'
  have hpow : (V : R) ^ m = (V : R) ^ (m - μ) * (V : R) ^ μ := by
    rw [← pow_add, Nat.sub_add_cancel hμ']
  rw [bakerCoeff, hpow]
  push_cast at hnat ⊢
  rw [← hnat]
  ring

/-- `n_μ ≤ m! V^m 2^{(x + a + h + 1) l}`. -/
theorem bakerCoeff_le (h a l m x V μ : ℕ) (hμ : μ ≤ m) (hV : ∀ i < h, x + a + i + 1 ∣ V) :
    (bakerCoeff h a l m x V μ : ℝ) ≤ m.factorial * (V : ℝ) ^ m * 2 ^ ((x + a + h + 1) * l) := by
  have hb := binomNat_le h l μ (x + a) V fun i hi ↦ hV i hi
  have hch : ((m.choose μ * μ.factorial : ℕ) : ℝ) ≤ m.factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hμ
    have h2 : m.choose μ * μ.factorial ≤ m.factorial := by
      calc m.choose μ * μ.factorial ≤ m.choose μ * μ.factorial * (m - μ).factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
        _ = m.factorial := h1
    exact_mod_cast h2
  have hpow : (V : ℝ) ^ (m - μ) * (V : ℝ) ^ μ = (V : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hμ]
  rw [bakerCoeff]
  push_cast at hch ⊢
  calc (m.choose μ : ℝ) * μ.factorial * (V : ℝ) ^ (m - μ) * (binomNat h l μ (x + a) V : ℝ)
      ≤ m.factorial * (V : ℝ) ^ (m - μ) * ((V : ℝ) ^ μ * 2 ^ ((x + a + h + 1) * l)) := by
        gcongr
    _ = m.factorial * (V : ℝ) ^ m * 2 ^ ((x + a + h + 1) * l) := by
        rw [← hpow]; ring

end Matveev.Baker
