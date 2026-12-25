module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Jets of `q(cz)e^{βz}` ([M] (17.6))

Blueprint M6c4c, item 3. For a polynomial `q`, `c, β ∈ ℂ` and `τ ∈ ℕ`:

`(1/τ!) (d/dz)^τ [q(cz)e^{βz}] (x) = Σ_{i≤τ} c^i Δ^{[i]}q(cx) · β^{τ−i}/(τ−i)! · e^{βx}`

(`jet_poly_exp`), with `Δ^{[i]}` the Hasse derivative. This is the computation behind [M]
(17.6): the jets of the auxiliary function at `x` are, term by term, Hasse derivatives of the
polynomial part times powers of the exponent.
-/

@[expose] public section

open Polynomial Finset Complex

namespace Matveev

/-- `(d/dz)^m q(cz) = c^m q^{(m)}(cz)`. -/
lemma iteratedDeriv_eval_mul (q : ℂ[X]) (c : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ q.eval (c * z)) = fun z ↦ c ^ m * (derivative^[m] q).eval (c * z) := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z ↦ q.eval (c * z)) = fun z ↦ c * (derivative q).eval (c * z) := by
      funext z
      have h0 := (q.hasDerivAt (c * z)).comp z ((hasDerivAt_id z).const_mul c)
      have h : HasDerivAt (fun z ↦ q.eval (c * z)) (c * (derivative q).eval (c * z)) z := by
        rw [show c * (derivative q).eval (c * z) = (derivative q).eval (c * z) * (c * 1) by ring]
        exact h0
      exact h.deriv
    rw [hd]
    have : (fun z ↦ c * (derivative q).eval (c * z)) =
        fun z ↦ (C c * derivative q).eval (c * z) := by funext z; simp
    rw [this, ih, Function.iterate_succ_apply]
    funext z
    rw [iterate_derivative_C_mul]
    simp only [eval_mul, eval_C]
    ring

/-- `(d/dz)^m e^{βz} = β^m e^{βz}`. -/
lemma iteratedDeriv_exp_mul (β : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ exp (β * z)) = fun z ↦ β ^ m * exp (β * z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h0 := (((hasDerivAt_id z).const_mul β).cexp).const_mul (β ^ m)
    have h : HasDerivAt (fun z ↦ β ^ m * exp (β * z)) (β ^ (m + 1) * exp (β * z)) z := by
      rw [show β ^ (m + 1) * exp (β * z) = β ^ m * (exp (β * id z) * (β * 1)) by
        simp only [id, pow_succ]; ring]
      exact h0
    exact h.deriv

/-- **The jet of `q(cz)e^{βz}` at `x`**:
`(1/τ!)(d/dz)^τ [q(cz)e^{βz}](x) = Σ_{i≤τ} c^i Δ^{[i]}q(cx) β^{τ−i}/(τ−i)! e^{βx}`. -/
theorem jet_poly_exp (q : ℂ[X]) (c β x : ℂ) (τ : ℕ) :
    iteratedDeriv τ (fun z ↦ q.eval (c * z) * exp (β * z)) x / τ.factorial =
      ∑ i ∈ range (τ + 1), c ^ i * (hasseDeriv i q).eval (c * x) *
        (β ^ (τ - i) / (τ - i).factorial) * exp (β * x) := by
  have hdf : Differentiable ℂ (fun z ↦ q.eval (c * z)) := fun z ↦
    (q.differentiableAt).comp z (differentiableAt_id.const_mul c)
  have hdg : Differentiable ℂ (fun z ↦ exp (β * z)) := fun z ↦
    (differentiableAt_id.const_mul β).cexp
  have hf : ContDiffAt ℂ τ (fun z ↦ q.eval (c * z)) x := hdf.contDiff.contDiffAt
  have hg : ContDiffAt ℂ τ (fun z ↦ exp (β * z)) x := hdg.contDiff.contDiffAt
  have hmul := iteratedDeriv_mul hf hg
  have e : (fun z ↦ q.eval (c * z) * exp (β * z)) =
      (fun z ↦ q.eval (c * z)) * fun z ↦ exp (β * z) := rfl
  rw [e, hmul, sum_div]
  simp only [iteratedDeriv_eval_mul, iteratedDeriv_exp_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hh : (derivative^[i] q) = i.factorial • hasseDeriv i q := by
    rw [← factorial_smul_hasseDeriv]; rfl
  rw [hh]
  have hfac : (τ.choose i : ℂ) * i.factorial * (τ - i).factorial = τ.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((τ - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (τ.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos τ).ne'
  have h4 : (τ.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  simp only [nsmul_eq_mul, eval_mul, eval_natCast]
  rw [← hfac]
  field_simp

end Matveev
