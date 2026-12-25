module

public import Matveev.SubstError

/-!
# The interpolated function `f_s(ζ) = e^{ζ v_s·ℓ}Ψ_s(ζ)` ([M] (17.3))

Blueprint M6c4e (the note "which function is interpolated"). [M] (17.3) multiplies `Ψ_s` by
`ᾱ^{v_s z}`, so the exponents become `β(λ) + v_s·ℓ = l·ℓ − λ_{j₀}Λ/b` with `l ∈ L_s`. This keeps
the circle bound at `e^{2^{−s}η^{−1}L|ζ|}`.

* `jet_exp_mul`: Leibniz with an exponential,
  `(1/τ!)(e^{βz}g)^{(τ)}(x) = Σ_{i≤τ} β^i/i! e^{βx} (1/(τ−i)!) g^{(τ−i)}(x)`;
* `norm_jet_exp_mul_le`: if the jets of `g` at `x` up to order `τ` are `≤ E`, those of `e^{βz}g`
  are `≤ |e^{βx}| e^{|β|} E`;
* `AuxSetup.fS` and `AuxSetup.differentiable_fS`.
-/

@[expose] public section

open Finset

namespace Matveev

/-- **Leibniz with an exponential**:
`(1/τ!)(e^{βz}g)^{(τ)}(x) = Σ_{i≤τ} β^i/i! e^{βx} (1/(τ−i)!)g^{(τ−i)}(x)`. -/
theorem jet_exp_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) (β x : ℂ) (τ : ℕ) :
    iteratedDeriv τ (fun z ↦ Complex.exp (β * z) * g z) x / τ.factorial =
      ∑ i ∈ range (τ + 1), β ^ i / i.factorial * Complex.exp (β * x) *
        (iteratedDeriv (τ - i) g x / (τ - i).factorial) := by
  have hdf : Differentiable ℂ (fun z ↦ Complex.exp (β * z)) := fun z ↦
    (differentiableAt_id.const_mul β).cexp
  have hf : ContDiffAt ℂ τ (fun z ↦ Complex.exp (β * z)) x := hdf.contDiff.contDiffAt
  have hg' : ContDiffAt ℂ τ g x := hg.contDiff.contDiffAt
  have e : (fun z ↦ Complex.exp (β * z) * g z) = (fun z ↦ Complex.exp (β * z)) * g := rfl
  rw [e, iteratedDeriv_mul hf hg', sum_div]
  simp only [iteratedDeriv_exp_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hfac : (τ.choose i : ℂ) * i.factorial * (τ - i).factorial = τ.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((τ - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : (τ.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← hfac]
  field_simp

/-- If `|g^{(i)}(x)|/i! ≤ E` for `i ≤ τ`, then `|(e^{βz}g)^{(τ)}(x)|/τ! ≤ |e^{βx}|e^{|β|}E`. -/
theorem norm_jet_exp_mul_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) (β x : ℂ) (τ : ℕ) {E : ℝ}
    (hE : ∀ i ≤ τ, ‖iteratedDeriv i g x‖ / i.factorial ≤ E) :
    ‖iteratedDeriv τ (fun z ↦ Complex.exp (β * z) * g z) x / τ.factorial‖ ≤
      ‖Complex.exp (β * x)‖ * Real.exp ‖β‖ * E := by
  have hE0 : 0 ≤ E := le_trans (by positivity) (hE 0 (Nat.zero_le _))
  rw [jet_exp_mul hg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (τ + 1), ‖β ^ i / i.factorial * Complex.exp (β * x) *
      (iteratedDeriv (τ - i) g x / (τ - i).factorial)‖ ≤
      ‖β‖ ^ i / i.factorial * (‖Complex.exp (β * x)‖ * E) := by
    intro i hi
    have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj := hE (τ - i) (Nat.sub_le τ i)
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    have : 0 ≤ ‖β‖ ^ i / i.factorial := by positivity
    calc ‖β‖ ^ i / i.factorial * ‖Complex.exp (β * x)‖ *
          (‖iteratedDeriv (τ - i) g x‖ / (τ - i).factorial)
        ≤ ‖β‖ ^ i / i.factorial * ‖Complex.exp (β * x)‖ * E := by gcongr
      _ = ‖β‖ ^ i / i.factorial * (‖Complex.exp (β * x)‖ * E) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul]
  have hs := Real.sum_le_exp_of_nonneg (norm_nonneg β) (τ + 1)
  calc (∑ i ∈ range (τ + 1), ‖β‖ ^ i / i.factorial) * (‖Complex.exp (β * x)‖ * E)
      ≤ Real.exp ‖β‖ * (‖Complex.exp (β * x)‖ * E) := by gcongr
    _ = ‖Complex.exp (β * x)‖ * Real.exp ‖β‖ * E := by ring

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- `v_s = 2^{−s}v₀`. -/
noncomputable def vs (s : ℕ) : ι → ℝ := ((2 : ℝ) ^ s)⁻¹ • A.v₀

/-- `Ψ_s` is entire. -/
lemma differentiable_psi (s : ℕ) (m : ι → ℕ) : Differentiable ℂ (A.psi s m) := by
  have hpsi : A.psi s m = fun z ↦ ∑ u, A.Kc s m u *
      ((A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z) *
        Complex.exp (A.beta (A.lam s u.2) * z)) := by
    funext z
    unfold psi
    refine sum_congr rfl fun u _ ↦ ?_
    rw [term_eq, mul_comm z]
  rw [hpsi]
  intro z
  refine DifferentiableAt.fun_sum fun u _ ↦ ?_
  exact ((((A.qpol m u).differentiableAt).comp z (differentiableAt_id.const_mul _)).mul
    (differentiableAt_id.const_mul _).cexp).const_mul _

/-- **The interpolated function** `f_s(ζ) = e^{ζ v_s·ℓ}Ψ_s(ζ)` ((17.3), without the constant). -/
noncomputable def fS (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  Complex.exp (A.dot (A.vs s) * z) * A.psi s m z

lemma differentiable_fS (s : ℕ) (m : ι → ℕ) : Differentiable ℂ (A.fS s m) := fun z ↦
  ((differentiableAt_id.const_mul _).cexp).mul (A.differentiable_psi s m z)

/-- The jets of `f_s` from those of `Ψ_s`. -/
theorem norm_jet_fS_le (s : ℕ) (m : ι → ℕ) (x : ℂ) (τ : ℕ) {E : ℝ}
    (hE : ∀ i ≤ τ, ‖iteratedDeriv i (A.psi s m) x‖ / i.factorial ≤ E) :
    ‖iteratedDeriv τ (A.fS s m) x‖ / τ.factorial ≤
      ‖Complex.exp (A.dot (A.vs s) * x)‖ * Real.exp ‖A.dot (A.vs s)‖ * E := by
  have h := norm_jet_exp_mul_le (A.differentiable_psi s m) (A.dot (A.vs s)) x τ hE
  rw [norm_div, Complex.norm_natCast] at h
  exact h

end AuxSetup

end Matveev
