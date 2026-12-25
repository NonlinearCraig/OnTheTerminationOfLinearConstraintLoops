module

public import Matveev.MatveevConstants
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# The field `E(i)` for a real number field `E`

Blueprint M6c7b6c. Let `τ : E →+* ℂ` have real values. Then `X² + 1` is irreducible over `E`, and
`F = E[X]/(X² + 1) = E(i)` is a number field of degree `2[E:ℚ]`. `τ` extends to `τ' : F →+* ℂ`
with `τ'(i) = i`, so `τ'` is not real. The root `i` has height `0` (`i⁴ = 1`). If `E = ℚ(α)`,
then `F = ℚ(α, i)` (`exists_imag_ext`).

This is used for the *mixed* case of the reduction to `ℚ(α)` (`Matveev/ReduceField.lean`):
`σ(K) ⊄ ℝ` but `σ(ℚ(α)) ⊆ ℝ`. Theorem 2.1 for `χ = 1` needs real logarithms, so in that case
we work over `F` (with `χ = 2`) instead of `ℚ(α)`.
-/

@[expose] public section

open Polynomial NumberField Height

namespace Matveev

universe u

/-- `X² + 1` is irreducible over a field with a real embedding. -/
lemma irreducible_X_sq_add_one {E : Type*} [Field E] (τ : E →+* ℂ) (hτ : ∀ x, (τ x).im = 0) :
    Irreducible (X ^ 2 + 1 : E[X]) := by
  have hdeg : (X ^ 2 + 1 : E[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_
  have hx' : x ^ 2 + 1 = 0 := by simpa using hx
  have h : τ x ^ 2 + 1 = 0 := by rw [← map_pow, ← map_one τ, ← map_add, hx', map_zero]
  have hre := congrArg Complex.re h
  simp only [sq, Complex.add_re, Complex.mul_re, hτ x, Complex.one_re, Complex.zero_re,
    mul_zero, sub_zero] at hre
  nlinarith [mul_self_nonneg (τ x).re]

/-- **The field `E(i)`** for a number field `E` with a real embedding `τ` (see the module
docstring). -/
theorem exists_imag_ext {E : Type u} [Field E] [NumberField E] (τ : E →+* ℂ)
    (hτ : ∀ x, (τ x).im = 0) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (g : E →+* F) (τ' : F →+* ℂ) (ii : F),
      τ'.comp g = τ ∧ τ' ii = Complex.I ∧ logHeight₁ ii = 0 ∧
      Module.finrank ℚ F = 2 * Module.finrank ℚ E ∧
      ∀ {ι : Type*} (α : ι → E), IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
        IntermediateField.adjoin ℚ (Set.range (fun o : Option ι ↦ o.elim ii (fun j ↦ g (α j))))
          = ⊤ := by
  set f : E[X] := X ^ 2 + 1 with hf
  have : Fact (Irreducible f) := ⟨irreducible_X_sq_add_one τ hτ⟩
  have hf0 : f ≠ 0 := Irreducible.ne_zero Fact.out
  have hdeg : f.natDegree = 2 := by rw [hf]; compute_degree!
  have : Module.Finite E (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have : NumberField (AdjoinRoot f) := NumberField.of_module_finite E (AdjoinRoot f)
  have hroot : AdjoinRoot.root f ^ 2 + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := f)
    rw [hf, map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact this
  have hI : f.eval₂ τ Complex.I = 0 := by
    rw [hf]; simp [Complex.I_sq]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, AdjoinRoot.of f,
    AdjoinRoot.lift τ Complex.I hI, AdjoinRoot.root f, ?_, AdjoinRoot.lift_root hI, ?_, ?_, ?_⟩
  · ext x
    simp
  · -- `i⁴ = 1`
    have h4 : AdjoinRoot.root f ^ 4 = 1 := by
      have h2 : AdjoinRoot.root f ^ 2 = -1 := eq_neg_of_add_eq_zero_left hroot
      calc AdjoinRoot.root f ^ 4 = (AdjoinRoot.root f ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring
    have := logHeight₁_pow (AdjoinRoot.root f) 4
    rw [h4, logHeight₁_one] at this
    push_cast at this
    linarith
  · have h := Module.finrank_mul_finrank ℚ E (AdjoinRoot f)
    have h2 : Module.finrank E (AdjoinRoot f) = 2 := by
      rw [← hdeg]; exact finrank_quotient_span_eq_natDegree
    rw [h2] at h
    rw [← h]; ring
  · intro ι α hK
    set M := IntermediateField.adjoin ℚ
      (Set.range (fun o : Option ι ↦ o.elim (AdjoinRoot.root f) (fun j ↦ AdjoinRoot.of f (α j))))
      with hM
    have hrootM : AdjoinRoot.root f ∈ M := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hg : ∀ x : E, AdjoinRoot.of f x ∈ M := by
      intro x
      have hx : x ∈ IntermediateField.adjoin ℚ (Set.range α) := by rw [hK]; trivial
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩
      | algebraMap r =>
        have : AdjoinRoot.of f (algebraMap ℚ E r) = algebraMap ℚ (AdjoinRoot f) r :=
          (IsScalarTower.algebraMap_apply ℚ E (AdjoinRoot f) r).symm
        rw [this]
        exact IntermediateField.algebraMap_mem M r
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    rw [eq_top_iff]
    rintro x -
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        exact mul_mem (hg a) (pow_mem hrootM n)

end Matveev
