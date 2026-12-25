module

public import Matveev.KummerField
public import Mathlib.FieldTheory.Tower

/-!
# The field of square roots: `[K' : ℚ] ≤ 2^r [K : ℚ]`

Blueprint M6c5d2. For `ω_i ∈ ℂ` with `ω_i² = σ(α_i)`, the field
`K' = σ(K) ⊔ ℚ(ω₁) ⊔ ⋯ ⊔ ℚ(ω_r)` (`rootField σ ω`) has `[K' : ℚ] ≤ 2^r D`
(`finrank_rootField_le_two_pow`). Each `ω_i` is a root of `X² − σ(α_i)`, a polynomial over the
previous field, so it at most doubles the degree (`finrank_sup_adjoin_le_two`). The general
bound `finrank_rootField_le` (`≤ D(kD)^r`) is too weak for (18.5).
-/

@[expose] public section

open IntermediateField Module Polynomial
open scoped IntermediateField

namespace Matveev

/-- Adjoining `x` with `x² ∈ E` at most doubles the degree. -/
theorem finrank_sup_adjoin_le_two (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] {x : ℂ}
    (hx : x ^ 2 ∈ E) : finrank ℚ (E ⊔ ℚ⟮x⟯ : IntermediateField ℚ ℂ) ≤ 2 * finrank ℚ E := by
  set e : E := ⟨x ^ 2, hx⟩
  set p : E[X] := X ^ 2 - C e with hp
  have hpm : p.Monic := by rw [hp]; exact monic_X_pow_sub_C e (by norm_num)
  have hroot : aeval x p = 0 := by
    rw [hp]; simp [e]
  have hint : IsIntegral E x := ⟨p, hpm, by rw [← aeval_def]; exact hroot⟩
  have hdeg : (minpoly E x).natDegree ≤ 2 := by
    have h := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hpm.ne_zero hroot)
    rw [hp, natDegree_X_pow_sub_C] at h
    exact h
  have hfin : finrank E E⟮x⟯ ≤ 2 := by rw [adjoin.finrank hint]; exact hdeg
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hint
  have hsup : (E ⊔ ℚ⟮x⟯ : IntermediateField ℚ ℂ) = IntermediateField.restrictScalars ℚ E⟮x⟯ := by
    rw [restrictScalars_adjoin_eq_sup]
  rw [hsup]
  have htower : finrank ℚ (IntermediateField.restrictScalars ℚ E⟮x⟯) =
      finrank ℚ E * finrank E E⟮x⟯ :=
    (finrank_mul_finrank ℚ E E⟮x⟯).symm
  rw [htower, mul_comm]
  exact Nat.mul_le_mul_right _ hfin

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {r : ℕ} (ω : Fin r → ℂ)
  {α : Fin r → K} (hω : ∀ i, ω i ^ 2 = σ (α i))
include hω

/-- **`[K' : ℚ] ≤ 2^r D`** for the field of square roots. -/
theorem finrank_rootField_le_two_pow :
    finrank ℚ (rootField σ ω) ≤ 2 ^ r * finrank ℚ K := by
  classical
  have hK : finrank ℚ σ.toRatAlgHom.fieldRange = finrank ℚ K :=
    (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
  have hFK : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv
  have hint : ∀ i, IsIntegral ℚ (ω i) := isIntegral_ω σ ω two_pos hω
  -- the partial sups are finite-dimensional
  have hsupfd : ∀ s : Finset (Fin r),
      FiniteDimensional ℚ ((s.sup fun i ↦ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; infer_instance
    | insert i s hi ih =>
      have : FiniteDimensional ℚ ℚ⟮ω i⟯ := adjoin.finiteDimensional (hint i)
      rw [Finset.sup_insert]; infer_instance
  -- induction over the finset of adjoined roots
  have key : ∀ s : Finset (Fin r),
      finrank ℚ (σ.toRatAlgHom.fieldRange ⊔ s.sup fun i ↦ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ) ≤
        2 ^ s.card * finrank ℚ K := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, pow_zero, one_mul, hK]
    | insert i s hi ih =>
      have := hsupfd s
      set E := (σ.toRatAlgHom.fieldRange ⊔ s.sup fun i ↦ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)
        with hEdef
      have e : (σ.toRatAlgHom.fieldRange ⊔ (insert i s).sup fun i ↦ ℚ⟮ω i⟯ :
          IntermediateField ℚ ℂ) = E ⊔ ℚ⟮ω i⟯ := by
        rw [Finset.sup_insert, hEdef, sup_comm (ℚ⟮ω i⟯ : IntermediateField ℚ ℂ), ← sup_assoc]
      rw [e, Finset.card_insert_of_notMem hi, pow_succ]
      have hsq : ω i ^ 2 ∈ E := by
        rw [hω i]
        exact (le_sup_left : σ.toRatAlgHom.fieldRange ≤ E) (AlgHom.mem_fieldRange.mpr ⟨α i, rfl⟩)
      calc finrank ℚ (E ⊔ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ) ≤ 2 * finrank ℚ E :=
            finrank_sup_adjoin_le_two E hsq
        _ ≤ 2 * (2 ^ s.card * finrank ℚ K) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ s.card * 2 * finrank ℚ K := by ring
  have h := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

end Matveev
