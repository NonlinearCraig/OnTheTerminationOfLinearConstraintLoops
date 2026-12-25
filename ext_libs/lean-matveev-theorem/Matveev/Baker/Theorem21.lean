module

public import Matveev.Baker.Lemma8
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Baker's theorem (Theorem 2.1 of *Transcendental Number Theory*)

Blueprint B0 and the target of milestone M5a.

> **Theorem 2.1.** If `α₁, …, αₙ` are nonzero algebraic numbers such that `log α₁, …, log αₙ`
> are linearly independent over `ℚ`, then `1, log α₁, …, log αₙ` are linearly independent over
> the field of algebraic numbers. (Any determinations of the logarithms may be used.)

* `AlgData.false_of_numberField`: inside a number field, the hypotheses of `lemma8` that are
  not "data" (the common denominator `δ`, the house bound `G`, the size and height bound `B`,
  the parameter `k`) are produced automatically.
* `baker`: the statement over `ℂ`. If `β₀ + Σ βᵢ ℓᵢ = 0` with not all `β` zero, normalize a
  nonzero `β_{i₁}` to `−1`, move `i₁` to the last position (`Fin.succAbove`), and work in the
  number field `ℚ(α, β)` with `σ` its inclusion into `ℂ`.
-/

@[expose] public section

open Real Height NumberField

namespace Matveev.Baker

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ}

/-- **Baker's contradiction in a number field.** If `ℓₙ = σ β₀ + Σ_r σ(β_r) ℓ_r` where
`exp ℓ_r = σ α_r`, `exp ℓₙ = σ αₙ`, and `ℓ_0, …, ℓ_{N−1}, ℓₙ` are linearly independent over `ℚ`,
we reach a contradiction. -/
theorem false_of_numberField (A : AlgData K N) (σ : K →+* ℂ) (ℓ : Fin N → ℂ) (ℓn : ℂ)
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) : False := by
  classical
  -- a common denominator
  let s : Finset K :=
    Finset.univ.image A.α ∪ {A.αn} ∪ Finset.univ.image A.β ∪ {A.β₀}
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ s
  set δ := y.natAbs with hδ_def
  have hδ : 0 < δ := Int.natAbs_pos.mpr hy0
  have hint : ∀ x ∈ s, IsIntegral ℤ ((δ : K) * x) := fun x hx ↦ by
    have h := hy x hx
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with h' | h'
    · have e : ((δ : ℕ) : K) = (y : K) := by
        conv_rhs => rw [h']
        simp [hδ_def]
      rw [e]; exact h
    · have e : ((δ : ℕ) : K) = -(y : K) := by
        conv_rhs => rw [h']
        simp [hδ_def]
      rw [e, neg_mul]; exact h.neg
  have hmα : ∀ r, A.α r ∈ s := fun r ↦ by simp [s]
  have hmαn : A.αn ∈ s := by simp [s]
  have hmβ : ∀ r, A.β r ∈ s := fun r ↦ by simp [s]
  have hmβ₀ : A.β₀ ∈ s := by simp [s]
  -- the house bound
  set G : ℝ := 1 + δ + ∑ x ∈ s, house ((δ : K) * x) with hG_def
  have hsum0 : 0 ≤ ∑ x ∈ s, house ((δ : K) * x) := Finset.sum_nonneg fun _ _ ↦ house_nonneg _
  have hG : 1 ≤ G := by have := (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ); linarith
  have hδG : (δ : ℝ) ≤ G := by linarith
  have hhouse : ∀ x ∈ s, house ((δ : K) * x) ≤ G := fun x hx ↦ by
    have := Finset.single_le_sum (fun x _ ↦ house_nonneg ((δ : K) * x)) hx
    have := (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
    linarith
  -- the size and height bound
  set s1 := ∑ r, ‖σ (A.β r)‖
  set s2 := ∑ r, ‖ℓ r‖
  set s3 := ∑ r, |log ‖ℓ r‖|
  set s4 := ∑ r, logHeight₁ (A.α r)
  set s5 := ∑ r, logHeight₁ (A.β r)
  have e1 : ∀ r, ‖σ (A.β r)‖ ≤ s1 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (σ (A.β i))) (Finset.mem_univ r)
  have e2 : ∀ r, ‖ℓ r‖ ≤ s2 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (ℓ i)) (Finset.mem_univ r)
  have e3 : ∀ r, |log ‖ℓ r‖| ≤ s3 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (log ‖ℓ i‖)) (Finset.mem_univ r)
  have e4 : ∀ r, logHeight₁ (A.α r) ≤ s4 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ zero_le_logHeight₁ (A.α i)) (Finset.mem_univ r)
  have e5 : ∀ r, logHeight₁ (A.β r) ≤ s5 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ zero_le_logHeight₁ (A.β i)) (Finset.mem_univ r)
  have n1 : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have n2 : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have n3 : 0 ≤ s3 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have n4 : 0 ≤ s4 := Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
  have n5 : 0 ≤ s5 := Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
  have n6 := norm_nonneg (σ A.β₀)
  have n7 := norm_nonneg ℓn
  have n8 := zero_le_logHeight₁ A.αn
  have n9 := zero_le_logHeight₁ A.β₀
  set B : ℝ := 1 + (s1 + ‖σ A.β₀‖ + s2 + ‖ℓn‖ + s3 + s4 + logHeight₁ A.αn + s5 +
    logHeight₁ A.β₀) with hB_def
  exact lemma8 hℓ hℓn hrel hind hδ hG hδG (fun r ↦ hint _ (hmα r)) (hint _ hmαn)
    (fun r ↦ hint _ (hmβ r)) (hint _ hmβ₀) (fun r ↦ hhouse _ (hmα r)) (hhouse _ hmαn)
    (fun r ↦ hhouse _ (hmβ r)) (hhouse _ hmβ₀) (B := B) (by linarith)
    (fun r ↦ by linarith [e1 r]) (by linarith) (fun r ↦ by linarith [e2 r]) (by linarith)
    (fun r ↦ by linarith [e3 r]) (fun r ↦ by linarith [e4 r]) (by linarith)
    (fun r ↦ by linarith [e5 r]) (by linarith) (k := 2 * N + 8) le_rfl

end AlgData

/-- **Baker's theorem** (*Transcendental Number Theory*, Theorem 2.1). Let `ℓ₁, …, ℓₙ` be
logarithms of algebraic numbers `α₁, …, αₙ` (`exp ℓᵢ = αᵢ`), linearly independent over `ℚ`. If
`β₀ + Σᵢ βᵢ ℓᵢ = 0` with algebraic `β₀, β₁, …, βₙ`, then all the `β` are zero. -/
theorem baker {n : ℕ} (α ℓ : Fin n → ℂ) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hℓ : ∀ i, Complex.exp (ℓ i) = α i) (hind : LinearIndependent ℚ ℓ)
    (β₀ : ℂ) (β : Fin n → ℂ) (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (h : β₀ + ∑ i, β i * ℓ i = 0) : β₀ = 0 ∧ β = 0 := by
  classical
  by_cases hb : β = 0
  · subst hb
    simpa using h
  exfalso
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hb
  simp only [Pi.zero_apply] at hi₁
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := i₁.pos; omega⟩
  -- the number field `ℚ(α, β)`
  let S : Set ℂ := Set.range α ∪ Set.range β ∪ {β₀}
  let K := IntermediateField.adjoin ℚ S
  have hSint : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hx)
    · exact (hα i).isIntegral
    · exact (hβ i).isIntegral
    · rw [Set.mem_singleton_iff.mp hx]; exact hβ₀.isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hSint
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := ⟨⟩
  let ofS : ∀ x ∈ S, K := fun x hx ↦ ⟨x, IntermediateField.subset_adjoin ℚ S hx⟩
  let a : Fin (N + 1) → K := fun i ↦ ofS (α i) (by simp [S])
  let b : Fin (N + 1) → K := fun i ↦ ofS (β i) (by simp [S])
  let b₀ : K := ofS β₀ (by simp [S])
  let σ : K →+* ℂ := (IntermediateField.val K).toRingHom
  have hσa : ∀ i, σ (a i) = α i := fun i ↦ rfl
  have hσb : ∀ i, σ (b i) = β i := fun i ↦ rfl
  have hσb₀ : σ b₀ = β₀ := rfl
  -- the normalized relation, with `i₁` moved to the end
  let A : AlgData K N := ⟨fun r ↦ a (i₁.succAbove r), a i₁,
    fun r ↦ -b (i₁.succAbove r) / b i₁, -b₀ / b i₁⟩
  have hrel : ℓ i₁ = σ A.β₀ + ∑ r, σ (A.β r) * ℓ (i₁.succAbove r) := by
    simp only [A, map_div₀, map_neg, hσb, hσb₀]
    rw [Fin.sum_univ_succAbove _ i₁] at h
    have e : ∑ r, -β (i₁.succAbove r) / β i₁ * ℓ (i₁.succAbove r) =
        -(∑ r, β (i₁.succAbove r) * ℓ (i₁.succAbove r)) / β i₁ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [e, ← add_div, eq_div_iff hi₁]
    linear_combination h
  -- independence of the reindexed logarithms
  let f : Fin (N + 1) → Fin (N + 1) := Fin.snoc (fun r ↦ i₁.succAbove r) i₁
  have hf : Function.Injective f := by
    intro x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast r =>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy.symm (Fin.succAbove_ne i₁ r)
    | cast r =>
      induction y using Fin.lastCases with
      | last =>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy (Fin.succAbove_ne i₁ r)
      | cast r' =>
        simp only [f, Fin.snoc_castSucc] at hxy
        rw [Fin.succAbove_right_inj.mp hxy]
  have hcomp : (Fin.snoc (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁) : Fin (N + 1) → ℂ) = ℓ ∘ f := by
    funext x
    induction x using Fin.lastCases with
    | last => simp [f]
    | cast r => simp [f]
  have hind' : LinearIndependent ℚ
      (Fin.snoc (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁) : Fin (N + 1) → ℂ) := by
    rw [hcomp]; exact hind.comp f hf
  exact AlgData.false_of_numberField A σ (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁)
    (fun r ↦ by rw [hℓ]; rfl) (by rw [hℓ]; rfl) hrel hind'

end Matveev.Baker
