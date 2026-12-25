module

public import Matveev.KernelCompletion
public import Matveev.DiscHeight

/-!
# Ingredients at the infinite places for the Siegel lemma

* `norm_det_basisH`, `norm_det_ideal`: the determinants of the embeddings of an integral basis and of
  a basis of an ideal.
* `exists_efam`: an orthonormal basis of the kernel of a matrix over `K` at every embedding, chosen
  compatibly with complex conjugation.
-/

@[expose] public section

open NumberField Module Matrix Finset
open scoped ComplexConjugate

namespace Matveev.SiegelBV

open DiscHeight

variable {K : Type*} [Field K] [NumberField K]

section Det

variable (K) in
/-- An integral basis of `K`, indexed by the embeddings. -/
noncomputable def basisH : Basis (K →+* ℂ) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (equivReindex K).symm

open scoped Classical in
lemma norm_det_basisH :
    ‖(emb fun ρ ↦ ((basisH K ρ : 𝓞 K) : K)).det‖ = √|(discr K : ℝ)| := by
  have h3 : ‖(emb fun ρ ↦ ((basisH K ρ : 𝓞 K) : K)).det‖ ^ 2 = |(discr K : ℝ)| := by
    have h := discr_eq_basisMatrix_det_sq K
    have hB : emb (fun ρ ↦ ((basisH K ρ : 𝓞 K) : K)) = (basisMatrix K)ᵀ := by
      ext σ τ
      simp [emb, basisH]
    rw [hB, det_transpose, ← norm_pow, ← h, Complex.norm_intCast]
  rw [← h3, Real.sqrt_sq (norm_nonneg _)]

open scoped Classical in
lemma norm_det_ideal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ‖(emb fun ρ ↦ ((Ideal.selfBasis (basisH K) I hI ρ : 𝓞 K) : K)).det‖ =
      √|(discr K : ℝ)| * Ideal.absNorm I := by
  set b := basisH K
  set bI := Ideal.selfBasis b I hI
  let P : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := b.toMatrix ((↑) ∘ bI)
  have h2 : emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) =
      emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) * P.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := b.sum_repr (bI τ : 𝓞 K)
    have h' := congrArg (fun x : 𝓞 K ↦ (x : K)) h
    simp only [map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [P, Basis.toMatrix_apply]
  have hP : ‖(P.map (fun z ↦ (z : ℂ))).det‖ = Ideal.absNorm I := by
    have h := Ideal.natAbs_det_basis_change b I bI
    have hc : (P.map (fun z ↦ (z : ℂ))).det = ((P.det : ℤ) : ℂ) := (Int.cast_det (R := ℂ) P).symm
    rw [hc, ← h, Complex.norm_intCast, Basis.det_apply, Nat.cast_natAbs, Int.cast_abs]
  rw [h2, det_mul, norm_mul, hP, norm_det_basisH]

end Det

section Family

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {M : ℕ}

/-- The matrix of the weighted rows at the embedding `ψ`. -/
def wMat {𝕜 : Type*} [RCLike 𝕜] (a : I → J → K) (q : J → ℝ) (ψ : K →+* 𝕜) : Matrix I J 𝕜 :=
  of fun i j ↦ ψ (a i j) * (q j : 𝕜)

omit [NumberField K] [Fintype I] [DecidableEq J] in
lemma wMat_mul_eq_one {𝕜 : Type*} [RCLike 𝕜] (a : I → J → K) (B : J → I → K)
    (hB : ∀ i i', ∑ j, a i j * B j i' = if i = i' then 1 else 0) (q : J → ℝ) (hq : ∀ j, 0 < q j)
    (ψ : K →+* 𝕜) : wMat a q ψ * (of fun j i ↦ ψ (B j i) / (q j : 𝕜)) = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : ∀ j, wMat a q ψ i j * (of fun j i ↦ ψ (B j i) / (q j : 𝕜)) j i' = ψ (a i j * B j i') :=
    fun j ↦ by
      have : (q j : 𝕜) ≠ 0 := by exact_mod_cast (hq j).ne'
      simp only [wMat, of_apply, map_mul]
      field_simp
  rw [sum_congr rfl fun j _ ↦ h j, ← map_sum, hB]
  split_ifs <;> simp

omit [NumberField K] in
/-- The completion at one embedding into `𝕜`. -/
lemma exists_compl {𝕜 : Type*} [RCLike 𝕜] (e : J ≃ I ⊕ Fin M) (a : I → J → K) (B : J → I → K)
    (hB : ∀ i i', ∑ j, a i j * B j i' = if i = i' then 1 else 0) (q : J → ℝ) (hq : ∀ j, 0 < q j)
    (ψ : K →+* 𝕜) :
    ∃ E : Fin M → J → 𝕜,
      ‖(stack e (wMat a q ψ) E).det‖ ≤ ∏ i, √(∑ j, ‖wMat a q ψ i j‖ ^ 2) ∧
      (stack e (wMat a q ψ) E).det ≠ 0 ∧
      ∀ p : J → K, (∀ i, ∑ j, a i j * p j = 0) →
        ∑ j, ‖ψ (p j) / (q j : 𝕜)‖ ^ 2 = ∑ m, ‖∑ j, E m j * (ψ (p j) / (q j : 𝕜))‖ ^ 2 := by
  obtain ⟨E, h1, h2⟩ := exists_completion e (wMat a q ψ) _ (wMat_mul_eq_one a B hB q hq ψ)
  refine ⟨E, norm_det_stack_le e _ E h1, det_stack_ne_zero e _ E h2, fun p hp ↦ h2 _ ?_⟩
  funext i
  have h : ∀ j, wMat a q ψ i j * (ψ (p j) / (q j : 𝕜)) = ψ (a i j * p j) := fun j ↦ by
    have : (q j : 𝕜) ≠ 0 := by exact_mod_cast (hq j).ne'
    simp only [wMat, of_apply, map_mul]
    field_simp
  simp only [mulVec, dotProduct, h, Pi.zero_apply]
  rw [← map_sum, hp, map_zero]

omit [NumberField K] in
/-- The completion at an infinite place; at a real place it is real. -/
lemma exists_compl_place (e : J ≃ I ⊕ Fin M) (a : I → J → K) (B : J → I → K)
    (hB : ∀ i i', ∑ j, a i j * B j i' = if i = i' then 1 else 0) (q : J → ℝ) (hq : ∀ j, 0 < q j)
    (w : InfinitePlace K) :
    ∃ E : Fin M → J → ℂ,
      ‖(stack e (wMat a q w.embedding) E).det‖ ≤ ∏ i, √(∑ j, ‖wMat a q w.embedding i j‖ ^ 2) ∧
      (stack e (wMat a q w.embedding) E).det ≠ 0 ∧
      (∀ p : J → K, (∀ i, ∑ j, a i j * p j = 0) →
        ∑ j, ‖w.embedding (p j) / (q j : ℂ)‖ ^ 2 =
          ∑ m, ‖∑ j, E m j * (w.embedding (p j) / (q j : ℂ))‖ ^ 2) ∧
      (w.IsReal → ∀ m j, conj (E m j) = E m j) := by
  by_cases hw : w.IsReal
  · obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* ℝ, ∀ x, w.embedding x = ((ψ x : ℝ) : ℂ) :=
      ⟨InfinitePlace.embedding_of_isReal hw, fun x ↦
        (InfinitePlace.embedding_of_isReal_apply hw x).symm⟩
    obtain ⟨E, h1, h2, h3⟩ := exists_compl e a B hB q hq ψ
    have hmat : stack e (wMat a q w.embedding) (fun m j ↦ ((E m j : ℝ) : ℂ)) =
        (stack e (wMat a q ψ) E).map Complex.ofRealHom := by
      ext r j
      rcases h : e r with i | m <;> simp [stack, wMat, h, hψ]
    have hdet : (stack e (wMat a q w.embedding) (fun m j ↦ ((E m j : ℝ) : ℂ))).det =
        (((stack e (wMat a q ψ) E).det : ℝ) : ℂ) := by
      rw [hmat]
      exact (RingHom.map_det Complex.ofRealHom _).symm
    refine ⟨fun m j ↦ ((E m j : ℝ) : ℂ), ?_, ?_, fun p hp ↦ ?_, fun _ m j ↦ Complex.conj_ofReal _⟩
    · rw [hdet, Complex.norm_real]
      refine h1.trans_eq ?_
      refine prod_congr rfl fun i _ ↦ ?_
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      simp [wMat, hψ]
    · rw [hdet]
      exact_mod_cast h2
    · have h := h3 p hp
      have e1 : ∀ j, w.embedding (p j) / (q j : ℂ) =
          ((ψ (p j) / q j : ℝ) : ℂ) := fun j ↦ by
        rw [hψ]; push_cast; rfl
      simp only [e1, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real]
      simpa using h
  · obtain ⟨E, h1, h2, h3⟩ := exists_compl e a B hB q hq w.embedding
    exact ⟨E, h1, h2, fun p hp ↦ h3 p hp, fun h ↦ absurd h hw⟩

omit [NumberField K] in
/-- Completions at all embeddings, compatible with complex conjugation. -/
theorem exists_efam (e : J ≃ I ⊕ Fin M) (a : I → J → K) (B : J → I → K)
    (hB : ∀ i i', ∑ j, a i j * B j i' = if i = i' then 1 else 0) (q : J → ℝ) (hq : ∀ j, 0 < q j) :
    ∃ E : (K →+* ℂ) → Fin M → J → ℂ,
      (∀ σ m j, conj (E σ m j) = E (ComplexEmbedding.conjugate σ) m j) ∧
      (∀ σ, ‖(stack e (wMat a q σ) (E σ)).det‖ ≤ ∏ i, √(∑ j, ‖wMat a q σ i j‖ ^ 2)) ∧
      (∀ σ, (stack e (wMat a q σ) (E σ)).det ≠ 0) ∧
      ∀ σ, ∀ p : J → K, (∀ i, ∑ j, a i j * p j = 0) →
        ∑ j, ‖σ (p j) / (q j : ℂ)‖ ^ 2 = ∑ m, ‖∑ j, E σ m j * (σ (p j) / (q j : ℂ))‖ ^ 2 := by
  classical
  choose E0 h1 h2 h3 h4 using exists_compl_place e a B hB q hq
  set E : (K →+* ℂ) → Fin M → J → ℂ := fun σ m j ↦
    if σ = (InfinitePlace.mk σ).embedding then E0 (InfinitePlace.mk σ) m j
    else conj (E0 (InfinitePlace.mk σ) m j) with hE
  have hpos : ∀ σ : K →+* ℂ, σ = (InfinitePlace.mk σ).embedding →
      E σ = E0 (InfinitePlace.mk σ) := fun σ h ↦ by
    funext m j
    simp only [hE, ite_eq_left h]
  have hneg : ∀ σ : K →+* ℂ, σ ≠ (InfinitePlace.mk σ).embedding →
      E σ = fun m j ↦ conj (E0 (InfinitePlace.mk σ) m j) := fun σ h ↦ by
    funext m j
    simp only [hE, ite_eq_right h]
  have hconj : ∀ σ : K →+* ℂ, σ ≠ (InfinitePlace.mk σ).embedding →
      ∀ x, σ x = conj ((InfinitePlace.mk σ).embedding x) := fun σ h x ↦ by
    have h' := (InfinitePlace.embedding_mk_eq σ).resolve_left fun h' ↦ h h'.symm
    rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
  have hstack : ∀ σ : K →+* ℂ, σ ≠ (InfinitePlace.mk σ).embedding →
      stack e (wMat a q σ) (E σ) = (stack e (wMat a q (InfinitePlace.mk σ).embedding)
        (E0 (InfinitePlace.mk σ))).map (starRingEnd ℂ) := fun σ h ↦ by
    ext r j
    rw [hneg σ h]
    rcases hr : e r with i | m
    · simp [stack, wMat, hr, hconj σ h (a i j)]
    · simp [stack, hr]
  have hdet : ∀ σ : K →+* ℂ, σ ≠ (InfinitePlace.mk σ).embedding →
      (stack e (wMat a q σ) (E σ)).det = conj (stack e (wMat a q (InfinitePlace.mk σ).embedding)
        (E0 (InfinitePlace.mk σ))).det := fun σ h ↦ by
    rw [hstack σ h]
    exact (RingHom.map_det (starRingEnd ℂ) _).symm
  refine ⟨E, fun σ m j ↦ ?_, fun σ ↦ ?_, fun σ ↦ ?_, fun σ p hp ↦ ?_⟩
  · have hmk : InfinitePlace.mk (ComplexEmbedding.conjugate σ) = InfinitePlace.mk σ :=
      InfinitePlace.mk_conjugate_eq σ
    by_cases h : σ = (InfinitePlace.mk σ).embedding
    · by_cases h' : ComplexEmbedding.conjugate σ = (InfinitePlace.mk σ).embedding
      · have hreal : (InfinitePlace.mk σ).IsReal := by
          rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff, ← h]
          exact h'.trans h.symm
        rw [hpos σ h, hpos _ (by rw [hmk]; exact h'), hmk]
        exact h4 _ hreal m j
      · rw [hpos σ h, hneg _ (by rw [hmk]; exact h'), hmk]
    · have h' := (InfinitePlace.embedding_mk_eq σ).resolve_left fun h' ↦ h h'.symm
      rw [hneg σ h, hpos _ (by rw [hmk]; exact h'.symm), hmk, Complex.conj_conj]
  · by_cases h : σ = (InfinitePlace.mk σ).embedding
    · rw [hpos σ h]
      have := h1 (InfinitePlace.mk σ)
      rwa [← h] at this
    · rw [hdet σ h, RCLike.norm_conj]
      refine (h1 _).trans_eq (prod_congr rfl fun i _ ↦ ?_)
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      simp [wMat, hconj σ h (a i j)]
  · by_cases h : σ = (InfinitePlace.mk σ).embedding
    · rw [hpos σ h]
      have := h2 (InfinitePlace.mk σ)
      rwa [← h] at this
    · rw [hdet σ h]
      exact (map_ne_zero _).mpr (h2 _)
  · by_cases h : σ = (InfinitePlace.mk σ).embedding
    · rw [hpos σ h]
      have := h3 (InfinitePlace.mk σ) p hp
      rwa [← h] at this
    · rw [hneg σ h]
      have h0 := h3 (InfinitePlace.mk σ) p hp
      have e1 : ∀ j, σ (p j) / (q j : ℂ) =
          conj ((InfinitePlace.mk σ).embedding (p j) / (q j : ℂ)) := fun j ↦ by
        rw [hconj σ h, map_div₀, Complex.conj_ofReal]
      simp only [e1, ← map_mul, ← map_sum, RCLike.norm_conj]
      exact h0

end Family

end Matveev.SiegelBV
