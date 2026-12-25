module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# The discriminant of a number field and the heights of its generators

If `K = ℚ(α₁, …, αₙ)` has degree `D`, and `a ≥ D h(α_j)` for all `j`, then

`log |Δ_K| ≤ D log D + 2(D − 1) a`   (`log_discr_le`).

This is [M] Lemma 14.1, quoted there from [1] (Matveev 1998), Lemma 6.2. [M] says that Yu states it with
reference to a letter of Masser to Wüstholz (1990). The proof below was worked out without access to
[1]. *Added 2026-11-30:* [1], read since, has essentially the same proof (monomials, Hadamard's
inequality, an ideal), with the exponents `D_j − 1` from the tower of the fields `ℚ(α₁, …, α_j)`. So no
novelty is claimed. A related inequality between discriminants and heights is in
J. H. Silverman, *Lower bounds for height functions*, Duke Math. J. **51** (1984), 395–403 (named
from memory; we did not consult it).

* `exists_monomials`: some `e : ι → ℕ` with `Σ e_j ≤ D − 1` has the property that the monomials
  `α^f`, `f ≤ e`, span `K`. Start with `e = 0` and raise one exponent at a time. If the span `W`
  of the monomials is not `K`, then `α_j W ⊄ W` for some `j`, so raising `e_j` by one raises the
  dimension. Choose a basis `ω` of `K` among these monomials.
* For each `j` there is `n_j ≥ 1` with `a_j = n_j α_j` integral and `N((n_j, a_j)) = n_j^{D−1}`
  (Mathlib); then `n_j` is the finite part of the height of `α_j`. With `N = ∏ n_j^{e_j}` and
  `I = ∏ (n_j, a_j)^{e_j}`, the `N ω_i` lie in `I`, and `N(I) = N^{D−1}`. So
  `|Δ_K| N^{2(D−1)} ≤ |det σ(N ω)|² = N^{2D} |det σ(ω)|²` (`discr_mul_absNorm_sq_le`).
* Hadamard's inequality (`norm_det_sq_le`) bounds `|det σ(ω)|²` by
  `D^D ∏_σ ∏_j max(1, |σ α_j|)^{2e_j}`. Altogether `|Δ_K| ≤ D^D ∏_j H(α_j)^{2e_j}`.
-/

@[expose] public section

open NumberField Module Matrix Finset

namespace Matveev.DiscHeight

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The product of `n` nonnegative reals with sum at most `n²` is at most `n^n`. -/
lemma prod_le_card_pow (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i ≤ (Fintype.card κ : ℝ) ^ 2) :
    ∏ i, z i ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := Real.geom_mean_le_arith_mean univ (fun _ : κ ↦ (1 : ℝ)) z (fun _ _ ↦ zero_le_one)
    (by simpa using hn) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  have h2 : (∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹) ≤ Fintype.card κ := by
    refine h1.trans ?_
    rw [div_le_iff₀ hn, ← sq]
    exact hs
  calc ∏ i, z i = ((∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹)) ^ Fintype.card κ :=
        (Real.rpow_inv_natCast_pow hP Fintype.card_ne_zero).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h2 _

open scoped ComplexOrder in
/-- **Hadamard's inequality** for a matrix with entries of absolute value at most `1`. -/
lemma norm_det_sq_le_one (B : Matrix κ κ ℂ) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖B.det‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
  have hG := posSemidef_self_mul_conjTranspose B
  have hdet : (B * Bᴴ).det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htr : (B * Bᴴ).trace = ((∑ i, ∑ j, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h1 : ‖B.det‖ ^ 2 = ∏ i, hG.1.eigenvalues i := by
    have h := hG.1.det_eq_prod_eigenvalues
    rw [hdet] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  have h2 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = ∑ i, hG.1.eigenvalues i := by
    have h := hG.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  rw [h1]
  refine prod_le_card_pow _ hG.eigenvalues_nonneg ?_
  rw [← h2]
  calc ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ ∑ _i : κ, ∑ _j : κ, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        exact pow_le_one₀ (norm_nonneg _) (hB i j)
    _ = _ := by simp [sq]

/-- **Hadamard's inequality**, for a matrix whose row `i` has entries of absolute value at most
`c_i`. -/
lemma norm_det_sq_le (A : Matrix κ κ ℂ) (c : κ → ℝ) (hc : ∀ i, 0 < c i)
    (hA : ∀ i j, ‖A i j‖ ≤ c i) :
    ‖A.det‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ * (∏ i, c i) ^ 2 := by
  set B : Matrix κ κ ℂ := of fun i j ↦ ((c i)⁻¹ : ℂ) * A i j with hBdef
  have hAB : A = of fun i j ↦ (c i : ℂ) * B i j := by
    ext i j
    have : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
    simp [hBdef, this]
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := fun i j ↦ by
    rw [hBdef, of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hc i), inv_mul_le_iff₀ (hc i), mul_one]
    exact hA i j
  have hP : 0 ≤ ∏ i, c i := prod_nonneg fun i _ ↦ (hc i).le
  have hdet : ‖A.det‖ = (∏ i, c i) * ‖B.det‖ := by
    rw [hAB, det_mul_column, norm_mul, norm_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc i)]
  rw [hdet, mul_pow, mul_comm]
  gcongr
  exact norm_det_sq_le_one B hB

end Hadamard

section Monomials

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] (α : ι → K)

/-- The monomial `α^f`. -/
def mon (f : ι → ℕ) : K := ∏ j, α j ^ f j

/-- The span of the monomials `α^f`, `f ≤ e`. -/
def monSpan (e : ι → ℕ) : Submodule ℚ K := Submodule.span ℚ (mon α '' {f | f ≤ e})

omit [NumberField K] in
lemma mon_zero : mon α 0 = 1 := by simp [mon]

omit [NumberField K] in
lemma mon_add_single [DecidableEq ι] (f : ι → ℕ) (j : ι) :
    mon α (f + Pi.single j 1) = α j * mon α f := by
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

lemma one_mem_monSpan (e : ι → ℕ) : (1 : K) ∈ monSpan α e :=
  Submodule.subset_span ⟨0, fun _ ↦ Nat.zero_le _, mon_zero α⟩

omit [Fintype ι] in
/-- A subspace containing `1` and stable under all `α_j` is the whole field. -/
lemma eq_top_of_stable (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) (W : Submodule ℚ K)
    (h1 : (1 : K) ∈ W) (hst : ∀ j, ∀ x ∈ W, α j * x ∈ W) : W = ⊤ := by
  have hadj : Algebra.adjoin ℚ (Set.range α) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, hK, IntermediateField.top_toSubalgebra]
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Algebra.adjoin ℚ (Set.range α) := by rw [hadj]; trivial
  have key : ∀ x ∈ W, y * x ∈ W := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hst j
    | algebraMap r =>
      intro x hx
      rw [← Algebra.smul_def]
      exact W.smul_mem r hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [add_mul]
      exact W.add_mem (hy trivial x hx) (hz trivial x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [mul_assoc]
      exact hy trivial _ (hz trivial x hx)
  simpa using key 1 h1

/-- There are exponents `e` with `Σ e_j ≤ k` such that the monomials `α^f`, `f ≤ e`, span a space
of dimension at least `k + 1`, for every `k < [K : ℚ]`. -/
lemma exists_monSpan_finrank (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) (k : ℕ)
    (hk : k + 1 ≤ finrank ℚ K) :
    ∃ e : ι → ℕ, ∑ j, e j ≤ k ∧ k + 1 ≤ finrank ℚ (monSpan α e) := by
  classical
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    have : monSpan α 0 ≠ ⊥ := fun h ↦ by
      have := one_mem_monSpan α 0
      rw [h, Submodule.mem_bot] at this
      exact one_ne_zero this
    have := Submodule.one_le_finrank_iff.mpr this
    omega
  | succ k ih =>
    obtain ⟨e, he, hfe⟩ := ih (by omega)
    by_cases hbig : k + 1 + 1 ≤ finrank ℚ (monSpan α e)
    · exact ⟨e, by omega, hbig⟩
    have hne : monSpan α e ≠ ⊤ := fun h ↦ by
      rw [h, finrank_top] at hbig
      omega
    obtain ⟨j, x, hx, hjx⟩ : ∃ j, ∃ x ∈ monSpan α e, α j * x ∉ monSpan α e := by
      by_contra! hcon
      exact hne (eq_top_of_stable α hK _ (one_mem_monSpan α e) hcon)
    obtain ⟨e', he'⟩ : ∃ e' : ι → ℕ, e' = e + Pi.single j 1 := ⟨_, rfl⟩
    have hsum : ∑ i, e' i = ∑ i, e i + 1 := by
      rw [he']
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
    have hup : ∀ f : ι → ℕ, f ≤ e → f + Pi.single j 1 ≤ e' := fun f hf i ↦ by
      rw [he']
      exact Nat.add_le_add_right (hf i) _
    have hle : monSpan α e ≤ monSpan α e' := by
      refine Submodule.span_mono (Set.image_mono fun f hf i ↦ ?_)
      rw [he']
      exact (hf i).trans (Nat.le_add_right _ _)
    have hmul : monSpan α e ≤ (monSpan α e').comap (LinearMap.mulLeft ℚ (α j)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← mon_add_single]
      exact Submodule.subset_span ⟨_, hup f hf, rfl⟩
    have hlt : monSpan α e < monSpan α e' :=
      lt_of_le_of_ne hle fun h ↦ hjx (h ▸ hmul hx)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact ⟨e', by omega, by omega⟩

/-- There is a basis of `K` made of monomials `α^f` with `f ≤ e`, `Σ e_j ≤ D − 1`. -/
lemma exists_monomials (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    ∃ e : ι → ℕ, ∑ j, e j ≤ finrank ℚ K - 1 ∧
      ∃ f : (K →+* ℂ) → ι → ℕ, (∀ σ, f σ ≤ e) ∧ LinearIndependent ℚ fun σ ↦ mon α (f σ) := by
  have hD : 0 < finrank ℚ K := finrank_pos
  obtain ⟨e, he, hfe⟩ := exists_monSpan_finrank α hK (finrank ℚ K - 1) (by omega)
  refine ⟨e, he, ?_⟩
  have htop : monSpan α e = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℚ
    (fun f : {f : ι → ℕ // f ≤ e} ↦ mon α f.1)
  have hsp' : ⊤ ≤ Submodule.span ℚ (Set.range ((fun f : {f : ι → ℕ // f ≤ e} ↦ mon α f.1) ∘ a)) := by
    rw [hsp, ← htop, monSpan]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  let b := Basis.mk hli hsp'
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card (K →+* ℂ) = Fintype.card κ := by
    rw [Embeddings.card, finrank_eq_card_basis b]
  let ε : (K →+* ℂ) ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨fun σ ↦ (a (ε σ)).1, fun σ ↦ (a (ε σ)).2, ?_⟩
  exact hli.comp ε ε.injective

end Monomials

section Discr

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The matrix `σ(w_τ)`. -/
noncomputable def emb (w : (K →+* ℂ) → K) : Matrix (K →+* ℂ) (K →+* ℂ) ℂ :=
  of fun σ τ ↦ σ (w τ)

lemma emb_sum (b : (K →+* ℂ) → K) (M : Matrix (K →+* ℂ) (K →+* ℂ) ℤ) :
    emb (fun τ ↦ ∑ ρ, (M ρ τ : K) * b ρ) = emb b * M.map (fun z ↦ (z : ℂ)) := by
  ext σ τ
  simp [emb, Matrix.mul_apply, mul_comm]

open scoped Classical in
/-- If the `w_τ` lie in the ideal `I`, then `|Δ_K| N(I)² ≤ |det σ(w_τ)|²`, unless the determinant
is `0`. -/
lemma discr_mul_absNorm_sq_le (I : Ideal (𝓞 K)) (w : (K →+* ℂ) → 𝓞 K) (hw : ∀ τ, w τ ∈ I)
    (hdet : (emb fun τ ↦ (w τ : K)).det ≠ 0) :
    |(discr K : ℝ)| * (Ideal.absNorm I : ℝ) ^ 2 ≤ ‖(emb fun τ ↦ (w τ : K)).det‖ ^ 2 := by
  have hI : I ≠ ⊥ := by
    rintro rfl
    apply hdet
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    refine det_eq_zero_of_column_eq_zero τ fun σ ↦ ?_
    have : w τ = 0 := by simpa using hw τ
    simp [emb, this]
  let b : Basis (K →+* ℂ) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  let bI : Basis (K →+* ℂ) ℤ I := Ideal.selfBasis b I hI
  let P : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := b.toMatrix ((↑) ∘ bI)
  let M : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := bI.toMatrix fun τ ↦ ⟨w τ, hw τ⟩
  have h1 : (emb fun τ ↦ (w τ : K)) = emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) * M.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := bI.sum_repr ⟨w τ, hw τ⟩
    have h' := congrArg (fun x : I ↦ ((x : 𝓞 K) : K)) h
    simp only [Submodule.coe_sum, map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [M, Basis.toMatrix_apply]
  have h2 : emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) = emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) * P.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := b.sum_repr (bI τ : 𝓞 K)
    have h' := congrArg (fun x : 𝓞 K ↦ (x : K)) h
    simp only [map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [P, Basis.toMatrix_apply]
  have h3 : ‖(emb (fun ρ ↦ ((b ρ : 𝓞 K) : K))).det‖ ^ 2 = |(discr K : ℝ)| := by
    have h := discr_eq_basisMatrix_det_sq K
    have hB : emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) = (basisMatrix K)ᵀ := by
      ext σ τ
      simp [emb, b]
    rw [hB, det_transpose, ← norm_pow, ← h, Complex.norm_intCast]
  have hcast : ∀ Q : Matrix (K →+* ℂ) (K →+* ℂ) ℤ,
      (Q.map (fun z ↦ (z : ℂ))).det = ((Q.det : ℤ) : ℂ) := fun Q ↦
    (Int.cast_det (R := ℂ) Q).symm
  have hP : ‖((P.det : ℤ) : ℂ)‖ = Ideal.absNorm I := by
    have h := Ideal.natAbs_det_basis_change b I bI
    rw [← h, Complex.norm_intCast, Basis.det_apply, Nat.cast_natAbs, Int.cast_abs]
  rw [h1, h2, det_mul, det_mul, hcast, hcast] at hdet ⊢
  have hM0 : M.det ≠ 0 := fun h ↦ hdet (by simp [h])
  have hM : (1 : ℝ) ≤ ‖((M.det : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hM0
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h3, hP]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)

end Discr

section Main

variable {K : Type*} [Field K] [NumberField K]

/-- The infinite part of the height as a product over the embeddings. -/
lemma prod_infinitePlace_eq (x : K) :
    ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult = ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
  classical
  rw [← prod_fiberwise univ InfinitePlace.mk (fun σ : K →+* ℂ ↦ max ‖σ x‖ 1)]
  refine prod_congr rfl fun v _ ↦ ?_
  have h : ∀ σ ∈ univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = v),
      max ‖σ x‖ 1 = max (v x) 1 := fun σ hσ ↦ by
    rw [← (mem_filter.mp hσ).2, InfinitePlace.apply]
  rw [prod_congr rfl h, prod_const, InfinitePlace.card_filter_mk_eq]

open Height in
/-- If `n x = a` is integral and `N((n, a)) = n^{D−1}`, then `n` is the finite part of the height
of `x`. -/
lemma mulHeight₁_eq_mul (x : K) {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a)
    (hN : (Ideal.span {(n : 𝓞 K), a}).absNorm = n ^ (finrank ℚ K - 1)) :
    mulHeight₁ x = n * ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set t : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with ht
  have hx : x = (a : K) / n := by rw [← ha]; field_simp
  have eK : ![(a : K), (n : K)] = fun i ↦ (t i : K) := by
    funext i; fin_cases i <;> simp [t]
  have h0K : (fun i ↦ (t i : K)) ≠ 0 := fun h ↦ hnK (by simpa [t] using congrFun h 1)
  have hf := absNorm_mul_finprod_finitePlace_eq_one (x := t) (fun h ↦ h0K (by
    funext i; simp [h]))
  have hspan : Ideal.span (Set.range t) = Ideal.span {(n : 𝓞 K), a} := by
    rw [ht, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Set.pair_comm]
  rw [hspan, hN] at hf
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v (t i : K) = ((n : ℝ) ^ (finrank ℚ K - 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hf)
  have hinf : ∏ v : InfinitePlace K, (⨆ i, v (t i : K)) ^ v.mult =
      (n : ℝ) ^ finrank ℚ K * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq (K := K), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [← mul_pow]
    congr 1
    have hvn : v (n : K) = n := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hs : (⨆ i, v (t i : K)) = max (v (a : K)) (v (n : K)) := by
      rw [← Finset.sup'_univ_eq_ciSup]
      simp [t, Fin.univ_succ, Finset.sup'_insert]
    rw [hs, ← ha, map_mul, hvn, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_one]
  have hD : 0 < finrank ℚ K := finrank_pos
  rw [← prod_infinitePlace_eq]
  nth_rewrite 1 [hx]
  rw [mulHeight₁_div_eq_mulHeight, eK, NumberField.mulHeight_eq h0K, hfin, hinf]
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ K = d + 1 := ⟨finrank ℚ K - 1, by omega⟩
  rw [hd, Nat.add_sub_cancel, pow_succ]
  field_simp

open scoped Classical in
/-- The determinant of the embeddings of a basis is not zero. -/
lemma det_emb_ne_zero (w : (K →+* ℂ) → K) (hw : LinearIndependent ℚ w) : (emb w).det ≠ 0 := by
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let b := basisOfLinearIndependentOfCardEqFinrank hw hcard
  have hb : (b : (K →+* ℂ) → K) = w := coe_basisOfLinearIndependentOfCardEqFinrank hw hcard
  have h1 := Algebra.discr_not_zero_of_basis ℚ b
  have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ w
    (RingHom.equivRatAlgHom K ℂ)
  have h3 : Algebra.embeddingsMatrixReindex ℚ ℂ w (RingHom.equivRatAlgHom K ℂ) = (emb w)ᵀ := by
    ext σ τ
    simp [Algebra.embeddingsMatrixReindex, emb]
  rw [hb] at h1
  rw [h3, det_transpose] at h2
  intro h
  rw [h, zero_pow two_ne_zero] at h2
  exact h1 ((map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp h2)

variable {ι : Type*} [Fintype ι] (α : ι → K)

open Height in
/-- `|Δ_K| ≤ D^D ∏_j H(α_j)^{2e_j}` with `Σ e_j ≤ D − 1`. -/
theorem exists_discr_le (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    ∃ e : ι → ℕ, ∑ j, e j ≤ finrank ℚ K - 1 ∧
      |(discr K : ℝ)| ≤
        (finrank ℚ K : ℝ) ^ finrank ℚ K * (∏ j, mulHeight₁ (α j) ^ e j) ^ 2 := by
  classical
  obtain ⟨e, he, f, hf, hli⟩ := exists_monomials α hK
  refine ⟨e, he, ?_⟩
  choose n hn a ha hN using fun j ↦
    exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (α j)
  set D := finrank ℚ K with hDdef
  have hD : 0 < D := finrank_pos
  have hcard : Fintype.card (K →+* ℂ) = D := Embeddings.card K ℂ
  set N : ℕ := ∏ j, n j ^ e j with hNdef
  have hN0 : N ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hn j)
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  -- the ideal and the integral multiples of the monomials
  set I : Ideal (𝓞 K) := ∏ j, Ideal.span {(n j : 𝓞 K), a j} ^ e j with hI
  have hIN : I.absNorm = N ^ (D - 1) := by
    rw [hI, map_prod, hNdef, ← prod_pow]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, hN, ← pow_mul, ← pow_mul, mul_comm]
  set w : (K →+* ℂ) → 𝓞 K := fun τ ↦ ∏ j, ((n j : 𝓞 K) ^ (e j - f τ j) * a j ^ f τ j) with hw
  have hwI : ∀ τ, w τ ∈ I := fun τ ↦ by
    refine Ideal.prod_mem_prod fun j _ ↦ ?_
    have h1 : (n j : 𝓞 K) ∈ Ideal.span {(n j : 𝓞 K), a j} := Ideal.subset_span (by simp)
    have h2 : a j ∈ Ideal.span {(n j : 𝓞 K), a j} := Ideal.subset_span (by simp)
    have h3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h1 (e j - f τ j))
      (Ideal.pow_mem_pow h2 (f τ j))
    rwa [← pow_add, Nat.sub_add_cancel (hf τ j)] at h3
  have hwK : ∀ τ, (w τ : K) = (N : K) * mon α (f τ) := fun τ ↦ by
    rw [hw, hNdef, mon]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    refine (congrArg (fun z : K ↦ (n j : K) ^ (e j - f τ j) * z ^ f τ j) (ha j).symm).trans ?_
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hf τ j)]
  have hEw : (emb fun τ ↦ (w τ : K)) = (N : ℂ) • emb fun τ ↦ mon α (f τ) := by
    ext σ τ
    simp [emb, hwK]
  have hdet0 : (emb fun τ ↦ mon α (f τ)).det ≠ 0 := det_emb_ne_zero _ hli
  have hdet : (emb fun τ ↦ (w τ : K)).det = (N : ℂ) ^ D * (emb fun τ ↦ mon α (f τ)).det := by
    rw [hEw, det_smul, hcard]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have h1 := discr_mul_absNorm_sq_le I w hwI (by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hNC) hdet0)
  rw [hdet, hIN, norm_mul, norm_pow, Complex.norm_natCast] at h1
  -- Hadamard
  set c : (K →+* ℂ) → ℝ := fun σ ↦ ∏ j, max ‖σ (α j)‖ 1 ^ e j with hc
  have hc0 : ∀ σ, 0 < c σ := fun σ ↦ prod_pos fun j _ ↦ by positivity
  have h2 := norm_det_sq_le (emb fun τ ↦ mon α (f τ)) c hc0 (fun σ τ ↦ by
    simp only [emb, of_apply, mon, map_prod, map_pow, norm_prod, norm_pow, hc]
    gcongr with j _
    calc ‖σ (α j)‖ ^ f τ j ≤ max ‖σ (α j)‖ 1 ^ f τ j := by gcongr; exact le_max_left _ _
      _ ≤ max ‖σ (α j)‖ 1 ^ e j := pow_le_pow_right₀ (le_max_right _ _) (hf τ j))
  rw [hcard] at h2
  -- assemble
  have h3 : |(discr K : ℝ)| ≤ (N : ℝ) ^ 2 * ‖(emb fun τ ↦ mon α (f τ)).det‖ ^ 2 := by
    have hpow : ((N : ℝ) ^ D) = (N : ℝ) ^ (D - 1) * N := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    push_cast at h1
    rw [hpow] at h1
    have hpos : (0 : ℝ) < ((N : ℝ) ^ (D - 1)) ^ 2 := by positivity
    refine le_of_mul_le_mul_right (h1.trans_eq ?_) hpos
    ring
  have h4 : ∏ j, mulHeight₁ (α j) ^ e j = N * ∏ σ, c σ := by
    rw [hc, prod_comm, hNdef]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [mulHeight₁_eq_mul (α j) (hn j) (ha j) (hN j), mul_pow, prod_pow]
  rw [h4]
  calc |(discr K : ℝ)| ≤ (N : ℝ) ^ 2 * ‖(emb fun τ ↦ mon α (f τ)).det‖ ^ 2 := h3
    _ ≤ (N : ℝ) ^ 2 * ((D : ℝ) ^ D * (∏ σ, c σ) ^ 2) := by gcongr
    _ = _ := by ring

open Height in
/-- `log |Δ_K| ≤ D log D + 2(D − 1) a`, if `K = ℚ(α)` and `a ≥ D h(α_j)` for all `j`. -/
theorem log_discr_le (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) {a : ℝ}
    (ha : ∀ j, logHeight₁ (α j) ≤ a) :
    Real.log |(discr K : ℝ)| ≤
      finrank ℚ K * Real.log (finrank ℚ K) + 2 * ((finrank ℚ K : ℝ) - 1) * a := by
  obtain ⟨e, he, hle⟩ := exists_discr_le α hK
  have hD : 0 < finrank ℚ K := finrank_pos
  have hD0 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hD
  have hH : ∀ j, 0 < mulHeight₁ (α j) := fun j ↦ mulHeight₁_pos (α j)
  have hP : 0 < ∏ j, mulHeight₁ (α j) ^ e j := prod_pos fun j _ ↦ pow_pos (hH j) _
  have hd0 : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h1 := Real.log_le_log hd0 hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod fun j _ ↦ (pow_pos (hH j) _).ne'] at h1
  have h2 : ∑ j, Real.log (mulHeight₁ (α j) ^ e j) ≤ (∑ j, (e j : ℝ)) * a := by
    rw [sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (ha j) (Nat.cast_nonneg _)
  have h3 : (∑ j, (e j : ℝ)) * a ≤ ((finrank ℚ K : ℝ) - 1) * a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨j⟩⟩
    · have hone : finrank ℚ K = 1 := by
        rw [Set.range_eq_empty, IntermediateField.adjoin_empty] at hK
        exact IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hK
      simp [hone]
    · have ha0 : 0 ≤ a := (zero_le_logHeight₁ (x := α j)).trans (ha j)
      refine mul_le_mul_of_nonneg_right ?_ ha0
      have h5 : ((∑ j, e j : ℕ) : ℝ) ≤ ((finrank ℚ K - 1 : ℕ) : ℝ) := by exact_mod_cast he
      rw [Nat.cast_sub hD] at h5
      push_cast at h5
      exact h5
  push_cast at h1
  linarith

end Main

end Matveev.DiscHeight
