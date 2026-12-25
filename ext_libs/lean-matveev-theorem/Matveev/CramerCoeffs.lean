module

public import Matveev.Cramer
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Small coefficients of a dependence `m₀ b = Σ m_i Z_i` ([M] Lemma 4.4)

Blueprint M6c1 (Lemma 7.1). Let `Z₁, …, Z_r ∈ ℤ^ι` be independent, `b ∈ ℤ^ι` with `b_{j₀} ≠ 0`,
and `m₀ b = Σ m_i Z_i` for some `m₀ ≠ 0`. With weights `A_j > 0`, sum-norms
`‖Z_i‖_A = Σ_j |Z_{i,j}| A_j ≤ X_i` and `|b_j| A_j ≤ X_b`, there is such a dependence
`c₀ b = Σ c_i Z_i` (`c₀ ≠ 0`) and a set `J ∋ j₀` of `r` coordinates with

* `|c₀| ∏_{j ∈ J} A_j ≤ ∏ X_i`;
* `|c_i| X_i ∏_{j ∈ J} A_j ≤ r X_b ∏ X_i`.

This is [M]'s Lemma 4.4 (sum-norm form). The proof is Cramer's rule on an invertible `r × r`
minor whose rows include `j₀`. The determinant bound with column sums
(`abs_det_mul_prod_le_colsum`) loses no factorial.
-/

@[expose] public section

open Finset

namespace Matveev

/-- A common denominator for finitely many rationals. -/
lemma exists_common_den {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ p : ι → ℤ, ∀ j, (p j : ℚ) = q j * N := by
  classical
  refine ⟨∏ j, (q j).den, prod_pos fun j _ ↦ (q j).den_pos,
    fun j ↦ (q j).num * ∏ i ∈ univ.erase j, ((q i).den : ℤ), fun j ↦ ?_⟩
  rw [← mul_prod_erase univ (fun i ↦ (q i).den) (mem_univ j)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- The Leibniz bound with weighted column sums: `|det N| ∏ u ≤ ∏_i Σ_k |N k i| u_k`. -/
lemma abs_det_mul_prod_le_colsum {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m m ℝ)
    (u : m → ℝ) (hu : ∀ k, 0 ≤ u k) :
    |N.det| * ∏ k, u k ≤ ∏ i, ∑ k, |N k i| * u k := by
  have hσ : ∀ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ k, u k =
      ∏ i, |N (σ i) i| * u (σ i) := by
    intro σ
    have hs : |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| = |∏ i, N (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, ← Equiv.prod_comp σ u, abs_prod, ← prod_mul_distrib]
  have hnn : ∀ f : m → m, 0 ≤ ∏ i, |N (f i) i| * u (f i) := fun f ↦
    prod_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hu _)
  rw [Matrix.det_apply, prod_univ_sum, Fintype.piFinset_univ]
  calc |∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i, N (σ i) i| * ∏ k, u k
      ≤ (∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)|) * ∏ k, u k :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (prod_nonneg fun k _ ↦ hu k)
    _ = ∑ σ : Equiv.Perm m, ∏ i, |N (σ i) i| * u (σ i) := by
        rw [sum_mul]; exact sum_congr rfl fun σ _ ↦ hσ σ
    _ = ∑ f ∈ univ.map ⟨fun σ : Equiv.Perm m ↦ (σ : m → m), DFunLike.coe_injective⟩,
          ∏ i, |N (f i) i| * u (f i) := by rw [sum_map]; rfl
    _ ≤ ∑ f : m → m, ∏ i, |N (f i) i| * u (f i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ ↦ hnn f

/-- Integer vectors that are independent over `ℤ` are independent over `ℚ`. -/
lemma linearIndependent_rat_of_int {ι κ : Type*} [Fintype κ] (Z : κ → ι → ℤ)
    (hZ : LinearIndependent ℤ Z) : LinearIndependent ℚ (fun i j ↦ (Z i j : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨N, hN, p, hp⟩ := exists_common_den g
  have hpz : ∑ i, p i • Z i = 0 := by
    funext j
    have := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    have h2 : ((∑ i, p i * Z i j : ℤ) : ℚ) = (∑ i, g i * (Z i j : ℚ)) * N := by
      push_cast; rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by rw [hp i]; ring
    rw [this, zero_mul] at h2
    exact_mod_cast h2
  have := Fintype.linearIndependent_iff.mp hZ p hpz i
  have h3 := hp i
  rw [this, Int.cast_zero] at h3
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  exact (mul_eq_zero.mp h3.symm).resolve_right hN'

set_option maxHeartbeats 400000 in
-- one long linear-algebra argument
/-- **Small coefficients of a dependence** ([M] Lemma 4.4, sum-norm form; see the module
docstring). -/
theorem cramer_coeffs {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (Z : Fin r → ι → ℤ)
    (hZ : LinearIndependent ℤ Z) (b : ι → ℤ) (m₀ : ℤ) (m : Fin r → ℤ) (hm₀ : m₀ ≠ 0)
    (hrel : m₀ • b = ∑ i, m i • Z i) (j₀ : ι) (hb : b j₀ ≠ 0)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) (X : Fin r → ℝ) (hX : ∀ i, ∑ j, |(Z i j : ℝ)| * A j ≤ X i)
    (Xb : ℝ) (hXb : ∀ j, |(b j : ℝ)| * A j ≤ Xb) :
    ∃ (J : Finset ι) (c₀ : ℤ) (c : Fin r → ℤ), j₀ ∈ J ∧ J.card = r ∧ c₀ ≠ 0 ∧
      c₀ • b = ∑ i, c i • Z i ∧ |(c₀ : ℝ)| * ∏ j ∈ J, A j ≤ ∏ i, X i ∧
      ∀ i, |(c i : ℝ)| * X i * ∏ j ∈ J, A j ≤ r * Xb * ∏ i, X i := by
  classical
  -- the rows, over `ℚ`, span `ℚ^r`
  let v : ι → (Fin r → ℚ) := fun j i ↦ (Z i j : ℚ)
  have hZq := linearIndependent_rat_of_int Z hZ
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hfv : ∀ j, f (v j) = 0 := fun j ↦ hle (Submodule.subset_span ⟨j, rfl⟩)
    let y : Fin r → ℚ := fun i ↦ f (fun j ↦ if i = j then 1 else 0)
    have hfy : ∀ w : Fin r → ℚ, f w = ∑ i, w i * y i := by
      intro w; rw [LinearMap.pi_apply_eq_sum_univ f w]; simp [y]
    have hy : ∑ i, y i • (fun j ↦ (Z i j : ℚ)) = 0 := by
      funext j
      have := hfv j
      rw [hfy] at this
      simpa [v, mul_comm] using this
    have hy0 := Fintype.linearIndependent_iff.mp hZq y hy
    apply hf0
    refine LinearMap.ext fun w ↦ ?_
    rw [hfy]
    simp [hy0]
  -- the row `j₀` is nonzero
  have hrelj : ∀ j, m₀ * b j = ∑ i, m i * Z i j := by
    intro j
    have := congrFun hrel j
    simpa [Finset.sum_apply] using this
  have hv0 : v j₀ ≠ 0 := by
    intro h
    have hz : ∀ i, Z i j₀ = 0 := fun i ↦ by
      have := congrFun h i; simpa [v] using this
    have := hrelj j₀
    simp only [hz, mul_zero, sum_const_zero] at this
    exact mul_ne_zero hm₀ hb this
  -- a basis of rows containing `j₀`
  obtain ⟨b₁, -, hj₀b, hsp, hind⟩ := exists_linearIndepOn_extension
    (LinearIndepOn.singleton (R := ℚ) hv0) (Set.subset_univ {j₀})
  set J : Finset ι := b₁.toFinset with hJdef
  have hJcoe : (J : Set ι) = b₁ := Set.coe_toFinset b₁
  have hj₀J : j₀ ∈ J := by rw [Set.mem_toFinset]; exact hj₀b rfl
  have hindJ : LinearIndependent ℚ (fun j : J ↦ v j) := by rw [← hJcoe] at hind; exact hind
  have hrangeJ : Set.range (fun j : J ↦ v j) = v '' (J : Set ι) := by ext x; simp
  have hJspan : Submodule.span ℚ (Set.range (fun j : J ↦ v j)) = ⊤ := by
    rw [hrangeJ, hJcoe, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hsp ⟨j, Set.mem_univ _, rfl⟩
  have hcard : J.card = r := by
    have := finrank_span_eq_card hindJ
    rw [hJspan, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at this
    exact this.symm
  -- the square minor on the rows `J`
  let e : Fin r ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
  let N : Matrix (Fin r) (Fin r) ℤ := fun k i ↦ Z i (e k)
  have hNdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hrow : LinearIndependent ℚ (fun k ↦ v (e k)) := hindJ.comp e e.injective
    have hsum : ∑ k, (y k : ℚ) • v (e k) = 0 := by
      funext i
      have := congrFun hy i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, N] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v]
      exact_mod_cast this
    have := Fintype.linearIndependent_iff.mp hrow (fun k ↦ (y k : ℚ)) hsum
    apply hy0
    funext k
    exact_mod_cast this k
  -- Cramer
  let bJ : Fin r → ℤ := fun k ↦ b (e k)
  let c : Fin r → ℤ := N.cramer bJ
  have hc : Matrix.mulVec N c = N.det • bJ := Matrix.mulVec_cramer N bJ
  -- the full dependence
  have hw : Matrix.mulVec N (m₀ • c - N.det • m) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hc]
    funext k
    have h1 := hrelj (e k)
    have h2 : (Matrix.mulVec N m) k = ∑ i, m i * Z i (e k) := by
      simp only [Matrix.mulVec, dotProduct, N]; exact sum_congr rfl fun i _ ↦ by ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, ← h1, bJ]
    ring
  have hw0 : m₀ • c - N.det • m = 0 := by
    by_contra hne
    exact hNdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hw⟩)
  have hmc : ∀ i, m₀ * c i = N.det * m i := by
    intro i; have := congrFun hw0 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this; linarith
  have hrel' : N.det • b = ∑ i, c i • Z i := by
    funext j
    apply mul_left_cancel₀ hm₀
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    calc m₀ * (N.det * b j) = N.det * (m₀ * b j) := by ring
      _ = N.det * ∑ i, m i * Z i j := by rw [hrelj j]
      _ = ∑ i, (N.det * m i) * Z i j := by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, (m₀ * c i) * Z i j := sum_congr rfl fun i _ ↦ by rw [hmc i]
      _ = m₀ * ∑ i, c i * Z i j := by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  -- the bounds
  have hprodJ : ∏ k, A (e k) = ∏ j ∈ J, A j := by
    rw [Equiv.prod_comp e (fun j : J ↦ A j)]; exact prod_coe_sort J A
  have hsumJ : ∀ g : ι → ℝ, (∀ j, 0 ≤ g j) → ∑ k, g (e k) ≤ ∑ j, g j := by
    intro g hg
    rw [Equiv.sum_comp e (fun j : J ↦ g j), sum_coe_sort J g]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ J) fun j _ _ ↦ hg j
  have hAe : ∀ k, 0 ≤ A (e k) := fun k ↦ (hA _).le
  set F : Fin r → ℝ := fun i ↦ ∑ k, |((N k i : ℤ) : ℝ)| * A (e k) with hF
  have hF0 : ∀ i, 0 ≤ F i := fun i ↦ sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hAe k)
  have hFX : ∀ i, F i ≤ X i := fun i ↦
    (hsumJ (fun j ↦ |(Z i j : ℝ)| * A j) fun j ↦ mul_nonneg (abs_nonneg _) (hA j).le).trans (hX i)
  have hX0 : ∀ i, 0 ≤ X i := fun i ↦ (hF0 i).trans (hFX i)
  have hdetR : ∀ M : Matrix (Fin r) (Fin r) ℤ,
      |(M.det : ℝ)| * ∏ k, A (e k) ≤ ∏ i, ∑ k, |((M k i : ℤ) : ℝ)| * A (e k) := by
    intro M
    have := abs_det_mul_prod_le_colsum ((Int.castRingHom ℝ).mapMatrix M) (fun k ↦ A (e k)) hAe
    rw [← RingHom.map_det] at this
    simpa using this
  refine ⟨J, N.det, c, hj₀J, hcard, hNdet, hrel', ?_, ?_⟩
  · rw [← hprodJ]
    exact (hdetR N).trans (prod_le_prod₀ (fun i _ ↦ hF0 i) fun i _ ↦ hFX i)
  · intro i
    have hS : ∑ k, |((bJ k : ℤ) : ℝ)| * A (e k) ≤ r * Xb := by
      calc ∑ k, |((bJ k : ℤ) : ℝ)| * A (e k) ≤ ∑ _k : Fin r, Xb := sum_le_sum fun k _ ↦ hXb _
        _ = r * Xb := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hupd : (fun i' ↦ ∑ k, |(((N.updateCol i bJ) k i' : ℤ) : ℝ)| * A (e k)) =
        Function.update F i (∑ k, |((bJ k : ℤ) : ℝ)| * A (e k)) := by
      funext i'
      by_cases h : i' = i
      · subst h; simp [Matrix.updateCol_apply]
      · simp [Matrix.updateCol_apply, h, hF]
    have h1 := hdetR (N.updateCol i bJ)
    rw [hupd, prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase,
      ← Matrix.cramer_apply] at h1
    have h2 : ∏ i' ∈ univ.erase i, F i' ≤ ∏ i' ∈ univ.erase i, X i' :=
      prod_le_prod₀ (fun i' _ ↦ hF0 i') fun i' _ ↦ hFX i'
    have h3 : |(c i : ℝ)| * ∏ k, A (e k) ≤ r * Xb * ∏ i' ∈ univ.erase i, X i' :=
      h1.trans (mul_le_mul hS h2 (prod_nonneg fun i' _ ↦ hF0 i')
        (le_trans (sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hAe k)) hS))
    rw [hprodJ] at h3
    calc |(c i : ℝ)| * X i * ∏ j ∈ J, A j = X i * (|(c i : ℝ)| * ∏ j ∈ J, A j) := by ring
      _ ≤ X i * (r * Xb * ∏ i' ∈ univ.erase i, X i') := mul_le_mul_of_nonneg_left h3 (hX0 i)
      _ = r * Xb * (X i * ∏ i' ∈ univ.erase i, X i') := by ring
      _ = r * Xb * ∏ i, X i := by rw [mul_prod_erase _ X (mem_univ i)]

end Matveev
