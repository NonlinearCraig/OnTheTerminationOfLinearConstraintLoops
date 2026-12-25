module

public import Matveev.DiscHeight
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
set_option linter.unusedSectionVars false

/-!
# A determinant inequality for the Mahler measure

Let `x` be an algebraic integer of degree `d` that is not a root of unity, `E = ℚ(x)`, `M = ∏ max(1, |σx|)`
and `p > d + 1` a prime. Then

`Δ_E² p^{2d} ≤ (2d)^{2d} M^{2(2d−1)(p+1)}`   (`discr_sq_mul_le`).

This is the case of one prime of formula (7) in E. M. Matveev, *A relationship between the Mahler
measure and the discriminant of algebraic numbers*, Math. Notes 59:3 (1996), 293–297, with the
discriminant of the field in place of that of `x`. The method is Dobrowolski's, in the form of Cantor and
Straus. The differences are that the condition `p > d + 1` makes the reduction to `deg x^p = deg x`
unnecessary, and that the determinant is evaluated in the basis `1, X, …, X^{d−1}, f, X f, …, X^{d−1} f`,
`f` the minimal polynomial, in which it is block triangular.

* `aeval_pow_mem`: `f(x^p)` is divisible by `p`, since `f(X^p) ≡ f(X)^p`.
* `aeval_pow_ne_zero`: `f(x^p) ≠ 0` if `x` is not a root of unity.
* `adjoin_pow_eq_top`: `ℚ(x^p) = E` if `p > d + 1`.
-/

@[expose] public section

open NumberField Module Matrix Finset Polynomial

namespace Matveev.MahlerDet

open DiscHeight

section Algebra

variable {K : Type*} [Field K] [NumberField K]

/-- `f(x^p) ∈ p 𝓞` if `f(x) = 0`, `f` with integer coefficients. -/
lemma aeval_pow_mem {p : ℕ} (hp : p.Prime) (x : 𝓞 K) (f : ℤ[X]) (hf : aeval x f = 0) :
    aeval (x ^ p) f ∈ Ideal.span {(p : 𝓞 K)} := by
  have := Fact.mk hp
  have hmod : (expand ℤ p f - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self]
  obtain ⟨g, hg⟩ : C (p : ℤ) ∣ expand ℤ p f - f ^ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun q ↦ q.coeff i) hmod
    simp only [coeff_map, coeff_zero, eq_intCast] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
  have h1 : aeval (x ^ p) f = aeval x (expand ℤ p f - f ^ p) := by
    rw [map_sub, map_pow, hf, zero_pow hp.ne_zero, sub_zero, expand_aeval]
  rw [h1, hg, map_mul, aeval_C]
  refine Ideal.mul_mem_right _ _ ?_
  simp

/-- If `x^p` is a root of the minimal polynomial of the generator `x ≠ 0`, then `x` is a root of unity. -/
lemma pow_eq_one_of_aeval_pow {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0) {p : ℕ}
    (hp : 2 ≤ p) (h : aeval (x ^ p) (minpoly ℚ x) = 0) : ∃ n, 0 < n ∧ x ^ n = 1 := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  -- the endomorphism with `x ↦ x^p`
  let pb := IntermediateField.adjoin.powerBasis hint
  let e : IntermediateField.adjoin ℚ {x} ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hx).trans IntermediateField.topEquiv
  have hlift : aeval (x ^ p) (minpoly ℚ pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]; exact h
  let φ : K →ₐ[ℚ] K := (pb.lift (x ^ p) hlift).comp
      (e.symm : K →ₐ[ℚ] IntermediateField.adjoin ℚ {x})
  have hφ : φ x = x ^ p := by
    have he : e.symm x = IntermediateField.AdjoinSimple.gen ℚ x := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change pb.lift (x ^ p) hlift (e.symm x) = _
    rw [he, ← IntermediateField.adjoin.powerBasis_gen hint]
    exact pb.lift_gen _ _
  have hiter : ∀ k, (φ^[k]) x = x ^ p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hφ, ← pow_mul, pow_succ, mul_comm]
  -- the orbit of `x` is finite, since its elements are roots of the minimal polynomial
  have hroot : ∀ k, (φ^[k]) x ∈ (minpoly ℚ x).rootSet K := by
    intro k
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := congrArg φ ih
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
  obtain ⟨k, l, hkl, heq⟩ : ∃ k l : ℕ, k ≠ l ∧ (φ^[k]) x = (φ^[l]) x := by
    by_contra! hcon
    have hinj : Function.Injective fun k ↦ (⟨(φ^[k]) x, hroot k⟩ : (minpoly ℚ x).rootSet K) :=
      fun k l hkl ↦ by
        by_contra hne
        exact hcon k l hne (congrArg Subtype.val hkl)
    exact not_injective_infinite_finite _ hinj
  rw [hiter, hiter] at heq
  wlog hlt : k < l generalizing k l
  · exact this l k hkl.symm heq.symm (by omega)
  have hlt' : p ^ k < p ^ l := Nat.pow_lt_pow_right (by omega) hlt
  refine ⟨p ^ l - p ^ k, by omega, ?_⟩
  have h1 : x ^ p ^ k * x ^ (p ^ l - p ^ k) = x ^ p ^ k * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hlt'.le, mul_one, heq]
  exact mul_left_cancel₀ (pow_ne_zero _ hx0) h1

/-- If `p > d + 1` then `x^p` generates the same field as `x`. -/
lemma adjoin_pow_eq_top {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpd : finrank ℚ K + 1 < p) : IntermediateField.adjoin ℚ {x ^ p} = ⊤ := by
  set F := IntermediateField.adjoin ℚ {x ^ p} with hF
  let β : F := ⟨x ^ p, IntermediateField.mem_adjoin_simple_self ℚ (x ^ p)⟩
  -- `x ∈ F`
  suffices hxF : x ∈ F by
    rw [eq_top_iff, ← hx, IntermediateField.adjoin_simple_le_iff]
    exact hxF
  by_cases hβ : ∃ b : F, b ^ p = β
  · obtain ⟨b, hb⟩ := hβ
    have hb' : (b : K) ^ p = x ^ p := congrArg Subtype.val hb
    have hb0 : (b : K) ≠ 0 := fun h ↦ by
      rw [h, zero_pow hp.ne_zero] at hb'
      exact pow_ne_zero p hx0 hb'.symm
    by_cases h1 : x / b = 1
    · rw [div_eq_one_iff_eq hb0] at h1
      rw [h1]
      exact b.2
    · exfalso
      have hζ : IsPrimitiveRoot (x / (b : K)) p := by
        have hpow : (x / (b : K)) ^ p = 1 := by
          rw [div_pow, hb', div_self (pow_ne_zero p hx0)]
        rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) h1
        · rw [← h]; exact IsPrimitiveRoot.orderOf _
      have hdeg : (p - 1) ≤ finrank ℚ K := by
        have h2 : (minpoly ℚ (x / (b : K))).natDegree ≤ finrank ℚ K :=
          minpoly.natDegree_le _
        rw [← cyclotomic_eq_minpoly_rat hζ hp.pos, natDegree_cyclotomic,
          Nat.totient_prime hp] at h2
        exact h2
      omega
  · exfalso
    push Not at hβ
    have hirr : Irreducible (X ^ p - C β) := irreducible_X_pow_sub_C_of_prime hp hβ
    have hmin : minpoly F x = X ^ p - C β := by
      refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C β hp.ne_zero)).symm
      simp [β, IntermediateField.algebraMap_apply]
    have h2 : (minpoly F x).natDegree ≤ finrank F K := minpoly.natDegree_le x
    rw [hmin, natDegree_X_pow_sub_C] at h2
    have h3 : finrank ℚ F * finrank F K = finrank ℚ K := finrank_mul_finrank ℚ F K
    have h4 : 0 < finrank ℚ F := finrank_pos
    have h5 : finrank F K ≤ finrank ℚ K := by
      rw [← h3]; exact Nat.le_mul_of_pos_left _ h4
    omega

/-- The powers of a generator are linearly independent. -/
lemma linearIndependent_pow {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) :
    LinearIndependent ℚ fun i : Fin (finrank ℚ K) ↦ x ^ (i : ℕ) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hdeg : (minpoly ℚ x).natDegree = finrank ℚ K := by
    rw [← IntermediateField.adjoin.finrank hint, hx, IntermediateField.finrank_top']
  have := _root_.linearIndependent_pow (K := ℚ) x
  rwa [hdeg] at this

end Algebra

section Det

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The determinant inequality, with the algebraic facts as hypotheses. -/
theorem det_ineq (x : 𝓞 K) (f : ℤ[X]) (hf : f.Monic) (hfd : f.natDegree = finrank ℚ K)
    (hfx : aeval x f = 0) {p : ℕ} (hp : p.Prime) (hfp : aeval (x ^ p) f ≠ 0)
    (hli : LinearIndependent ℚ fun i : Fin (finrank ℚ K) ↦ (x : K) ^ (i : ℕ))
    (hlip : LinearIndependent ℚ fun i : Fin (finrank ℚ K) ↦ ((x : K) ^ p) ^ (i : ℕ)) :
    |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * finrank ℚ K) ≤
      ((2 * finrank ℚ K : ℕ) : ℝ) ^ (2 * finrank ℚ K) *
        (∏ σ : K →+* ℂ, max ‖σ x‖ 1) ^ (2 * (2 * finrank ℚ K - 1) * (p + 1)) := by
  set d := finrank ℚ K with hd
  have hcard : Fintype.card (K →+* ℂ) = d := Embeddings.card K ℂ
  let e : Fin d ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  -- the points and the polynomials
  let v : Fin (d + d) → ℂ := Fin.addCases (fun i ↦ e i x) (fun i ↦ e i x ^ p)
  let P : Fin (d + d) → ℂ[X] := Fin.addCases (fun j ↦ X ^ (j : ℕ))
    (fun j ↦ X ^ (j : ℕ) * f.map (Int.castRingHom ℂ))
  have hfm : (f.map (Int.castRingHom ℂ)).Monic := hf.map _
  have hfmd : (f.map (Int.castRingHom ℂ)).natDegree = d := by rw [hf.natDegree_map, hfd]
  have hPd : ∀ i, (P i).natDegree = i := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [P]
    · simp only [P, Fin.addCases_right]
      rw [(monic_X_pow _).natDegree_mul hfm, natDegree_X_pow, hfmd, Fin.val_natAdd, add_comm]
  have hPm : ∀ i, (P i).Monic := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [P, Fin.addCases_left]; exact monic_X_pow _
    · simp only [P, Fin.addCases_right]; exact (monic_X_pow _).mul hfm
  have hV : (of fun i j ↦ (P j).eval (v i)).det = (vandermonde v).det :=
    (det_eval_matrixOfPolynomials_eq_det_vandermonde v P hPd hPm).symm
  -- evaluation of `f`
  have heval : ∀ (σ : K →+* ℂ) (y : 𝓞 K), (f.map (Int.castRingHom ℂ)).eval (σ (y : K)) =
      σ ((aeval y f : 𝓞 K) : K) := by
    intro σ y
    have h := hom_eval₂ f (algebraMap ℤ (𝓞 K)) (σ.comp (algebraMap (𝓞 K) K)) y
    rw [eval_map, aeval_def]
    refine (Eq.trans ?_ h.symm)
    congr 1
    exact RingHom.ext_int _ _
  -- the two diagonal blocks
  let wA : (K →+* ℂ) → 𝓞 K := fun τ ↦ x ^ ((e.symm τ : Fin d) : ℕ)
  let wB : (K →+* ℂ) → 𝓞 K := fun τ ↦ aeval (x ^ p) f * (x ^ p) ^ ((e.symm τ : Fin d) : ℕ)
  let EA := emb fun τ ↦ (wA τ : K)
  let EB := emb fun τ ↦ (wB τ : K)
  have hblock : (of fun i j ↦ (P j).eval (v i)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (EA.submatrix e e) 0
        (of fun i j : Fin d ↦ (e i (x : K) ^ p) ^ (j : ℕ)) (EB.submatrix e e) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [P, v, EA, wA, emb]
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, of_apply,
        P, v, Fin.addCases_left, Fin.addCases_right, fromBlocks_apply₁₂, Matrix.zero_apply,
        eval_mul, heval, hfx]
      simp
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, of_apply,
        P, v, Fin.addCases_left, Fin.addCases_right, fromBlocks_apply₂₁, eval_pow, eval_X]
    · simp only [submatrix_apply, finSumFinEquiv_apply_right, of_apply,
        P, v, Fin.addCases_right, fromBlocks_apply₂₂, eval_mul, eval_pow, eval_X, EB, wB, emb,
        Equiv.symm_apply_apply]
      have h1 := heval (e i) (x ^ p)
      have h2 : (e i) (((x ^ p : 𝓞 K) : K)) = (e i) (x : K) ^ p := by
        rw [← map_pow]; rfl
      rw [h2] at h1
      rw [h1, ← map_pow, ← map_pow, ← map_mul]
      congr 1
      rw [mul_comm]
      rfl
  have hdet : (vandermonde v).det = EA.det * EB.det := by
    rw [← hV, ← det_submatrix_equiv_self finSumFinEquiv, hblock, det_fromBlocks_zero₁₂,
      det_submatrix_equiv_self, det_submatrix_equiv_self]
  -- lower bounds for the blocks
  have hA0 : EA.det ≠ 0 := by
    refine det_emb_ne_zero _ ?_
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext τ
    simp [wA]
  have hfK : ((aeval (x ^ p) f : 𝓞 K) : K) ≠ 0 := by
    simpa using hfp
  have hB0 : EB.det ≠ 0 := by
    refine det_emb_ne_zero _ ?_
    have h1 := hlip.comp e.symm e.symm.injective
    have h2 := h1.map' (LinearMap.mulLeft ℚ ((aeval (x ^ p) f : 𝓞 K) : K))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hfK))
    convert h2 using 1
    funext τ
    simp [wB]
  have hA := discr_mul_absNorm_sq_le (⊤ : Ideal (𝓞 K)) wA (fun _ ↦ trivial) hA0
  have hB := discr_mul_absNorm_sq_le (Ideal.span {(p : 𝓞 K)}) wB
    (fun τ ↦ Ideal.mul_mem_right _ _ (aeval_pow_mem hp x f hfx)) hB0
  rw [Ideal.absNorm_top, Nat.cast_one, one_pow, mul_one] at hA
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hB
  push_cast at hB
  -- Hadamard
  set M := ∏ σ : K →+* ℂ, max ‖σ x‖ 1 with hM
  have hH := norm_det_sq_le (vandermonde v) (fun i ↦ max ‖v i‖ 1 ^ (2 * d - 1))
    (fun i ↦ by positivity) (fun i j ↦ by
      rw [vandermonde_apply, norm_pow]
      calc ‖v i‖ ^ (j : ℕ) ≤ max ‖v i‖ 1 ^ (j : ℕ) := by gcongr; exact le_max_left _ _
        _ ≤ max ‖v i‖ 1 ^ (2 * d - 1) := by
            refine pow_le_pow_right₀ (le_max_right _ _) ?_
            have := j.2
            omega)
  have hmaxp : ∀ r : ℝ, 0 ≤ r → max (r ^ p) 1 = max r 1 ^ p := fun r hr ↦ by
    rcases le_total r 1 with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_one₀ hr h), one_pow]
    · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
  have hprodv : ∏ i, max ‖v i‖ 1 = M ^ (p + 1) := by
    rw [Fin.prod_univ_add]
    simp only [v, Fin.addCases_left, Fin.addCases_right, norm_pow, hmaxp _ (norm_nonneg _)]
    rw [prod_pow, e.prod_comp (fun σ : K →+* ℂ ↦ max ‖σ x‖ 1), ← hM, pow_succ, mul_comm]
  rw [prod_pow, hprodv, Fintype.card_fin] at hH
  have hcomb : |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * d) ≤ ‖(vandermonde v).det‖ ^ 2 := by
    rw [hdet, norm_mul, mul_pow]
    calc |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * d) =
          |(discr K : ℝ)| * (|(discr K : ℝ)| * ((p : ℝ) ^ d) ^ 2) := by
            rw [← pow_mul, mul_comm d 2]; ring
      _ ≤ _ := mul_le_mul hA hB (by positivity) (by positivity)
  refine hcomb.trans (hH.trans_eq ?_)
  rw [two_mul d, ← pow_mul, ← pow_mul]
  congr 2
  ring

end Det

section Main

variable {K : Type*} [Field K] [NumberField K]

/-- **The determinant inequality** for a generator `x` of `K` that is an algebraic integer and not a root
of unity, and a prime `p > d + 1`. -/
theorem discr_sq_mul_le (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → (x : K) ^ n ≠ 1) {p : ℕ} (hp : p.Prime) (hpd : finrank ℚ K + 1 < p) :
    |(discr K : ℝ)| ^ 2 * (p : ℝ) ^ (2 * finrank ℚ K) ≤
      ((2 * finrank ℚ K : ℕ) : ℝ) ^ (2 * finrank ℚ K) *
        (∏ σ : K →+* ℂ, max ‖σ x‖ 1) ^ (2 * (2 * finrank ℚ K - 1) * (p + 1)) := by
  have hxK : (x : K) ≠ 0 := by simpa using hx0
  have hint : IsIntegral ℤ (x : K) := x.isIntegral_coe
  have hintQ : IsIntegral ℚ (x : K) := Algebra.IsIntegral.isIntegral _
  set f := minpoly ℤ (x : K) with hf
  have hmap : minpoly ℚ (x : K) = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmonic : f.Monic := minpoly.monic hint
  have hdeg : f.natDegree = finrank ℚ K := by
    rw [← hmonic.natDegree_map (algebraMap ℤ ℚ), ← hmap, ← IntermediateField.adjoin.finrank hintQ, hx,
      IntermediateField.finrank_top']
  have hcoe : ∀ (y : 𝓞 K) (g : ℤ[X]), ((aeval y g : 𝓞 K) : K) = aeval (y : K) g := fun y g ↦
    (aeval_algebraMap_apply K y g).symm
  have hfx : aeval x f = 0 := by
    have h := (hcoe x f).trans (minpoly.aeval ℤ (x : K))
    exact RingOfIntegers.coe_eq_zero_iff.mp h
  have hfp : aeval (x ^ p) f ≠ 0 := fun h ↦ by
    have h1 : aeval ((x : K) ^ p) f = 0 := by
      have h2 := hcoe (x ^ p) f
      rw [h] at h2
      have h3 : ((x ^ p : 𝓞 K) : K) = (x : K) ^ p := map_pow _ _ _
      rw [h3] at h2
      rw [← h2]
      rfl
    have h4 : aeval ((x : K) ^ p) (minpoly ℚ (x : K)) = 0 := by
      rw [hmap, aeval_map_algebraMap]; exact h1
    obtain ⟨n, hn, hxn⟩ := pow_eq_one_of_aeval_pow hx hxK hp.two_le h4
    exact hroot n hn hxn
  exact det_ineq x f hmonic hdeg hfx hp hfp (linearIndependent_pow hx)
    (linearIndependent_pow (adjoin_pow_eq_top hx hxK hp hpd))

end Main

end Matveev.MahlerDet
