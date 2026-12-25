module

public import Matveev.ZeroLower
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.Index

/-!
# Many independent functions on a connected subgroup

`docs/blueprint/zero-estimate.md`, Step 6. Let `l` be a basis of a saturated lattice of rank `ν`, and let `I` select `ν` coordinates with
`d = |det (l_{i, I k})| ≠ 0`. Then there are `d · ∏_{j ∉ I} (T_j + 1)` monomials in `box T` (times `T_0 + 1` if `Y₀` is not zero on the
subgroup) that are linearly independent on the subgroup and on its translates, if `T_j ≥ d` for `j ∈ I` (`exists_space`).
-/

@[expose] public section

open MvPolynomial Finset Module
open scoped Pointwise

namespace Matveev.Zero

variable {ι : Type*} [Fintype ι]

/-- Monomials with different characters are independent on the subgroup. -/
lemma eq_zero_of_restrict {A : Subgroup (G ι)} {e : Prop}
    (hne : ¬ e → ∃ x ∈ A, add x ≠ 0) {S : Set (Option ι →₀ ℕ)}
    (hS : ∀ m ∈ S, ∀ m' ∈ S, res A (ex m) = res A (ex m') → ex m = ex m') (hSe : e → ∀ m ∈ S, m none = 0)
    {f : R ι} (hf : f ∈ restrictSupport ℂ S) (hfI : f ∈ I (A : Set (G ι))) : f = 0 := by
  classical
  rw [mem_restrictSupport_iff] at hf
  ext m
  show f.coeff m = 0
  by_contra hm
  have hms : m ∈ f.support := mem_support_iff.mpr hm
  -- the coefficient of `Y₀^{m₀}` in the class of `m`
  have h1 : (classPoly A f (res A (ex m))).coeff (m none) = f.coeff m := by
    rw [classPoly, Polynomial.finsetSum_coeff, sum_eq_single m]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro m' hm' hne'
      obtain ⟨hm's, hres⟩ := mem_filter.mp hm'
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
      intro h0
      refine hne' ?_
      have h2 := hS m' (hf hm's) m (hf hms) hres
      ext i
      cases i with
      | none => exact h0.symm
      | some j =>
        have h3 := congrFun h2 j
        simp only [ex] at h3
        exact_mod_cast h3
    · intro hnot
      have hmem : m ∈ f.support.filter (fun m' ↦ res A (ex m') = res A (ex m)) := mem_filter.mpr ⟨hms, rfl⟩
      exact absurd hmem hnot
  by_cases hee : e
  · have h2 := classPoly_eval hfI (res A (ex m)) 1 A.one_mem
    rw [add_one'] at h2
    rw [hSe hee m (hf hms), Polynomial.coeff_zero_eq_eval_zero, h2] at h1
    exact hm h1.symm
  · rw [classPoly_eq_zero hfI (hne hee), Polynomial.coeff_zero] at h1
    exact hm h1.symm

/-- Translations only lower the exponent of `Y₀`. -/
lemma tr_mem_restrict (g : G ι) {S : Set (Option ι →₀ ℕ)}
    (hS : ∀ m ∈ S, ∀ m' : Option ι →₀ ℕ, (∀ j, m' (some j) = m (some j)) → m' none ≤ m none → m' ∈ S)
    {f : R ι} (hf : f ∈ restrictSupport ℂ S) : tr g f ∈ restrictSupport ℂ S := by
  classical
  rw [mem_restrictSupport_iff] at hf
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hmS := hf hm
  -- powers of `Y₀ + a`
  have hpow : ∀ k : ℕ, ∀ m' ∈ ((X none + C (Multiplicative.toAdd g.1) : R ι) ^ k).support,
      (∀ j, m' (some j) = 0) ∧ m' none ≤ k := by
    intro k
    induction k with
    | zero =>
      intro m' hm'
      rw [pow_zero] at hm'
      have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := (1 : ℂ)) hm')
      subst h0
      exact ⟨fun _ ↦ rfl, le_rfl⟩
    | succ k ih =>
      intro m' hm'
      rw [pow_succ] at hm'
      obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm')
      obtain ⟨ha1, ha2⟩ := ih a ha
      have hc' := support_add hc
      rcases Finset.mem_union.mp hc' with h | h
      · rw [support_X] at h
        have h0 := Finset.mem_singleton.mp h
        subst h0
        exact ⟨fun j ↦ by simp [ha1 j], by simpa using ha2⟩
      · have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) h)
        subst h0
        exact ⟨fun j ↦ by simp [ha1 j], by simp; omega⟩
  -- the multiplicative part
  set m₁ : Option ι →₀ ℕ := m - Finsupp.single none (m none) with hm₁
  have hm₁s : ∀ j, m₁ (some j) = m (some j) := fun j ↦ by simp [hm₁]
  have hm₁n : m₁ none = 0 := by simp [hm₁]
  have h1 : tr g (monomial m (f.coeff m)) =
      monomial m₁ (f.coeff m * ∏ j, (g.2 j : ℂ) ^ m (some j)) *
        (X none + C (Multiplicative.toAdd g.1)) ^ m none := by
    rw [tr, aeval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fintype.prod_option]
    have h2 : ∏ j, trX g (some j) ^ m (some j) = C (∏ j, (g.2 j : ℂ) ^ m (some j)) * monomial m₁ 1 := by
      have h3 : (monomial m₁ (1 : ℂ) : R ι) = ∏ j, X (some j) ^ m (some j) := by
        rw [MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _),
          Fintype.prod_option, hm₁n, pow_zero, one_mul]
        exact prod_congr rfl fun j _ ↦ by rw [hm₁s]
      rw [h3, map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [trX, mul_pow, map_pow]
    rw [h2, trX]
    have h4 : (monomial m₁ (f.coeff m * ∏ j, (g.2 j : ℂ) ^ m (some j)) : R ι) =
        C (f.coeff m) * (C (∏ j, (g.2 j : ℂ) ^ m (some j)) * monomial m₁ 1) := by
      rw [C_mul_monomial, C_mul_monomial, mul_one]
    rw [h4]
    simp only [algebraMap_eq]
    ring
  rw [h1, mem_restrictSupport_iff]
  intro m' hm'
  obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm')
  have ha' := Finset.mem_singleton.mp (support_monomial_subset ha)
  subst ha'
  obtain ⟨hc1, hc2⟩ := hpow _ c hc
  refine hS m hmS _ (fun j ↦ ?_) ?_
  · rw [add_apply, hm₁s, hc1, add_zero]
  · rw [add_apply, hm₁n, zero_add]
    exact hc2

section Reps

variable {ν : ℕ}

/-- Representatives of `ℤ^ν` modulo a lattice of index `d`, with entries in `[0, d)`. -/
lemma exists_reps (r : Fin ν → Fin ν → ℤ) (hd : Matrix.det (Matrix.of r) ≠ 0) :
    ∃ v : Fin (Matrix.det (Matrix.of r)).natAbs → Fin ν → ℕ,
      (∀ q k, v q k < (Matrix.det (Matrix.of r)).natAbs) ∧
      ∀ q q', (fun k ↦ (v q k : ℤ) - v q' k) ∈ Submodule.span ℤ (Set.range r) → q = q' := by
  classical
  set d := (Matrix.det (Matrix.of r)).natAbs with hdd
  have hd0 : 0 < d := Int.natAbs_pos.mpr hd
  have hli : LinearIndependent ℤ r := by
    have h1 : LinearIndependent ℤ (Matrix.of r).row := Matrix.linearIndependent_rows_of_det_ne_zero hd
    exact h1
  set N := Submodule.span ℤ (Set.range r) with hN
  set bN := Basis.span hli with hbN
  have hcard : Nat.card ((Fin ν → ℤ) ⧸ N) = d := by
    rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin ν)) N bN, hdd]
    congr 1
    have h1 : ((↑) ∘ bN : Fin ν → Fin ν → ℤ) = r := by
      funext i
      simp [bN, Basis.span_apply]
    rw [h1, Pi.basisFun_det_apply]
  have hfin : Finite ((Fin ν → ℤ) ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  set eq := (Finite.equivFinOfCardEq hcard).symm with heq
  -- multiples of `d` lie in the lattice
  have hmul : ∀ x : Fin ν → ℤ, (d : ℤ) • x ∈ N := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul, ← hcard]
    exact card_nsmul_eq_zero'
  choose z hz using fun q ↦ Submodule.Quotient.mk_surjective N (eq q)
  refine ⟨fun q k ↦ (z q k % d).toNat, fun q k ↦ ?_, fun q q' h ↦ ?_⟩
  · have h1 := Int.emod_lt_of_pos (z q k) (by exact_mod_cast hd0 : (0 : ℤ) < d)
    have h2 := Int.emod_nonneg (z q k) (by exact_mod_cast hd0.ne' : (d : ℤ) ≠ 0)
    show (z q k % d).toNat < d
    omega
  · have hred : ∀ q, (fun k ↦ (((z q k % d).toNat : ℕ) : ℤ)) = z q - (d : ℤ) • fun k ↦ z q k / d := by
      intro q
      funext k
      have h2 := Int.emod_nonneg (z q k) (by exact_mod_cast hd0.ne' : (d : ℤ) ≠ 0)
      rw [Int.toNat_of_nonneg h2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have := Int.emod_add_mul_ediv (z q k) d
      linarith
    have h1 : z q - z q' ∈ N := by
      have e : z q - z q' = (fun k ↦ (((z q k % d).toNat : ℕ) : ℤ) - ((z q' k % d).toNat : ℕ)) +
          ((d : ℤ) • (fun k ↦ z q k / d) - (d : ℤ) • fun k ↦ z q' k / d) := by
        have e1 := hred q
        have e2 := hred q'
        have e3 : (fun k ↦ (((z q k % d).toNat : ℕ) : ℤ) - ((z q' k % d).toNat : ℕ)) =
            (fun k ↦ (((z q k % d).toNat : ℕ) : ℤ)) - fun k ↦ (((z q' k % d).toNat : ℕ) : ℤ) := rfl
        rw [e3, e1, e2]
        abel
      rw [e]
      exact N.add_mem h (N.sub_mem (hmul _) (hmul _))
    have h2 := (Submodule.Quotient.eq N).mpr h1
    rw [hz, hz] at h2
    exact eq.injective h2

end Reps

section Space

variable {ν : ℕ} {l : Fin ν → ι → ℤ}

open Classical in
/-- **The space of monomials.** -/
theorem exists_space
    (hprim : ∀ x : ι → ℤ, (∀ w ∈ perp (Set.range l), dot x w = 0) → x ∈ Submodule.span ℤ (Set.range l))
    (e : Prop) (J : Fin ν ↪ ι) (hd : Matrix.det (Matrix.of fun i k ↦ l i (J k)) ≠ 0) (T : Option ι → ℕ)
    (hT : ∀ k, (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤ T (some (J k))) :
    ∃ U : Submodule ℂ (R ι), U ≤ box T ∧
      (∀ g : G ι, ∀ f ∈ U, f ∈ I (g • (sub (Set.range l) e : Set (G ι))) → f = 0) ∧
      finrank ℂ U = (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs *
        (∏ j : {j // j ∉ Set.range J}, (T (some j) + 1)) * ((if e then 0 else T none) + 1) := by
  set r : Fin ν → Fin ν → ℤ := fun i k ↦ l i (J k) with hr
  set d := (Matrix.det (Matrix.of r)).natAbs with hdd
  obtain ⟨v, hv, hvinj⟩ := exists_reps r hd
  have hli : LinearIndependent ℤ r := Matrix.linearIndependent_rows_of_det_ne_zero hd
  set A := sub (Set.range l) e with hA
  -- the exponents
  set Idx := Fin d × (∀ j : {j // j ∉ Set.range J}, Fin (T (some j) + 1)) × Fin ((if e then 0 else T none) + 1)
    with hIdx
  set φ : Idx → (Option ι →₀ ℕ) := fun i ↦ Finsupp.equivFunOnFinite.symm fun o ↦ o.elim (i.2.2 : ℕ)
    fun j ↦ if h : ∃ k, J k = j then v i.1 h.choose else (i.2.1 ⟨j, fun ⟨k, hk⟩ ↦ h ⟨k, hk⟩⟩ : ℕ) with hφ
  have hφJ : ∀ i k, φ i (some (J k)) = v i.1 k := by
    intro i k
    have h : ∃ k', J k' = J k := ⟨k, rfl⟩
    show (if h : ∃ k', J k' = J k then v i.1 h.choose else _) = _
    rw [dite_eq_left h, J.injective h.choose_spec]
  have hφn : ∀ i, φ i none = i.2.2 := fun i ↦ rfl
  have hφo : ∀ i (j : {j // j ∉ Set.range J}), φ i (some j) = i.2.1 j := by
    intro i j
    have h : ¬ ∃ k, J k = j.1 := j.2
    show (if h : ∃ k', J k' = j.1 then v i.1 h.choose else _) = _
    rw [dite_eq_right h]
  -- different indices have different characters
  have hres : ∀ i i', res A (ex (φ i)) = res A (ex (φ i')) → i.1 = i'.1 ∧ i.2.1 = i'.2.1 := by
    intro i i' h
    have h1 := hprim _ (chi'_sub_iff.mp (res_eq_iff.mp h))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h1
    have hcJ : ∑ a, c a • r a = fun k ↦ (v i.1 k : ℤ) - v i'.1 k := by
      funext k
      have h2 := congrFun hc (J k)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, ex, hφJ] at h2 ⊢
      exact h2
    have h3 : i.1 = i'.1 := by
      refine hvinj _ _ ?_
      rw [← hcJ]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have h4 : c = 0 := by
      rw [h3] at hcJ
      simp only [sub_self] at hcJ
      funext a
      exact Fintype.linearIndependent_iff.mp hli c hcJ a
    refine ⟨h3, funext fun j ↦ Fin.ext ?_⟩
    have h5 := congrFun hc j
    rw [h4] at h5
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, Pi.sub_apply, ex, hφo] at h5
    omega
  have hφinj : Function.Injective φ := by
    intro i i' h
    obtain ⟨h1, h2⟩ := hres i i' (by rw [h])
    have h3 : i.2.2 = i'.2.2 := Fin.ext (by rw [← hφn, ← hφn, h])
    exact Prod.ext h1 (Prod.ext h2 h3)
  set S := Set.range φ with hS
  refine ⟨restrictSupport ℂ S, ?_, ?_, ?_⟩
  · refine restrictSupport_mono ℂ ?_
    rintro _ ⟨i, rfl⟩ o
    cases o with
    | none =>
      rw [hφn]
      have := i.2.2.2
      split_ifs at this <;> omega
    | some j =>
      by_cases h : j ∈ Set.range J
      · obtain ⟨k, rfl⟩ := h
        rw [hφJ]
        exact (hv _ _).le.trans (hT k)
      · rw [hφo i ⟨j, h⟩]
        exact Nat.lt_succ_iff.mp (i.2.1 ⟨j, h⟩).2
  · intro g f hf hfI
    have h1 : tr g f ∈ I (A : Set (G ι)) := mem_I_smul.mp hfI
    have h2 : tr g f ∈ restrictSupport ℂ S := by
      refine tr_mem_restrict g ?_ hf
      rintro _ ⟨i, rfl⟩ m' hm' hm'n
      have hlt : m' none < (if e then 0 else T none) + 1 := by
        have h3 := i.2.2.2
        rw [hφn] at hm'n
        omega
      refine ⟨(i.1, i.2.1, ⟨m' none, hlt⟩), ?_⟩
      ext o
      cases o with
      | none => rfl
      | some j =>
        rw [hm' j]
        rfl
    have h3 : tr g f = 0 := by
      refine eq_zero_of_restrict (A := A) (e := e)
        (fun he ↦ exists_add_ne_zero he) (S := S) ?_ ?_ h2 h1
      · rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h
        obtain ⟨h1, h2⟩ := hres i i' h
        funext j
        show ((φ i (some j) : ℕ) : ℤ) = (φ i' (some j) : ℕ)
        congr 1
        show (if h : ∃ k', J k' = j then v i.1 h.choose else _) =
          (if h : ∃ k', J k' = j then v i'.1 h.choose else _)
        rw [h1, h2]
      · rintro he _ ⟨i, rfl⟩
        rw [hφn]
        have h5 := i.2.2.2
        have h6 : (if e then 0 else T none) = 0 := ite_eq_left he
        omega
    have h4 := congrArg (tr g⁻¹) h3
    rwa [tr_tr, inv_mul_cancel, tr_one, map_zero] at h4
  · rw [finrank_eq_card_basis ((basisRestrictSupport ℂ S).reindex (Equiv.ofInjective φ hφinj).symm)]
    simp only [hIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    ring

end Space

end Matveev.Zero
