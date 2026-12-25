module

public import Matveev.SiegelBV
public import Matveev.WLenBaseChange

/-!
# The Siegel lemma with weights ([M] Lemma 13.1)

Proves `siegel_weighted`, the statement of `matveev_lemma131` (`Matveev/Cited/MatveevSiegel.lean`), from
the case of independent integral rows (`exists_solution` in `Matveev/SiegelBV.lean`).

* `siegel_indep`: independent rows over `K`. Scale them to be integral. With
  `r₀ = |Δ|^{1/(2D)} (∏ q_j^{−1} ∏ ‖a_i‖)^{1/M}`, take `t = √(J/M) r₀ > r₀`.
* `siegel_weighted`: choose a maximal independent set of rows. The other rows contribute factors
  `max(q, ‖a_i‖)/q ≥ 1`, and dropping them only lowers the exponent `1/(J − I)`. If all rows vanish,
  a coordinate vector works.
-/

@[expose] public section

open NumberField Module Matrix Finset

namespace Matveev.SiegelBV

variable {K : Type*} [Field K] [NumberField K] {J : Type*} [Fintype J]

/-- The length of an integral vector that is short at every embedding. -/
lemma wLen_le_pow (q : J → ℝ) (p : J → 𝓞 K) (hp : p ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ σ : K →+* ℂ, ∑ j, ‖σ (p j) / (q j : ℂ)‖ ^ 2 ≤ s ^ 2) :
    wLen (fun j ↦ (q j)⁻¹) (fun j ↦ (p j : K)) ≤ s ^ finrank ℚ K := by
  rw [wLen_eq _ p hp, ← Embeddings.card K ℂ, ← card_univ, ← prod_const]
  have h1 : ∏ σ : K →+* ℂ, √(∑ j, ‖σ (p j) * (((q j)⁻¹ : ℝ) : ℂ)‖ ^ 2) ≤ ∏ _σ : K →+* ℂ, s := by
    refine prod_le_prod₀ (fun σ _ ↦ Real.sqrt_nonneg _) fun σ _ ↦ ?_
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hs)
    refine le_trans (le_of_eq ?_) (h σ)
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  have hne : Ideal.span (Set.range p) ≠ ⊥ := fun h0 ↦ hp <| by
    funext j
    have : p j ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨j, rfl⟩
    rw [h0] at this
    simpa using this
  have h2 : ((Ideal.span (Set.range p)).absNorm : ℝ)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hne)
  calc _ ≤ (∏ σ : K →+* ℂ, √(∑ j, ‖σ (p j) * (((q j)⁻¹ : ℝ) : ℂ)‖ ^ 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left h2 (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h1

/-- A nonzero vector can be scaled to be integral, by a positive integer. -/
lemma exists_integral (a : J → K) :
    ∃ (n : ℕ) (a' : J → 𝓞 K), n ≠ 0 ∧ ∀ j, (a' j : K) = (n : K) * a j := by
  classical
  choose n hn b hb _ using fun j ↦
    exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (a j)
  refine ⟨∏ j, n j, fun j ↦ ((∏ i ∈ univ.erase j, n i : ℕ) : 𝓞 K) * b j,
    prod_ne_zero_iff.mpr fun j _ ↦ hn j, fun j ↦ ?_⟩
  rw [← mul_prod_erase univ n (mem_univ j)]
  have h : ((((∏ i ∈ univ.erase j, n i : ℕ) : 𝓞 K) * b j : 𝓞 K) : K) =
      ((∏ i ∈ univ.erase j, n i : ℕ) : K) * (b j : K) := by
    push_cast
    rfl
  rw [h, ← hb j]
  push_cast
  ring

/-- A nonzero vector has positive length. -/
lemma wLen_pos (q : J → ℝ) (hq : ∀ j, 0 < q j) (a : J → K) (ha : a ≠ 0) : 0 < wLen q a := by
  obtain ⟨n, a', hn, ha'⟩ := exists_integral a
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h0 : a' ≠ 0 := fun h ↦ ha <| by
    funext j
    have := ha' j
    rw [h] at this
    simpa [hnK] using this.symm
  rw [← HeightBaseChange.wLen_smul q hnK a, ← funext ha', wLen_eq q a' h0]
  have hne : Ideal.span (Set.range a') ≠ ⊥ := fun h ↦ h0 <| by
    funext j
    have : a' j ∈ Ideal.span (Set.range a') := Ideal.subset_span ⟨j, rfl⟩
    rw [h] at this
    simpa using this
  refine mul_pos (prod_pos fun σ _ ↦ Real.sqrt_pos.mpr ?_) (inv_pos.mpr ?_)
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
    refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, mem_univ j, ?_⟩
    have h1 : σ ((a' j : 𝓞 K) : K) ≠ 0 := (map_ne_zero σ).mpr (by
      simpa using hj)
    have h2 : (q j : ℂ) ≠ 0 := by exact_mod_cast (hq j).ne'
    have := norm_pos_iff.mpr (mul_ne_zero h1 h2)
    positivity
  · exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)

/-- Independent rows have a right inverse. -/
lemma exists_right_inverse {I : Type*} [Fintype I] [DecidableEq I] (a : I → J → K)
    (ha : LinearIndependent K a) :
    ∃ B : J → I → K, ∀ i i', ∑ j, a i j * B j i' = if i = i' then 1 else 0 := by
  classical
  have hrank : (Matrix.of a).rank = Fintype.card I := LinearIndependent.rank_matrix (M := of a) ha
  have hsurj : Function.Surjective (Matrix.of a).mulVec := by
    have h : LinearMap.range (Matrix.of a).mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_fintype_fun_eq_card]
      -- `Matrix.rank` is this dimension by definition up to Mathlib v4.36, and by a lemma from v4.37 on
      first
        | exact hrank
        | rw [Matrix.finrank_range_mulVecLin]; exact hrank
    exact LinearMap.range_eq_top.mp h
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hsurj
  refine ⟨B, fun i i' ↦ ?_⟩
  have := congrFun (congrFun hB i) i'
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

/-- `(q^{−n} y)^{1/n} = q^{−1} y^{1/n}`. -/
lemma rpow_aux {q y : ℝ} (hq : 0 < q) (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0) :
    ((q⁻¹) ^ n * y) ^ (1 / (n : ℝ)) = q⁻¹ * y ^ (1 / (n : ℝ)) := by
  rw [Real.mul_rpow (by positivity) hy, one_div, Real.pow_rpow_inv_natCast (by positivity) hn]

/-- The Siegel lemma for independent rows. -/
theorem siegel_indep {I : Type*} [Fintype I] [Nonempty I] (a : I → J → K)
    (ha : LinearIndependent K a) (hIJ : Fintype.card I < Fintype.card J) (q : J → ℝ)
    (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, wLen q (a i) ^ (1 / (finrank ℚ K : ℝ))) ^
            (1 / ((Fintype.card J - Fintype.card I : ℕ) : ℝ)) := by
  classical
  obtain ⟨B, hB⟩ := exists_right_inverse a ha
  choose n a' hn ha' using fun i ↦ exists_integral (a i)
  set D := finrank ℚ K with hD
  set M := Fintype.card J - Fintype.card I with hM
  have hD0 : D ≠ 0 := finrank_pos.ne'
  have hM0 : M ≠ 0 := by omega
  have hMJ : (M : ℝ) < Fintype.card J := by
    have : 0 < Fintype.card I := Fintype.card_pos
    exact_mod_cast (by omega : M < Fintype.card J)
  have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let e : J ≃ I ⊕ Fin M := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have hnK : ∀ i, (n i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hn i)
  have hB' : ∀ i i', ∑ j, (a' i j : K) * (B j i' / (n i' : K)) = if i = i' then 1 else 0 := by
    intro i i'
    have h1 : ∀ j, (a' i j : K) * (B j i' / (n i' : K)) =
        (n i : K) / (n i' : K) * (a i j * B j i') := fun j ↦ by
      rw [ha']; ring
    rw [sum_congr rfl fun j _ ↦ h1 j, ← mul_sum, hB]
    split_ifs with h
    · rw [h, div_self (hnK i'), mul_one]
    · rw [mul_zero]
  have hw : ∀ i, wLen q (fun j ↦ (a' i j : K)) = wLen q (a i) := fun i ↦ by
    rw [funext (ha' i), HeightBaseChange.wLen_smul q (hnK i)]
  have ha0 : ∀ i, 0 < wLen q (a i) := fun i ↦ wLen_pos q hq _ (ha.ne_zero i)
  -- the radius
  set x : I → ℝ := fun i ↦ wLen q (a i) ^ (1 / (D : ℝ)) with hx
  have hx0 : ∀ i, 0 < x i := fun i ↦ Real.rpow_pos_of_pos (ha0 i) _
  set X := (∏ j, q j)⁻¹ * ∏ i, x i with hX
  have hX0 : 0 < X := mul_pos (inv_pos.mpr (prod_pos fun j _ ↦ hq j)) (prod_pos fun i _ ↦ hx0 i)
  have hd0 : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  set r := |(discr K : ℝ)| ^ (1 / (2 * (D : ℝ))) * X ^ (1 / (M : ℝ)) with hr
  have hr0 : 0 < r := mul_pos (Real.rpow_pos_of_pos hd0 _) (Real.rpow_pos_of_pos hX0 _)
  set t := √((Fintype.card J : ℝ) / M) * r with ht
  have hrt : r < t := by
    have : 1 < √((Fintype.card J : ℝ) / M) := by
      rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ hMR, one_mul]
      exact hMJ
    rw [ht]
    exact lt_mul_of_one_lt_left hr0 this
  have ht0 : 0 < t := hr0.trans hrt
  have hrpow : (r ^ D) ^ M = √|(discr K : ℝ)| ^ M * ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (a i) := by
    have h1 : (|(discr K : ℝ)| ^ (1 / (2 * (D : ℝ)))) ^ D = √|(discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
      congr 1
      field_simp
    have h2 : ((X ^ (1 / (M : ℝ))) ^ D) ^ M = X ^ D := by
      rw [← pow_mul, mul_comm D M, pow_mul, one_div, Real.rpow_inv_natCast_pow hX0.le hM0]
    have h3 : X ^ D = ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (a i) := by
      rw [hX, mul_pow, ← prod_pow]
      congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      rw [hx, one_div, Real.rpow_inv_natCast_pow (ha0 i).le hD0]
    rw [hr, mul_pow, mul_pow, h1, h2, h3]
    ring
  have hlt : √|(discr K : ℝ)| ^ M * ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (fun j ↦ (a' i j : K)) <
      (t ^ D) ^ M := by
    simp only [hw]
    rw [← hrpow]
    exact pow_lt_pow_left₀ (pow_lt_pow_left₀ hrt hr0.le hD0) (by positivity) hM0
  obtain ⟨p, hp0, hp, hps⟩ := exists_solution e a' _ hB' q hq ht0 hlt
  refine ⟨fun j ↦ (p j : K), fun h ↦ hp0 ?_, fun i ↦ ?_, ?_⟩
  · funext j
    have := congrFun h j
    simpa using this
  · have h1 := congrArg (fun z : 𝓞 K ↦ (z : K)) (hp i)
    simp only [map_sum, map_mul, map_zero, ha'] at h1
    have h2 : (n i : K) * ∑ j, a i j * (p j : K) = 0 := by
      rw [mul_sum, ← h1]
      exact sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    exact (mul_eq_zero.mp h2).resolve_left (hnK i)
  · have hsq : (√(Fintype.card J : ℝ) * r) ^ 2 = M * t ^ 2 := by
      have h1 : √(Fintype.card J : ℝ) ^ 2 = Fintype.card J := Real.sq_sqrt (by positivity)
      have h2 : √((Fintype.card J : ℝ) / M) ^ 2 = (Fintype.card J : ℝ) / M :=
        Real.sq_sqrt (by positivity)
      rw [ht, mul_pow, mul_pow _ r, h1, h2]
      field_simp
    have hlen := wLen_le_pow q p hp0 (s := √(Fintype.card J : ℝ) * r) (by positivity)
      (fun σ ↦ (hps σ).trans_eq hsq.symm)
    calc wLen (fun j ↦ (q j)⁻¹) (fun j ↦ (p j : K)) ^ (1 / (D : ℝ))
        ≤ ((√(Fintype.card J : ℝ) * r) ^ D) ^ (1 / (D : ℝ)) :=
          Real.rpow_le_rpow (wLen_nonneg _ _) hlen (by positivity)
      _ = √(Fintype.card J : ℝ) * r := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hD0]
      _ = _ := by rw [hr, mul_assoc]

/-- **The Siegel lemma with weights** ([M] Lemma 13.1 with (13.2)). -/
theorem siegel_weighted {I : Type*} [Fintype I] (hIJ : Fintype.card I < Fintype.card J)
    (a : I → J → K) (q : J → ℝ) (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, max ((∏ j, q j) ^ (1 / (Fintype.card J : ℝ)))
              (wLen q (a i) ^ (1 / (finrank ℚ K : ℝ)))) ^
            (1 / ((Fintype.card J : ℝ) - Fintype.card I)) := by
  classical
  have hJ0 : Fintype.card J ≠ 0 := by omega
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hD0 : finrank ℚ K ≠ 0 := finrank_pos.ne'
  have hQ : 0 < ∏ j, q j := prod_pos fun j _ ↦ hq j
  set g := (∏ j, q j) ^ (1 / (Fintype.card J : ℝ)) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hQ _
  have hgJ : g ^ Fintype.card J = ∏ j, q j := by
    rw [hg, one_div, Real.rpow_inv_natCast_pow hQ.le hJ0]
  set x : I → ℝ := fun i ↦ wLen q (a i) ^ (1 / (finrank ℚ K : ℝ)) with hx
  set c : I → ℝ := fun i ↦ max g (x i) / g with hc
  have hc1 : ∀ i, 1 ≤ c i := fun i ↦ (one_le_div hg0).mpr (le_max_left _ _)
  have hmax : ∀ i, max g (x i) = g * c i := fun i ↦ by
    rw [hc]; field_simp
  have hxc : ∀ i, x i ≤ g * c i := fun i ↦ (le_max_right _ _).trans_eq (hmax i)
  set C := ∏ i, c i with hC
  have hC1 : 1 ≤ C := by
    rw [hC]
    exact Finset.one_le_prod₀ fun i _ ↦ hc1 i
  have hd1 : 1 ≤ |(discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hdr : 1 ≤ |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K : ℝ))) :=
    Real.one_le_rpow hd1 (by positivity)
  have hJ1 : 1 ≤ √(Fintype.card J : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ0
  -- the target bound
  have hsub : ((Fintype.card J - Fintype.card I : ℕ) : ℝ) =
      (Fintype.card J : ℝ) - Fintype.card I := by
    rw [Nat.cast_sub hIJ.le]
  have hsplit : ∀ m, m ≤ Fintype.card J →
      (∏ j, q j)⁻¹ * g ^ m = (g⁻¹) ^ (Fintype.card J - m) := fun m hm ↦ by
    rw [← hgJ, ← Nat.sub_add_cancel hm, Nat.add_sub_cancel, pow_add, inv_pow]
    field_simp
  have htarget : ((∏ j, q j)⁻¹ * ∏ i, max g (x i)) ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) =
      g⁻¹ * C ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) := by
    simp only [hmax]
    rw [prod_mul_distrib, prod_const, card_univ, ← mul_assoc, hsplit _ hIJ.le, ← hsub,
      rpow_aux hg0 (zero_le_one.trans hC1) (by omega)]
  rw [htarget]
  have hsubpos : (0 : ℝ) < (Fintype.card J : ℝ) - Fintype.card I := by
    rw [sub_pos]; exact_mod_cast hIJ
  -- independent rows
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' K a
  have hκ : Finite κ := Finite.of_injective f hf
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ Fintype.card I := Fintype.card_le_of_injective f hf
  -- a common zero of the chosen rows is a zero of all rows
  have hall : ∀ p : J → K, (∀ k, ∑ j, a (f k) j * p j = 0) → ∀ i, ∑ j, a i j * p j = 0 := by
    intro p hp i
    let φ : (J → K) →ₗ[K] K :=
      { toFun := fun v ↦ ∑ j, v j * p j
        map_add' := fun v w ↦ by simp [add_mul, sum_add_distrib]
        map_smul' := fun r v ↦ by simp [mul_sum, mul_assoc] }
    have hmem : a i ∈ Submodule.span K (Set.range (a ∘ f)) := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    have hle : Submodule.span K (Set.range (a ∘ f)) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hp k
    exact hle hmem
  rcases isEmpty_or_nonempty κ with hκe | hκn
  · -- all rows vanish
    obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ q univ_nonempty
    have hgle : g ≤ q j₀ := by
      refine le_of_pow_le_pow_left₀ hJ0 (hq j₀).le ?_
      rw [hgJ, ← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun j _ ↦ (hq j).le) fun j _ ↦ hj₀ j (mem_univ j)
    let p : J → 𝓞 K := Pi.single j₀ 1
    have hp0 : p ≠ 0 := fun h ↦ by
      have := congrFun h j₀
      simp [p] at this
    refine ⟨fun j ↦ (p j : K), fun h ↦ hp0 ?_, hall _ fun k ↦ (hκe.false k).elim, ?_⟩
    · funext j
      have := congrFun h j
      simpa using this
    have hlen := wLen_le_pow q p hp0 (s := (q j₀)⁻¹) (inv_pos.mpr (hq j₀)).le fun σ ↦ by
      rw [Finset.sum_eq_single j₀]
      · simp [p]
      · intro j _ hj
        simp [p, hj]
      · simp
    calc wLen (fun j ↦ (q j)⁻¹) (fun j ↦ (p j : K)) ^ (1 / (finrank ℚ K : ℝ))
        ≤ ((q j₀)⁻¹ ^ finrank ℚ K) ^ (1 / (finrank ℚ K : ℝ)) :=
          Real.rpow_le_rpow (wLen_nonneg _ _) hlen (by positivity)
      _ = (q j₀)⁻¹ := by
          rw [one_div, Real.pow_rpow_inv_natCast (inv_pos.mpr (hq j₀)).le hD0]
      _ ≤ g⁻¹ := inv_anti₀ hg0 hgle
      _ = 1 * 1 * (g⁻¹ * 1) := by ring
      _ ≤ _ := by
          have hC' : 1 ≤ C ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) :=
            Real.one_le_rpow hC1 (by positivity)
          gcongr
  · obtain ⟨p, hp0, hp, hlen⟩ := siegel_indep (a ∘ f) hli (by omega) q hq
    refine ⟨p, hp0, hall p hp, hlen.trans ?_⟩
    have hκJ : Fintype.card κ < Fintype.card J := by omega
    have hprod : ∏ k, x (f k) ≤ g ^ Fintype.card κ * C := by
      calc ∏ k, x (f k) ≤ ∏ k, (g * c (f k)) :=
            prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (wLen_nonneg _ _) _) fun k _ ↦ hxc _
        _ = g ^ Fintype.card κ * ∏ k, c (f k) := by
            rw [prod_mul_distrib, prod_const, card_univ]
        _ ≤ g ^ Fintype.card κ * C := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : ∏ k, c (f k) = ∏ i ∈ univ.map ⟨f, hf⟩, c i := by
              rw [prod_map]; rfl
            rw [h1, hC]
            exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
              (fun i _ ↦ zero_le_one.trans (hc1 i)) fun i _ _ ↦ hc1 i
    have hstep : ((∏ j, q j)⁻¹ * ∏ k, x (f k)) ^
        (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ)) ≤
          g⁻¹ * C ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) := by
      have hC0 : 0 ≤ C := zero_le_one.trans hC1
      calc ((∏ j, q j)⁻¹ * ∏ k, x (f k)) ^ (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ))
          ≤ ((∏ j, q j)⁻¹ * (g ^ Fintype.card κ * C)) ^
              (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow ?_ ?_ (by positivity)
            · exact mul_nonneg (inv_pos.mpr hQ).le
                (prod_nonneg fun k _ ↦ Real.rpow_nonneg (wLen_nonneg _ _) _)
            · exact mul_le_mul_of_nonneg_left hprod (inv_pos.mpr hQ).le
        _ = g⁻¹ * C ^ (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ)) := by
            rw [← mul_assoc, hsplit _ hκJ.le, rpow_aux hg0 hC0 (by omega)]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hg0).le
            refine Real.rpow_le_rpow_of_exponent_le hC1 ?_
            rw [← hsub]
            refine one_div_le_one_div_of_le ?_ ?_
            · rw [hsub]; exact hsubpos
            · exact_mod_cast (by omega :
                Fintype.card J - Fintype.card I ≤ Fintype.card J - Fintype.card κ)
    exact mul_le_mul_of_nonneg_left hstep (by positivity)

end Matveev.SiegelBV
