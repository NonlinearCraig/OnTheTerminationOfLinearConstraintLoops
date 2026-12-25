import SLC.Unconditional.VerifiersNPAndExp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Exponential

/-!
# Complexity Membership Verifiers A (Top Module)

Completes Sections 3B-2b, 3C, and 4 on top of `SLC.Unconditional.VerifiersNPAndExp`:
- `InCoNP Turing.turingCostModel` for `fieldTestRatLang`, `fieldFiniteDepthRatLang`,
  `fieldFiniteDepthRealLang`, `fieldFiniteTimeRatLang`, `fieldFiniteTimeRealLang`,
  `ratTermLang`, `realTermLang`, `ratCoverLang`, `realCoverLang`, `ratDTILang`, `realDTILang`.
- `InCoNP Turing.turingCostModel` for `integerFiniteDepthLang` (Theorem 31),
  `Separations.levelLang` (`0, 1, 2, 4`), `InDP` for `diffLang` (Theorem 39),
  `ratTermInfDepthLang`, `realTermInfDepthLang`, and Corollary 41 upper bounds.
- `InEXPTIME Turing.turingCostModel` for `ratTimeLeLang`, `realTimeLeLang`, `ratDepthLeLang`,
  `realDepthLeLang`, `intDepthLeLang` (and `Thresholds.*` variants, Theorem 45).
- `InCoNEXPTIME Turing.turingCostModel` for `intTimeLeLang` / `integerRuntimeThresholdLang`,
  and `integerExactRuntimeLang` (`InNEXPTIME ∩ InCoNEXPTIME`, Theorem 48).
-/

namespace SLC.Unconditional.VerifiersA

open Polynomial Matrix Finset Filter Topology
open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional
open SLC.Unconditional.Arith
open SLC.Routes.ShortA5Bounds
open SLC.Quantitative24

/-! ## Section 3B-2b: `exists_short_erase_cert`, `exists_short_reject_cert`, and `coNP` of Field Problems -/

section Thm27EraseAndReject

private theorem exists_short_poly_quotient {D B_g B_e : ℕ}
    (g_int e_int : ℤ[X])
    (hg_ne : g_int ≠ 0) (hg_deg : g_int.natDegree ≤ D)
    (hg_coeff : ∀ k, (g_int.coeff k).natAbs ≤ 2 ^ B_g)
    (he_deg : e_int.natDegree ≤ D)
    (he_coeff : ∀ k, (e_int.coeff k).natAbs ≤ 2 ^ B_e)
    (hdvd : SLC.PencilBasis.liftQ g_int ∣ SLC.PencilBasis.liftQ e_int) :
    ∃ (q_list : List ℚ),
      q_list.length ≤ D + 1 ∧
      (∀ c ∈ q_list, c.num.natAbs ≤ 2 ^ ((2 * D + 1 + max B_g B_e + 3) * (2 * D + 2)) ∧
        c.den ≤ 2 ^ ((2 * D + 1 + max B_g B_e + 3) * (2 * D + 2))) ∧
      SLC.PencilBasis.liftQ e_int = SLC.PencilBasis.liftQ g_int * polyOfRatList q_list := by
  classical
  rcases hdvd with ⟨q0, hq0⟩
  have hgq_ne : SLC.PencilBasis.liftQ g_int ≠ 0 := fun h0 =>
    hg_ne (SLC.PencilBasis.liftQ_injective (by simpa using h0))
  have hq0_deg : q0.natDegree ≤ D := by
    by_cases hq0_z : q0 = 0
    · simp [hq0_z]
    · have he_ne : SLC.PencilBasis.liftQ e_int ≠ 0 := by
        rw [hq0]; exact mul_ne_zero hgq_ne hq0_z
      have hmul := congrArg Polynomial.natDegree hq0
      rw [Polynomial.natDegree_mul hgq_ne hq0_z, SLC.PencilBasis.liftQ_degree] at hmul
      omega
  let B_ga := max B_g B_e
  let a_coef : Fin (D + 1) → Fin (2 * D + 1) → ℤ := fun k deg_idx =>
    if _ : k.val ≤ deg_idx.val then g_int.coeff (deg_idx.val - k.val) else 0
  have ha_bd : ∀ k deg_idx, (a_coef k deg_idx).natAbs ≤ 2 ^ B_ga := fun k deg_idx => by
    dsimp [a_coef]; split_ifs
    · exact (hg_coeff _).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    · simp [Nat.one_le_two_pow]
  have hv_bd : ∀ deg_idx : Fin (2 * D + 1), (e_int.coeff deg_idx.val).natAbs ≤ 2 ^ B_ga := fun deg_idx =>
    (he_coeff _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hsolve : ∃ x : Fin (D + 1) → ℚ, ∀ deg_idx : Fin (2 * D + 1),
      ∑ k : Fin (D + 1), x k * (a_coef k deg_idx : ℚ) = ((e_int.coeff deg_idx.val : ℤ) : ℚ) := by
    refine ⟨fun k => q0.coeff k.val, fun deg_idx => ?_⟩
    have hce := congrArg (fun p : ℚ[X] => p.coeff deg_idx.val) hq0.symm
    rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => q0.coeff i * (SLC.PencilBasis.liftQ g_int).coeff j)] at hce
    set M_rng := max (deg_idx.val + 1) (D + 1)
    have hs1 : ∑ i ∈ Finset.range (deg_idx.val + 1),
          q0.coeff i * (SLC.PencilBasis.liftQ g_int).coeff (deg_idx.val - i) =
        ∑ i ∈ Finset.range M_rng,
          q0.coeff i * (if i ≤ deg_idx.val then ((g_int.coeff (deg_idx.val - i) : ℤ) : ℚ) else 0) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _)) (fun i hi1 hi2 => by
        rw [Finset.mem_range] at hi1 hi2; rw [if_neg (by omega), mul_zero])]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
      simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
    have hs2 : ∑ i ∈ Finset.range (D + 1),
          q0.coeff i * (if i ≤ deg_idx.val then ((g_int.coeff (deg_idx.val - i) : ℤ) : ℚ) else 0) =
        ∑ i ∈ Finset.range M_rng,
          q0.coeff i * (if i ≤ deg_idx.val then ((g_int.coeff (deg_idx.val - i) : ℤ) : ℚ) else 0) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun i hi1 hi2 => by
        rw [Finset.mem_range] at hi1 hi2
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq0_deg (by omega)), zero_mul])]
    rw [hs1, ← hs2, ← Fin.sum_univ_eq_sum_range] at hce
    simpa [a_coef, SLC.PencilBasis.liftQ] using hce
  obtain ⟨d_q, z_q, hd_ne, hd_bd, hz_bd, hz_eq⟩ :=
    small_int_poly_div_sol a_coef (fun deg_idx => e_int.coeff deg_idx.val) ha_bd hv_bd hsolve
  let q_int : ℤ[X] := ∑ k : Fin (D + 1), Polynomial.C (z_q k) * Polynomial.X ^ k.val
  let q_rat : ℚ[X] := Polynomial.C (d_q⁻¹ : ℚ) * SLC.PencilBasis.liftQ q_int
  have hq_int_deg : q_int.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  have hq_rat_deg : q_rat.natDegree ≤ D :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((SLC.PencilBasis.liftQ_degree _).trans_le hq_int_deg)
  have hq_int_coeff : ∀ k, (q_int.coeff k).natAbs ≤ 2 ^ ((2 * D + 1 + B_ga + 3) * (2 * D + 2)) := fun k => by
    dsimp [q_int]; rw [finsetSum_coeff]
    by_cases hk : k < D + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simpa [Fintype.card_fin] using hz_bd ⟨k, hk⟩
      · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hjk (Fin.ext h.symm))]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun j _ => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro h; apply hk; rw [h]; exact j.isLt)])]
      simp [Nat.one_le_two_pow]
  have heq_mul : SLC.PencilBasis.liftQ g_int * q_rat = SLC.PencilBasis.liftQ e_int := by
    have hdeg_mul : (SLC.PencilBasis.liftQ g_int * q_rat).natDegree ≤ 2 * D :=
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add ((SLC.PencilBasis.liftQ_degree _).trans_le hg_deg) hq_rat_deg).trans (by omega))
    ext k
    by_cases hk : k < 2 * D + 1
    · have hk' := hz_eq ⟨k, hk⟩
      have hLHS : (SLC.PencilBasis.liftQ g_int * q_rat).coeff k =
          ∑ i : Fin (D + 1), ((z_q i : ℚ) / (d_q : ℚ)) * (a_coef i ⟨k, hk⟩ : ℚ) := by
        rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => q_rat.coeff i * (SLC.PencilBasis.liftQ g_int).coeff j)]
        set M_rng := max (k + 1) (D + 1)
        have hs1 : ∑ i ∈ Finset.range (k + 1),
              q_rat.coeff i * (SLC.PencilBasis.liftQ g_int).coeff (k - i) =
            ∑ i ∈ Finset.range M_rng,
              q_rat.coeff i * (if i ≤ k then ((g_int.coeff (k - i) : ℤ) : ℚ) else 0) := by
          rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _)) (fun i hi1 hi2 => by
            rw [Finset.mem_range] at hi1 hi2; rw [if_neg (by omega), mul_zero])]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
          simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
        have hs2 : ∑ i ∈ Finset.range (D + 1),
              q_rat.coeff i * (if i ≤ k then ((g_int.coeff (k - i) : ℤ) : ℚ) else 0) =
            ∑ i ∈ Finset.range M_rng,
              q_rat.coeff i * (if i ≤ k then ((g_int.coeff (k - i) : ℤ) : ℚ) else 0) := by
          rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun i hi1 hi2 => by
            rw [Finset.mem_range] at hi1 hi2
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_rat_deg (by omega)), zero_mul])]
        rw [hs1, ← hs2, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hqi : q_rat.coeff i.val = (z_q i : ℚ) / (d_q : ℚ) := by
          dsimp [q_rat, q_int]
          rw [Polynomial.coeff_C_mul, SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom,
            Polynomial.coeff_map, eq_intCast, finsetSum_coeff, Finset.sum_eq_single i]
          · simp [div_eq_mul_inv, mul_comm]
          · intro j _ hji; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hji (Fin.ext h.symm))]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hqi]; dsimp [a_coef]; split_ifs <;> ring
      rw [hLHS, hk']
      simp [SLC.PencilBasis.liftQ]
    · have h1 : (SLC.PencilBasis.liftQ g_int * q_rat).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mul (by omega))
      have h2 : (SLC.PencilBasis.liftQ e_int).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [SLC.PencilBasis.liftQ_degree]
        exact lt_of_le_of_lt he_deg (by omega)
      rw [h1, h2]
  have hq_rat_bd := int_poly_height_le_of_div_c hd_ne
    (by simpa [Fintype.card_fin] using hd_bd) hq_int_coeff
  refine ⟨ratListOfPoly D q_rat, (length_ratListOfPoly D q_rat).le, fun c hc => ?_, ?_⟩
  · simp only [ratListOfPoly, List.mem_ofFn] at hc
    obtain ⟨k, rfl⟩ := hc
    have hbd_k := hq_rat_bd k.val
    have hpow_le : max ((2 * D + 1 + B_ga + 3) * (2 * D + 1 + 1)) ((2 * D + 1 + B_ga + 3) * (2 * D + 2)) ≤
        (2 * D + 1 + max B_g B_e + 3) * (2 * D + 2) := by
      have h1 : (2 * D + 1 + B_ga + 3) * (2 * D + 1 + 1) = (2 * D + 1 + max B_g B_e + 3) * (2 * D + 2) := by ring
      rw [h1, max_self]
    exact ⟨hbd_k.1.trans (Nat.pow_le_pow_right (by decide) hpow_le),
      hbd_k.2.trans (Nat.pow_le_pow_right (by decide) hpow_le)⟩
  · rw [polyOfRatList_ratListOfPoly hq_rat_deg, heq_mul]

private theorem exists_short_poly_quotient_gen {D B_g B_e : ℕ}
    (g_int e_int : ℤ[X])
    (hg_ne : g_int ≠ 0) (hg_deg : g_int.natDegree ≤ D)
    (hg_coeff : ∀ k, (g_int.coeff k).natAbs ≤ 2 ^ B_g)
    (he_deg : e_int.natDegree ≤ D)
    (he_coeff : ∀ k, (e_int.coeff k).natAbs ≤ 2 ^ B_e)
    (hdvd : SLC.PencilBasis.liftQ g_int ∣ SLC.PencilBasis.liftQ e_int) :
    ∃ (q_list : List ℚ),
      q_list.length ≤ D + 1 ∧
      (∀ c ∈ q_list, c.num.natAbs ≤ 2 ^ ((2 * D + 1 + max B_g B_e + 3) * (2 * D + 2)) ∧
        c.den ≤ 2 ^ ((2 * D + 1 + max B_g B_e + 3) * (2 * D + 2))) ∧
      SLC.PencilBasis.liftQ e_int = SLC.PencilBasis.liftQ g_int * polyOfRatList q_list :=
  exists_short_poly_quotient g_int e_int hg_ne hg_deg hg_coeff he_deg he_coeff hdvd

private theorem clear_denoms_ratPolyList {D B : ℕ} (gs : List ℚ)
    (hlen : gs.length ≤ D + 1)
    (hbd : ∀ q ∈ gs, q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B) :
    ∃ (g_int : ℤ[X]) (d_den : ℕ),
      0 < d_den ∧ d_den ≤ 2 ^ ((D + 1) * B) ∧
      g_int.natDegree ≤ D ∧
      (∀ k, (g_int.coeff k).natAbs ≤ 2 ^ ((D + 1) * B)) ∧
      SLC.PencilBasis.liftQ g_int = Polynomial.C (d_den : ℚ) * polyOfRatList gs := by
  let d_den : ℕ := ∏ i : Fin gs.length, gs[i.val].den
  have hd_pos : 0 < d_den := Finset.prod_pos fun i _ => gs[i.val].den_pos
  have hd_bd : d_den ≤ 2 ^ ((D + 1) * B) := by
    calc d_den ≤ ∏ _i : Fin gs.length, 2 ^ B :=
          Finset.prod_le_prod' fun i _ => (hbd gs[i.val] (List.getElem_mem _)).2
      _ = (2 ^ B) ^ gs.length := by simp
      _ = 2 ^ (B * gs.length) := by rw [← pow_mul]
      _ ≤ 2 ^ ((D + 1) * B) := Nat.pow_le_pow_right (by decide) (by rw [mul_comm]; exact Nat.mul_le_mul_right B hlen)
  let c_fun : Fin gs.length → ℤ := fun i =>
    gs[i.val].num * ((∏ j ∈ Finset.univ.erase i, gs[j.val].den : ℕ) : ℤ)
  have hc_eq : ∀ i : Fin gs.length, (c_fun i : ℚ) = (d_den : ℚ) * gs[i.val] := fun i => by
    have hden_split : d_den = gs[i.val].den * ∏ j ∈ Finset.univ.erase i, gs[j.val].den := by
      dsimp only [d_den]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin gs.length => gs[j.val].den) (Finset.mem_univ i)]
    have hq_eq : (gs[i.val] : ℚ) = (gs[i.val].num : ℚ) / (gs[i.val].den : ℚ) :=
      gs[i.val].num_div_den.symm
    have hden_ne : (gs[i.val].den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr gs[i.val].den_pos.ne'
    rw [hq_eq]
    dsimp only [c_fun]
    rw [Int.cast_mul, Int.cast_natCast, hden_split, Nat.cast_mul]
    field_simp [hden_ne]
  have hc_bd : ∀ i : Fin gs.length, (c_fun i).natAbs ≤ 2 ^ ((D + 1) * B) := fun i => by
    dsimp only [c_fun]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := (hbd gs[i.val] (List.getElem_mem _)).1
    have h2 : ∏ j ∈ Finset.univ.erase i, gs[j.val].den ≤ ∏ _j ∈ Finset.univ.erase i, 2 ^ B :=
      Finset.prod_le_prod' fun j _ => (hbd gs[j.val] (List.getElem_mem _)).2
    have hcard : (Finset.univ.erase i : Finset (Fin gs.length)).card = gs.length - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const, hcard, ← pow_mul] at h2
    calc gs[i.val].num.natAbs * ∏ j ∈ Finset.univ.erase i, gs[j.val].den
        ≤ 2 ^ B * 2 ^ (B * (gs.length - 1)) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (B + B * (gs.length - 1)) := (pow_add 2 B _).symm
      _ ≤ 2 ^ ((D + 1) * B) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have hpos : 1 ≤ gs.length := Fin.pos i
          have hadd : B + B * (gs.length - 1) = B * gs.length := by
            calc B + B * (gs.length - 1) = B * 1 + B * (gs.length - 1) := by ring
              _ = B * (1 + (gs.length - 1)) := (Nat.mul_add _ _ _).symm
              _ = B * gs.length := by rw [Nat.add_sub_of_le hpos]
          rw [hadd, mul_comm B _]
          exact Nat.mul_le_mul_right B hlen
  let g_int : ℤ[X] := ∑ i : Fin gs.length, Polynomial.C (c_fun i) * Polynomial.X ^ i.val
  refine ⟨g_int, d_den, hd_pos, hd_bd, ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)
  · intro k
    dsimp only [g_int]; rw [finsetSum_coeff]
    by_cases hk : k < gs.length
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simpa using hc_bd ⟨k, hk⟩
      · intro j _ hjk
        change (Polynomial.C (c_fun j) * Polynomial.X ^ j.val).coeff k = 0
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hjk (Fin.ext h.symm))]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun j _ => by
        change (Polynomial.C (c_fun j) * Polynomial.X ^ j.val).coeff k = 0
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro h; apply hk; rw [h]; exact j.isLt)])]
      simp [Nat.one_le_two_pow]
  · ext k
    simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast,
      Polynomial.coeff_C_mul]
    dsimp only [g_int]
    rw [finsetSum_coeff]
    by_cases hk : k < gs.length
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, polyOfRatList_coeff, dif_pos hk, hc_eq ⟨k, hk⟩]
      · intro j _ hjk
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hjk (Fin.ext h.symm))]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero (fun j _ => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro h; apply hk; rw [h]; exact j.isLt)])]
      simp [polyOfRatList_coeff, hk]

private theorem exists_short_poly_quotient_rat {D B_g B_e : ℕ}
    (gs : List ℚ) (e_int : ℤ[X])
    (hg_ne : polyOfRatList gs ≠ 0) (hg_len : gs.length ≤ D + 1)
    (hg_bd : ∀ q ∈ gs, q.num.natAbs ≤ 2 ^ B_g ∧ q.den ≤ 2 ^ B_g)
    (he_deg : e_int.natDegree ≤ D)
    (he_coeff : ∀ k, (e_int.coeff k).natAbs ≤ 2 ^ B_e)
    (hdvd : polyOfRatList gs ∣ SLC.PencilBasis.liftQ e_int) :
    ∃ (q_list : List ℚ),
      q_list.length ≤ D + 1 ∧
      (∀ c ∈ q_list,
        c.num.natAbs ≤ 2 ^ ((2 * D + 1 + max ((D + 1) * B_g) B_e + 3) * (2 * D + 2) + (D + 1) * B_g) ∧
        c.den ≤ 2 ^ ((2 * D + 1 + max ((D + 1) * B_g) B_e + 3) * (2 * D + 2) + (D + 1) * B_g)) ∧
      SLC.PencilBasis.liftQ e_int = polyOfRatList gs * polyOfRatList q_list := by
  obtain ⟨g_int, d_den, hd_pos, hd_bd, hg_deg, hg_coeff, hg_eq⟩ := clear_denoms_ratPolyList gs hg_len hg_bd
  have hd_ne : (d_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hg_int_ne : g_int ≠ 0 := fun h0 => by
    apply hg_ne
    have h1 := hg_eq
    rw [h0, map_zero, zero_eq_mul] at h1
    exact h1.resolve_left (Polynomial.C_ne_zero.mpr hd_ne)
  have hdvd_int : SLC.PencilBasis.liftQ g_int ∣ SLC.PencilBasis.liftQ e_int := by
    rw [hg_eq]
    rcases hdvd with ⟨q, hq⟩
    refine ⟨Polynomial.C (d_den : ℚ)⁻¹ * q, ?_⟩
    rw [hq]
    calc polyOfRatList gs * q
        = (Polynomial.C (d_den : ℚ) * Polynomial.C (d_den : ℚ)⁻¹) * (polyOfRatList gs * q) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hd_ne, Polynomial.C_1, one_mul]
      _ = (Polynomial.C (d_den : ℚ) * polyOfRatList gs) * (Polynomial.C (d_den : ℚ)⁻¹ * q) := by ring
  obtain ⟨q0, hq0_len, hq0_bd, hq0_eq⟩ :=
    exists_short_poly_quotient_gen g_int e_int hg_int_ne hg_deg hg_coeff he_deg he_coeff hdvd_int
  let q_list : List ℚ := q0.map (fun c => (d_den : ℚ) * c)
  have hq_len : q_list.length ≤ D + 1 := by simpa [q_list] using hq0_len
  have hq_poly : polyOfRatList q_list = Polynomial.C (d_den : ℚ) * polyOfRatList q0 := by
    ext k
    rw [Polynomial.coeff_C_mul, polyOfRatList_coeff, polyOfRatList_coeff]
    by_cases hk : k < q0.length
    · rw [dif_pos (by simpa [q_list] using hk), dif_pos hk]
      simp [q_list]
    · rw [dif_neg (by simpa [q_list] using hk), dif_neg hk, mul_zero]
  refine ⟨q_list, hq_len, fun c hc => ?_, ?_⟩
  · simp only [q_list, List.mem_map] at hc
    obtain ⟨c0, hc0_mem, rfl⟩ := hc
    obtain ⟨hn0, hd0⟩ := hq0_bd c0 hc0_mem
    have heq : (d_den : ℚ) * c0 = (((d_den : ℤ) * c0.num : ℤ) : ℚ) / (c0.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den c0]
      push_cast; ring
    obtain ⟨hn, hd⟩ := Decision.rat_parts_le_of_eq_div (Int.natCast_pos.mpr c0.den_pos).ne' heq
    have hnum_le : ((d_den : ℤ) * c0.num).natAbs ≤
        2 ^ ((2 * D + 1 + max ((D + 1) * B_g) B_e + 3) * (2 * D + 2) + (D + 1) * B_g) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast,
        Nat.add_comm ((2 * D + 1 + max ((D + 1) * B_g) B_e + 3) * (2 * D + 2)), pow_add]
      exact Nat.mul_le_mul hd_bd hn0
    have hden_le : c0.den ≤
        2 ^ ((2 * D + 1 + max ((D + 1) * B_g) B_e + 3) * (2 * D + 2) + (D + 1) * B_g) :=
      hd0.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    exact ⟨hn.trans hnum_le, hd.trans hden_le⟩
  · rw [hq_poly, hq0_eq, hg_eq]; ring

private theorem int_poly_prod_bounds {D B : ℕ} (qs : List ℤ[X])
    (hqs : ∀ q ∈ qs, q.natDegree ≤ D ∧ ∀ k, (q.coeff k).natAbs ≤ 2 ^ B) :
    qs.prod.natDegree ≤ qs.length * D ∧
    ∀ k, (qs.prod.coeff k).natAbs ≤ 2 ^ (qs.length * (D + B + 1)) := by
  induction qs with
  | nil =>
    simp only [List.prod_nil, Polynomial.natDegree_one, List.length_nil, zero_mul, le_refl, true_and]
    intro k
    rw [Polynomial.coeff_one]; split_ifs <;> simp
  | cons q rest ih =>
    have hq := hqs q (List.mem_cons_self)
    obtain ⟨hdeg_rest, hcoeff_rest⟩ := ih fun r hr => hqs r (List.mem_cons_of_mem q hr)
    rw [List.prod_cons, List.length_cons]
    refine ⟨(Polynomial.natDegree_mul_le.trans (Nat.add_le_add hq.1 hdeg_rest)).trans_eq (by ring), fun k => ?_⟩
    have hH1 : SLC.Uniform.Height q (2 ^ B) := fun i => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hq.2 i
    have hH2 : SLC.Uniform.Height rest.prod (2 ^ (rest.length * (D + B + 1))) := fun i => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hcoeff_rest i
    have hmul := (hH1.mul hH2 hq.1) k
    have hmul_nat : ((q * rest.prod).coeff k).natAbs ≤ (D + 1) * 2 ^ B * 2 ^ (rest.length * (D + B + 1)) := by
      rw [← Int.natCast_natAbs] at hmul; exact_mod_cast hmul
    have hD1 : D + 1 ≤ 2 ^ (D + 1) :=
      (nat_add_one_le_two_pow_3b D).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ D))
    calc ((q * rest.prod).coeff k).natAbs
        ≤ 2 ^ (D + 1) * 2 ^ B * 2 ^ (rest.length * (D + B + 1)) :=
          hmul_nat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD1))
      _ = 2 ^ ((rest.length + 1) * (D + B + 1)) := by
          simp only [← pow_add]; congr 1; ring

private theorem short_rational_point_pos_of_int_polys {D B : ℕ} (qs : List ℤ[X])
    (hqs : ∀ q ∈ qs, q.natDegree ≤ D ∧ ∀ k, (q.coeff k).natAbs ≤ 2 ^ B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ q ∈ qs, 0 < Polynomial.aeval t₀ q) :
    let Dp := (qs.length + 2) * (D + 1)
    let Bp := (qs.length + 2) * ((D + 1) + B + 3)
    ∃ ρ : ℚ, 0 < ρ ∧ ρ < 1 ∧
      (∀ q ∈ qs, 0 < Polynomial.aeval (ρ : ℝ) q) ∧
      (encodeRat ρ).length ≤ dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval (Dp + Bp) + 1) := by
  intro Dp Bp
  let qs' : List ℤ[X] := Polynomial.X :: (Polynomial.C 1 - Polynomial.X) :: qs
  have hqs' : ∀ q ∈ qs', q.natDegree ≤ D + 1 ∧ ∀ k, (q.coeff k).natAbs ≤ 2 ^ (B + 1) := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · refine ⟨by simp, fun k => ?_⟩
      rw [Polynomial.coeff_X]; split_ifs <;> simp [Nat.one_le_two_pow]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · refine ⟨(Polynomial.natDegree_sub_le _ _).trans (by simp), fun k => ?_⟩
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X]
        split_ifs <;> simp [Nat.one_le_two_pow]
      · exact ⟨(hqs q hq2).1.trans (Nat.le_succ _), fun k =>
          (hqs q hq2).2 k |>.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  let P_prod : ℤ[X] := qs'.prod
  obtain ⟨hdeg_P, hcoeff_P⟩ := int_poly_prod_bounds qs' hqs'
  have hdeg_Dp : P_prod.natDegree ≤ Dp := by
    have hlen : qs'.length = qs.length + 2 := by simp [qs']
    simpa [P_prod, hlen, Dp] using hdeg_P
  have hcoeff_Bp : ∀ k, (P_prod.coeff k).natAbs ≤ 2 ^ Bp := fun k => by
    refine (hcoeff_P k).trans (Nat.pow_le_pow_right (by decide) ?_)
    have hlen : qs'.length = qs.length + 2 := by simp [qs']
    rw [hlen]; dsimp [Bp]; nlinarith
  have hP_eval : Polynomial.aeval t₀ P_prod ≠ 0 := by
    change Polynomial.aeval t₀ (Polynomial.X * ((Polynomial.C 1 - Polynomial.X) * qs.prod)) ≠ 0
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_C, eq_intCast, Int.cast_one, Polynomial.aeval_X]
    have hprod_pos : 0 < Polynomial.aeval t₀ qs.prod := by
      clear hdeg_Dp hcoeff_Bp hdeg_P hcoeff_P hqs'
      induction qs with
      | nil => simp
      | cons q r ih =>
        rw [List.prod_cons, map_mul]
        exact mul_pos (hpos q List.mem_cons_self) (ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => hpos q' (List.mem_cons_of_mem _ hq')))
    exact mul_ne_zero ht₀.1.ne' (mul_ne_zero (by linarith [ht₀.2]) hprod_pos.ne')
  have hP_ne : P_prod ≠ 0 := fun h0 => hP_eval (by rw [h0, map_zero])
  let P_R : ℝ[X] := P_prod.map (algebraMap ℤ ℝ)
  have hPR_ne : P_R ≠ 0 := by
    intro h0; apply hP_ne; ext k
    have := congrArg (fun p : ℝ[X] => p.coeff k) h0
    simpa [P_R] using this
  have hP_evalR : ∀ x : ℝ, P_R.eval x = Polynomial.aeval x P_prod := fun x => by
    rw [Polynomial.aeval_def, show P_R = P_prod.map (algebraMap ℤ ℝ) from rfl, Polynomial.eval_map]
  have h0_root : (0 : ℝ) ∈ P_R.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne, Polynomial.IsRoot.def, hP_evalR]
    change Polynomial.aeval (0 : ℝ) (Polynomial.X * ((Polynomial.C 1 - Polynomial.X) * qs.prod)) = 0
    simp
  have h1_root : (1 : ℝ) ∈ P_R.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne, Polynomial.IsRoot.def, hP_evalR]
    change Polynomial.aeval (1 : ℝ) (Polynomial.X * ((Polynomial.C 1 - Polynomial.X) * qs.prod)) = 0
    simp
  let L_set := P_R.roots.toFinset.filter (· < t₀)
  let U_set := P_R.roots.toFinset.filter (t₀ < ·)
  have hL_ne : L_set.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_root, ht₀.1⟩⟩
  have hU_ne : U_set.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1_root, ht₀.2⟩⟩
  let α := L_set.max' hL_ne
  let β := U_set.min' hU_ne
  have hα_mem : α ∈ L_set := Finset.max'_mem L_set hL_ne
  have hβ_mem : β ∈ U_set := Finset.min'_mem U_set hU_ne
  have hα_lt : α < t₀ := (Finset.mem_filter.mp hα_mem).2
  have hβ_gt : t₀ < β := (Finset.mem_filter.mp hβ_mem).2
  have hα_nn : 0 ≤ α := Finset.le_max' L_set 0 (Finset.mem_filter.mpr ⟨h0_root, ht₀.1⟩)
  have hβ_le : β ≤ 1 := Finset.min'_le U_set 1 (Finset.mem_filter.mpr ⟨h1_root, ht₀.2⟩)
  have hα_root : Polynomial.aeval α P_prod = 0 := by
    rw [← hP_evalR]
    exact (Polynomial.mem_roots hPR_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hα_mem).1)
  have hβ_root : Polynomial.aeval β P_prod = 0 := by
    rw [← hP_evalR]
    exact (Polynomial.mem_roots hPR_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hβ_mem).1)
  have hsep := int_poly_root_separation hP_ne hP_ne hdeg_Dp hdeg_Dp hcoeff_Bp hcoeff_Bp
    (hα_lt.trans hβ_gt).ne hα_root hβ_root
  let E_sep : ℕ := SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval (Dp + Bp)
  have hsep' : (2 : ℝ) ^ (-(E_sep : ℤ)) ≤ β - α := by
    rw [_root_.zpow_neg, zpow_natCast]
    exact hsep.trans_eq (by rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr (hα_lt.trans hβ_gt)))
  have hα_lt_2 : α < (2 : ℝ) ^ 1 := hα_lt.trans (ht₀.2.trans (by norm_num))
  obtain ⟨ρf, _, hρ_int, hρ_len⟩ :=
    exists_short_dyadics_in_interval 1 E_sep 1 hα_nn (hα_lt.trans hβ_gt) hsep' hα_lt_2
  let ρ := ρf 0
  have hρ_ab := hρ_int 0
  refine ⟨ρ, by exact_mod_cast hα_nn.trans_lt hρ_ab.1, by exact_mod_cast hρ_ab.2.trans_le hβ_le, fun q hq => ?_, hρ_len 0⟩
  have hq_pos_t₀ : 0 < Polynomial.aeval t₀ q := hpos q hq
  have hq_no_root : ∀ x ∈ Set.Ioo α β, Polynomial.aeval x q ≠ 0 := by
    intro x hx hqx
    have hx_root : x ∈ P_R.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne, Polynomial.IsRoot.def, hP_evalR]
      change Polynomial.aeval x (Polynomial.X * ((Polynomial.C 1 - Polynomial.X) * qs.prod)) = 0
      have hqdvd : q ∣ qs.prod := List.dvd_prod hq
      rcases hqdvd with ⟨rest, hrest⟩
      rw [hrest, map_mul, map_mul, map_mul, hqx, zero_mul, mul_zero, mul_zero]
    rcases lt_trichotomy x t₀ with hxt | rfl | hxt
    · exact absurd (Finset.le_max' L_set x (Finset.mem_filter.mpr ⟨hx_root, hxt⟩)) (not_le_of_gt hx.1)
    · exact hq_pos_t₀.ne' hqx
    · exact absurd (Finset.min'_le U_set x (Finset.mem_filter.mpr ⟨hx_root, hxt⟩)) (not_le_of_gt hx.2)
  by_contra hle; push Not at hle
  let qR : ℝ[X] := q.map (algebraMap ℤ ℝ)
  have hqR_eval : ∀ x : ℝ, qR.eval x = Polynomial.aeval x q := fun x => by
    rw [Polynomial.aeval_def, show qR = q.map (algebraMap ℤ ℝ) from rfl, Polynomial.eval_map]
  rw [← hqR_eval] at hle hq_pos_t₀
  rcases le_or_gt (ρ : ℝ) t₀ with hle_ρ | hgt_ρ
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle_ρ qR.continuous.continuousOn ⟨hle, hq_pos_t₀.le⟩
    exact hq_no_root z ⟨hρ_ab.1.trans_le hz.1, hz.2.trans_lt hβ_gt⟩ (by rwa [← hqR_eval])
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hgt_ρ.le qR.continuous.continuousOn ⟨hle, hq_pos_t₀.le⟩
    exact hq_no_root z ⟨hα_lt.trans_le hz.1, hz.2.trans_lt hρ_ab.2⟩ (by rwa [← hqR_eval])

/-- Single-step check inside `thm27EraseStepCand` separated out for modular completeness proofs. -/
def thm27EraseSingleOk (wL_t uN us_t wIdx_t wStep : Word) : Word :=
  let wActs := fst wStep
  let wg := fst (fst (sndWord wStep))
  let wa := fst (sndWord (fst (sndWord wStep)))
  let wb := fst (sndWord (sndWord (fst (sndWord wStep))))
  let wM := sndWord (sndWord (sndWord (fst (sndWord wStep))))
  let uDMax := fst (sndWord (sndWord wStep))
  let rpart := sndWord (sndWord (sndWord wStep))
  let wDen := fst rpart
  let wNumMat := fst (sndWord rpart)
  let wQnn := fst (sndWord (sndWord rpart))
  let wKTNum := fst (sndWord (sndWord (sndWord rpart)))
  let wEqQ := sndWord (sndWord (sndWord (sndWord rpart)))
  let wK := actsK wActs
  let uDActs := actsDMax wActs
  let uDMax2 := (true :: uDActs) ++ (true :: uDMax)
  if !(thm27ActsOkWord wL_t uN us_t wActs).isEmpty &&
     !(isValidUnaryWord uDMax).isEmpty &&
     !(ratRootIntervalOkWord wg wa wb).isEmpty &&
     !(ratLtWord wb (encodeRat 1)).isEmpty &&
     !(ratPolyPosAtRootWord wa wb wM wDen).isEmpty &&
     (unaryLtWord (true :: uDMax) (listLengthUnaryWord wDen)).isEmpty &&
     !(isMatPolyLenLeWord wNumMat us_t [true] uDMax).isEmpty &&
     !(isMatPolyLenLeWord wQnn us_t [true] uDMax).isEmpty &&
     !(isMatPolyLenLeWord wKTNum us_t [true] uDMax).isEmpty &&
     !(isMatPolyLenLeWord wEqQ us_t [true] uDMax).isEmpty &&
     !(ratPolyPosAtRootWord wa wb wM (matEntryWord wNumMat wIdx_t [])).isEmpty then
    let wOnes := pair (ofFnUnaryWord (fun _ => pair (encodeRat 1) []) us_t) []
    let wDenMat := diagScalarPolyMatWord wDen [true]
    let wKT := matTransposeWord us_t wK
    let perJ := ofFnUnaryWithWord (fun q =>
      let rp := fst q
      let ju := sndWord q
      let wg' := fst (fst rp)
      let wa' := fst (sndWord (fst rp))
      let wb' := fst (sndWord (sndWord (fst rp)))
      let wM' := sndWord (sndWord (sndWord (fst rp)))
      let wNum' := fst (sndWord rp)
      let wQnn' := fst (sndWord (sndWord rp))
      let wKTN' := fst (sndWord (sndWord (sndWord rp)))
      let wEqQ' := sndWord (sndWord (sndWord (sndWord rp)))
      boolWord (!(ratPolyNonnegAtRootWord wg' wa' wb' wM' (matEntryWord wNum' ju [])
          (matEntryWord wQnn' ju [])).isEmpty &&
        !(ratPolyEqMulWord (matEntryWord wKTN' ju []) wg' (matEntryWord wEqQ' ju [])).isEmpty))
      us_t (pair (pair wg (pair wa (pair wb wM))) (pair wNumMat (pair wQnn (pair wKTNum wEqQ))))
    if !(ratPolyMatMulEqWord wOnes wNumMat wDenMat [true] [true] us_t uDMax2).isEmpty &&
       !(ratPolyMatMulEqWord wKT wNumMat wKTNum us_t [true] us_t uDMax2).isEmpty &&
       (perJ == ofFnUnaryWord (fun _ => [true]) us_t) then
      [true]
    else []
  else []

private theorem thm27EraseStepCand_eq_singleOk (ranking : Bool) (p : Word) :
    let q := fst p
    let ut := sndWord p
    let head := fst q
    let tail := sndWord q
    let wRows := fst (fst head)
    let uN := sndWord (fst head)
    let uR := fst (sndWord head)
    let wSels := sndWord (sndWord head)
    let wIdxs := fst tail
    let wSteps := sndWord tail
    thm27EraseStepCand ranking p =
      thm27EraseSingleOk
        (pencilSubMatWord wRows uN (listGetWord ut wSels) (boolWord ranking))
        uN (unarySubWord uR ut) (listGetWord ut wIdxs) (listGetWord ut wSteps) := rfl

/-- Explicit `Polynomial ℕ` bounding a single `thm27EraseStepCand` step certificate length. -/
noncomputable def thm27EraseStepBitsPoly : Polynomial ℕ :=
  let L := Polynomial.X
  let mPoly := lemma25TestBitsPoly.comp (Polynomial.C 3 * L + Polynomial.C 1)
  let bDetPoly := (Polynomial.C 2 * L + Polynomial.C 1 + mPoly) * L + L * L
  let dPoly := Polynomial.C 2 * L * L + Polynomial.C 1
  let bEPoly := bDetPoly + Polynomial.C 3 * L + mPoly + Polynomial.C 4
  let bGPoly := dPoly * (Polynomial.C 3 * bEPoly + Polynomial.C 3)
  let bQPoly := (Polynomial.C 2 * dPoly + Polynomial.C 1 + (dPoly + Polynomial.C 1) * bGPoly + bEPoly + Polynomial.C 3) *
      (Polynomial.C 2 * dPoly + Polynomial.C 2) + (dPoly + Polynomial.C 1) * bGPoly + Polynomial.C 10
  let algArg := dPoly + bEPoly + (dPoly + Polynomial.C 1) + bEPoly + Polynomial.C 4
  let dpPoly := (L + Polynomial.C 4) * (dPoly + Polynomial.C 1)
  let bpPoly := (L + Polynomial.C 4) * (dPoly + bEPoly + Polynomial.C 5)
  let sepLen := dyadicWitnessPoly.comp (Polynomial.C 1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.comp (dpPoly + bpPoly) + Polynomial.C 1)
  let rootBound := (dPoly + Polynomial.C 1) * algPointBitsExpPoly.comp algArg +
    Polynomial.C 64 * (algPointBitsExpPoly.comp algArg + sepLen + Polynomial.C 10)
  let matBound := L * (Polynomial.C 2 * (Polynomial.C 2 * (dPoly *
    (Polynomial.C 2 * (Polynomial.C 3 * bQPoly + Polynomial.C 7) + Polynomial.C 2)) + Polynomial.C 2) + Polynomial.C 2)
  let denBound := dPoly * (Polynomial.C 2 * (Polynomial.C 3 * bQPoly + Polynomial.C 7) + Polynomial.C 2)
  Polynomial.C 64 * (thm27ActsBitsPoly + rootBound + dPoly + denBound + Polynomial.C 4 * matBound + Polynomial.C 64)

private theorem matEntryWord_encodeRatPolyMat_top {R C : ℕ} (M : Fin R → Fin C → List ℚ)
    (i : Fin R) (j : Fin C) :
    matEntryWord (encodeRatPolyMat M) (unary i.val) (unary j.val) = encodeRatPolyList (M i j) := by
  unfold matEntryWord encodeRatPolyMat
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList _ _ (by simp),
    List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_ofFn, Fin.cast_mk, Fin.eta, id_eq]

private theorem ones_row_mat_eq (s' : ℕ) :
    pair (ofFnUnaryWord (fun _ => pair (encodeRat 1) []) (unary s')) [] =
      encodeRatPolyMat (fun (_ : Fin 1) (_ : Fin s') => ([1] : List ℚ)) := by
  have h1 : encodeList id ((List.finRange s').map fun _ => pair (encodeRat 1) []) =
      encodeList encodeRatPolyList (List.ofFn fun _ : Fin s' => [1]) := by
    rw [encodeList_eq_encodeList_id encodeRatPolyList]
    congr 1
    apply List.ext_getElem <;> simp [encodeRatPolyList, encodeList_cons, encodeList_nil]
  have hfin1 : List.finRange 1 = [0] := rfl
  rw [encodeRatPolyMat, ofFnUnaryWord_eq, hfin1, encodeList_cons, encodeList_nil, h1]

private theorem thm27EraseStep_len_bound
    {L s' D_e B_e B_q_cap wActs_len wgs_len wa_len wb_len wM_len wDen_len wNum_len wQnn_len wKTN_len wEqQ_len wStep_len : ℕ}
    (hs'_w : s' ≤ L)
    (hDe : D_e = 2 * L * L + 1)
    (hDe3 : 3 ≤ D_e)
    (hBe : B_e ≤ ((2 * L + 1 + lemma25TestBitsPoly.eval (3 * L + 1)) * L + L * L) +
      3 * L + lemma25TestBitsPoly.eval (3 * L + 1) + 4)
    (hBq : B_q_cap = (2 * D_e + 1 + (D_e + 1) * (D_e * (3 * B_e + 3)) + B_e + 3) * (2 * D_e + 2) +
      (D_e + 1) * (D_e * (3 * B_e + 3)) + 10)
    (hActs : wActs_len ≤ thm27ActsBitsPoly.eval L)
    (hgs : wgs_len ≤ (D_e + 1) * algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
      16 * (algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
        dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
          ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10) + 100)
    (ha : wa_len ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
      dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
        ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10)
    (hb : wb_len ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
      dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
        ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10)
    (hM : wM_len ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) + 10)
    (hDen : wDen_len ≤ (D_e + 1) * (2 * (3 * B_q_cap + 7) + 2))
    (hNum : wNum_len ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2))
    (hQnn : wQnn_len ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2))
    (hKTN : wKTN_len ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2))
    (hEqQ : wEqQ_len ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2))
    (hStep : wStep_len ≤ 2 * wActs_len + 4 * wgs_len + 8 * wa_len + 16 * wb_len + 16 * wM_len +
      4 * D_e + 8 * wDen_len + 16 * wNum_len + 32 * wQnn_len + 64 * wKTN_len + 64 * wEqQ_len + 128) :
    wStep_len ≤ thm27EraseStepBitsPoly.eval L := by
  let mVal := lemma25TestBitsPoly.eval (3 * L + 1)
  let bDetVal := (2 * L + 1 + mVal) * L + L * L
  let bEVal := bDetVal + 3 * L + mVal + 4
  let bGVal := D_e * (3 * bEVal + 3)
  let bQVal := (2 * D_e + 1 + (D_e + 1) * bGVal + bEVal + 3) * (2 * D_e + 2) + (D_e + 1) * bGVal + 10
  let algVal := algPointBitsExpPoly.eval (D_e + bEVal + (D_e + 1) + bEVal + 4)
  let sepVal := dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
    ((L + 4) * (D_e + 1) + (L + 4) * (D_e + bEVal + 5)) + 1)
  let rootVal := (D_e + 1) * algVal + 64 * (algVal + sepVal + 10)
  let matVal := L * (2 * (2 * (D_e * (2 * (3 * bQVal + 7) + 2)) + 2) + 2)
  let denVal := D_e * (2 * (3 * bQVal + 7) + 2)
  have hBe_val : B_e ≤ bEVal := hBe
  have hBq_val : B_q_cap ≤ bQVal := by
    rw [hBq]
    have hbg : D_e * (3 * B_e + 3) ≤ bGVal := by dsimp [bGVal]; gcongr
    dsimp [bQVal]; gcongr
  have hMat_cmp : s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2) ≤
      L * (2 * (2 * ((D_e + 1) * (2 * (3 * bQVal + 7) + 2)) + 2) + 2) := by
    calc s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2)
        ≤ L * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2) :=
          Nat.mul_le_mul_right _ hs'_w
      _ ≤ L * (2 * (2 * ((D_e + 1) * (2 * (3 * bQVal + 7) + 2)) + 2) + 2) := by
          simp only [one_mul]; gcongr
  have h3Mat : 3 * (L * (2 * (2 * ((D_e + 1) * (2 * (3 * bQVal + 7) + 2)) + 2) + 2)) ≤ 4 * matVal := by
    dsimp [matVal]
    have hDe_scale : 3 * (D_e + 1) ≤ 4 * D_e := by omega
    have hmul_le : L * (3 * (2 * (2 * ((D_e + 1) * (2 * (3 * bQVal + 7) + 2)) + 2) + 2)) ≤
        L * (4 * (2 * (2 * (D_e * (2 * (3 * bQVal + 7) + 2)) + 2) + 2)) := by
      refine Nat.mul_le_mul_left L ?_
      set C := 2 * (3 * bQVal + 7) + 2
      have hC : 3 * (2 * (2 * ((D_e + 1) * C) + 2) + 2) = 12 * ((D_e + 1) * C) + 18 := by ring
      have hC' : 4 * (2 * (2 * (D_e * C) + 2) + 2) = 16 * (D_e * C) + 24 := by ring
      rw [hC, hC']
      have h1 : 12 * ((D_e + 1) * C) ≤ 16 * (D_e * C) := by
        calc 12 * ((D_e + 1) * C) = 4 * (3 * (D_e + 1)) * C := by ring
          _ ≤ 4 * (4 * D_e) * C := Nat.mul_le_mul_right C (Nat.mul_le_mul_left 4 hDe_scale)
          _ = 16 * (D_e * C) := by ring
      omega
    linarith
  have hDen_cmp : wDen_len ≤ 2 * denVal := by
    have h1 : wDen_len ≤ (D_e + 1) * (2 * (3 * bQVal + 7) + 2) :=
      hDen.trans (Nat.mul_le_mul_left _ (by gcongr))
    have h2 : (D_e + 1) * (2 * (3 * bQVal + 7) + 2) ≤ 2 * denVal := by
      dsimp [denVal]
      exact (Nat.mul_le_mul_right _ (by omega : D_e + 1 ≤ 2 * D_e)).trans_eq (Nat.mul_assoc 2 D_e _)
    exact h1.trans h2
  have halg_mono : algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) ≤ algVal :=
    monotone_eval_nat algPointBitsExpPoly (by omega)
  have hsep_mono : dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
      ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) ≤ sepVal := by
    have h1 : (s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5) ≤
        (L + 4) * (D_e + 1) + (L + 4) * (D_e + bEVal + 5) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) (by omega))
    have h2 := monotone_eval_nat SLC.Routes.ShortA5Bounds.rootSepExpPoly h1
    exact monotone_eval_nat dyadicWitnessPoly (Nat.add_le_add_right (Nat.add_le_add_left h2 1) 1)
  have hroot_sum : 4 * wgs_len + 8 * wa_len + 16 * wb_len + 16 * wM_len ≤ 64 * rootVal := by
    have hgs' : wgs_len ≤ (D_e + 1) * algVal + 16 * (algVal + sepVal + 10) + 100 :=
      hgs.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ halg_mono)
        (Nat.mul_le_mul_left 16 (by omega))) 100)
    have ha' : wa_len ≤ algVal + sepVal + 10 := ha.trans (by omega)
    have hb' : wb_len ≤ algVal + sepVal + 10 := hb.trans (by omega)
    have hM' : wM_len ≤ algVal + 10 := hM.trans (by omega)
    dsimp [rootVal]
    omega
  have heval_poly : thm27EraseStepBitsPoly.eval L =
      64 * (thm27ActsBitsPoly.eval L + rootVal + D_e + denVal + 4 * matVal + 64) := by
    simp only [thm27EraseStepBitsPoly, mVal, bDetVal, bEVal, bGVal, bQVal, algVal, sepVal,
      rootVal, matVal, denVal, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← hDe]
  have h4mat' : 16 * wNum_len + 32 * wQnn_len + 64 * wKTN_len + 64 * wEqQ_len ≤
      64 * (4 * matVal) := by
    have hNm := hNum.trans hMat_cmp
    have hQm := hQnn.trans hMat_cmp
    have hKm := hKTN.trans hMat_cmp
    have hEm := hEqQ.trans hMat_cmp
    omega
  rw [heval_poly]
  omega

private theorem exists_short_erase_cert {n r s : ℕ} (P : Rows n r) (ranking : Bool)
    (ι : Fin (s + 1) → Fin r) (hs1 : s + 1 ≤ r) (wa_w : ShortActsWitness P ranking ι)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) {w₀ : Fin (s + 1) → ℝ}
    (hsep : SLC.Saturated.Separator (wa_w.K_rat.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t₀)) w₀)
    {idx : Fin (s + 1)} (hidx_pos : 0 < w₀ idx) :
    ∃ wStep : Word,
      (!(thm27EraseSingleOk
        (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
          (encodeList unary (List.ofFn fun j : Fin (s + 1) => (ι j).val)) (boolWord ranking))
        (unary n) (unary (s + 1)) (unary idx.val) wStep).isEmpty) = true ∧
      wStep.length ≤ thm27EraseStepBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length := by
  classical
  set w := encodePackedRows ⟨n, r, P⟩
  have hconv := encodePackedRows_converse_bounds P
  have hn_w : n ≤ w.length := hconv.1
  have hr_w : r ≤ w.length := hconv.2.1
  let s' := s + 1
  have hs'_w : s' ≤ w.length := hs1.trans hr_w
  have hrk_w : wa_w.rk ≤ w.length := wa_w.hrk.trans hn_w
  let m := SLC.Uniform.normalizedBits wa_w.rk (w.length + 2) (s'.log2 + 1)
  have hm_le : m ≤ lemma25TestBitsPoly.eval (3 * w.length + 1) := by
    have hlog : s'.log2 ≤ w.length :=
      (log2_mono_3b hs'_w).trans (log2_le_of_le_two_pow Nat.lt_two_pow_self.le)
    have hphi := (m_le_testBits_self wa_w.rk s' w.length m rfl).trans
      ((SLC.Uniform.phi_testBits_le_fixed (b := w.length + 1) (s := s') wa_w.hrk).trans
        (lemma25TestBound_le_poly n (w.length + 1) s'.log2))
    exact hphi.trans (monotone_eval_nat lemma25TestBitsPoly (by omega))
  -- Vertex of K_rat(t₀)ᵀ *ᵥ x = 0, ∑ x = 1, x ≥ 0 maximizing x idx
  let K_t₀ : Matrix (Fin s') (Fin s') ℝ :=
    wa_w.K_rat.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t₀)
  let E : Matrix (Fin (s' + 1)) (Fin s') ℝ := fun i j =>
    if hi : i.val < s' then K_t₀ j ⟨i.val, hi⟩ else 1
  let e_rhs : Fin (s' + 1) → ℝ := fun i => if i.val < s' then 0 else 1
  let I_mat : Matrix (Fin s') (Fin s') ℝ := 1
  let i_rhs : Fin s' → ℝ := 0
  let obj : Fin s' → ℝ := Pi.single idx 1
  have hE₀ : E *ᵥ w₀ = e_rhs := by
    ext i; dsimp only [E, e_rhs, mulVec, dotProduct]
    by_cases hi : i.val < s'
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      have h0 := congrFun hsep.annihilate ⟨i.val, hi⟩
      simpa [K_t₀, mulVec, dotProduct, Matrix.transpose_apply] using h0
    · simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul]
      exact hsep.total
  have hI₀ : ∀ i, i_rhs i ≤ (I_mat *ᵥ w₀) i := fun i => by
    simpa [I_mat, i_rhs] using hsep.nonnegative i
  have hker_zero : ∀ v : Fin s' → ℝ, E *ᵥ v = 0 → (∀ i, 0 ≤ (I_mat *ᵥ v) i) → v = 0 := by
    intro v hv hnn
    have hsum0 : ∑ j : Fin s', v j = 0 := by
      have hlast := congrFun hv ⟨s', Nat.lt_succ_self s'⟩
      simpa [E, mulVec, dotProduct] using hlast
    have hnn' : ∀ j, 0 ≤ v j := fun j => by simpa [I_mat] using hnn j
    ext j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn' k)).mp hsum0 j (Finset.mem_univ j)
  obtain ⟨tag, x₁, hdet_ne, hM_eq, hE₁, hI₁, hobj₁⟩ :=
    poly_ineq_eq_vertex E e_rhs I_mat i_rhs obj w₀ hE₀ hI₀
      (fun v hv hEv hIv _ => absurd (hker_zero v hEv hIv) hv)
      (fun v hv hEv hIv => absurd (hker_zero v hEv (fun i => (hIv i).ge)) hv)
  -- Check that `x₁ idx > 0`
  have hx₁_idx : 0 < x₁ idx := by
    have h0 : w₀ idx = obj ⬝ᵥ w₀ := by simp [obj, dotProduct, Pi.single_apply, ite_mul]
    have h1 : x₁ idx = obj ⬝ᵥ x₁ := by simp [obj, dotProduct, Pi.single_apply, ite_mul]
    linarith
  have hx₁_nn : ∀ j, 0 ≤ x₁ j := fun j => by simpa [I_mat, i_rhs] using hI₁ j
  have hx₁_sum : ∑ j, x₁ j = 1 := by
    have hlast := congrFun hE₁ ⟨s', Nat.lt_succ_self s'⟩
    simpa [E, e_rhs, mulVec, dotProduct] using hlast
  -- Build integer polynomial matrix `M_int` and `rhs_int` for `tag`
  let rowInt : Fin (s' + 1) ⊕ Fin s' ⊕ Fin s' → Fin s' → ℤ[X] := fun t j => match t with
    | .inl i => if hi : i.val < s' then wa_w.U_int j ⟨i.val, hi⟩ else 1
    | .inr (.inl i) => if i = j then 1 else 0
    | .inr (.inr k) => if k = j then 1 else 0
  let rhsInt : Fin (s' + 1) ⊕ Fin s' ⊕ Fin s' → ℤ[X] := fun t => match t with
    | .inl i => if i.val < s' then 0 else 1
    | _ => 0
  let M_int : Matrix (Fin s') (Fin s') ℤ[X] := fun a j => rowInt (tag a) j
  let v_rhs_int : Fin s' → ℤ[X] := fun a => rhsInt (tag a)
  let evHom : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (algebraMap ℤ ℝ) t₀
  have hcomp_hom : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ :=
    RingHom.ext fun _ => by simp
  have hcomp_alg : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ :=
    RingHom.ext fun _ => by simp
  have hrow_ev : ∀ t j, evHom (rowInt t j) =
      (match t with | .inl i => E i | .inr (.inl i) => I_mat i | .inr (.inr k) => Pi.single k 1) j := by
    intro t j; rcases t with i | i | k
    · by_cases hi : i.val < s'
      · dsimp only [rowInt, E, K_t₀, evHom]
        rw [dif_pos hi, dif_pos hi, wa_w.hK_eq]
        simp only [Matrix.map_apply, SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp_hom]
      · simp [rowInt, E, hi, evHom]
    · by_cases hij : i = j <;> simp [rowInt, I_mat, Matrix.one_apply, hij, evHom]
    · by_cases hkj : k = j <;> simp [rowInt, Pi.single_apply, hkj, evHom]
  have hrhs_ev : ∀ t, evHom (rhsInt t) =
      (match t with | .inl i => e_rhs i | .inr (.inl i) => i_rhs i | .inr (.inr _) => 0) := by
    intro t; rcases t with i | i | k
    · by_cases hi : i.val < s' <;> simp [rhsInt, e_rhs, hi, evHom]
    · simp [rhsInt, i_rhs, evHom]
    · simp [rhsInt, evHom]
  let rowOf : Fin (s' + 1) ⊕ Fin s' ⊕ Fin s' → (Fin s' → ℝ) := fun t => match t with
    | .inl i => E i | .inr (.inl i) => I_mat i | .inr (.inr k) => Pi.single k 1
  let rhsOf : Fin (s' + 1) ⊕ Fin s' ⊕ Fin s' → ℝ := fun t => match t with
    | .inl i => e_rhs i | .inr (.inl i) => i_rhs i | .inr (.inr _) => 0
  let M_real : Matrix (Fin s') (Fin s') ℝ := Matrix.of (fun a => rowOf (tag a))
  have hdet_real : M_real.det ≠ 0 := by
    convert hdet_ne using 2
    ext a b; dsimp [M_real, rowOf]; rcases tag a with i | i | k <;> rfl
  have hM_real_eq : M_real *ᵥ x₁ = fun a => rhsOf (tag a) := by
    convert hM_eq using 1
    · congr 1; ext a b; dsimp [M_real, rowOf]; rcases tag a with i | i | k <;> rfl
    · ext a; dsimp [rhsOf]; rcases tag a with i | i | k <;> rfl
  have hM_ev : M_int.map evHom = M_real := by
    ext a j; dsimp only [M_real, rowOf, Matrix.map_apply, Matrix.of_apply]; exact hrow_ev (tag a) j
  have hdet_ev : evHom M_int.det ≠ 0 := by
    have hd := RingHom.map_det evHom M_int
    change evHom M_int.det = (M_int.map evHom).det at hd
    rw [hd, hM_ev]; exact hdet_real
  have hM_real_inj : Function.Injective M_real.mulVec := by
    intro u v huv
    have h0 : M_real *ᵥ (u - v) = 0 := by
      change M_real.mulVec (u - v) = 0
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hadj : M_real.adjugate *ᵥ (M_real *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hzero : u - v = 0 := by
      ext j
      have hj := congrFun hadj j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
      exact hj.resolve_left hdet_real
    exact sub_eq_zero.mp hzero
  -- Choose sign `sgn ∈ {1, -1}` so `0 < evHom (sgn • M_int.det)`
  let sgn : ℤ := if 0 < evHom M_int.det then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> decide
  have hsgn_ev_pos : 0 < (sgn : ℝ) * evHom M_int.det := by
    dsimp [sgn]; split_ifs with hp
    · simpa using hp
    · have hlt : evHom M_int.det < 0 := lt_of_le_of_ne (not_lt.mp hp) hdet_ev
      push_cast; linarith
  let Den_int : ℤ[X] := Polynomial.C sgn * M_int.det
  let Num_int : Fin s' → ℤ[X] := fun j => Polynomial.C sgn * (M_int.adjugate *ᵥ v_rhs_int) j
  let KTNum_int : Fin s' → ℤ[X] := wa_w.U_intᵀ *ᵥ Num_int
  have hDen_ev : Polynomial.aeval t₀ Den_int = (sgn : ℝ) * evHom M_int.det := by
    dsimp [Den_int]
    rw [map_mul, Polynomial.aeval_C, eq_intCast]
    simp [evHom, Polynomial.aeval_def, Polynomial.coe_eval₂RingHom]
  have hDen_pos : 0 < Polynomial.aeval t₀ Den_int := by rw [hDen_ev]; exact hsgn_ev_pos
  have hM_mul_Num : M_int *ᵥ Num_int = Den_int • v_rhs_int := by
    have hadj : M_int *ᵥ (M_int.adjugate *ᵥ v_rhs_int) = M_int.det • v_rhs_int := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hNum_smul : Num_int = Polynomial.C sgn • (M_int.adjugate *ᵥ v_rhs_int) := rfl
    rw [hNum_smul, Matrix.mulVec_smul, hadj, smul_smul]
  have hNum_ev_eq : ∀ j, Polynomial.aeval t₀ (Num_int j) = Polynomial.aeval t₀ Den_int * x₁ j := by
    have hv_eq : (fun j => Polynomial.aeval t₀ (Num_int j)) = Polynomial.aeval t₀ Den_int • x₁ := by
      have hLHS : M_real *ᵥ (fun j => evHom (Num_int j)) = M_real *ᵥ (evHom Den_int • x₁) := by
        have h1 : (M_int.map evHom) *ᵥ (fun j => evHom (Num_int j)) =
            fun a => evHom ((M_int *ᵥ Num_int) a) := by
          funext a; exact (RingHom.map_mulVec evHom M_int Num_int a).symm
        have h2 : M_real *ᵥ (evHom Den_int • x₁) = evHom Den_int • (M_real *ᵥ x₁) :=
          Matrix.mulVec_smul _ _ _
        rw [← hM_ev, h1, hM_mul_Num, hM_ev, h2, hM_real_eq]
        ext a
        change evHom (Den_int * v_rhs_int a) = evHom Den_int * _
        rw [map_mul, hrhs_ev (tag a)]
      exact hM_real_inj hLHS
    intro j
    simpa [evHom, Polynomial.aeval_def, Polynomial.coe_eval₂RingHom] using congrFun hv_eq j
  -- Because `M_real *ᵥ x₁ = rhs_real` and `∑ x₁ = 1 ≠ 0`, `tag` MUST hit `.inl ⟨s', ...⟩`, hence `∑ Num_int = Den_int` identically!
  have hsum_row_hit : ∃ a₀ : Fin s', tag a₀ = .inl ⟨s', Nat.lt_succ_self s'⟩ := by
    by_contra hno
    have hrhs0 : ∀ a, (match tag a with | .inl i => e_rhs i | .inr (.inl i) => i_rhs i | .inr (.inr _) => 0) = 0 := by
      intro a
      rcases hta : tag a with i | i | k
      · have hne : i.val ≠ s' := fun h => hno ⟨a, by rw [hta]; congr; exact Fin.ext h⟩
        have hlt : i.val < s' := by omega
        simp [e_rhs, hlt]
      · simp [i_rhs]
      · rfl
    have hzero : M_real *ᵥ x₁ = 0 := by
      rw [hM_real_eq]; ext a; exact hrhs0 a
    have hx0 : x₁ = 0 := hM_real_inj (by simpa using hzero)
    rw [hx0] at hx₁_sum
    simp at hx₁_sum
  have hsum_Num : ∑ j, Num_int j = Den_int := by
    obtain ⟨a₀, ha₀⟩ := hsum_row_hit
    have hrow := congrFun hM_mul_Num a₀
    simp only [mulVec, dotProduct, M_int, rowInt, v_rhs_int, rhsInt, ha₀,
      lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul, mul_one] at hrow
    exact hrow
  -- Also at `t₀`, `KTNum_int` vanishes everywhere
  have hKTNum_ev : ∀ j, Polynomial.aeval t₀ (KTNum_int j) = 0 := by
    intro j
    have h1 : Polynomial.aeval t₀ (KTNum_int j) =
        ∑ i, evHom (wa_w.U_int i j) * Polynomial.aeval t₀ (Num_int i) := by
      simp only [KTNum_int, mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul,
        evHom, Polynomial.aeval_def, Polynomial.coe_eval₂RingHom]
    rw [h1]
    simp_rw [hNum_ev_eq, mul_left_comm _ (Polynomial.aeval t₀ Den_int), ← Finset.mul_sum]
    have hE_k := congrFun hE₁ ⟨j.val, j.isLt.trans (Nat.lt_succ_self s')⟩
    have hj_ev : ∑ i, evHom (wa_w.U_int i j) * x₁ i = 0 := by
      simpa [E, e_rhs, K_t₀, wa_w.hK_eq, Matrix.map_apply, SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom,
        evHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp_hom,
        mulVec, dotProduct, j.isLt] using hE_k
    rw [hj_ev, mul_zero]
  -- Degree & height bounds on `M_int`, `Den_int`, `Num_int`, `KTNum_int`
  have hM_deg : SLC.Uniform.Degrees M_int (2 * wa_w.rk) := fun a j => by
    dsimp [M_int, rowInt]; rcases hta : tag a with i | i | k
    · by_cases hi : i.val < s' <;> simp [hi]
      exact wa_w.hU_deg j _
    · by_cases hij : i = j <;> simp [hij]
    · by_cases hkj : k = j <;> simp [hkj]
  have hM_ht : SLC.Uniform.Heights M_int (2 ^ m) := fun a j k => by
    dsimp [M_int, rowInt]; rcases hta : tag a with i | i | c
    · by_cases hi : i.val < s'
      · simp only [hi, ↓reduceDIte]
        rw [← Int.natCast_natAbs]
        exact_mod_cast wa_w.hU_ht j ⟨i.val, hi⟩ k
      · simp only [hi, ↓reduceDIte]
        by_cases hk : k = 0 <;> simp [Polynomial.coeff_one, hk]
        exact_mod_cast Nat.one_le_two_pow (n := m)
    · by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        by_cases hk : k = 0 <;> simp [Polynomial.coeff_one, hk]
        exact_mod_cast Nat.one_le_two_pow (n := m)
      · simp [hij]
    · by_cases hcj : c = j
      · simp only [hcj, ↓reduceIte]
        by_cases hk : k = 0 <;> simp [Polynomial.coeff_one, hk]
        exact_mod_cast Nat.one_le_two_pow (n := m)
      · simp [hcj]
  let D_e : ℕ := 2 * w.length * w.length + 1
  let B_det_e : ℕ := SLC.Uniform.detBits s' (2 * wa_w.rk) m
  let B_e : ℕ := B_det_e + 3 * w.length + m + 4
  have hD_e_gen : s' * (2 * wa_w.rk) ≤ D_e := by
    have : s' * (2 * wa_w.rk) ≤ w.length * (2 * w.length) :=
      Nat.mul_le_mul hs'_w (Nat.mul_le_mul_left 2 hrk_w)
    dsimp [D_e]; nlinarith
  have hDen_deg : Den_int.natDegree ≤ D_e := by
    have h1 := (Polynomial.natDegree_C_mul_le sgn M_int.det).trans hM_deg.det
    exact h1.trans (by nlinarith [hD_e_gen])
  have hNum_deg : ∀ j, (Num_int j).natDegree ≤ D_e := fun j => by
    dsimp [Num_int]
    have hsum_deg : (∑ a : Fin s', M_int.adjugate j a * v_rhs_int a).natDegree ≤ (s' - 1) * (2 * wa_w.rk) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      have hvr : (v_rhs_int a).natDegree = 0 := by
        dsimp [v_rhs_int, rhsInt]; rcases tag a with i | i | c
        · by_cases hi : i.val < s' <;> simp [hi]
        · simp
        · simp
      exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hM_deg.adj j a) hvr.le).trans_eq (Nat.add_zero _))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hsum_deg.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hD_e_gen))
  have hKTNum_deg : ∀ j, (KTNum_int j).natDegree ≤ D_e := fun j => by
    dsimp [KTNum_int]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    have hN : (Num_int i).natDegree ≤ (s' - 1) * (2 * wa_w.rk) := by
      dsimp [Num_int]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      have hvr : (v_rhs_int a).natDegree = 0 := by
        dsimp [v_rhs_int, rhsInt]; rcases tag a with k | k | c
        · by_cases hk : k.val < s' <;> simp [hk]
        · simp
        · simp
      exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hM_deg.adj i a) hvr.le).trans_eq (Nat.add_zero _))
    have hsum : 2 * wa_w.rk + (s' - 1) * (2 * wa_w.rk) = s' * (2 * wa_w.rk) := by
      have : 1 ≤ s' := Nat.succ_pos s
      calc 2 * wa_w.rk + (s' - 1) * (2 * wa_w.rk) = (1 + (s' - 1)) * (2 * wa_w.rk) := by ring
        _ = s' * (2 * wa_w.rk) := by rw [Nat.add_sub_of_le this]
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (wa_w.hU_deg i j) hN)).trans
      (hsum.symm ▸ hD_e_gen)
  have hDet_ht : SLC.Uniform.Height M_int.det (2 ^ B_det_e) :=
    (hM_ht.det hM_deg).mono (detHeight_le_two_pow_3b s' (2 * wa_w.rk) m)
  have hDen_coeff : ∀ k, (Den_int.coeff k).natAbs ≤ 2 ^ B_e := fun k => by
    dsimp [Den_int]
    rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
    have hs1_abs : sgn.natAbs = 1 := by dsimp [sgn]; split_ifs <;> decide
    rw [hs1_abs, one_mul]
    have h1 : (M_int.det.coeff k).natAbs ≤ 2 ^ B_det_e := by
      have := hDet_ht k; rw [← Int.natCast_natAbs] at this; exact_mod_cast this
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by dsimp [B_e]; omega))
  have hAdj_ht : SLC.Uniform.Heights M_int.adjugate (2 ^ B_det_e) := fun i j => by
    have hle : SLC.Uniform.detHeight (s' - 1) (2 * wa_w.rk) (2 ^ m) ≤
        SLC.Uniform.detHeight s' (2 * wa_w.rk) (2 ^ m) := by
      unfold SLC.Uniform.detHeight
      have hm_pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
      exact Nat.mul_le_mul (Nat.factorial_le (Nat.sub_le s' 1))
        (Nat.pow_le_pow_right (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hm_pos)) (Nat.sub_le s' 1))
    exact (hM_ht.adj hM_deg i j).mono (hle.trans (detHeight_le_two_pow_3b s' (2 * wa_w.rk) m))
  have hNum_ht_raw : ∀ j k, ((Num_int j).coeff k).natAbs ≤ 2 ^ (B_det_e + w.length) := fun j k => by
    dsimp [Num_int]
    rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
    have hs1_abs : sgn.natAbs = 1 := by dsimp [sgn]; split_ifs <;> decide
    rw [hs1_abs, one_mul]
    have hsum_h : SLC.Uniform.Height (∑ a, M_int.adjugate j a * v_rhs_int a)
        ((Finset.univ : Finset (Fin s')).card * 2 ^ B_det_e) := by
      apply SLC.Uniform.sum_height
      intro a _ k'
      have ha_r : v_rhs_int a = 0 ∨ v_rhs_int a = 1 := by
        dsimp [v_rhs_int, rhsInt]; rcases tag a with i | i | c
        · by_cases hi : i.val < s' <;> simp [hi]
        · simp
        · simp
      rcases ha_r with h0 | h1
      · simp [h0]
      · simpa [h1] using hAdj_ht j a k'
    have hnat : ((∑ a, M_int.adjugate j a * v_rhs_int a).coeff k).natAbs ≤ s' * 2 ^ B_det_e := by
      have := hsum_h k; rw [Finset.card_univ, Fintype.card_fin, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    calc ((∑ a, M_int.adjugate j a * v_rhs_int a).coeff k).natAbs
        ≤ s' * 2 ^ B_det_e := hnat
      _ ≤ 2 ^ w.length * 2 ^ B_det_e := Nat.mul_le_mul_right _ (hs'_w.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (B_det_e + w.length) := by rw [Nat.add_comm, pow_add]
  have hNum_coeff : ∀ j k, ((Num_int j).coeff k).natAbs ≤ 2 ^ B_e := fun j k =>
    (hNum_ht_raw j k).trans (Nat.pow_le_pow_right (by decide) (by dsimp [B_e]; omega))
  have hKTNum_coeff : ∀ j k, ((KTNum_int j).coeff k).natAbs ≤ 2 ^ B_e := fun j k => by
    have hsum_h : SLC.Uniform.Height (KTNum_int j)
        ((Finset.univ : Finset (Fin s')).card * ((2 * wa_w.rk + 1) * 2 ^ m * 2 ^ (B_det_e + w.length))) := by
      dsimp [KTNum_int]
      apply SLC.Uniform.sum_height
      intro i _
      have hUi : SLC.Uniform.Height (wa_w.U_int i j) (2 ^ m) := fun k' => by
        rw [← Int.natCast_natAbs]; exact_mod_cast wa_w.hU_ht i j k'
      have hNi : SLC.Uniform.Height (Num_int i) (2 ^ (B_det_e + w.length)) := fun k' => by
        rw [← Int.natCast_natAbs]; exact_mod_cast hNum_ht_raw i k'
      exact hUi.mul hNi (wa_w.hU_deg i j)
    have hnat : ((KTNum_int j).coeff k).natAbs ≤
        s' * ((2 * wa_w.rk + 1) * 2 ^ m * 2 ^ (B_det_e + w.length)) := by
      have := hsum_h k; rw [Finset.card_univ, Fintype.card_fin, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    have hs'_pow : s' ≤ 2 ^ w.length := hs'_w.trans Nat.lt_two_pow_self.le
    have h2rk : 2 * wa_w.rk + 1 ≤ 2 ^ (w.length + 2) := by
      have : 2 * wa_w.rk + 1 ≤ 2 * w.length + 2 := by omega
      have h2 : w.length + 1 ≤ 2 ^ (w.length + 1) :=
        (nat_add_one_le_two_pow_3b w.length).trans (Nat.pow_le_pow_right (by decide) (by omega))
      calc 2 * wa_w.rk + 1 ≤ 2 * (w.length + 1) := by omega
        _ ≤ 2 * 2 ^ (w.length + 1) := Nat.mul_le_mul_left 2 h2
        _ = 2 ^ (w.length + 2) := (pow_succ' 2 (w.length + 1)).symm
    calc ((KTNum_int j).coeff k).natAbs
        ≤ 2 ^ w.length * (2 ^ (w.length + 2) * 2 ^ m * 2 ^ (B_det_e + w.length)) :=
          hnat.trans (Nat.mul_le_mul hs'_pow (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2rk)))
      _ = 2 ^ (w.length + ((w.length + 2) + m + (B_det_e + w.length))) := by simp only [← pow_add, mul_assoc]
      _ ≤ 2 ^ B_e := Nat.pow_le_pow_right (by decide) (by dsimp [B_e]; omega)
  -- Common bounds & encoding helpers
  have hB_e_le : B_e ≤
      ((2 * w.length + 1 + lemma25TestBitsPoly.eval (3 * w.length + 1)) * w.length + w.length * w.length) +
        3 * w.length + lemma25TestBitsPoly.eval (3 * w.length + 1) + 4 := by
    have hdb : B_det_e ≤ (2 * w.length + 1 + m) * w.length + w.length * w.length := by
      dsimp [B_det_e, SLC.Uniform.detBits]
      nlinarith [hs'_w, hrk_w]
    dsimp [B_e]; nlinarith [hm_le]
  let B_g_cap : ℕ := D_e * (3 * B_e + 3)
  let B_q_cap : ℕ := (2 * D_e + 1 + (D_e + 1) * B_g_cap + B_e + 3) * (2 * D_e + 2) + (D_e + 1) * B_g_cap + 10
  have hB_e_le_q : B_e ≤ B_q_cap := by
    dsimp [B_q_cap]
    have h1 : B_e ≤ 2 * D_e + 1 + (D_e + 1) * B_g_cap + B_e + 3 := by omega
    have h2 : 1 ≤ 2 * D_e + 2 := by omega
    have h3 : B_e ≤ (2 * D_e + 1 + (D_e + 1) * B_g_cap + B_e + 3) * (2 * D_e + 2) :=
      h1.trans (Nat.le_mul_of_pos_right _ h2)
    omega
  -- Construct `(gs, a, b, M, Qnn, EqQ)` depending on Case A vs Case B
  have hex_root_and_quots :
      ∃ (gs : List ℚ) (a b M : ℚ) (Qnn_list EqQ_list : Fin s' → Fin 1 → List ℚ),
        (gs.length ≤ D_e + 1) ∧
        ((encodeRatPolyList gs).length ≤ (D_e + 1) * algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          16 * (algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
            dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10) + 100) ∧
        ((encodeRat a).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
            ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10) ∧
        ((encodeRat b).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
            ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10) ∧
        ((encodeRat M).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) + 10) ∧
        (∀ j, (Qnn_list j 0).length ≤ D_e + 1 ∧ ∀ q ∈ Qnn_list j 0, q.num.natAbs ≤ 2 ^ B_q_cap ∧ q.den ≤ 2 ^ B_q_cap) ∧
        (∀ j, (EqQ_list j 0).length ≤ D_e + 1 ∧ ∀ q ∈ EqQ_list j 0, q.num.natAbs ≤ 2 ^ B_q_cap ∧ q.den ≤ 2 ^ B_q_cap) ∧
        (!(ratRootIntervalOkWord (encodeRatPolyList gs) (encodeRat a) (encodeRat b)).isEmpty) = true ∧
        (!(ratLtWord (encodeRat b) (encodeRat 1)).isEmpty) = true ∧
        (!(ratPolyPosAtRootWord (encodeRat a) (encodeRat b) (encodeRat M)
          (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ Den_int)))).isEmpty) = true ∧
        (!(ratPolyPosAtRootWord (encodeRat a) (encodeRat b) (encodeRat M)
          (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int idx))))).isEmpty) = true ∧
        (∀ j : Fin s',
          (!(ratPolyNonnegAtRootWord (encodeRatPolyList gs) (encodeRat a) (encodeRat b) (encodeRat M)
            (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int j))))
            (encodeRatPolyList (Qnn_list j 0))).isEmpty) = true ∧
          (!(ratPolyEqMulWord (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (KTNum_int j))))
            (encodeRatPolyList gs) (encodeRatPolyList (EqQ_list j 0))).isEmpty) = true) := by
    by_cases hcase : (∃ j : Fin s', KTNum_int j ≠ 0) ∨
        (∃ j : Fin s', Num_int j ≠ 0 ∧ Polynomial.aeval t₀ (Num_int j) = 0)
    · -- Case A: at least one nonzero `KTNum_int j` or `Num_int j` vanishes at `t₀`
      have hex_f0 : ∃ f₀ : ℤ[X], f₀ ≠ 0 ∧ f₀.natDegree ≤ D_e ∧ (∀ k, (f₀.coeff k).natAbs ≤ 2 ^ B_e) ∧
          Polynomial.aeval t₀ f₀ = 0 := by
        rcases hcase with ⟨j, hj⟩ | ⟨j, hj, hj0⟩
        · exact ⟨KTNum_int j, hj, hKTNum_deg j, hKTNum_coeff j, hKTNum_ev j⟩
        · exact ⟨Num_int j, hj, hNum_deg j, hNum_coeff j, hj0⟩
      obtain ⟨f₀, hf₀_ne, hf₀_deg, hf₀_coeff, hf₀_ev⟩ := hex_f0
      let cs_int : Fin (s' + 4) → ℤ[X] := fun k =>
        if hk : k.val < s' then
          let j : Fin s' := ⟨k.val, hk⟩
          if 0 < Polynomial.aeval t₀ (Num_int j) then Num_int j else 1
        else if k.val = s' then Polynomial.X
        else if k.val = s' + 1 then Polynomial.C 1 - Polynomial.X
        else if k.val = s' + 2 then Den_int
        else Num_int idx
      let cs : Fin (s' + 4) → List ℚ := fun k => ratListOfPoly D_e (SLC.PencilBasis.liftQ (cs_int k))
      have hcs_deg : ∀ k, (cs_int k).natDegree ≤ D_e := fun k => by
        dsimp [cs_int]; split_ifs
        · exact hNum_deg _
        · simp
        · simp [D_e]
        · exact (Polynomial.natDegree_sub_le _ _).trans (by simp [D_e])
        · exact hDen_deg
        · exact hNum_deg idx
      have hcs_coeff : ∀ k i, ((cs_int k).coeff i).natAbs ≤ 2 ^ B_e := fun k i => by
        dsimp [cs_int]; split_ifs
        · exact hNum_coeff _ i
        · simp [Polynomial.coeff_one]; split_ifs <;> simp [Nat.one_le_two_pow]
        · simp [Polynomial.coeff_X]; split_ifs <;> simp [Nat.one_le_two_pow]
        · have h1 : (((Polynomial.C 1 - Polynomial.X : ℤ[X])).coeff i).natAbs ≤ 1 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X]
            split_ifs <;> decide
          exact h1.trans Nat.one_le_two_pow
        · exact hDen_coeff i
        · exact hNum_coeff idx i
      have hcs_len : ∀ k, (cs k).length ≤ D_e + 1 := fun k => by
        simp only [cs, ratListOfPoly, List.length_ofFn, le_refl]
      have hcs_bd : ∀ k, ∀ q ∈ cs k, q.num.natAbs ≤ 2 ^ B_e ∧ q.den ≤ 2 ^ B_e := fun k q hq => by
        simp only [cs, ratListOfPoly, List.mem_ofFn, SLC.PencilBasis.liftQ, Polynomial.coeff_map, eq_intCast] at hq
        obtain ⟨i, rfl⟩ := hq
        simpa using ⟨hcs_coeff k i.val, Nat.one_le_two_pow⟩
      have hcs_pos : ∀ k, 0 < Polynomial.aeval t₀ (polyOfRatList (cs k)) := fun k => by
        have hp : polyOfRatList (cs k) = SLC.PencilBasis.liftQ (cs_int k) :=
          polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le (hcs_deg k))
        rw [hp]
        have hev_eq : Polynomial.aeval t₀ (SLC.PencilBasis.liftQ (cs_int k)) = Polynomial.aeval t₀ (cs_int k) := by
          simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.aeval_def,
            Polynomial.eval₂_map, hcomp_alg]
        rw [hev_eq]
        dsimp [cs_int]; split_ifs with h1 h2 h3 h4 h5
        · exact h2
        · simp
        · rw [Polynomial.aeval_X]; exact ht₀.1
        · simp only [map_sub, map_one, Polynomial.aeval_X]; linarith [ht₀.2]
        · exact hDen_pos
        · rw [hNum_ev_eq idx]; exact mul_pos hDen_pos hx₁_idx
      obtain ⟨gs, a, b, M, hgs_len, _, _, hgs_bd, ha_pos, hat₀, ht₀b, hbM, hMa, _,
          hroot_ok, hpos_ok, hg_dvd, _, _, _, hlen_gs, hlen_a, hlen_b, hlen_M⟩ :=
        exists_short_alg_point_cert_ext hf₀_ne hf₀_deg hf₀_coeff ht₀.1 hf₀_ev cs hcs_len hcs_bd hcs_pos 1
      have hL_alg : D_e + B_e + (D_e + 1) + B_e + 1 + 1 ≤ D_e + B_e + (D_e + 1) + B_e + 4 := by omega
      have halg_mono : algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 1 + 1) ≤
          algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) :=
        monotone_eval_nat algPointBitsExpPoly hL_alg
      have hlen_gs_cap : (encodeRatPolyList gs).length ≤
          (D_e + 1) * algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          16 * (algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
            dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10) + 100 := by
        have hmul := Nat.mul_le_mul_left (D_e + 1) halg_mono
        have hle := hlen_gs.trans hmul
        omega
      have hlen_a_cap : (encodeRat a).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
            ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10 := by
        have hle := hlen_a.trans halg_mono
        omega
      have hlen_b_cap : (encodeRat b).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
            ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10 := by
        have hle := hlen_b.trans halg_mono
        omega
      have hlen_M_cap : (encodeRat M).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) + 10 := by
        have hle := hlen_M.trans halg_mono
        omega
      have hb_lt1 : (!(ratLtWord (encodeRat b) (encodeRat 1)).isEmpty) = true := by
        have hpos_1x := hpos_ok ⟨s' + 1, by omega⟩
        have hcs1x : cs ⟨s' + 1, by omega⟩ = ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X)) := by
          dsimp [cs, cs_int]
          have h1 : ¬ (s' + 1 < s') := by omega
          have h2 : ¬ (s' + 1 = s') := by omega
          simp [h1, h2]
        rw [hcs1x] at hpos_1x
        obtain ⟨_, _, _, hlip⟩ := (ratPolyPosAtRootWord_iff a b M _).mp hpos_1x
        have hp_1x : polyOfRatList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X))) =
            1 - Polynomial.X := by
          rw [polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le ((Polynomial.natDegree_sub_le _ _).trans (by simp [D_e])))]
          simp [SLC.PencilBasis.liftQ]
        rw [hp_1x, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at hlip
        have hM_nn : 0 ≤ M := by
          have hab : a < b := by exact_mod_cast hat₀.trans ht₀b
          linarith
        have hlip_ge1 : (1 : ℚ) ≤ ratPolyLipBound (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X))) M := by
          dsimp [ratPolyLipBound]
          have hlen1 : 1 < (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X))).length := by
            simp [ratListOfPoly]
          let j1 : Fin (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X))).length := ⟨1, hlen1⟩
          have hterm1 : (1 : ℚ) ≤ if j1.val = 0 then 0 else
              (j1.val : ℚ) * |(ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X)))[j1.val]| * M ^ (j1.val - 1) := by
            have he1 : (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X)))[1] = -1 := by
              simp only [ratListOfPoly, List.getElem_ofFn, SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom,
                map_sub, map_one, Polynomial.map_X, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
              norm_num
            have he1_abs : |(ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X)))[j1.val]| = 1 := by
              change |(ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X)))[1]| = 1
              rw [he1]; norm_num
            rw [if_neg (by dsimp [j1]; decide : j1.val ≠ 0), he1_abs]
            simp [j1]
          exact hterm1.trans (Finset.single_le_sum
            (f := fun j : Fin (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X))).length =>
              if j.val = 0 then (0 : ℚ) else
                (j.val : ℚ) * |(ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X)))[j.val]| * M ^ (j.val - 1))
            (fun j _ => by
              by_cases hj0 : j.val = 0
              · simp [hj0]
              · rw [if_neg hj0]
                exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (pow_nonneg hM_nn _))
            (Finset.mem_univ j1))
        have hb_lt_a : b < 1 := by
          have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (by exact_mod_cast (hat₀.trans ht₀b).le)
          have h1 : b - a ≤ (b - a) * ratPolyLipBound (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Polynomial.C 1 - Polynomial.X))) M := by
            simpa using mul_le_mul_of_nonneg_left hlip_ge1 hba_nn
          have h2 : b - a < 1 - a := h1.trans_lt hlip
          linarith
        simp [ratLtWord_encodeRat, boolWord, hb_lt_a]
      have hg_ne0 : polyOfRatList gs ≠ 0 := by
        intro h0
        have hab : a < b := by exact_mod_cast hat₀.trans ht₀b
        rcases ((ratRootIntervalOkWord_iff gs a b).mp hroot_ok).2 with ⟨heq, _⟩ | ⟨_, hneg⟩
        · exact hab.ne heq
        · rw [h0] at hneg; simp at hneg
      have hmax_bg : max ((D_e + 1) * (D_e * (3 * B_e + 3))) B_e ≤ (D_e + 1) * B_g_cap := by
        apply max_le le_rfl
        have h1 : B_e ≤ 3 * B_e + 3 := by omega
        have h2 : 3 * B_e + 3 ≤ D_e * (3 * B_e + 3) :=
          Nat.le_mul_of_pos_left _ (by dsimp [D_e]; omega)
        have h3 : D_e * (3 * B_e + 3) ≤ (D_e + 1) * B_g_cap :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        exact h1.trans (h2.trans h3)
      have hpow_q_cap :
          2 ^ ((2 * D_e + 1 + max ((D_e + 1) * (D_e * (3 * B_e + 3))) B_e + 3) * (2 * D_e + 2) +
            (D_e + 1) * (D_e * (3 * B_e + 3))) ≤ 2 ^ B_q_cap := by
        refine Nat.pow_le_pow_right (by decide) ?_
        dsimp [B_q_cap]
        have h1 : 2 * D_e + 1 + max ((D_e + 1) * (D_e * (3 * B_e + 3))) B_e + 3 ≤
            2 * D_e + 1 + (D_e + 1) * B_g_cap + B_e + 3 := by
          have := hmax_bg; omega
        have h2 : (2 * D_e + 1 + max ((D_e + 1) * (D_e * (3 * B_e + 3))) B_e + 3) * (2 * D_e + 2) ≤
            (2 * D_e + 1 + (D_e + 1) * B_g_cap + B_e + 3) * (2 * D_e + 2) :=
          Nat.mul_le_mul_right _ h1
        have h3 : (D_e + 1) * (D_e * (3 * B_e + 3)) = (D_e + 1) * B_g_cap := rfl
        omega
      have hQnn_ex : ∀ j : Fin s', ∃ qnn : List ℚ,
          qnn.length ≤ D_e + 1 ∧
          (∀ c ∈ qnn, c.num.natAbs ≤ 2 ^ B_q_cap ∧ c.den ≤ 2 ^ B_q_cap) ∧
          (!(ratPolyNonnegAtRootWord (encodeRatPolyList gs) (encodeRat a) (encodeRat b) (encodeRat M)
            (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int j))))
            (encodeRatPolyList qnn)).isEmpty) = true := by
        intro j
        by_cases hjpos : 0 < Polynomial.aeval t₀ (Num_int j)
        · refine ⟨[], by simp, fun _ h => by simp at h, ?_⟩
          have hcsj := hpos_ok ⟨j.val, by omega⟩
          have hcsj_eq : cs ⟨j.val, by omega⟩ = ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int j)) := by
            simp [cs, cs_int, j.isLt, hjpos]
          rw [hcsj_eq] at hcsj
          unfold ratPolyNonnegAtRootWord
          simp [hcsj]
        · by_cases hj0 : Num_int j = 0
          · refine ⟨[], by simp, fun _ h => by simp at h, ?_⟩
            unfold ratPolyNonnegAtRootWord
            rw [not_isEmpty_ite_bool, Bool.or_eq_true]; left
            rw [ratPolyEqMulWord_encodeRatPolyList, polyOfRatList_ratListOfPoly (by simp [hj0]),
              hj0, map_zero, polyOfRatList_nil, mul_zero]
          · have hjeq0 : Polynomial.aeval t₀ (Num_int j) = 0 := by
              have hnn : 0 ≤ Polynomial.aeval t₀ (Num_int j) := by
                rw [hNum_ev_eq j]; exact mul_nonneg hDen_pos.le (hx₁_nn j)
              exact le_antisymm (not_lt.mp hjpos) hnn
            have hdvd_j : polyOfRatList gs ∣ SLC.PencilBasis.liftQ (Num_int j) := by
              refine (hg_dvd _).mp ?_
              simpa [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.aeval_def,
                Polynomial.eval₂_map, hcomp_alg] using hjeq0
            obtain ⟨qnn, hq_len, hq_bd, hq_eq⟩ := exists_short_poly_quotient_rat gs (Num_int j)
              hg_ne0 hgs_len hgs_bd (hNum_deg j) (hNum_coeff j) hdvd_j
            refine ⟨qnn, hq_len, fun c hc => ?_, ?_⟩
            · obtain ⟨h1, h2⟩ := hq_bd c hc
              exact ⟨h1.trans hpow_q_cap, h2.trans hpow_q_cap⟩
            · unfold ratPolyNonnegAtRootWord
              rw [not_isEmpty_ite_bool, Bool.or_eq_true]; left
              rw [ratPolyEqMulWord_encodeRatPolyList, polyOfRatList_ratListOfPoly
                ((SLC.PencilBasis.liftQ_degree _).trans_le (hNum_deg j))]
              exact hq_eq
      have hEqQ_ex : ∀ j : Fin s', ∃ eqq : List ℚ,
          eqq.length ≤ D_e + 1 ∧
          (∀ c ∈ eqq, c.num.natAbs ≤ 2 ^ B_q_cap ∧ c.den ≤ 2 ^ B_q_cap) ∧
          (!(ratPolyEqMulWord (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (KTNum_int j))))
            (encodeRatPolyList gs) (encodeRatPolyList eqq)).isEmpty) = true := by
        intro j
        by_cases hj0 : KTNum_int j = 0
        · refine ⟨[], by simp, fun _ h => by simp at h, ?_⟩
          rw [ratPolyEqMulWord_encodeRatPolyList, polyOfRatList_ratListOfPoly (by simp [hj0]),
            hj0, map_zero, polyOfRatList_nil, mul_zero]
        · have hdvd_j : polyOfRatList gs ∣ SLC.PencilBasis.liftQ (KTNum_int j) := by
            refine (hg_dvd _).mp ?_
            simpa [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.aeval_def,
              Polynomial.eval₂_map, hcomp_alg] using hKTNum_ev j
          obtain ⟨eqq, hq_len, hq_bd, hq_eq⟩ := exists_short_poly_quotient_rat gs (KTNum_int j)
            hg_ne0 hgs_len hgs_bd (hKTNum_deg j) (hKTNum_coeff j) hdvd_j
          refine ⟨eqq, hq_len, fun c hc => ?_, ?_⟩
          · obtain ⟨h1, h2⟩ := hq_bd c hc
            exact ⟨h1.trans hpow_q_cap, h2.trans hpow_q_cap⟩
          · rw [ratPolyEqMulWord_encodeRatPolyList, polyOfRatList_ratListOfPoly
              ((SLC.PencilBasis.liftQ_degree _).trans_le (hKTNum_deg j))]
            exact hq_eq
      have hDen_ok : (!(ratPolyPosAtRootWord (encodeRat a) (encodeRat b) (encodeRat M)
          (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ Den_int)))).isEmpty) = true := by
        have hcs2 : cs ⟨s' + 2, by omega⟩ = ratListOfPoly D_e (SLC.PencilBasis.liftQ Den_int) := by
          dsimp [cs, cs_int]
          have h1 : ¬ (s' + 2 < s') := by omega
          have h2 : ¬ (s' + 2 = s') := by omega
          have h3 : ¬ (s' + 2 = s' + 1) := by omega
          simp [h1, h2, h3]
        rw [← hcs2]; exact hpos_ok ⟨s' + 2, by omega⟩
      have hIdx_ok : (!(ratPolyPosAtRootWord (encodeRat a) (encodeRat b) (encodeRat M)
          (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int idx))))).isEmpty) = true := by
        have hcs3 : cs ⟨s' + 3, by omega⟩ = ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int idx)) := by
          dsimp [cs, cs_int]
          have h1 : ¬ (s' + 3 < s') := by omega
          have h2 : ¬ (s' + 3 = s') := by omega
          have h3 : ¬ (s' + 3 = s' + 1) := by omega
          have h4 : ¬ (s' + 3 = s' + 2) := by omega
          simp [h1, h2, h3, h4]
        rw [← hcs3]; exact hpos_ok ⟨s' + 3, by omega⟩
      exact ⟨gs, a, b, M, fun j _ => (hQnn_ex j).choose, fun j _ => (hEqQ_ex j).choose,
        hgs_len, hlen_gs_cap, hlen_a_cap, hlen_b_cap, hlen_M_cap,
        fun j => ⟨(hQnn_ex j).choose_spec.1, (hQnn_ex j).choose_spec.2.1⟩,
        fun j => ⟨(hEqQ_ex j).choose_spec.1, (hEqQ_ex j).choose_spec.2.1⟩,
        hroot_ok, hb_lt1, hDen_ok, hIdx_ok,
        fun j => ⟨(hQnn_ex j).choose_spec.2.2, (hEqQ_ex j).choose_spec.2.2⟩⟩
    · -- Case B: all `KTNum_int j = 0`, and every nonzero `Num_int j` is positive at `t₀`
      push Not at hcase
      obtain ⟨hKT_all0, hNum_pos_of_ne⟩ := hcase
      let qs_b : List ℤ[X] := Den_int :: Num_int idx ::
        List.ofFn (fun j : Fin s' => if 0 < Polynomial.aeval t₀ (Num_int j) then Num_int j else 1)
      have hqs_len : qs_b.length = s' + 2 := by simp only [qs_b, List.length_cons, List.length_ofFn]
      have hqs_bd : ∀ q ∈ qs_b, q.natDegree ≤ D_e ∧ ∀ k, (q.coeff k).natAbs ≤ 2 ^ B_e := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact ⟨hDen_deg, hDen_coeff⟩
        · rcases List.mem_cons.mp hq1 with rfl | hq2
          · exact ⟨hNum_deg idx, hNum_coeff idx⟩
          · rw [List.mem_ofFn] at hq2
            obtain ⟨j, rfl⟩ := hq2
            split_ifs
            · exact ⟨hNum_deg j, hNum_coeff j⟩
            · exact ⟨by simp, fun k => by simp [Polynomial.coeff_one]; split_ifs <;> simp [Nat.one_le_two_pow]⟩
      have hqs_pos : ∀ q ∈ qs_b, 0 < Polynomial.aeval t₀ q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact hDen_pos
        · rcases List.mem_cons.mp hq1 with rfl | hq2
          · rw [hNum_ev_eq idx]; exact mul_pos hDen_pos hx₁_idx
          · rw [List.mem_ofFn] at hq2
            obtain ⟨j, rfl⟩ := hq2
            split_ifs with hp
            · exact hp
            · simp
      obtain ⟨ρ, hρ_pos, hρ_lt1, hρ_all_pos, hρ_len⟩ :=
        short_rational_point_pos_of_int_polys qs_b hqs_bd ht₀ hqs_pos
      let gs : List ℚ := [-ρ, 1]
      have hgs_len : gs.length ≤ D_e + 1 := by simp [gs, D_e]
      have hgs_poly : polyOfRatList gs = Polynomial.X - Polynomial.C ρ := by
        ext k
        rcases k with _ | _ | k
        · simp [gs, polyOfRatList]
        · simp [gs, polyOfRatList]
        · simp only [gs, polyOfRatList_coeff]
          split_ifs with h
          · simp at h
          · simp [Polynomial.coeff_X, Polynomial.coeff_C]
      have hρ_len_cap : (encodeRat ρ).length ≤ algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
            ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10 := by
        have h1 : (qs_b.length + 2) * (D_e + 1) ≤ (s' + 4) * (D_e + 1) := by rw [hqs_len]
        have h2 : (qs_b.length + 2) * (D_e + 1 + B_e + 3) ≤ (s' + 4) * (D_e + B_e + 5) := by
          rw [hqs_len]; exact Nat.mul_le_mul_left _ (by omega)
        have hsep_mono : SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((qs_b.length + 2) * (D_e + 1) + (qs_b.length + 2) * (D_e + 1 + B_e + 3)) ≤
            SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) :=
          monotone_eval_nat SLC.Routes.ShortA5Bounds.rootSepExpPoly (Nat.add_le_add h1 h2)
        have hdy_mono : dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((qs_b.length + 2) * (D_e + 1) + (qs_b.length + 2) * (D_e + 1 + B_e + 3)) + 1) ≤
            dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) :=
          monotone_eval_nat dyadicWitnessPoly (by omega)
        exact (hρ_len.trans hdy_mono).trans (by omega)
      have hlen_gs_cap : (encodeRatPolyList gs).length ≤
          (D_e + 1) * algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
          16 * (algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) +
            dyadicWitnessPoly.eval (1 + SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
              ((s' + 4) * (D_e + 1) + (s' + 4) * (D_e + B_e + 5)) + 1) + 10) + 100 := by
        have hneg : (encodeRat (-ρ)).length = (encodeRat ρ).length := by
          unfold encodeRat
          have hnum : (-ρ).num = -ρ.num := rfl
          have hden : (-ρ).den = ρ.den := rfl
          simp only [hnum, hden, length_pair, Decision.length_encodeInt, Int.natAbs_neg]
        have h1_len : (encodeRat (1 : ℚ)).length ≤ 10 := by decide
        have hlist : (encodeRatPolyList gs).length ≤
            2 * (2 * ((encodeRat ρ).length + 10) + 2) := by
          have hent : ∀ c ∈ gs, (encodeRat c).length ≤ (encodeRat ρ).length + 10 := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc1
            · rw [hneg]; omega
            · rcases List.mem_cons.mp hc1 with rfl | hc2
              · omega
              · simp at hc2
          simpa [gs, encodeRatPolyList] using (Decision.length_encodeList_le hent)
        omega
      have hlen_M_cap : (encodeRat (1 : ℚ)).length ≤
          algPointBitsExpPoly.eval (D_e + B_e + (D_e + 1) + B_e + 4) + 10 := by
        have h1_len : (encodeRat (1 : ℚ)).length ≤ 10 := by decide
        omega
      have hroot_ok : (!(ratRootIntervalOkWord (encodeRatPolyList gs) (encodeRat ρ) (encodeRat ρ)).isEmpty) = true := by
        rw [ratRootIntervalOkWord_iff]
        refine ⟨hρ_pos, Or.inl ⟨rfl, ?_⟩⟩
        simp [hgs_poly]
      have hρ_lt1_w : (!(ratLtWord (encodeRat ρ) (encodeRat 1)).isEmpty) = true := by
        simp [ratLtWord_encodeRat, boolWord, hρ_lt1]
      have hpos_of_mem : ∀ q ∈ qs_b,
          (!(ratPolyPosAtRootWord (encodeRat ρ) (encodeRat ρ) (encodeRat 1)
            (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ q)))).isEmpty) = true := by
        intro q hq
        rw [ratPolyPosAtRootWord_iff]
        refine ⟨by linarith, hρ_lt1.le, ?_, ?_⟩
        · have hp := polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le (hqs_bd q hq).1)
          rw [hp]
          have h0 : (0 : ℝ) < (((SLC.PencilBasis.liftQ q).eval ρ : ℚ) : ℝ) := by
            have hev : (((SLC.PencilBasis.liftQ q).eval ρ : ℚ) : ℝ) = Polynomial.aeval (ρ : ℝ) q := by
              simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.eval_map,
                Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Rat.cast_sum, Rat.cast_mul,
                Rat.cast_pow, eq_intCast, RingHom.coe_comp, Function.comp_apply, Int.coe_castRingHom,
                Rat.cast_intCast]
            rw [hev]; exact hρ_all_pos q hq
          exact_mod_cast h0
        · have hp := polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le (hqs_bd q hq).1)
          rw [hp, sub_self, zero_mul]
          have h0 : (0 : ℝ) < (((SLC.PencilBasis.liftQ q).eval ρ : ℚ) : ℝ) := by
            have hev : (((SLC.PencilBasis.liftQ q).eval ρ : ℚ) : ℝ) = Polynomial.aeval (ρ : ℝ) q := by
              simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.eval_map,
                Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Rat.cast_sum, Rat.cast_mul,
                Rat.cast_pow, eq_intCast, RingHom.coe_comp, Function.comp_apply, Int.coe_castRingHom,
                Rat.cast_intCast]
            rw [hev]; exact hρ_all_pos q hq
          exact_mod_cast h0
      have hDen_ok := hpos_of_mem Den_int (by simp [qs_b])
      have hIdx_ok := hpos_of_mem (Num_int idx) (by simp [qs_b])
      have hperJ : ∀ j : Fin s',
          (!(ratPolyNonnegAtRootWord (encodeRatPolyList gs) (encodeRat ρ) (encodeRat ρ) (encodeRat 1)
            (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int j))))
            (encodeRatPolyList [])).isEmpty) = true ∧
          (!(ratPolyEqMulWord (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (KTNum_int j))))
            (encodeRatPolyList gs) (encodeRatPolyList [])).isEmpty) = true := by
        intro j
        constructor
        · unfold ratPolyNonnegAtRootWord
          rw [not_isEmpty_ite_bool, Bool.or_eq_true]
          by_cases hj0 : Num_int j = 0
          · left
            rw [ratPolyEqMulWord_encodeRatPolyList, polyOfRatList_ratListOfPoly (by simp [hj0]),
              hj0, map_zero, polyOfRatList_nil, mul_zero]
          · right
            have hj_pos : 0 < Polynomial.aeval t₀ (Num_int j) := by
              have hnn : 0 ≤ Polynomial.aeval t₀ (Num_int j) := by
                rw [hNum_ev_eq j]; exact mul_nonneg hDen_pos.le (hx₁_nn j)
              exact lt_of_le_of_ne hnn (Ne.symm (hNum_pos_of_ne j hj0))
            apply hpos_of_mem
            apply List.mem_cons_of_mem
            apply List.mem_cons_of_mem
            rw [List.mem_ofFn]
            exact ⟨j, by simp [hj_pos]⟩
        · rw [ratPolyEqMulWord_encodeRatPolyList, polyOfRatList_ratListOfPoly (by simp [hKT_all0 j]),
            hKT_all0 j, map_zero, polyOfRatList_nil, mul_zero]
      exact ⟨gs, ρ, ρ, 1, fun _ _ => [], fun _ _ => [], hgs_len, hlen_gs_cap, hρ_len_cap, hρ_len_cap,
        hlen_M_cap, fun _ => ⟨by simp, fun _ h => by simp at h⟩, fun _ => ⟨by simp, fun _ h => by simp at h⟩,
        hroot_ok, hρ_lt1_w, hDen_ok, hIdx_ok, hperJ⟩
  obtain ⟨gs, a, b, M, Qnn_list, EqQ_list, hgs_len, hlen_gs_cap, hlen_a_cap, hlen_b_cap, hlen_M_cap,
    hQnn_bd, hEqQ_bd, hroot_ok, hb_lt1, hDen_ok, hIdx_ok, hperJ⟩ := hex_root_and_quots
  -- Assemble `wStep` and verify `thm27EraseSingleOk` and length bound
  let Den_list : List ℚ := ratListOfPoly D_e (SLC.PencilBasis.liftQ Den_int)
  let Num_list : Fin s' → Fin 1 → List ℚ := fun j _ => ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int j))
  let KTNum_list : Fin s' → Fin 1 → List ℚ := fun j _ => ratListOfPoly D_e (SLC.PencilBasis.liftQ (KTNum_int j))
  let wDen : Word := encodeRatPolyList Den_list
  let wNumMat : Word := encodeRatPolyMat Num_list
  let wQnn : Word := encodeRatPolyMat Qnn_list
  let wKTNum : Word := encodeRatPolyMat KTNum_list
  let wEqQ : Word := encodeRatPolyMat EqQ_list
  let wStep : Word := pair wa_w.wActs
    (pair (pair (encodeRatPolyList gs) (pair (encodeRat a) (pair (encodeRat b) (encodeRat M))))
      (pair (unary D_e)
        (pair wDen (pair wNumMat (pair wQnn (pair wKTNum wEqQ))))))
  have hD_e_ge3 : 3 ≤ D_e := by
    have h1 : 1 ≤ w.length := hs'_w.trans' (Nat.succ_pos s)
    have hww : 1 ≤ w.length * w.length := Nat.mul_le_mul h1 h1
    dsimp [D_e]; rw [mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hww) 1
  refine ⟨wStep, ?_, ?_⟩
  · -- Verify `thm27EraseSingleOk` returns `[true]`
    have hwStep_Acts : fst wStep = wa_w.wActs := fst_pair _ _
    have hwStep_g : fst (fst (sndWord wStep)) = encodeRatPolyList gs := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_a : fst (sndWord (fst (sndWord wStep))) = encodeRat a := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_b : fst (sndWord (sndWord (fst (sndWord wStep)))) = encodeRat b := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_M : sndWord (sndWord (sndWord (fst (sndWord wStep)))) = encodeRat M := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_D : fst (sndWord (sndWord wStep)) = unary D_e := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_Den : fst (sndWord (sndWord (sndWord wStep))) = wDen := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_Num : fst (sndWord (sndWord (sndWord (sndWord wStep)))) = wNumMat := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_Qnn : fst (sndWord (sndWord (sndWord (sndWord (sndWord wStep))))) = wQnn := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_KTN : fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wStep)))))) = wKTNum := by
      simp [wStep, fst_pair, sndWord_pair]
    have hwStep_EqQ : sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wStep)))))) = wEqQ := by
      simp [wStep, fst_pair, sndWord_pair]
    have hDen_len_chk : (unaryLtWord (true :: unary D_e) (listLengthUnaryWord wDen)).isEmpty = true := by
      have hl : listLengthUnaryWord wDen = unary (D_e + 1) := by
        rw [show wDen = encodeRatPolyList Den_list from rfl, encodeRatPolyList, encodeList_eq_encodeList_id,
          listLengthUnaryWord_encodeList, List.length_map]
        dsimp [Den_list, ratListOfPoly]
        rw [List.length_ofFn]
      rw [show true :: unary D_e = unary (D_e + 1) from List.replicate_succ.symm, hl,
        unaryLtWord_eq]
      simp [boolWord]
    have hNum_len_chk : (!(isMatPolyLenLeWord wNumMat (unary s') [true] (unary D_e)).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro j _; simp only [Num_list, ratListOfPoly, List.length_ofFn, le_refl]
    have hQnn_len_chk : (!(isMatPolyLenLeWord wQnn (unary s') [true] (unary D_e)).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro j k; rw [Fin.eq_zero k]; exact (hQnn_bd j).1
    have hKTN_len_chk : (!(isMatPolyLenLeWord wKTNum (unary s') [true] (unary D_e)).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro j _; simp only [KTNum_list, ratListOfPoly, List.length_ofFn, le_refl]
    have hEqQ_len_chk : (!(isMatPolyLenLeWord wEqQ (unary s') [true] (unary D_e)).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro j k; rw [Fin.eq_zero k]; exact (hEqQ_bd j).1
    have hIdx_ent : matEntryWord wNumMat (unary idx.val) [] =
        encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int idx))) := by
      change matEntryWord wNumMat (unary idx.val) (unary 0) = _
      simpa [wNumMat, Num_list] using matEntryWord_encodeRatPolyMat_top Num_list idx ⟨0, Nat.one_pos⟩
    have hIdx_ok' : (!(ratPolyPosAtRootWord (encodeRat a) (encodeRat b) (encodeRat M)
        (matEntryWord wNumMat (unary idx.val) [])).isEmpty) = true := by
      rw [hIdx_ent]; exact hIdx_ok
    have hOnes_eq : pair (ofFnUnaryWord (fun _ => pair (encodeRat 1) []) (unary s')) [] =
        encodeRatPolyMat (fun (_ : Fin 1) (_ : Fin s') => ([1] : List ℚ)) :=
      ones_row_mat_eq s'
    have hDenMat_eq : diagScalarPolyMatWord wDen [true] =
        encodeRatPolyMat (fun (_ : Fin 1) (_ : Fin 1) => Den_list) := by
      rw [show ([true] : Word) = unary 1 from rfl, show wDen = encodeRatPolyList Den_list from rfl,
        diagScalarPolyMatWord_encode]
      apply congrArg encodeRatPolyMat; funext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp
    let DMax2 : ℕ := (wa_w.DMax + 1) + (D_e + 1)
    have huDMax2 : (true :: actsDMax wa_w.wActs) ++ (true :: unary D_e) = unary DMax2 := by
      rw [wa_w.hwActs_DMax]
      dsimp only [DMax2, unary]
      rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
    have hNum_poly : ∀ j, polyOfRatList (Num_list j 0) = SLC.PencilBasis.liftQ (Num_int j) := fun j =>
      polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le (hNum_deg j))
    have hDen_poly : polyOfRatList Den_list = SLC.PencilBasis.liftQ Den_int :=
      polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le hDen_deg)
    have hKTNum_poly : ∀ j, polyOfRatList (KTNum_list j 0) = SLC.PencilBasis.liftQ (KTNum_int j) := fun j =>
      polyOfRatList_ratListOfPoly ((SLC.PencilBasis.liftQ_degree _).trans_le (hKTNum_deg j))
    have h1_poly : polyOfRatList ([1] : List ℚ) = 1 := by
      simp [polyOfRatList_cons, polyOfRatList_nil]
    have hSum_ok : (!(ratPolyMatMulEqWord
        (pair (ofFnUnaryWord (fun _ => pair (encodeRat 1) []) (unary s')) [])
        wNumMat (diagScalarPolyMatWord wDen [true])
        [true] [true] (unary s') (unary DMax2)).isEmpty) = true := by
      rw [hOnes_eq, hDenMat_eq, show ([true] : Word) = unary 1 from rfl, ratPolyMatMulEqWord_iff]
      · ext i j
        rw [Fin.eq_zero j]
        simp only [Matrix.mul_apply, Matrix.of_apply, h1_poly, one_mul, hNum_poly, hDen_poly]
        rw [← map_sum, hsum_Num]
      · intro i j
        rw [Fin.eq_zero j]
        constructor
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
          rw [h1_poly, one_mul, hNum_poly]
          exact ((SLC.PencilBasis.liftQ_degree _).trans_le (hNum_deg k)).trans
            (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))
        · rw [hDen_poly]
          exact ((SLC.PencilBasis.liftQ_degree _).trans_le hDen_deg).trans
            (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))
    let K_list : Fin s' → Fin s' → List ℚ := fun i j => ratListOfPoly wa_w.DMax (wa_w.K_rat i j)
    let KT_list : Fin s' → Fin s' → List ℚ := fun i j => K_list j i
    have hKT_eq : matTransposeWord (unary s') (actsK wa_w.wActs) = encodeRatPolyMat KT_list := by
      rw [wa_w.hwActs_K]
      change matTransposeWord (unary s') (encodeRatPolyMat K_list) = encodeRatPolyMat KT_list
      rw [encodeRatPolyMat_eq_encodeFinMatrix K_list, encodeRatPolyMat_eq_encodeFinMatrix KT_list]
      exact matTransposeWord_encode encodeRatPolyList (Matrix.of K_list)
    have hK_deg : ∀ i j, (wa_w.K_rat i j).natDegree ≤ wa_w.DMax := fun i j => by
      rw [wa_w.hK_eq]
      exact (SLC.PencilBasis.liftQ_degree _).trans_le ((wa_w.hU_deg i j).trans (by
        have := wa_w.hrk; have := wa_w.hDMax; omega))
    have hK_poly : ∀ i j, polyOfRatList (K_list i j) = wa_w.K_rat i j := fun i j =>
      polyOfRatList_ratListOfPoly (hK_deg i j)
    have hKT_ok : (!(ratPolyMatMulEqWord (matTransposeWord (unary s') (actsK wa_w.wActs)) wNumMat wKTNum
        (unary s') [true] (unary s') (unary DMax2)).isEmpty) = true := by
      rw [hKT_eq, show ([true] : Word) = unary 1 from rfl, ratPolyMatMulEqWord_iff]
      · ext i j : 1
        rw [Fin.eq_zero j]
        simp only [Matrix.mul_apply, Matrix.of_apply, KT_list, hK_poly, hNum_poly, hKTNum_poly]
        change ∑ k, (wa_w.K_rat k i) * SLC.PencilBasis.liftQ (Num_int k) =
          SLC.PencilBasis.liftQ ((wa_w.U_intᵀ *ᵥ Num_int) i)
        rw [wa_w.hK_eq]
        simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul]
      · intro i j
        rw [Fin.eq_zero j]
        constructor
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
          rw [show KT_list i k = K_list k i from rfl, hK_poly, hNum_poly]
          exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
            ((hK_deg k i).trans (Nat.le_succ _))
            (((SLC.PencilBasis.liftQ_degree _).trans_le (hNum_deg k)).trans (Nat.le_succ _)))
        · rw [hKTNum_poly]
          exact ((SLC.PencilBasis.liftQ_degree _).trans_le (hKTNum_deg i)).trans
            (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))
    have hperJ_eq : ofFnUnaryWithWord (fun q =>
        boolWord (!(ratPolyNonnegAtRootWord (fst (fst (fst q))) (fst (sndWord (fst (fst q))))
            (fst (sndWord (sndWord (fst (fst q))))) (sndWord (sndWord (sndWord (fst (fst q)))))
            (matEntryWord (fst (sndWord (fst q))) (sndWord q) [])
            (matEntryWord (fst (sndWord (sndWord (fst q)))) (sndWord q) [])).isEmpty &&
          !(ratPolyEqMulWord (matEntryWord (fst (sndWord (sndWord (sndWord (fst q))))) (sndWord q) [])
            (fst (fst (fst q)))
            (matEntryWord (sndWord (sndWord (sndWord (sndWord (fst q))))) (sndWord q) [])).isEmpty))
        (unary (s + 1))
        (pair (pair (encodeRatPolyList gs) (pair (encodeRat a) (pair (encodeRat b) (encodeRat M))))
          (pair wNumMat (pair wQnn (pair wKTNum wEqQ)))) =
        ofFnUnaryWord (fun _ => [true]) (unary (s + 1)) := by
      rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro j _
      simp only [fst_pair, sndWord_pair]
      dsimp only [wNumMat, wQnn, wKTNum, wEqQ]
      rw [show ([] : Word) = unary (0 : Fin 1).val from rfl,
        matEntryWord_encodeRatPolyMat_top Num_list j 0,
        matEntryWord_encodeRatPolyMat_top Qnn_list j 0,
        matEntryWord_encodeRatPolyMat_top KTNum_list j 0,
        matEntryWord_encodeRatPolyMat_top EqQ_list j 0]
      change boolWord (!(ratPolyNonnegAtRootWord (encodeRatPolyList gs) (encodeRat a) (encodeRat b) (encodeRat M)
          (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (Num_int j))))
          (encodeRatPolyList (Qnn_list j 0))).isEmpty &&
        !(ratPolyEqMulWord
          (encodeRatPolyList (ratListOfPoly D_e (SLC.PencilBasis.liftQ (KTNum_int j))))
          (encodeRatPolyList gs) (encodeRatPolyList (EqQ_list j 0))).isEmpty) = [true]
      rw [(hperJ j).1, (hperJ j).2]
      rfl
    have hvalid_De : (!(isValidUnaryWord (unary D_e)).isEmpty) = true :=
      (isValidUnaryWord_eq_true_iff _).mpr (by simp)
    have hres : thm27EraseSingleOk
        (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
          (encodeList unary (List.ofFn fun j : Fin (s + 1) => (ι j).val)) (boolWord ranking))
        (unary n) (unary (s + 1)) (unary idx.val) wStep = [true] := by
      unfold thm27EraseSingleOk
      dsimp only
      rw [hwStep_Acts, hwStep_g, hwStep_a, hwStep_b, hwStep_M, hwStep_D,
        hwStep_Den, hwStep_Num, hwStep_Qnn, hwStep_KTN, hwStep_EqQ]
      dsimp only [s'] at hNum_len_chk hQnn_len_chk hKTN_len_chk hEqQ_len_chk hSum_ok hKT_ok
      have hDen_ok' : (!(ratPolyPosAtRootWord (encodeRat a) (encodeRat b) (encodeRat M) wDen).isEmpty) = true := hDen_ok
      rw [if_pos (by
        simp only [Bool.and_eq_true, wa_w.hwActs_ok, hvalid_De, hroot_ok, hb_lt1, hDen_ok',
          hDen_len_chk, hNum_len_chk, hQnn_len_chk, hKTN_len_chk, hEqQ_len_chk, hIdx_ok', and_self])]
      rw [huDMax2, if_pos ((Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hSum_ok, hKT_ok⟩,
        beq_iff_eq.mpr hperJ_eq⟩)]
    rw [hres]; rfl
  · -- Length bound `wStep.length ≤ thm27EraseStepBitsPoly.eval w.length`
    have hwDen_len : wDen.length ≤ (D_e + 1) * (2 * (3 * B_e + 7) + 2) :=
      length_ratListOfPoly_encode_of_int hDen_coeff
    have hwDen_len_q : wDen.length ≤ (D_e + 1) * (2 * (3 * B_q_cap + 7) + 2) :=
      hwDen_len.trans (Nat.mul_le_mul_left _ (by gcongr))
    have hwNum_len : wNumMat.length ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2) :=
      length_encodeRatPolyMat_of_bounds Num_list
        (fun j _ => by simp only [Num_list, ratListOfPoly, List.length_ofFn, le_refl])
        (fun j _ q hq => by
          simp only [Num_list, ratListOfPoly, List.mem_ofFn, SLC.PencilBasis.liftQ,
            Polynomial.coeff_map, eq_intCast] at hq
          obtain ⟨k, rfl⟩ := hq
          exact ⟨by simpa using (hNum_coeff j k.val).trans (Nat.pow_le_pow_right (by decide) hB_e_le_q),
            by simpa using Nat.one_le_two_pow⟩)
    have hwQnn_len : wQnn.length ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2) :=
      length_encodeRatPolyMat_of_bounds Qnn_list (fun j k => by rw [Fin.eq_zero k]; exact (hQnn_bd j).1)
        (fun j k => by rw [Fin.eq_zero k]; exact (hQnn_bd j).2)
    have hwKTN_len : wKTNum.length ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2) :=
      length_encodeRatPolyMat_of_bounds KTNum_list
        (fun j _ => by simp only [KTNum_list, ratListOfPoly, List.length_ofFn, le_refl])
        (fun j _ q hq => by
          simp only [KTNum_list, ratListOfPoly, List.mem_ofFn, SLC.PencilBasis.liftQ,
            Polynomial.coeff_map, eq_intCast] at hq
          obtain ⟨k, rfl⟩ := hq
          exact ⟨by simpa using (hKTNum_coeff j k.val).trans (Nat.pow_le_pow_right (by decide) hB_e_le_q),
            by simpa using Nat.one_le_two_pow⟩)
    have hwEqQ_len : wEqQ.length ≤ s' * (2 * (1 * (2 * ((D_e + 1) * (2 * (3 * B_q_cap + 7) + 2)) + 2)) + 2) :=
      length_encodeRatPolyMat_of_bounds EqQ_list (fun j k => by rw [Fin.eq_zero k]; exact (hEqQ_bd j).1)
        (fun j k => by rw [Fin.eq_zero k]; exact (hEqQ_bd j).2)
    have hstep_len : wStep.length ≤
        2 * wa_w.wActs.length +
        4 * (encodeRatPolyList gs).length + 8 * (encodeRat a).length +
        16 * (encodeRat b).length + 16 * (encodeRat M).length +
        4 * D_e + 8 * wDen.length + 16 * wNumMat.length + 32 * wQnn.length +
        64 * wKTNum.length + 64 * wEqQ.length + 128 := by
      dsimp [wStep]
      simp only [length_pair, length_unary]
      omega
    exact thm27EraseStep_len_bound hs'_w rfl hD_e_ge3 hB_e_le rfl wa_w.hwActs_len
      hlen_gs_cap hlen_a_cap hlen_b_cap hlen_M_cap hwDen_len_q hwNum_len hwQnn_len hwKTN_len hwEqQ_len hstep_len

private theorem isPosTrailingWord_of_frequently_pos {p : ℚ[X]} {deg : ℕ}
    (hp_deg : p.natDegree ≤ deg) (hp_ne : p ≠ 0)
    (hev : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t p) :
    (!(isPosTrailingWord (encodeRatPolyList (ratListOfPoly deg p))).isEmpty) = true := by
  have htrail_pos : 0 < p.coeff p.natTrailingDegree := by
    have hnz : p.coeff p.natTrailingDegree ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp_ne
    by_contra hle
    have hneg : 0 < (-p).coeff (-p).natTrailingDegree := by
      rw [Polynomial.natTrailingDegree_neg, Polynomial.coeff_neg]
      linarith [lt_of_le_of_ne (not_lt.mp hle) hnz]
    have hev_neg := eventually_pos_of_isPosTrailing (neg_ne_zero.mpr hp_ne) hneg
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
    obtain ⟨ε, hε, hball⟩ := hev_neg
    obtain ⟨t, ⟨ht0, htε⟩, htp⟩ := hev ε hε
    have hlt := hball (by simpa [Real.dist_eq, abs_of_pos ht0] using htε) ht0
    rw [map_neg] at hlt
    linarith
  rw [isPosTrailingWord_iff]
  refine ⟨ratListOfPoly deg p, rfl, ?_⟩
  rw [polyOfRatList_ratListOfPoly hp_deg]
  exact ⟨hp_ne, htrail_pos⟩

private theorem isZeroOrPosTrailingWord_of_frequently_nonneg {p : ℚ[X]} {deg : ℕ}
    (hp_deg : p.natDegree ≤ deg)
    (hev : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t p) :
    (!(isZeroOrPosTrailingWord (encodeRatPolyList (ratListOfPoly deg p))).isEmpty) = true := by
  unfold isZeroOrPosTrailingWord
  rw [not_isEmpty_ite_bool, Bool.or_eq_true]
  by_cases hp0 : p = 0
  · left
    rw [show ([] : Word) = encodeRatPolyList [] from rfl, ratPolyEqMulWord_encodeRatPolyList,
      polyOfRatList_ratListOfPoly hp_deg, hp0, polyOfRatList_nil, mul_zero]
  · right
    exact isPosTrailingWord_of_frequently_pos hp_deg hp0 hev

private theorem feasibleSet_eq_of_fibers {n s' rk₁ rk₂ : ℕ}
    (L : Matrix (Fin n) (Fin s') ℚ[X])
    {K₁ : Matrix (Fin s') (Fin s') ℚ[X]} {h₁ : ℚ[X]}
    {K₂ : Matrix (Fin s') (Fin s') ℚ[X]} {h₂ : ℚ[X]}
    (fib₁ : ∀ t, SLC.Saturated.Fiber L rk₁ K₁ h₁ (Rat.castHom ℝ) t)
    (fib₂ : ∀ t, SLC.Saturated.Fiber L rk₂ K₂ h₂ (Rat.castHom ℝ) t)
    (t : ℝ) :
    SLC.Saturated.feasibleSet (SLC.Saturated.realQ (Rat.castHom ℝ) K₁ h₁) t =
      SLC.Saturated.feasibleSet (SLC.Saturated.realQ (Rat.castHom ℝ) K₂ h₂) t := by
  ext x
  simp only [SLC.Saturated.feasibleSet, Set.mem_setOf_eq]
  have hQeq : ∀ (K : Matrix (Fin s') (Fin s') ℚ[X]) (h : ℚ[X]),
      (SLC.Saturated.realQ (Rat.castHom ℝ) K h).map (Polynomial.evalRingHom t) =
        (SLC.Saturated.Q K h).map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) := fun K h => by
    ext i j; exact Polynomial.eval_map (Rat.castHom ℝ) t
  rw [hQeq K₁ h₁, hQeq K₂ h₂, ← (fib₁ t).image x, ← (fib₂ t).image x,
    ← (fib₁ t).values x, ← (fib₂ t).values x]

private theorem exists_dual_false_of_not_objective {s' : ℕ}
    (R : Matrix (Fin s') (Fin s') ℝ[X]) (c : Fin s' → ℝ)
    (hmiss : ¬ SLC.Saturated.Objective R c false) :
    ∃ u : Fin s' → ℝ, ∀ j : Fin s', c j ≤ ((R.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ u) j := by
  by_contra hno
  let A_f : Fin s' → (Fin s' → ℝ) →ₗ[ℝ] ℝ := fun j =>
    { toFun := fun u => ((R.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ u) j
      map_add' := fun u₁ u₂ => by simp [Matrix.mulVec_add]
      map_smul' := fun a u => by simp [Matrix.mulVec_smul] }
  have hno' : ¬ ∃ u, ∀ j, c j ≤ A_f j u := hno
  obtain ⟨v, hv_nn, hv_zero, hv_pos⟩ := (SLC.Paper.farkas A_f c).mp hno'
  have hv_ker : R.map (Polynomial.evalRingHom (1 / 2)) *ᵥ v = 0 := by
    ext i
    have hi := hv_zero (Pi.single i 1)
    simpa [A_f, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, ite_mul,
      mul_comm] using hi
  have hv_sum_pos : 0 < ∑ j, v j := by
    by_contra hle
    have h0 : ∑ j, v j = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ => hv_nn j)
    have hv0 : ∀ j, v j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hv_nn k)).mp h0 j (Finset.mem_univ j)
    simp [hv0] at hv_pos
  let v' : Fin s' → ℝ := (∑ j, v j)⁻¹ • v
  have hv'_mem : v' ∈ SLC.Saturated.feasibleSet R (1 / 2) := by
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hv_sum_pos.le) (hv_nn j), ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hv_ker, smul_zero]
    · simp [v', ← Finset.mul_sum, inv_mul_cancel₀ hv_sum_pos.ne']
  have hv'_pos : 0 < c ⬝ᵥ v' := by
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hv_sum_pos) (by simpa [dotProduct, mul_comm] using hv_pos)
  have hphi_pos : 0 < SLC.Saturated.phi R c (1 / 2) :=
    hv'_pos.trans_le (SLC.Saturated.le_phi R c hv'_mem)
  exact hmiss (by simpa [SLC.Saturated.Objective] using hphi_pos)

private theorem exists_dual_true_at_point {s' : ℕ}
    (Q : Matrix (Fin s') (Fin s') ℝ[X]) (c : Fin s' → ℝ) (M_slope t : ℝ)
    (hphi : ∀ v ∈ SLC.Saturated.feasibleSet Q t, c ⬝ᵥ v ≤ M_slope * t) :
    ∃ (u : Fin s' → ℝ) (lam_neg : ℝ), 0 ≤ lam_neg ∧
      ∀ j : Fin s', c j - M_slope * t ≤ ((Q.map (Polynomial.evalRingHom t))ᵀ *ᵥ u) j - lam_neg := by
  by_contra hno
  let A_f : Fin s' ⊕ Unit → ((Fin s' → ℝ) × ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun ul => match i with
        | .inl j => ((Q.map (Polynomial.evalRingHom t))ᵀ *ᵥ ul.1) j - ul.2
        | .inr () => ul.2
      map_add' := fun x y => by
        cases i with
        | inl j => simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]; ring
        | inr _ => rfl
      map_smul' := fun a x => by
        cases i with
        | inl j =>
          change ((Q.map (Polynomial.evalRingHom t))ᵀ *ᵥ (a • x.1)) j - a * x.2 =
            a * (((Q.map (Polynomial.evalRingHom t))ᵀ *ᵥ x.1) j - x.2)
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          ring
        | inr _ => rfl }
  let rhs_f : Fin s' ⊕ Unit → ℝ := fun i => match i with
    | .inl j => c j - M_slope * t
    | .inr () => 0
  have hno' : ¬ ∃ ul : (Fin s' → ℝ) × ℝ, ∀ i, rhs_f i ≤ A_f i ul := by
    rintro ⟨⟨u, l⟩, hl⟩
    exact hno ⟨u, l, hl (.inr ()), fun j => hl (.inl j)⟩
  obtain ⟨w, hw_nn, hw_zero, hw_pos⟩ := (SLC.Paper.farkas A_f rhs_f).mp hno'
  let v : Fin s' → ℝ := fun j => w (.inl j)
  have hv_nn : ∀ j, 0 ≤ v j := fun j => hw_nn (.inl j)
  have hv_ker : Q.map (Polynomial.evalRingHom t) *ᵥ v = 0 := by
    ext i
    have hi := hw_zero (Pi.single i 1, 0)
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, A_f, Matrix.mulVec_transpose,
      sub_zero, mul_zero, add_zero] at hi
    simpa [Matrix.mulVec, dotProduct, Matrix.vecMul, Pi.single_apply, ite_mul, mul_comm, v] using hi
  have hv_rhs_pos : 0 < ∑ j, v j * (c j - M_slope * t) := by
    simpa [Fintype.sum_sum_type, Fintype.sum_unique, rhs_f, v] using hw_pos
  have hv_sum_pos : 0 < ∑ j, v j := by
    by_contra hle
    have h0 : ∑ j, v j = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ => hv_nn j)
    have hv0 : ∀ j, v j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hv_nn k)).mp h0 j (Finset.mem_univ j)
    simp [hv0] at hv_rhs_pos
  let v' : Fin s' → ℝ := (∑ j, v j)⁻¹ • v
  have hv'_mem : v' ∈ SLC.Saturated.feasibleSet Q t := by
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hv_sum_pos.le) (hv_nn j), ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hv_ker, smul_zero]
    · simp [v', ← Finset.mul_sum, inv_mul_cancel₀ hv_sum_pos.ne']
  have hv'_pos : M_slope * t < c ⬝ᵥ v' := by
    have h1 : 0 < ∑ j, v' j * (c j - M_slope * t) := by
      have heq : ∑ j, v' j * (c j - M_slope * t) = (∑ j, v j)⁻¹ * ∑ j, v j * (c j - M_slope * t) := by
        simp [v', Finset.mul_sum, mul_assoc]
      rw [heq]; exact mul_pos (inv_pos.mpr hv_sum_pos) hv_rhs_pos
    have h2 : ∑ j, v' j * (c j - M_slope * t) = c ⬝ᵥ v' - M_slope * t := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv'_mem.2.2, one_mul,
        dotProduct]
      congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  linarith [hphi v' hv'_mem]

private theorem exists_slope_bound_of_not_objective_true {n r s' : ℕ} (P : Rows n r)
    (ι : Fin s' → Fin r) (hs' : s' ≤ r) (wa_w : ShortActsWitness P true ι)
    (hmiss : ¬ SLC.Saturated.Objective
      (SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat)
      (fun j => (ratC P (ι j) : ℝ)) true) :
    let w := encodePackedRows ⟨n, r, P⟩
    let M_slope : ℕ := 2 ^ theorem27TestBitsPoly.eval w.length + 1
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ v ∈ SLC.Saturated.feasibleSet (SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat) t,
        (fun j => (ratC P (ι j) : ℝ)) ⬝ᵥ v ≤ (M_slope : ℝ) * t := by
  intro w M_slope
  set R₀ := SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat
  set c_r : Fin s' → ℝ := fun j => (ratC P (ι j) : ℝ)
  have hconv := encodePackedRows_converse_bounds P
  let A_int : Fin s' → Fin n → ℤ := fun j i => P.A (ι j) i + P.B (ι j) i
  let B_int : Fin s' → Fin n → ℤ := fun j => P.B (ι j)
  let v_int : Fin s' → ℤ := fun j => P.rhs (ι j)
  have hA_eq : SLC.Uniform.ratRows A_int = fun j i => ratA P (ι j) i + ratB P (ι j) i := by
    funext j i; simp [SLC.Uniform.ratRows, A_int, ratA, ratB, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB]
  have hB_eq : SLC.Uniform.ratRows B_int = fun j => ratB P (ι j) := funext fun _ => rfl
  obtain ⟨hA_bd, hB_bd, hv_bd⟩ := rows_entry_bounds_3b P true ι
  simp only [↓reduceIte] at hA_bd
  have lt_unif : SLC.Saturated.genericRank
      (SLC.Saturated.pencil (SLC.Uniform.ratRows A_int) (SLC.Uniform.ratRows B_int)) < s' := by
    let f : ℚ[X] →+* FractionRing ℚ[X] := algebraMap ℚ[X] (FractionRing ℚ[X])
    have hf_inj : Function.Injective f := IsFractionRing.injective _ _
    let L_rat := SLC.Saturated.pencil (SLC.Uniform.ratRows A_int) (SLC.Uniform.ratRows B_int)
    have hL_eq : L_rat = SLC.Saturated.pencil
        (fun j i => ratA P (ι j) i + ratB P (ι j) i) (fun j => ratB P (ι j)) := by
      dsimp only [L_rat]; rw [hA_eq, hB_eq]
    by_contra hge
    have hrk_eq : SLC.Saturated.genericRank L_rat = s' :=
      le_antisymm (Matrix.rank_le_width _) (not_lt.mp hge)
    have hker_bot : LinearMap.ker (L_rat.map f).mulVecLin = ⊥ := by
      have hrng : Module.finrank (FractionRing ℚ[X]) (LinearMap.range (L_rat.map f).mulVecLin) = s' := by
        dsimp only [SLC.Saturated.genericRank] at hrk_eq
        rw [← Matrix.finrank_range_mulVecLin] at hrk_eq
        exact hrk_eq
      have hadd := LinearMap.finrank_range_add_finrank_ker (L_rat.map f).mulVecLin
      rw [hrng, Module.finrank_fin_fun] at hadd
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hK_zero : wa_w.K_rat = 0 := by
      ext i j : 1
      have hcol : (L_rat.map f) *ᵥ (fun a => f (wa_w.K_rat a j)) = 0 := by
        ext a
        have hk := congrArg (fun M : Matrix (Fin n) (Fin s') ℚ[X] => f (M a j)) wa_w.acts.kill
        simp only [↓reduceIte] at hk
        rw [← hL_eq] at hk
        simpa [Matrix.mul_apply, map_sum, map_mul, Matrix.mulVec, dotProduct] using hk
      have hin : (fun a => f (wa_w.K_rat a j)) ∈ LinearMap.ker (L_rat.map f).mulVecLin := hcol
      rw [hker_bot, Submodule.mem_bot] at hin
      have hi0 : f (wa_w.K_rat i j) = f 0 := (congrFun hin i).trans (map_zero f).symm
      exact hf_inj hi0
    obtain ⟨w_bez, hw_bez⟩ := wa_w.prim
    simp [hK_zero] at hw_bez
  obtain ⟨hrk_gen, D, g, K, h, c_n, U, a, sel, red, act, fib, norm, he_phi, _, _, hphi_tb, _,
      ⟨Z, _, hpiece⟩, _, _⟩ := SLC.Uniform.lemma25_complete hA_bd hB_bd hv_bd lt_unif
  have hfib_eq : ∀ t, SLC.Saturated.feasibleSet R₀ t =
      SLC.Saturated.feasibleSet (SLC.Saturated.realQ (Rat.castHom ℝ) K h) t := fun t =>
    feasibleSet_eq_of_fibers
      (SLC.Saturated.pencil (SLC.Uniform.ratRows A_int) (SLC.Uniform.ratRows B_int))
      (fun t' => by rw [hA_eq, hB_eq]; simpa using wa_w.fib t') fib t
  have hc_r_eq : c_r = fun j => (v_int j : ℝ) := by
    funext j; simp [c_r, v_int, ratC, SLC.IntegerHull.ratC]
  -- Check whether `(feasibleSet R₀ t).Nonempty` frequently as `t → 0⁺`
  by_cases hne_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (SLC.Saturated.feasibleSet R₀ t).Nonempty
  · -- Pick `δ₁ > 0` such that `(0, δ₁)` is disjoint from `Z` and inside `(0, 1)`
    let Zpos : Finset ℝ := Z.filter (0 < ·)
    let δ₁ : ℝ := if hZ : Zpos.Nonempty then min (1 / 2) ((Zpos.min' hZ) / 2) else 1 / 2
    have hδ₁_pos : 0 < δ₁ := by
      dsimp only [δ₁]; split_ifs with hZ
      · exact lt_min (by norm_num) (half_pos (Finset.mem_filter.mp (Finset.min'_mem Zpos hZ)).2)
      · norm_num
    have hδ₁_le : δ₁ ≤ 1 / 2 := by
      dsimp only [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hdisj : Disjoint (Set.Ioo 0 δ₁) (Z : Set ℝ) := by
      rw [Set.disjoint_left]
      intro t ht hz
      have htz : t ∈ Zpos := Finset.mem_filter.mpr ⟨hz, ht.1⟩
      dsimp only [δ₁] at ht
      rw [dif_pos ⟨t, htz⟩] at ht
      have hmin := Finset.min'_le Zpos t htz
      have hmin_pos : 0 < Zpos.min' ⟨t, htz⟩ := (Finset.mem_filter.mp (Finset.min'_mem Zpos ⟨t, htz⟩)).2
      linarith [ht.2.trans_le (min_le_right _ _)]
    have hne_ev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (SLC.Saturated.feasibleSet (SLC.Saturated.realQ (Rat.castHom ℝ) K h) t).Nonempty := by
      filter_upwards [hne_ev] with t ht; rwa [← hfib_eq t]
    have ht_win : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) δ₁ := Ioo_mem_nhdsGT hδ₁_pos
    obtain ⟨t₀, ht₀_win, ht₀_ne⟩ := (ht_win.and hne_ev').exists
    obtain ⟨⟨_, _, B₁, hB₁_bd, hB₁_all, _⟩, _⟩ := hpiece 0 δ₁ hdisj t₀ ht₀_win ht₀_ne
    let N : ℤ[X] := (SLC.Uniform.phiLP (SLC.Saturated.Q U a) v_int).value B₁
    let Dp : ℤ[X] := (SLC.Uniform.phiLP (SLC.Saturated.Q U a) v_int).den B₁
    have hphi_rat_fn : ∀ t ∈ Set.Ioo (0 : ℝ) δ₁,
        SLC.Saturated.phi R₀ c_r t = SLC.Uniform.atReal t N / SLC.Uniform.atReal t Dp ∧
        SLC.Uniform.atReal t Dp ≠ 0 := fun t ht => by
      have hb := hB₁_all t ht
      refine ⟨?_, hb.1⟩
      rw [← hb.2.2, hc_r_eq]
      unfold SLC.Saturated.phi
      rw [hfib_eq t]
    have hDp_ne : Dp ≠ 0 := fun h0 => by
      have ⟨_, hd⟩ := hphi_rat_fn t₀ ht₀_win
      apply hd; rw [h0, map_zero]
    have hphi_bdd : ∀ t ∈ Set.Ioo (0 : ℝ) δ₁, |SLC.Saturated.phi R₀ c_r t| ≤ ∑ j, |c_r j| := fun t ht => by
      have hne_t : (SLC.Saturated.feasibleSet R₀ t).Nonempty := by
        rw [hfib_eq t]
        obtain ⟨xB, hbf⟩ := ((SLC.Uniform.phiLP (SLC.Saturated.Q U a) v_int).pass_iff B₁ _ (hB₁_all t ht).1).mp (hB₁_all t ht).2.1
        exact ⟨_, (SLC.Uniform.phiLP_feasible_iff norm v_int t _).mp hbf.extend.1⟩
      rw [abs_le]; constructor
      · obtain ⟨v, hv, hphi_eq, _⟩ := SLC.Saturated.phi_max R₀ c_r hne_t
        rw [← hphi_eq]
        have hsum_le : -(∑ j, |c_r j|) ≤ c_r ⬝ᵥ v := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_le_sum
          intro j _
          have hvj : v j ≤ 1 := (Finset.single_le_sum (fun l _ => hv.1 l) (Finset.mem_univ j)).trans_eq hv.2.2
          exact neg_le_of_abs_le (by
            rw [abs_mul, abs_of_nonneg (hv.1 j)]
            exact mul_le_of_le_one_right (abs_nonneg _) hvj)
        exact hsum_le
      · obtain ⟨v, hv, hphi_eq, _⟩ := SLC.Saturated.phi_max R₀ c_r hne_t
        rw [← hphi_eq]
        apply Finset.sum_le_sum
        intro j _
        have hvj : v j ≤ 1 := (Finset.single_le_sum (fun l _ => hv.1 l) (Finset.mem_univ j)).trans_eq hv.2.2
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hv.1 j)).trans
          (mul_le_of_le_one_right (abs_nonneg _) hvj)
    -- Show `∀ᶠ t in 𝓝[>] 0, phi R₀ c_r t ≤ M_slope * t`
    -- Using trailing factorizations of `N` and `Dp`
    have hD_fac : ∃ (k_d : ℕ) (D₁ : ℤ[X]), Dp = Polynomial.X ^ k_d * D₁ ∧ D₁.coeff 0 ≠ 0 := by
      let k_d := Dp.natTrailingDegree
      let D₁ : ℤ[X] := ∑ i ∈ Finset.range (Dp.natDegree + 1 - k_d),
        Polynomial.C (Dp.coeff (i + k_d)) * Polynomial.X ^ i
      refine ⟨k_d, D₁, ?_, ?_⟩
      · ext m
        by_cases hm : m < k_d
        · rw [Polynomial.coeff_X_pow_mul', if_neg (by omega),
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm]
        · rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
          dsimp only [D₁]; rw [finsetSum_coeff]
          by_cases hle : m ≤ Dp.natDegree
          · rw [Finset.sum_eq_single (m - k_d)]
            · simp [Nat.sub_add_cancel (by omega : k_d ≤ m)]
            · intro b _ hbm; rw [Polynomial.coeff_C_mul_X_pow, if_neg hbm.symm]
            · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; apply Finset.sum_eq_zero; intro b hb
            rw [Finset.mem_range] at hb; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · dsimp only [D₁]; rw [finsetSum_coeff]
        have hk_le : k_d ≤ Dp.natDegree := @Polynomial.natTrailingDegree_le_natDegree _ _ Dp
        rw [Finset.sum_eq_single 0]
        · simpa [k_d] using Polynomial.coeff_natTrailingDegree_ne_zero.mpr hDp_ne
        · intro b _ hb0; simp [Polynomial.coeff_C_mul_X_pow, hb0.symm]
        · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
    obtain ⟨k_d, D₁, hDp_eq, hD₁_ne⟩ := hD_fac
    have hD₁_cont : Continuous (fun t : ℝ => SLC.Uniform.atReal t D₁) := by
      have hc : (fun t : ℝ => SLC.Uniform.atReal t D₁) =
          fun t => ((SLC.PencilBasis.liftQ D₁).map (Rat.castHom ℝ)).eval t :=
        funext fun t => by simp [SLC.Uniform.atReal, Polynomial.eval_map]
      rw [hc]; exact Polynomial.continuous _
    have hD₁_at0 : SLC.Uniform.atReal 0 D₁ = (D₁.coeff 0 : ℝ) := by
      simp [SLC.Uniform.atReal, SLC.PencilBasis.liftQ, Polynomial.eval₂_at_zero]
    have hD₁_nz : SLC.Uniform.atReal 0 D₁ ≠ 0 := by
      rw [hD₁_at0]; exact Int.cast_ne_zero.mpr hD₁_ne
    have hphi_le_M : ∀ᶠ t in 𝓝[>] (0 : ℝ), SLC.Saturated.phi R₀ c_r t ≤ (M_slope : ℝ) * t := by
      by_cases hN0 : N = 0
      · filter_upwards [ht_win, (Ioo_mem_nhdsGT zero_lt_one)] with t ht ⟨ht0, _⟩
        rw [(hphi_rat_fn t ht).1, hN0, map_zero, zero_div]
        exact mul_nonneg (Nat.cast_nonneg _) ht0.le
      · have hN_fac : ∃ (k_n : ℕ) (N₁ : ℤ[X]), N = Polynomial.X ^ k_n * N₁ ∧ N₁.coeff 0 ≠ 0 := by
          let k_n := N.natTrailingDegree
          let N₁ : ℤ[X] := ∑ i ∈ Finset.range (N.natDegree + 1 - k_n),
            Polynomial.C (N.coeff (i + k_n)) * Polynomial.X ^ i
          refine ⟨k_n, N₁, ?_, ?_⟩
          · ext m
            by_cases hm : m < k_n
            · rw [Polynomial.coeff_X_pow_mul', if_neg (by omega),
                Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm]
            · rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
              dsimp only [N₁]; rw [finsetSum_coeff]
              by_cases hle : m ≤ N.natDegree
              · rw [Finset.sum_eq_single (m - k_n)]
                · simp [Nat.sub_add_cancel (by omega : k_n ≤ m)]
                · intro b _ hbm; rw [Polynomial.coeff_C_mul_X_pow, if_neg hbm.symm]
                · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
                symm; apply Finset.sum_eq_zero; intro b hb
                rw [Finset.mem_range] at hb; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · dsimp only [N₁]; rw [finsetSum_coeff]
            have hk_le : k_n ≤ N.natDegree := @Polynomial.natTrailingDegree_le_natDegree _ _ N
            rw [Finset.sum_eq_single 0]
            · simpa [k_n] using Polynomial.coeff_natTrailingDegree_ne_zero.mpr hN0
            · intro b _ hb0; simp [Polynomial.coeff_C_mul_X_pow, hb0.symm]
            · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
        obtain ⟨k_n, N₁, hN_eq, hN₁_ne⟩ := hN_fac
        have hN₁_cont : Continuous (fun t : ℝ => SLC.Uniform.atReal t N₁) := by
          have hc : (fun t : ℝ => SLC.Uniform.atReal t N₁) =
              fun t => ((SLC.PencilBasis.liftQ N₁).map (Rat.castHom ℝ)).eval t :=
            funext fun t => by simp [SLC.Uniform.atReal, Polynomial.eval_map]
          rw [hc]; exact Polynomial.continuous _
        have hN₁_at0 : SLC.Uniform.atReal 0 N₁ = (N₁.coeff 0 : ℝ) := by
          simp [SLC.Uniform.atReal, SLC.PencilBasis.liftQ, Polynomial.eval₂_at_zero]
        have hN₁_nz : SLC.Uniform.atReal 0 N₁ ≠ 0 := by
          rw [hN₁_at0]; exact Int.cast_ne_zero.mpr hN₁_ne
        have hratio_tend : Tendsto (fun t : ℝ => SLC.Uniform.atReal t N₁ / SLC.Uniform.atReal t D₁)
            (𝓝[>] (0 : ℝ)) (𝓝 ((N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ))) := by
          have ht := (hN₁_cont.continuousAt.tendsto.div hD₁_cont.continuousAt.tendsto hD₁_nz).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rw [hN₁_at0, hD₁_at0] at ht
          exact ht
        have hkd_le_kn : k_d ≤ k_n := by
          by_contra hlt
          have hk_lt : k_n < k_d := Nat.lt_of_not_ge hlt
          have hpow_tend : Tendsto (fun t : ℝ => (t ^ (k_d - k_n) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
            have ht0 := ((continuous_pow (k_d - k_n)).continuousAt (x := (0 : ℝ)).tendsto).mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simpa [zero_pow (by omega : k_d - k_n ≠ 0)] using ht0
          have hzero_tend : Tendsto (fun t : ℝ =>
              SLC.Saturated.phi R₀ c_r t * (t ^ (k_d - k_n))) (𝓝[>] 0) (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (g := fun t => (∑ j, |c_r j|) * t ^ (k_d - k_n))
              (Eventually.of_forall fun t => norm_nonneg _) ?_ ?_
            · filter_upwards [ht_win] with t ht
              have h1 := hphi_bdd t ht
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _)]
              exact mul_le_mul_of_nonneg_right h1 (pow_nonneg ht.1.le _)
            · simpa using hpow_tend.const_mul (∑ j, |c_r j|)
          have h_eq_fn : ∀ᶠ t in 𝓝[>] (0 : ℝ),
              SLC.Saturated.phi R₀ c_r t * (t ^ (k_d - k_n)) =
                SLC.Uniform.atReal t N₁ / SLC.Uniform.atReal t D₁ := by
            filter_upwards [ht_win, hD₁_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually_ne hD₁_nz]
              with t ht hD1t
            rw [(hphi_rat_fn t ht).1, hN_eq, hDp_eq, map_mul, map_mul, map_pow, map_pow]
            have ht0 : t ≠ 0 := ht.1.ne'
            have hX : SLC.Uniform.atReal t Polynomial.X = t := by
              simp [SLC.Uniform.atReal, SLC.PencilBasis.liftQ]
            rw [hX]
            nth_rw 1 [show k_d = k_n + (k_d - k_n) by omega]
            rw [pow_add]
            have hpk : t ^ k_n ≠ 0 := pow_ne_zero _ ht0
            have hpd : t ^ (k_d - k_n) ≠ 0 := pow_ne_zero _ ht0
            field_simp [hpk, hpd, hD1t]
          have hlim0 : ((N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ)) = 0 :=
            tendsto_nhds_unique hratio_tend (hzero_tend.congr' h_eq_fn)
          exact div_ne_zero (Int.cast_ne_zero.mpr hN₁_ne) (Int.cast_ne_zero.mpr hD₁_ne) hlim0
        by_cases heq_k : k_n = k_d
        · have hphi_tend : Tendsto (SLC.Saturated.phi R₀ c_r) (𝓝[>] 0)
              (𝓝 ((N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ))) := by
            refine hratio_tend.congr' ?_
            filter_upwards [ht_win, hD₁_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually_ne hD₁_nz]
              with t ht hD1t
            rw [(hphi_rat_fn t ht).1, hN_eq, hDp_eq, heq_k, map_mul, map_mul, map_pow]
            have hpk : SLC.Uniform.atReal t Polynomial.X ^ k_d ≠ 0 := by
              simpa [SLC.Uniform.atReal, SLC.PencilBasis.liftQ] using pow_ne_zero k_d ht.1.ne'
            field_simp [hpk, hD1t]
          have hlim_le0 : (N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ) ≤ 0 := by
            by_contra hgt
            exact hmiss ⟨_, not_le.mp hgt, hphi_tend⟩
          have hlim_lt0 : (N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ) < 0 :=
            lt_of_le_of_ne hlim_le0 (div_ne_zero (Int.cast_ne_zero.mpr hN₁_ne) (Int.cast_ne_zero.mpr hD₁_ne))
          have hphi_lt0 := hphi_tend (Iio_mem_nhds hlim_lt0)
          filter_upwards [hphi_lt0, Ioo_mem_nhdsGT zero_lt_one] with t ht ⟨ht0, _⟩
          exact ht.le.trans (mul_nonneg (Nat.cast_nonneg _) ht0.le)
        · have hk_lt : k_d + 1 ≤ k_n := by omega
          have hN₁_bd : |N₁.coeff 0| ≤ (2 : ℤ) ^ theorem27TestBitsPoly.eval w.length := by
            have hN_sz : (N.coeff k_n).natAbs ≤ 2 ^ theorem27TestBitsPoly.eval w.length := by
              have hval_bd := hB₁_bd.value.2 k_n
              let rk_g := SLC.Saturated.genericRank
                (SLC.Saturated.pencil (SLC.Uniform.ratRows fun j i => P.A (ι j) i + P.B (ι j) i)
                  (SLC.Uniform.ratRows fun j => P.B (ι j)))
              let rb_g := SLC.Uniform.rowBits (rk_g + 1) (2 * rk_g)
                (SLC.Uniform.normalizedBits rk_g (w.length + 1 + 1) (s'.log2 + 1) + (w.length + 1))
              have hb_phi : rb_g ≤ theorem27TestBitsPoly.eval w.length := by
                have hn_w : n ≤ w.length := hconv.1
                have hr_w : r ≤ w.length := hconv.2.1
                have hs'_le : s' ≤ w.length := hs'.trans hr_w
                have hlog : s'.log2 ≤ w.length :=
                  (log2_mono_3b hs'_le).trans (log2_le_of_le_two_pow Nat.lt_two_pow_self.le)
                have htb' := hphi_tb.trans (lemma25TestBound_le_poly n (w.length + 1) s'.log2)
                have htb'' := htb'.trans (monotone_eval_nat lemma25TestBitsPoly (by omega : n + (w.length + 1) + s'.log2 ≤ 3 * w.length + 1))
                have hself : rb_g ≤ SLC.Uniform.testBits (SLC.Uniform.Program.boundDegree (rk_g + 1) (2 * rk_g)) rb_g := by
                  unfold SLC.Uniform.testBits SLC.Uniform.productBits; omega
                exact hself.trans (by
                  simpa [theorem27TestBitsPoly, Polynomial.eval_comp, Polynomial.eval_add,
                    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using htb'')
              have hnat : (N.coeff k_n).natAbs ≤ 2 ^ rb_g := by
                rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hval_bd
              exact hnat.trans (Nat.pow_le_pow_right (by decide) hb_phi)
            have hc0 : N₁.coeff 0 = N.coeff k_n := by
              have h := congrArg (fun p : ℤ[X] => p.coeff k_n) hN_eq
              rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h
              exact h.symm
            rw [hc0, ← Int.natCast_natAbs]; exact_mod_cast hN_sz
          have hlim_lt_M : |(N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ)| < (M_slope : ℝ) := by
            have hD_ge1 : (1 : ℝ) ≤ |(D₁.coeff 0 : ℝ)| := by
              have h1 : (1 : ℤ) ≤ |D₁.coeff 0| := Int.one_le_abs hD₁_ne
              exact_mod_cast h1
            have hN_le : |(N₁.coeff 0 : ℝ)| ≤ (2 : ℝ) ^ theorem27TestBitsPoly.eval w.length := by
              exact_mod_cast hN₁_bd
            calc |(N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ)|
                = |(N₁.coeff 0 : ℝ)| / |(D₁.coeff 0 : ℝ)| := abs_div _ _
              _ ≤ |(N₁.coeff 0 : ℝ)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hD_ge1
              _ = |(N₁.coeff 0 : ℝ)| := div_one _
              _ < (2 : ℝ) ^ theorem27TestBitsPoly.eval w.length + 1 := by linarith
              _ = (M_slope : ℝ) := by push_cast [M_slope]; rfl
          have hlim_lt' : (N₁.coeff 0 : ℝ) / (D₁.coeff 0 : ℝ) < (M_slope : ℝ) :=
            (abs_lt.mp hlim_lt_M).2
          have hratio_lt := hratio_tend (Iio_mem_nhds hlim_lt')
          have hratio_pos := (hratio_tend.abs) (Iio_mem_nhds hlim_lt_M)
          filter_upwards [ht_win, Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)), hratio_pos,
            hD₁_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually_ne hD₁_nz]
            with t ht ⟨ht0, ht1⟩ hrat hD1t
          rw [(hphi_rat_fn t ht).1, hN_eq, hDp_eq, map_mul, map_mul, map_pow, map_pow]
          have hX : SLC.Uniform.atReal t Polynomial.X = t := by
            simp [SLC.Uniform.atReal, SLC.PencilBasis.liftQ]
          rw [hX, show k_n = k_d + 1 + (k_n - (k_d + 1)) by omega, pow_add, pow_add, pow_one]
          have hpk : t ^ k_d ≠ 0 := pow_ne_zero _ ht0.ne'
          have heq_t : (t ^ k_d * t * t ^ (k_n - (k_d + 1)) * SLC.Uniform.atReal t N₁) /
              (t ^ k_d * SLC.Uniform.atReal t D₁) =
              t * (t ^ (k_n - (k_d + 1)) * (SLC.Uniform.atReal t N₁ / SLC.Uniform.atReal t D₁)) := by
            field_simp [hpk, hD1t]
          rw [heq_t, mul_comm (M_slope : ℝ) t]
          refine mul_le_mul_of_nonneg_left ?_ ht0.le
          have hpow1 : t ^ (k_n - (k_d + 1)) ≤ 1 := pow_le_one₀ ht0.le ht1.le
          have hpow0 : 0 ≤ t ^ (k_n - (k_d + 1)) := pow_nonneg ht0.le _
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg hpow0]
            exact (mul_le_of_le_one_left (abs_nonneg _) hpow1).trans hrat.le)
    filter_upwards [hphi_le_M] with t ht v hv
    exact (SLC.Saturated.le_phi R₀ c_r hv).trans ht
  · -- `¬ ∀ᶠ t in 𝓝[>] 0, (feasibleSet R₀ t).Nonempty`
    let frows : Fin s' ⊕ (Fin s' × Bool) ⊕ Bool → SLC.Saturated.Parametric.Row s'
      | .inl i => ⟨fun j => if j = i then 1 else 0, 0⟩
      | .inr (.inl (i, false)) => ⟨R₀ i, 0⟩
      | .inr (.inl (i, true)) => ⟨fun j => -R₀ i j, 0⟩
      | .inr (.inr false) => ⟨fun _ => 1, 1⟩
      | .inr (.inr true) => ⟨fun _ => -1, -1⟩
    obtain ⟨q_fs, hq_fs⟩ := SLC.Saturated.Parametric.feasible_stable frows
    have hiff : ∀ t, SLC.Saturated.Parametric.Feasible frows t ↔ (SLC.Saturated.feasibleSet R₀ t).Nonempty := by
      intro t
      unfold SLC.Saturated.Parametric.Feasible SLC.Saturated.feasibleSet
      apply exists_congr
      intro v
      simp only [Sum.forall, Prod.forall, Bool.forall_bool, SLC.Saturated.Parametric.gap, frows,
        Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_zero, neg_mul, one_mul,
        Finset.sum_neg_distrib, sub_nonpos, neg_le_neg_iff, apply_ite (Polynomial.eval t),
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Set.mem_setOf_eq, funext_iff, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Pi.zero_apply, Polynomial.coe_evalRingHom]
      constructor
      · rintro ⟨h1, h2, h3a, h3b⟩
        exact ⟨h1, fun i => by linarith [(h2 i).1, (h2 i).2], by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun i => ⟨by linarith [h2 i], by linarith [h2 i]⟩,
          by linarith, by linarith⟩
    have hq_not : ¬ q_fs := fun hq => hne_ev (hq_fs.mono fun t ht => (hiff t).mp (ht.mpr hq))
    filter_upwards [hq_fs] with t ht v hv
    exact absurd ((ht.mp ((hiff t).mpr ⟨v, hv⟩))) hq_not

noncomputable def thm27RejectEndBitsPoly : Polynomial ℕ :=
  let L := Polynomial.X
  let mPoly := lemma25TestBitsPoly.comp (Polynomial.C 3 * L + Polynomial.C 1)
  let tbPoly := theorem27TestBitsPoly
  let DObj := (Polynomial.C 2 * L + Polynomial.C 1) * (Polynomial.C 2 * L) + Polynomial.C 4 * L + Polynomial.C 4
  let BObj := ((Polynomial.C 2 * L + Polynomial.C 1) * L + (Polynomial.C 4 * L + Polynomial.C 4 + mPoly + tbPoly) *
      (Polynomial.C 2 * L + Polynomial.C 1)) * (Polynomial.C 2 * L + Polynomial.C 4) +
    Polynomial.C 4 * L + mPoly + tbPoly + Polynomial.C 20
  let pCap := (DObj + Polynomial.C 1) * (Polynomial.C 2 * (Polynomial.C 3 * BObj + Polynomial.C 7) + Polynomial.C 2)
  let mCap := L * (Polynomial.C 2 * (L * (Polynomial.C 2 * pCap + Polynomial.C 2)) + Polynomial.C 2)
  Polynomial.C 64 * (thm27ActsBitsPoly + mCap + pCap + DObj + Polynomial.C 64)

private theorem thm27RejectFalse_len_bound
    {L s' m_v DMax wActs_len wQ_len wU_len wLam_len wEnd_len : ℕ}
    (hs'_w : s' ≤ L)
    (hm_le : m_v ≤ lemma25TestBitsPoly.eval (3 * L + 1))
    (hDM : DMax ≤ 4 * L + 2)
    (hActs : wActs_len ≤ thm27ActsBitsPoly.eval L)
    (hQ : wQ_len ≤ s' * (2 * (s' * (2 * ((DMax + 1) * (2 * (3 * (m_v + 1) + 7) + 2)) + 2)) + 2))
    (hU : wU_len ≤ s' * (2 * (3 * ((2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) + 1) + 7) + 2))
    (hLam : wLam_len ≤ 10)
    (hEnd : wEnd_len ≤ 2 * wActs_len + 4 * wQ_len + 8 * wU_len + 8 * wLam_len + 32) :
    wEnd_len ≤ thm27RejectEndBitsPoly.eval L := by
  let mVal := lemma25TestBitsPoly.eval (3 * L + 1)
  let tbVal := theorem27TestBitsPoly.eval L
  let DObjVal := (2 * L + 1) * (2 * L) + 4 * L + 4
  let BObjVal := ((2 * L + 1) * L + (4 * L + 4 + mVal + tbVal) * (2 * L + 1)) * (2 * L + 4) +
    4 * L + mVal + tbVal + 20
  let pCapVal := (DObjVal + 1) * (2 * (3 * BObjVal + 7) + 2)
  let mCapVal := L * (2 * (L * (2 * pCapVal + 2)) + 2)
  have hm_b : m_v + 1 ≤ BObjVal := by dsimp [BObjVal]; omega
  have hDM_le : DMax + 1 ≤ DObjVal + 1 := by
    dsimp [DObjVal]; omega
  have hQ_le : wQ_len ≤ mCapVal := by
    refine hQ.trans ?_
    dsimp [mCapVal, pCapVal]
    gcongr
  have hU_bd : (2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) + 1 ≤ BObjVal := by
    have h1 : (2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) ≤
        ((4 * L + 4 + mVal + tbVal) * (2 * L + 1)) * (2 * L + 4) := by
      have hL1 : 2 * s' + (4 * L + m_v + 4) + 3 ≤ 6 * L + 7 + mVal := by omega
      have hL2 : 2 * s' + 1 ≤ 2 * L + 1 := by omega
      have hmul : (2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) ≤
          (6 * L + 7 + mVal) * (2 * L + 1) := Nat.mul_le_mul hL1 hL2
      have h2 : 6 * L + 7 + mVal ≤ (4 * L + 4 + mVal + tbVal) * 2 := by omega
      have h2' : (6 * L + 7 + mVal) * (2 * L + 1) ≤
          ((4 * L + 4 + mVal + tbVal) * 2) * (2 * L + 1) := Nat.mul_le_mul_right _ h2
      have h2'' : ((4 * L + 4 + mVal + tbVal) * 2) * (2 * L + 1) =
          (4 * L + 4 + mVal + tbVal) * (2 * L + 1) * 2 := by ring
      have h3 : 2 ≤ 2 * L + 4 := by omega
      exact hmul.trans (h2'.trans (h2''.symm ▸ Nat.mul_le_mul_left _ h3))
    have h1' : (2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) ≤
        ((2 * L + 1) * L + (4 * L + 4 + mVal + tbVal) * (2 * L + 1)) * (2 * L + 4) :=
      h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have h1'' : (2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) + 1 ≤
        ((2 * L + 1) * L + (4 * L + 4 + mVal + tbVal) * (2 * L + 1)) * (2 * L + 4) + 20 :=
      Nat.add_le_add h1' (by decide)
    dsimp [BObjVal]
    omega
  have hU_le : wU_len ≤ mCapVal := by
    refine hU.trans ?_
    have h1 : s' * (2 * (3 * ((2 * s' + (4 * L + m_v + 4) + 3) * (2 * s' + 1) + 1) + 7) + 2) ≤
        L * (2 * (3 * BObjVal + 7) + 2) := by gcongr
    have h1_p : 2 * (3 * BObjVal + 7) + 2 ≤ pCapVal := by
      dsimp [pCapVal]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : L * (2 * (3 * BObjVal + 7) + 2) ≤ L * pCapVal := Nat.mul_le_mul_left L h1_p
    rcases Nat.eq_zero_or_pos L with rfl | hLp
    · simp only [Nat.le_zero] at hs'_w; subst hs'_w; simp
    · have hpc1 : pCapVal ≤ 2 * pCapVal + 2 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ 2)
      have hpc2 : 2 * pCapVal + 2 ≤ L * (2 * pCapVal + 2) := Nat.le_mul_of_pos_left _ hLp
      have hpc3 : L * (2 * pCapVal + 2) ≤ 2 * (L * (2 * pCapVal + 2)) + 2 :=
        Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ 2)
      exact h1.trans (h2.trans (Nat.mul_le_mul_left L (hpc1.trans (hpc2.trans hpc3))))
  have heval : thm27RejectEndBitsPoly.eval L =
      64 * (thm27ActsBitsPoly.eval L + mCapVal + pCapVal + DObjVal + 64) := by
    simp only [thm27RejectEndBitsPoly, mVal, tbVal, DObjVal, BObjVal, pCapVal, mCapVal,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [heval]
  calc wEnd_len
      ≤ 2 * wActs_len + 4 * wQ_len + 8 * wU_len + 8 * wLam_len + 32 := hEnd
    _ ≤ 2 * thm27ActsBitsPoly.eval L + 4 * mCapVal + 8 * mCapVal + 8 * 10 + 32 := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left 2 hActs) (Nat.mul_le_mul_left 4 hQ_le))
          (Nat.mul_le_mul_left 8 hU_le)) (Nat.mul_le_mul_left 8 hLam)) le_rfl
    _ ≤ 64 * (thm27ActsBitsPoly.eval L + mCapVal + pCapVal + DObjVal + 64) := by omega

private theorem exists_short_reject_cert_false {n r s' : ℕ} (P : Rows n r)
    (ι : Fin s' → Fin r) (hs' : s' ≤ r) (wa_w : ShortActsWitness P false ι)
    (hmiss : ¬ SLC.Saturated.Objective
      (SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat)
      (fun j => (ratC P (ι j) : ℝ)) false) :
    ∃ wEnd : Word,
      (!(thm27RejectEndOkWord false (thd3 (encodePackedRows ⟨n, r, P⟩))
        (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val))
        (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
          (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val)) (boolWord false))
        (unary n) (unary s') wEnd).isEmpty) = true ∧
      wEnd.length ≤ thm27RejectEndBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length := by
  classical
  set w := encodePackedRows ⟨n, r, P⟩
  have hconv := encodePackedRows_converse_bounds P
  have hn_w : n ≤ w.length := hconv.1
  have hr_w : r ≤ w.length := hconv.2.1
  have hs'_w : s' ≤ w.length := hs'.trans hr_w
  let m := SLC.Uniform.normalizedBits wa_w.rk (w.length + 2) (s'.log2 + 1)
  have hm_le : m ≤ lemma25TestBitsPoly.eval (3 * w.length + 1) := by
    have hlog : s'.log2 ≤ w.length :=
      (log2_mono_3b hs'_w).trans (log2_le_of_le_two_pow Nat.lt_two_pow_self.le)
    have hphi := (m_le_testBits_self wa_w.rk s' w.length m rfl).trans
      ((SLC.Uniform.phi_testBits_le_fixed (b := w.length + 1) (s := s') wa_w.hrk).trans
        (lemma25TestBound_le_poly n (w.length + 1) s'.log2))
    exact hphi.trans (monotone_eval_nat lemma25TestBitsPoly (by omega))
  let Q_rat : Matrix (Fin s') (Fin s') ℚ[X] := SLC.Saturated.Q wa_w.K_rat wa_w.h_rat
  let Q_int : Matrix (Fin s') (Fin s') ℤ[X] := fun i j =>
    -wa_w.U_int i j + (if i = j then wa_w.a_int else 0)
  have hQ_eq : Q_rat = Q_int.map SLC.PencilBasis.liftQ := by
    ext i j : 1
    simp only [Q_rat, SLC.Saturated.Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Q_int, Matrix.map_apply, map_add, map_neg, wa_w.hK_eq, wa_w.hh_eq]
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  have hQ_deg : ∀ i j, (Q_int i j).natDegree ≤ 2 * wa_w.rk := fun i j => by
    dsimp [Q_int]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_neg]; exact wa_w.hU_deg i j)
      (by split_ifs <;> simp [wa_w.ha_deg]))
  have hQ_ht : ∀ i j k, ((Q_int i j).coeff k).natAbs ≤ 2 ^ (m + 1) := fun i j k => by
    simp only [Q_int, Polynomial.coeff_add, Polynomial.coeff_neg]
    have h1 : ((wa_w.U_int i j).coeff k).natAbs ≤ 2 ^ m := wa_w.hU_ht i j k
    have h2 : ((if i = j then wa_w.a_int else 0).coeff k).natAbs ≤ 2 ^ m := by
      by_cases hij : i = j
      · rw [if_pos hij]; exact wa_w.ha_ht k
      · simp [hij]
    calc (-(wa_w.U_int i j).coeff k + (if i = j then wa_w.a_int else 0).coeff k).natAbs
        ≤ ((wa_w.U_int i j).coeff k).natAbs + ((if i = j then wa_w.a_int else 0).coeff k).natAbs := by
          simpa [Int.natAbs_neg] using Int.natAbs_add_le (-(wa_w.U_int i j).coeff k) _
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add h1 h2
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_two]
  -- Evaluate `Q_int` at `1/2`, scaled by `2^(2*n)`
  let Q_mid_int : Fin s' → Fin s' → ℤ := fun i j =>
    ∑ k : Fin (2 * n + 1), (Q_int i j).coeff k.val * (2 : ℤ) ^ (2 * n - k.val)
  let c_mid_int : Fin s' → ℤ := fun j => P.rhs (ι j) * (2 : ℤ) ^ (2 * n)
  let R₀ := SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat
  have hQ_mid_real : ∀ i j, (Q_mid_int i j : ℝ) =
      (2 : ℝ) ^ (2 * n) * (R₀.map (Polynomial.evalRingHom (1 / 2)) i j) := by
    intro i j
    have hRQ : R₀.map (Polynomial.evalRingHom (1 / 2)) i j =
        (((Q_rat i j).eval (1 / 2) : ℚ) : ℝ) := by
      dsimp [R₀, Q_rat, SLC.Saturated.realQ]
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_map]
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Rat.cast_mul, Rat.cast_pow]
    rw [hRQ, hQ_eq, Matrix.map_apply]
    have hdeg_le : (Q_int i j).natDegree < 2 * n + 1 :=
      (hQ_deg i j).trans_lt (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 wa_w.hrk))
    have hev_rat : (SLC.PencilBasis.liftQ (Q_int i j)).eval (1 / 2) =
        (Q_mid_int i j : ℚ) / (2 : ℚ) ^ (2 * n) := by
      rw [Polynomial.eval_eq_sum_range' (by rwa [SLC.PencilBasis.liftQ_degree]),
        ← Fin.sum_univ_eq_sum_range]
      dsimp [Q_mid_int]; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
      have hk : k.val ≤ 2 * n := Nat.lt_succ_iff.mp k.isLt
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      have hpow : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ k.val * (2 : ℚ) ^ (2 * n - k.val) := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      rw [one_div, inv_pow, hpow]
      field_simp [h2ne]
    rw [hev_rat]; push_cast
    have h2ne : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2ne]
  have hc_mid_real : ∀ j, (c_mid_int j : ℝ) = (2 : ℝ) ^ (2 * n) * (ratC P (ι j) : ℝ) := fun j => by
    dsimp [c_mid_int, ratC, SLC.IntegerHull.ratC]; push_cast; ring
  obtain ⟨u₀, hu₀⟩ := exists_dual_false_of_not_objective R₀ _ hmiss
  let y₀ : Fin (2 * s') → ℝ := fun a =>
    if ha : a.val < s' then max (u₀ ⟨a.val, ha⟩) 0 else max (-u₀ ⟨a.val - s', by omega⟩) 0
  let I_mat : Matrix (Fin (s' + 2 * s')) (Fin (2 * s')) ℝ := fun r c =>
    if hr : r.val < s' then
      if hc : c.val < s' then (Q_mid_int ⟨c.val, hc⟩ ⟨r.val, hr⟩ : ℝ)
      else -(Q_mid_int ⟨c.val - s', by omega⟩ ⟨r.val, hr⟩ : ℝ)
    else if r.val - s' = c.val then 1 else 0
  let i_rhs : Fin (s' + 2 * s') → ℝ := fun r =>
    if hr : r.val < s' then (c_mid_int ⟨r.val, hr⟩ : ℝ) else 0
  let E0 : Matrix (Fin 0) (Fin (2 * s')) ℝ := fun i => Fin.elim0 i
  let e0 : Fin 0 → ℝ := fun i => Fin.elim0 i
  let obj : Fin (2 * s') → ℝ := fun _ => -1
  have hI₀ : ∀ i, i_rhs i ≤ (I_mat *ᵥ y₀) i := fun r_i => by
    dsimp [I_mat, i_rhs, Matrix.mulVec, dotProduct]
    by_cases hr : r_i.val < s'
    · simp only [hr, ↓reduceDIte]
      have hsplit : ∑ c : Fin (2 * s'),
          (if hc : c.val < s' then (Q_mid_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩ : ℝ)
            else -(Q_mid_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩ : ℝ)) * y₀ c =
          ∑ i : Fin s', (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * u₀ i := by
        have heq_f : ∀ i : Fin s',
            (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * u₀ i =
            (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * max (u₀ i) 0 +
              (-(Q_mid_int i ⟨r_i.val, hr⟩ : ℝ)) * max (-u₀ i) 0 := fun i => by
          have hsub : max (u₀ i) 0 - max (-u₀ i) 0 = u₀ i := by
            rcases le_total (u₀ i) 0 with h | h <;> simp [h]
          calc (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * u₀ i
              = (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * (max (u₀ i) 0 - max (-u₀ i) 0) := by rw [hsub]
            _ = (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * max (u₀ i) 0 +
                -(Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * max (-u₀ i) 0 := by ring
        rw [Finset.sum_congr rfl fun i _ => heq_f i, Finset.sum_add_distrib]
        let f : Fin (2 * s') → ℝ := fun c =>
          (if hc : c.val < s' then (Q_mid_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩ : ℝ)
            else -(Q_mid_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩ : ℝ)) * y₀ c
        change ∑ c : Fin (2 * s'), f c = _
        rw [← Fin.sum_congr' f (Nat.two_mul s').symm, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [f, y₀]; simp [i.isLt]
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [f, y₀]
          have hnot : ¬ (s' + i.val < s') := by omega
          simp [hnot]
      rw [hsplit, hc_mid_real ⟨r_i.val, hr⟩]
      have hsum_eq : ∑ i : Fin s', (Q_mid_int i ⟨r_i.val, hr⟩ : ℝ) * u₀ i =
          (2 : ℝ) ^ (2 * n) * ((R₀.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ u₀) ⟨r_i.val, hr⟩ := by
        simp_rw [hQ_mid_real, mul_assoc, ← Finset.mul_sum]
        rfl
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (hu₀ ⟨r_i.val, hr⟩) (pow_nonneg (by norm_num) _)
    · simp only [hr, ↓reduceDIte]
      have hlt : r_i.val - s' < 2 * s' := by omega
      rw [Finset.sum_eq_single ⟨r_i.val - s', hlt⟩]
      · simp only [↓reduceIte, one_mul, y₀]
        split_ifs <;> exact le_max_right _ _
      · intro c _ hc; rw [if_neg (fun h => hc (Fin.ext h.symm)), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hnn_of_I : ∀ v : Fin (2 * s') → ℝ, (∀ i, 0 ≤ (I_mat *ᵥ v) i) → ∀ c, 0 ≤ v c := by
    intro v hv c
    have h1 := hv ⟨s' + c.val, by omega⟩
    have hc_not : ¬ (s' + c.val < s') := by omega
    simp only [I_mat, Matrix.mulVec, dotProduct, hc_not, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
    rw [Finset.sum_eq_single c] at h1
    · simpa using h1
    · intro x _ hxc; rw [if_neg (fun h => hxc (Fin.ext h.symm)), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hzero_of_I : ∀ v : Fin (2 * s') → ℝ, (∀ i, (I_mat *ᵥ v) i = 0) → v = 0 := by
    intro v hv; ext c
    have h1 := hv ⟨s' + c.val, by omega⟩
    have hc_not : ¬ (s' + c.val < s') := by omega
    simp only [I_mat, Matrix.mulVec, dotProduct, hc_not, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
    rw [Finset.sum_eq_single c] at h1
    · simpa using h1
    · intro x _ hxc; rw [if_neg (fun h => hxc (Fin.ext h.symm)), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  obtain ⟨tag, y₁, hdet_ne, hM_eq, _, hI₁, _⟩ :=
    poly_ineq_eq_vertex E0 e0 I_mat i_rhs obj y₀ (funext fun i => Fin.elim0 i) hI₀
      (fun v _ _ hIv _ => by
        have hnn := hnn_of_I v hIv
        have hsum : 0 ≤ ∑ c, v c := Finset.sum_nonneg fun c _ => hnn c
        simpa [obj, dotProduct, neg_mul] using neg_nonpos.mpr hsum)
      (fun v hv _ hIv => absurd (hzero_of_I v hIv) hv)
  -- Integer subsystem `M_int *ᵥ x = rhs_int`
  let rowInt : Fin 0 ⊕ Fin (s' + 2 * s') ⊕ Fin (2 * s') → Fin (2 * s') → ℤ := fun t c =>
    match t with
    | .inl i => Fin.elim0 i
    | .inr (.inl r_i) =>
      if hr : r_i.val < s' then
        if hc : c.val < s' then Q_mid_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩
        else -Q_mid_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩
      else if r_i.val - s' = c.val then 1 else 0
    | .inr (.inr k) => if k = c then 1 else 0
  let rhsInt : Fin 0 ⊕ Fin (s' + 2 * s') ⊕ Fin (2 * s') → ℤ := fun t =>
    match t with
    | .inl i => Fin.elim0 i
    | .inr (.inl r_i) => if hr : r_i.val < s' then c_mid_int ⟨r_i.val, hr⟩ else 0
    | .inr (.inr _) => 0
  let M_int : Matrix (Fin (2 * s')) (Fin (2 * s')) ℤ := fun a c => rowInt (tag a) c
  let v_rhs_int : Fin (2 * s') → ℤ := fun a => rhsInt (tag a)
  have hM_int_det : M_int.det ≠ 0 := by
    intro h0
    apply hdet_ne
    have hdet : (M_int.map (Int.castRingHom ℝ)).det = ((M_int.det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
    rw [h0, Int.cast_zero] at hdet
    rw [← hdet]
    apply congrArg Matrix.det
    ext a c
    dsimp only [Matrix.of_apply, Matrix.map_apply, M_int, rowInt]
    rcases tag a with i | r_i | k
    · exact Fin.elim0 i
    · dsimp only [I_mat]
      by_cases hr : r_i.val < s'
      · by_cases hc : c.val < s' <;> simp [hr, hc]
      · by_cases hrc : r_i.val - s' = c.val <;> simp [hr, hrc]
    · dsimp only; simp only [Pi.single_apply, Int.coe_castRingHom, Int.cast_ite, Int.cast_one, Int.cast_zero]
      by_cases hkc : k = c
      · subst hkc; simp
      · simp [hkc, Ne.symm hkc]
  have hsolve_u : ∃ x : Fin (2 * s') → ℚ, ∀ a : Fin (2 * s'),
      ∑ c : Fin (2 * s'), x c * (M_int a c : ℚ) = (v_rhs_int a : ℚ) := by
    let M_q : Matrix (Fin (2 * s')) (Fin (2 * s')) ℚ := M_int.map (Int.castRingHom ℚ)
    have hdet_q : M_q.det ≠ 0 := by
      intro h0; apply hM_int_det
      have h1 : M_q.det = (M_int.det : ℚ) := by
        simpa [M_q] using (RingHom.map_det (Int.castRingHom ℚ) M_int).symm
      rw [h0] at h1; exact Int.cast_eq_zero.mp h1.symm
    have hunit : IsUnit M_q.det := isUnit_iff_ne_zero.mpr hdet_q
    let x_q : Fin (2 * s') → ℚ := M_q⁻¹ *ᵥ (fun a => (v_rhs_int a : ℚ))
    refine ⟨x_q, fun a => ?_⟩
    have hm : M_q *ᵥ x_q = fun a => (v_rhs_int a : ℚ) := by
      dsimp [x_q]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have ha := congrFun hm a
    simpa [M_q, Matrix.mulVec, dotProduct, mul_comm] using ha
  -- Bound entries of `M_int` and `v_rhs_int` by `2 ^ B_mid`
  let B_mid : ℕ := 4 * w.length + m + 4
  have hQ_mid_bd : ∀ i j, (Q_mid_int i j).natAbs ≤ 2 ^ B_mid := fun i j => by
    have hsum : (Q_mid_int i j).natAbs ≤ ∑ _k : Fin (2 * n + 1), 2 ^ (m + 1) * 2 ^ (2 * n) := by
      dsimp [Q_mid_int]
      refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Int.natAbs_mul]
      have h1 := hQ_ht i j k.val
      have h2 : ((2 : ℤ) ^ (2 * n - k.val)).natAbs ≤ 2 ^ (2 * n) := by
        rw [Int.natAbs_pow]; norm_num
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      exact Nat.mul_le_mul h1 h2
    have h2n : 2 * n + 1 ≤ 2 ^ (2 * w.length + 1) := by
      have hlt : n < 2 ^ w.length := hn_w.trans_lt Nat.lt_two_pow_self
      have h1 : 2 * n + 1 ≤ 2 ^ (w.length + 1) := by rw [pow_succ, mul_two]; omega
      exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hsum_eq : (∑ _k : Fin (2 * n + 1), 2 ^ (m + 1) * 2 ^ (2 * n)) =
        (2 * n + 1) * (2 ^ (m + 1) * 2 ^ (2 * n)) := by simp
    rw [hsum_eq] at hsum
    calc (Q_mid_int i j).natAbs
        ≤ (2 * n + 1) * (2 ^ (m + 1) * 2 ^ (2 * n)) := hsum
      _ ≤ 2 ^ (2 * w.length + 1) * (2 ^ (m + 1) * 2 ^ (2 * w.length)) :=
          Nat.mul_le_mul h2n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = 2 ^ (2 * w.length + 1 + ((m + 1) + 2 * w.length)) := by simp only [← pow_add, mul_assoc]
      _ ≤ 2 ^ B_mid := Nat.pow_le_pow_right (by decide) (by dsimp [B_mid]; omega)
  have hc_mid_bd : ∀ j, (c_mid_int j).natAbs ≤ 2 ^ B_mid := fun j => by
    dsimp [c_mid_int]
    rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
    have hc_le : (P.rhs (ι j)).natAbs ≤ 2 ^ w.length := (hconv.2.2.2.1 (ι j)).1
    calc (P.rhs (ι j)).natAbs * 2 ^ (2 * n)
        ≤ 2 ^ w.length * 2 ^ (2 * w.length) := Nat.mul_le_mul hc_le (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ (w.length + 2 * w.length) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ B_mid := Nat.pow_le_pow_right (by decide) (by dsimp [B_mid]; omega)
  have hM_int_bd : ∀ a c, (M_int a c).natAbs ≤ 2 ^ B_mid := fun a c => by
    dsimp [M_int, rowInt]; rcases tag a with i | r_i | k
    · exact Fin.elim0 i
    · by_cases hr : r_i.val < s'
      · by_cases hc : c.val < s' <;> simp [hr, hc, hQ_mid_bd, Int.natAbs_neg, Nat.one_le_two_pow]
      · by_cases hrc : r_i.val - s' = c.val <;> simp [hr, hrc, Nat.one_le_two_pow]
    · by_cases hkc : k = c <;> simp [hkc, Nat.one_le_two_pow]
  have hv_rhs_bd : ∀ a, (v_rhs_int a).natAbs ≤ 2 ^ B_mid := fun a => by
    dsimp [v_rhs_int, rhsInt]; rcases tag a with i | r_i | k
    · exact Fin.elim0 i
    · by_cases hr : r_i.val < s'
      · simp [hr, hc_mid_bd]
      · simp [hr]
    · simp
  obtain ⟨d_u, z_u, hd_u_ne, hd_u_bd, hz_u_bd, hz_u_eq⟩ :=
    small_int_poly_div_sol (fun c a => M_int a c) v_rhs_int (fun c a => hM_int_bd a c) hv_rhs_bd hsolve_u
  have hy₁_eq : ∀ c : Fin (2 * s'), ((z_u c : ℚ) / (d_u : ℚ) : ℝ) = y₁ c := by
    let z_r : Fin (2 * s') → ℝ := fun c => ((z_u c : ℚ) / (d_u : ℚ) : ℝ)
    have hM_z : (M_int.map (Int.castRingHom ℝ)) *ᵥ z_r = fun a => (v_rhs_int a : ℝ) := by
      ext a
      have ha : (∑ c, ((z_u c : ℚ) / (d_u : ℚ)) * (M_int a c : ℚ)) = (v_rhs_int a : ℚ) := hz_u_eq a
      have har := congrArg (Rat.cast (K := ℝ)) ha
      simpa [Matrix.mulVec, dotProduct, z_r, mul_comm] using har
    have hM_y : (M_int.map (Int.castRingHom ℝ)) *ᵥ y₁ = fun a => (v_rhs_int a : ℝ) := by
      convert hM_eq using 1
      · apply congrArg (· *ᵥ y₁)
        ext a c
        dsimp only [Matrix.of_apply, Matrix.map_apply, M_int, rowInt]
        rcases tag a with i | r_i | k
        · exact Fin.elim0 i
        · dsimp only [I_mat]
          by_cases hr : r_i.val < s'
          · by_cases hc : c.val < s' <;> simp [hr, hc]
          · by_cases hrc : r_i.val - s' = c.val <;> simp [hr, hrc]
        · dsimp only; simp only [Pi.single_apply, Int.coe_castRingHom, Int.cast_ite, Int.cast_one, Int.cast_zero]
          by_cases hkc : k = c
          · subst hkc; simp
          · simp [hkc, Ne.symm hkc]
      · ext a
        dsimp only [v_rhs_int, rhsInt]
        rcases tag a with i | r_i | k
        · exact Fin.elim0 i
        · dsimp only [i_rhs]; by_cases hr : r_i.val < s' <;> simp [hr]
        · simp
    have hdet_r : (M_int.map (Int.castRingHom ℝ)).det ≠ 0 := by
      convert hdet_ne using 2
      ext a c
      dsimp only [Matrix.of_apply, Matrix.map_apply, M_int, rowInt]
      rcases tag a with i | r_i | k
      · exact Fin.elim0 i
      · dsimp only [I_mat]
        by_cases hr : r_i.val < s'
        · by_cases hc : c.val < s' <;> simp [hr, hc]
        · by_cases hrc : r_i.val - s' = c.val <;> simp [hr, hrc]
      · dsimp only; simp only [Pi.single_apply, Int.coe_castRingHom, Int.cast_ite, Int.cast_one, Int.cast_zero]
        by_cases hkc : k = c
        · subst hkc; simp
        · simp [hkc, Ne.symm hkc]
    have hinj : Function.Injective (M_int.map (Int.castRingHom ℝ)).mulVec := fun x₁ x₂ h => by
      have hsub : (M_int.map (Int.castRingHom ℝ)) *ᵥ (x₁ - x₂) = 0 := by
        rw [Matrix.mulVec_sub, h, sub_self]
      have hunit : IsUnit (M_int.map (Int.castRingHom ℝ)).det := isUnit_iff_ne_zero.mpr hdet_r
      have hmul := congrArg ((M_int.map (Int.castRingHom ℝ))⁻¹ *ᵥ ·) hsub
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact sub_eq_zero.mp hmul
    exact congrFun (hinj (hM_z.trans hM_y.symm))
  -- Build `u_rat : Fin s' → ℚ` and verify `thm27RejectEndOkWord false`
  let u_rat : Fin s' → ℚ := fun i =>
    ((z_u ⟨i.val, by omega⟩ - z_u ⟨s' + i.val, by omega⟩ : ℤ) : ℚ) / (d_u : ℚ)
  have hu_rat_dual : ∀ j : Fin s',
      ratC P (ι j) ≤ ((Q_rat.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ u_rat) j + 0 := by
    intro j
    rw [add_zero]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := pow_pos (by norm_num) _
    have hreal : (ratC P (ι j) : ℝ) ≤
        ((R₀.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ (fun i => (u_rat i : ℝ))) j := by
      refine le_of_mul_le_mul_left ?_ h2n_pos
      rw [← hc_mid_real j]
      have hj := hI₁ ⟨j.val, by omega⟩
      have hj_rhs : i_rhs ⟨j.val, by omega⟩ = (c_mid_int j : ℝ) := by
        simp [i_rhs, j.isLt]
      have hj_lhs : (I_mat *ᵥ y₁) ⟨j.val, by omega⟩ =
          (2 : ℝ) ^ (2 * n) * ((R₀.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ (fun i => (u_rat i : ℝ))) j := by
        simp only [I_mat, Matrix.mulVec, dotProduct, j.isLt, ↓reduceDIte]
        let f : Fin (2 * s') → ℝ := fun c =>
          (if hc : c.val < s' then (Q_mid_int ⟨c.val, hc⟩ j : ℝ)
            else -(Q_mid_int ⟨c.val - s', by omega⟩ j : ℝ)) * y₁ c
        change ∑ c : Fin (2 * s'), f c = _
        rw [← Fin.sum_congr' f (Nat.two_mul s').symm, Fin.sum_univ_add]
        have hsub : ∀ i : Fin s', (u_rat i : ℝ) =
            y₁ ⟨i.val, by omega⟩ - y₁ ⟨s' + i.val, by omega⟩ := fun i => by
          rw [← hy₁_eq ⟨i.val, by omega⟩, ← hy₁_eq ⟨s' + i.val, by omega⟩]
          dsimp [u_rat]; push_cast; ring
        have heq_s : ∑ i : Fin s', f (Fin.cast (Nat.two_mul s').symm (Fin.castAdd s' i)) +
            ∑ i : Fin s', f (Fin.cast (Nat.two_mul s').symm (Fin.natAdd s' i)) =
            ∑ i : Fin s', (Q_mid_int i j : ℝ) * (u_rat i : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [f]
          have hnot : ¬ (s' + i.val < s') := by omega
          rw [dif_pos i.isLt, dif_neg hnot, hsub i]
          have hc1 : Fin.cast (Nat.two_mul s').symm (Fin.castAdd s' i) = ⟨i.val, by omega⟩ := Fin.ext rfl
          have hc2 : Fin.cast (Nat.two_mul s').symm (Fin.natAdd s' i) = ⟨s' + i.val, by omega⟩ := Fin.ext rfl
          simp only [Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, Fin.eta, Nat.add_sub_cancel_left]
          rw [hc1, hc2]
          ring
        rw [heq_s]
        simp_rw [hQ_mid_real, mul_assoc, ← Finset.mul_sum]
        rfl
      linarith [hj, hj_rhs, hj_lhs]
    have hR_eq : ((R₀.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ (fun i => (u_rat i : ℝ))) j =
        (((Q_rat.map (Polynomial.evalRingHom (1 / 2)))ᵀ *ᵥ u_rat) j : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul,
        Matrix.map_apply, Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      dsimp [R₀, SLC.Saturated.realQ, Q_rat]
      rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
        Rat.cast_sum]
      simp [Rat.cast_mul, Rat.cast_pow]
    rw [hR_eq] at hreal
    exact_mod_cast hreal
  have hQ_deg' : ∀ i j, (Q_rat i j).natDegree ≤ wa_w.DMax := fun i j => by
    rw [hQ_eq, Matrix.map_apply, SLC.PencilBasis.liftQ_degree]
    exact (hQ_deg i j).trans (by rw [wa_w.hDMax]; have := wa_w.hrk; omega)
  let Q_list : Fin s' → Fin s' → List ℚ := fun i j => ratListOfPoly wa_w.DMax (Q_rat i j)
  let wQ := encodeRatPolyMat Q_list
  let wU := encodeFinVec encodeRat u_rat
  let wLam := encodeRat 0
  let wEnd := pair wa_w.wActs (pair wQ (pair wU wLam))
  have hwEnd_ok : (!(thm27RejectEndOkWord false (thd3 w)
      (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val))
      (pencilSubMatWord (thd3 w) (unary n)
        (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val)) (boolWord false))
      (unary n) (unary s') wEnd).isEmpty) = true := by
    unfold thm27RejectEndOkWord
    dsimp only
    rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair]
    rw [if_pos wa_w.hwActs_ok, wa_w.hwActs_K, wa_w.hwActs_h, wa_w.hwActs_DMax, rhsSubVecWord_encode]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hc1 : (!(isMatPolyLenLeWord wQ (unary s') (unary s') (unary wa_w.DMax)).isEmpty) = true :=
      (isMatPolyLenLeWord_iff Q_list).mpr fun i j => by simp [Q_list, ratListOfPoly]
    have hc2 : (!(isValidListWord isValidRatWord wU).isEmpty) = true :=
      (isValidRatPolyList_iff _).mpr ⟨List.ofFn u_rat, by
        dsimp only [wU, encodeRatPolyList]
        rw [encodeFinVec_eq_encodeList_id]
        exact ((encodeList_eq_encodeList_id encodeRat (List.ofFn u_rat)).trans
          (congrArg (encodeList id) List.map_ofFn)).symm⟩
    have hc3 : (listLengthUnaryWord wU == unary s') = true := by
      rw [beq_iff_eq]; dsimp only [wU]
      rw [encodeFinVec_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn]
    have hc4 : (!(isValidRatWord wLam).isEmpty) = true := by decide
    have hc5 : (!(ratLeWord wLam (encodeRat 0)).isEmpty) = true := by
      simp [wLam, ratLeWord_encodeRat, boolWord]
    have hD2 : (true :: unary wa_w.DMax) ++ (true :: unary wa_w.DMax) = unary (2 * (wa_w.DMax + 1)) := by
      simp only [unary, ← List.replicate_succ, ← List.replicate_add, ← Nat.two_mul]
    have hK_deg : ∀ i j, (wa_w.K_rat i j).natDegree ≤ wa_w.DMax := fun i j => by
      rw [wa_w.hK_eq, Matrix.map_apply, SLC.PencilBasis.liftQ_degree]
      exact (wa_w.hU_deg i j).trans (by rw [wa_w.hDMax]; have := wa_w.hrk; omega)
    have hh_deg : wa_w.h_rat.natDegree ≤ wa_w.DMax := by
      rw [wa_w.hh_eq, SLC.PencilBasis.liftQ_degree]
      exact wa_w.ha_deg.trans (by rw [wa_w.hDMax]; have := wa_w.hrk; omega)
    have hc6 : (!(ratPolyMatAddEqWord wQ
        (encodeRatPolyMat fun i j => ratListOfPoly wa_w.DMax (wa_w.K_rat i j))
        (diagScalarPolyMatWord (encodeRatPolyList (ratListOfPoly wa_w.DMax wa_w.h_rat)) (unary s'))
        (unary s') (unary s') ((true :: unary wa_w.DMax) ++ (true :: unary wa_w.DMax))).isEmpty) = true := by
      rw [diagScalarPolyMatWord_encode, hD2, ratPolyMatAddEqWord_iff]
      · ext i j : 1
        simp only [Matrix.add_apply, Matrix.of_apply]
        dsimp only [Q_list]
        rw [polyOfRatList_ratListOfPoly (hQ_deg' i j), polyOfRatList_ratListOfPoly (hK_deg i j)]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, polyOfRatList_ratListOfPoly hh_deg]; simp [Q_rat, SLC.Saturated.Q]
        · rw [if_neg hij, polyOfRatList_nil]; simp [Q_rat, SLC.Saturated.Q, hij]
      · intro i j
        refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le
            ((polyOfRatList_natDegree_le _).trans (by simp [Q_list, ratListOfPoly]))
            ((polyOfRatList_natDegree_le _).trans (by simp [ratListOfPoly]))), ?_⟩
        by_cases hij : i = j
        · rw [if_pos hij]; exact (polyOfRatList_natDegree_le _).trans (by simp [ratListOfPoly])
        · rw [if_neg hij, polyOfRatList_nil]; simp
    have hcond : ((!(isMatPolyLenLeWord wQ (unary s') (unary s') (unary wa_w.DMax)).isEmpty) &&
        (!(isValidListWord isValidRatWord wU).isEmpty) &&
        (listLengthUnaryWord wU == unary s') &&
        (!(isValidRatWord wLam).isEmpty) &&
        (!(ratLeWord wLam (encodeRat 0)).isEmpty) &&
        (!(ratPolyMatAddEqWord wQ
          (encodeRatPolyMat fun i j => ratListOfPoly wa_w.DMax (wa_w.K_rat i j))
          (diagScalarPolyMatWord (encodeRatPolyList (ratListOfPoly wa_w.DMax wa_w.h_rat)) (unary s'))
          (unary s') (unary s') ((true :: unary wa_w.DMax) ++ (true :: unary wa_w.DMax))).isEmpty)) = true := by
      simp only [hc1, hc2, hc3, hc4, hc5, hc6, Bool.and_self]
    rw [if_pos hcond]
    have hQmid_eq : evalPolyMatWord wQ (encodeRat (1 / 2)) (unary s') (unary s') =
        encodeFinMatrix encodeRat (Matrix.of fun i j => (Q_rat i j).eval (1 / 2)) := by
      dsimp only [wQ]
      rw [evalPolyMatWord_encode Q_list (1 / 2)]
      apply congrArg (encodeFinMatrix encodeRat)
      ext i j
      simp only [Matrix.of_apply, Q_list, polyOfRatList_ratListOfPoly (hQ_deg' i j)]
    have hQT_eq : matTransposeWord (unary s')
        (encodeFinMatrix encodeRat (Matrix.of fun i j => (Q_rat i j).eval (1 / 2))) =
        encodeFinMatrix encodeRat (Matrix.of fun i j => (Q_rat i j).eval (1 / 2))ᵀ :=
      matTransposeWord_encode encodeRat _
    have hMV_eq : ratMatVecWord
        (encodeFinMatrix encodeRat (Matrix.of fun i j => (Q_rat i j).eval (1 / 2))ᵀ) wU =
        encodeFinVec encodeRat ((Matrix.of fun i j => (Q_rat i j).eval (1 / 2))ᵀ *ᵥ u_rat) :=
      ratMatVecWord_encode _ u_rat
    rw [hQmid_eq, hQT_eq, hMV_eq, not_isEmpty_boolWord, beq_iff_eq,
      ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    simp only [fst_pair, sndWord_pair]
    have hdu : ratC P (ι j) ≤
        ((Matrix.of fun i j => (Q_rat i j).eval (1 / 2))ᵀ *ᵥ u_rat) j + 0 := by
      simpa [Q_rat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply] using hu_rat_dual j
    rw [encodeFinVec_eq_encodeList_id, listGetWord_encodeList _ _ (by simp), List.getElem_ofFn,
      encodeFinVec_eq_encodeList_id, listGetWord_encodeList _ _ (by simp), List.getElem_ofFn,
      show wLam = encodeRat 0 from rfl, ratAddWord_encodeRat, ratLeWord_encodeRat,
      decide_eq_true hdu, boolWord_true]
    rfl
  refine ⟨wEnd, hwEnd_ok, ?_⟩
  have hwQ_len : wQ.length ≤
      s' * (2 * (s' * (2 * ((wa_w.DMax + 1) * (2 * (3 * (m + 1) + 7) + 2)) + 2)) + 2) := by
    refine length_encodeRatPolyMat_of_bounds (D := wa_w.DMax + 1) (B := m + 1) Q_list
      (fun i j => by simp [Q_list, ratListOfPoly])
      fun i j q hq => ?_
    simp only [Q_list, ratListOfPoly, List.mem_ofFn, hQ_eq, Matrix.map_apply, SLC.PencilBasis.liftQ,
      Polynomial.coeff_map, eq_intCast] at hq
    obtain ⟨k, rfl⟩ := hq
    simpa using ⟨hQ_ht i j k.val, Nat.one_le_two_pow⟩
  let B_u_cap : ℕ := (2 * s' + B_mid + 3) * (2 * s' + 1) + 1
  simp only [Fintype.card_fin] at hd_u_bd hz_u_bd
  have hwU_len : wU.length ≤ s' * (2 * (3 * B_u_cap + 7) + 2) := by
    have hent : ∀ q ∈ List.ofFn u_rat, (encodeRat q).length ≤ 3 * B_u_cap + 7 := fun q hq => by
      rw [List.mem_ofFn] at hq
      obtain ⟨i, rfl⟩ := hq
      have hnum : (z_u ⟨i.val, by omega⟩ - z_u ⟨s' + i.val, by omega⟩).natAbs ≤ 2 ^ B_u_cap := by
        have h1 : (z_u ⟨i.val, by omega⟩).natAbs ≤ 2 ^ ((2 * s' + B_mid + 3) * (2 * s' + 1)) :=
          hz_u_bd ⟨i.val, by omega⟩
        have h2 : (z_u ⟨s' + i.val, by omega⟩).natAbs ≤ 2 ^ ((2 * s' + B_mid + 3) * (2 * s' + 1)) :=
          hz_u_bd ⟨s' + i.val, by omega⟩
        have hsub : (z_u ⟨i.val, by omega⟩ - z_u ⟨s' + i.val, by omega⟩).natAbs ≤
            (z_u ⟨i.val, by omega⟩).natAbs + (z_u ⟨s' + i.val, by omega⟩).natAbs :=
          Int.natAbs_sub_le _ _
        have hsum : (z_u ⟨i.val, by omega⟩).natAbs + (z_u ⟨s' + i.val, by omega⟩).natAbs ≤
            2 ^ ((2 * s' + B_mid + 3) * (2 * s' + 1)) + 2 ^ ((2 * s' + B_mid + 3) * (2 * s' + 1)) :=
          Nat.add_le_add h1 h2
        rw [← two_mul, ← pow_succ'] at hsum
        exact hsub.trans hsum
      have hden : d_u.natAbs ≤ 2 ^ B_u_cap :=
        hd_u_bd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      exact Decision.length_encodeRat_le_of_le (Int.cast_ne_zero.mpr hd_u_ne) rfl hnum hden
    have hent_id : ∀ w' ∈ List.ofFn (fun i => encodeRat (u_rat i)), w'.length ≤ 3 * B_u_cap + 7 :=
      fun w' hw' => by
        rw [List.mem_ofFn] at hw'; obtain ⟨i, rfl⟩ := hw'
        exact hent (u_rat i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    dsimp [wU]
    rw [encodeFinVec_eq_encodeList_id]
    simpa [List.length_ofFn] using Decision.length_encodeList_le (enc := id) hent_id
  have hwLam_len : wLam.length ≤ 10 := by decide
  have hwEnd_len : wEnd.length ≤
      2 * wa_w.wActs.length + 4 * wQ.length + 8 * wU.length + 8 * wLam.length + 32 := by
    dsimp [wEnd]
    simp only [length_pair]
    omega
  exact thm27RejectFalse_len_bound hs'_w hm_le (wa_w.hDMax.le.trans (by omega)) wa_w.hwActs_len
    hwQ_len hwU_len hwLam_len hwEnd_len

private theorem isZeroOrPosTrailingWord_of_frequently_nonneg_list {cs : List ℚ}
    (hev : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t (polyOfRatList cs)) :
    (!(isZeroOrPosTrailingWord (encodeRatPolyList cs)).isEmpty) = true := by
  unfold isZeroOrPosTrailingWord
  rw [not_isEmpty_ite_bool, Bool.or_eq_true]
  by_cases hp0 : polyOfRatList cs = 0
  · left
    rw [show ([] : Word) = encodeRatPolyList [] from rfl, ratPolyEqMulWord_encodeRatPolyList,
      hp0, polyOfRatList_nil, mul_zero]
  · right
    have htrail_pos : 0 < (polyOfRatList cs).coeff (polyOfRatList cs).natTrailingDegree := by
      have hnz : (polyOfRatList cs).coeff (polyOfRatList cs).natTrailingDegree ≠ 0 :=
        Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0
      by_contra hle
      have hneg : 0 < (-polyOfRatList cs).coeff (-polyOfRatList cs).natTrailingDegree := by
        rw [Polynomial.natTrailingDegree_neg, Polynomial.coeff_neg]
        linarith [lt_of_le_of_ne (not_lt.mp hle) hnz]
      have hev_neg := eventually_pos_of_isPosTrailing (neg_ne_zero.mpr hp0) hneg
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
      obtain ⟨ε, hε, hball⟩ := hev_neg
      obtain ⟨t, ⟨ht0, htε⟩, htp⟩ := hev ε hε
      have hlt := hball (by simpa [Real.dist_eq, abs_of_pos ht0] using htε) ht0
      rw [map_neg] at hlt
      linarith
    rw [isPosTrailingWord_iff]
    exact ⟨cs, rfl, hp0, htrail_pos⟩

private theorem unaryLtWord_unary (a b : ℕ) :
    unaryLtWord (unary a) (unary b) = boolWord (decide (a < b)) := by
  rw [unaryLtWord_eq, length_unary, length_unary]

private theorem thm27RejectTrue_len_bound
    {L s' DObj B_obj wActs_len wQ_len wU_len wQTu_len wDen_len wLam_len wM_len wCProd_len wEnd_len : ℕ}
    (hs'_w : s' ≤ L)
    (hDObj : DObj = (2 * L + 1) * (2 * L) + 4 * L + 4)
    (hB : B_obj ≤ ((2 * L + 1) * L + (4 * L + 4 + lemma25TestBitsPoly.eval (3 * L + 1) +
        theorem27TestBitsPoly.eval L) * (2 * L + 1)) * (2 * L + 4) +
      4 * L + lemma25TestBitsPoly.eval (3 * L + 1) + theorem27TestBitsPoly.eval L + 20)
    (hActs : wActs_len ≤ thm27ActsBitsPoly.eval L)
    (hQ : wQ_len ≤ s' * (2 * (s' * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2))
    (hU : wU_len ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2))
    (hQTu : wQTu_len ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2))
    (hDen : wDen_len ≤ (DObj + 1) * (2 * (3 * B_obj + 7) + 2))
    (hLam : wLam_len ≤ (DObj + 1) * (2 * (3 * B_obj + 7) + 2))
    (hM : wM_len ≤ 3 * B_obj + 7)
    (hCProd : wCProd_len ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2))
    (hEnd : wEnd_len ≤ 2 * wActs_len + 4 * wQ_len + 4 * wU_len + 8 * wQTu_len +
      8 * wDen_len + 16 * wLam_len + 16 * wM_len + 16 * wCProd_len + 16 * DObj + 64) :
    wEnd_len ≤ thm27RejectEndBitsPoly.eval L := by
  let mVal := lemma25TestBitsPoly.eval (3 * L + 1)
  let tbVal := theorem27TestBitsPoly.eval L
  let DObjVal := (2 * L + 1) * (2 * L) + 4 * L + 4
  let BObjVal := ((2 * L + 1) * L + (4 * L + 4 + mVal + tbVal) * (2 * L + 1)) * (2 * L + 4) +
    4 * L + mVal + tbVal + 20
  let pCapVal := (DObjVal + 1) * (2 * (3 * BObjVal + 7) + 2)
  let mCapVal := L * (2 * (L * (2 * pCapVal + 2)) + 2)
  have hDObj_eq : DObj = DObjVal := hDObj
  have hB' : B_obj ≤ BObjVal := hB
  have hQ_le : wQ_len ≤ mCapVal := by
    refine hQ.trans ?_
    rw [hDObj_eq]
    dsimp [mCapVal, pCapVal]
    gcongr
  have h1vec : ∀ len, len ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2) →
      len ≤ mCapVal := fun len hlen => by
    refine hlen.trans ?_
    rw [hDObj_eq]
    rcases Nat.eq_zero_or_pos L with rfl | hLp
    · simp only [Nat.le_zero] at hs'_w; subst hs'_w; simp
    · have h1L : 1 ≤ L := hLp
      dsimp [mCapVal, pCapVal]
      gcongr
  have hU_le := h1vec wU_len hU
  have hQTu_le := h1vec wQTu_len hQTu
  have hCProd_le := h1vec wCProd_len hCProd
  have hDen_le : wDen_len ≤ pCapVal := by
    refine hDen.trans ?_; rw [hDObj_eq]; dsimp [pCapVal]; gcongr
  have hLam_le : wLam_len ≤ pCapVal := by
    refine hLam.trans ?_; rw [hDObj_eq]; dsimp [pCapVal]; gcongr
  have hM_le : wM_len ≤ pCapVal := by
    refine hM.trans ?_
    have h1 : 3 * B_obj + 7 ≤ 2 * (3 * BObjVal + 7) + 2 := by omega
    exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have heval : thm27RejectEndBitsPoly.eval L =
      64 * (thm27ActsBitsPoly.eval L + mCapVal + pCapVal + DObjVal + 64) := by
    simp only [thm27RejectEndBitsPoly, mVal, tbVal, DObjVal, BObjVal, pCapVal, mCapVal,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [heval]
  calc wEnd_len
      ≤ 2 * wActs_len + 4 * wQ_len + 4 * wU_len + 8 * wQTu_len +
          8 * wDen_len + 16 * wLam_len + 16 * wM_len + 16 * wCProd_len + 16 * DObj + 64 := hEnd
    _ ≤ 2 * thm27ActsBitsPoly.eval L + 4 * mCapVal + 4 * mCapVal + 8 * mCapVal +
          8 * pCapVal + 16 * pCapVal + 16 * pCapVal + 16 * mCapVal + 16 * DObjVal + 64 := by
        rw [← hDObj_eq]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left 2 hActs) (Nat.mul_le_mul_left 4 hQ_le))
            (Nat.mul_le_mul_left 4 hU_le)) (Nat.mul_le_mul_left 8 hQTu_le))
            (Nat.mul_le_mul_left 8 hDen_le)) (Nat.mul_le_mul_left 16 hLam_le))
            (Nat.mul_le_mul_left 16 hM_le)) (Nat.mul_le_mul_left 16 hCProd_le))
            (Nat.mul_le_mul_left 16 le_rfl)) le_rfl
    _ ≤ 64 * (thm27ActsBitsPoly.eval L + mCapVal + pCapVal + DObjVal + 64) := by omega

private noncomputable def rejectTrueQInt {n r s' : ℕ} (P : Rows n r) (ι : Fin s' → Fin r)
    (wa_w : ShortActsWitness P true ι) : Matrix (Fin s') (Fin s') ℤ[X] :=
  fun i j => -wa_w.U_int i j + (if i = j then wa_w.a_int else 0)

private structure RejectTruePolys {n r s' : ℕ} (P : Rows n r) (ι : Fin s' → Fin r)
    (wa_w : ShortActsWitness P true ι) where
  M_slope : ℕ
  hM_slope : M_slope = 2 ^ theorem27TestBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length + 1
  Den_int : ℤ[X]
  U_int : Fin s' → ℤ[X]
  Lam_int : ℤ[X]
  QTu_int : Fin s' → ℤ[X]
  CProd_int : Fin s' → ℤ[X]
  B_obj : ℕ
  hB_le : B_obj ≤ ((2 * (encodePackedRows ⟨n, r, P⟩).length + 1) * (encodePackedRows ⟨n, r, P⟩).length +
      (4 * (encodePackedRows ⟨n, r, P⟩).length + 4 +
        lemma25TestBitsPoly.eval (3 * (encodePackedRows ⟨n, r, P⟩).length + 1) +
        theorem27TestBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length + 1)) * (2 * (encodePackedRows ⟨n, r, P⟩).length + 4) +
      4 * (encodePackedRows ⟨n, r, P⟩).length +
      lemma25TestBitsPoly.eval (3 * (encodePackedRows ⟨n, r, P⟩).length + 1) +
      theorem27TestBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length + 20
  hm_B : SLC.Uniform.normalizedBits wa_w.rk ((encodePackedRows ⟨n, r, P⟩).length + 2) (s'.log2 + 1) + 1 ≤ B_obj
  hM_B : M_slope ≤ 2 ^ B_obj
  hDen_ne : Den_int ≠ 0
  hDen_deg : Den_int.natDegree ≤ (2 * (encodePackedRows ⟨n, r, P⟩).length + 1) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length) + 4 * (encodePackedRows ⟨n, r, P⟩).length + 4
  hDen_ht : ∀ k, (Den_int.coeff k).natAbs ≤ 2 ^ B_obj
  hU_deg : ∀ i, (U_int i).natDegree ≤ (2 * (encodePackedRows ⟨n, r, P⟩).length + 1) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length) + 4 * (encodePackedRows ⟨n, r, P⟩).length + 4
  hU_ht : ∀ i k, ((U_int i).coeff k).natAbs ≤ 2 ^ B_obj
  hLam_deg : Lam_int.natDegree ≤ (2 * (encodePackedRows ⟨n, r, P⟩).length + 1) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length) + 4 * (encodePackedRows ⟨n, r, P⟩).length + 4
  hLam_ht : ∀ k, (Lam_int.coeff k).natAbs ≤ 2 ^ B_obj
  hQTu_deg : ∀ j, (QTu_int j).natDegree ≤ (2 * (encodePackedRows ⟨n, r, P⟩).length + 1) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length) + 4 * (encodePackedRows ⟨n, r, P⟩).length + 4
  hQTu_ht : ∀ j k, ((QTu_int j).coeff k).natAbs ≤ 2 ^ B_obj
  hCProd_deg : ∀ j, (CProd_int j).natDegree ≤ (2 * (encodePackedRows ⟨n, r, P⟩).length + 1) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length) + 4 * (encodePackedRows ⟨n, r, P⟩).length + 4
  hCProd_ht : ∀ j k, ((CProd_int j).coeff k).natAbs ≤ 2 ^ B_obj
  hQTu_eq : QTu_int = (rejectTrueQInt P ι wa_w)ᵀ *ᵥ U_int
  hCProd_eq : ∀ j, CProd_int j =
    Den_int * (Polynomial.C (P.rhs (ι j)) - Polynomial.C (M_slope : ℤ) * Polynomial.X)
  hDen_freq : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t Den_int
  hLam_freq : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t (-Lam_int)
  hDiff_freq : ∀ j : Fin s', ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε,
    0 ≤ Polynomial.aeval t (QTu_int j + Lam_int - CProd_int j)

private theorem exists_short_reject_true_polys {n r s' : ℕ} (P : Rows n r)
    (ι : Fin s' → Fin r) (hs' : s' ≤ r) (wa_w : ShortActsWitness P true ι)
    (hmiss : ¬ SLC.Saturated.Objective
      (SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat)
      (fun j => (ratC P (ι j) : ℝ)) true) :
    Nonempty (RejectTruePolys P ι wa_w) := by
  classical
  set w := encodePackedRows ⟨n, r, P⟩
  have hconv := encodePackedRows_converse_bounds P
  have hn_w : n ≤ w.length := hconv.1
  have hr_w : r ≤ w.length := hconv.2.1
  have hs'_w : s' ≤ w.length := hs'.trans hr_w
  have hrk_w : wa_w.rk ≤ w.length := wa_w.hrk.trans hn_w
  let m := SLC.Uniform.normalizedBits wa_w.rk (w.length + 2) (s'.log2 + 1)
  have hm_le : m ≤ lemma25TestBitsPoly.eval (3 * w.length + 1) := by
    have hlog : s'.log2 ≤ w.length :=
      (log2_mono_3b hs'_w).trans (log2_le_of_le_two_pow Nat.lt_two_pow_self.le)
    have hphi := (m_le_testBits_self wa_w.rk s' w.length m rfl).trans
      ((SLC.Uniform.phi_testBits_le_fixed (b := w.length + 1) (s := s') wa_w.hrk).trans
        (lemma25TestBound_le_poly n (w.length + 1) s'.log2))
    exact hphi.trans (monotone_eval_nat lemma25TestBitsPoly (by omega))
  let Q_rat : Matrix (Fin s') (Fin s') ℚ[X] := SLC.Saturated.Q wa_w.K_rat wa_w.h_rat
  let Q_int : Matrix (Fin s') (Fin s') ℤ[X] := rejectTrueQInt P ι wa_w
  have hQ_eq : Q_rat = Q_int.map SLC.PencilBasis.liftQ := by
    ext i j : 1
    simp only [Q_rat, SLC.Saturated.Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Q_int, rejectTrueQInt, Matrix.map_apply, map_add, map_neg, wa_w.hK_eq, wa_w.hh_eq]
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  have hQ_deg : ∀ i j, (Q_int i j).natDegree ≤ 2 * wa_w.rk := fun i j => by
    dsimp [Q_int, rejectTrueQInt]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_neg]; exact wa_w.hU_deg i j)
      (by split_ifs <;> simp [wa_w.ha_deg]))
  have hQ_ht : ∀ i j k, ((Q_int i j).coeff k).natAbs ≤ 2 ^ (m + 1) := fun i j k => by
    simp only [Q_int, rejectTrueQInt, Polynomial.coeff_add, Polynomial.coeff_neg]
    have h1 : ((wa_w.U_int i j).coeff k).natAbs ≤ 2 ^ m := wa_w.hU_ht i j k
    have h2 : ((if i = j then wa_w.a_int else 0).coeff k).natAbs ≤ 2 ^ m := by
      by_cases hij : i = j
      · rw [if_pos hij]; exact wa_w.ha_ht k
      · simp [hij]
    calc (-(wa_w.U_int i j).coeff k + (if i = j then wa_w.a_int else 0).coeff k).natAbs
        ≤ ((wa_w.U_int i j).coeff k).natAbs + ((if i = j then wa_w.a_int else 0).coeff k).natAbs := by
          simpa [Int.natAbs_neg] using Int.natAbs_add_le (-(wa_w.U_int i j).coeff k) _
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add h1 h2
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_two]
  let R₀ := SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat
  let M_slope : ℕ := 2 ^ theorem27TestBitsPoly.eval w.length + 1
  have hslope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ v ∈ SLC.Saturated.feasibleSet R₀ t,
        (fun j => (ratC P (ι j) : ℝ)) ⬝ᵥ v ≤ (M_slope : ℝ) * t :=
    exists_slope_bound_of_not_objective_true P ι hs' wa_w hmiss
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_ev
  obtain ⟨δ, hδ_pos, hslope_ball⟩ := hslope_ev
  let t_k : ℕ → ℝ := fun k => δ / (k + 2 : ℝ)
  have ht_k_pos : ∀ k, 0 < t_k k := fun k => div_pos hδ_pos (by positivity)
  have ht_k_lt : ∀ k, t_k k < δ := fun k => by
    dsimp [t_k]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 2 : ℝ))]
    nlinarith
  have hQ_eval_eq : ∀ (t : ℝ) (i j : Fin s'),
      R₀.map (Polynomial.evalRingHom t) i j = Polynomial.aeval t (Q_int i j) := fun t i j => by
    dsimp only [R₀, SLC.Saturated.realQ, Matrix.map_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_map]
    rw [← show Q_rat = SLC.Saturated.Q wa_w.K_rat wa_w.h_rat from rfl, hQ_eq, Matrix.map_apply]
    simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom]
    rw [Polynomial.map_map, show (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ from RingHom.ext_int _ _]
    simp only [Polynomial.eval_map, Polynomial.aeval_def]
  let c_poly : Fin s' → ℤ[X] := fun j =>
    Polynomial.C (P.rhs (ι j)) - Polynomial.C (M_slope : ℤ) * Polynomial.X
  have hc_eval_eq : ∀ (t : ℝ) (j : Fin s'),
      Polynomial.aeval t (c_poly j) = (ratC P (ι j) : ℝ) - (M_slope : ℝ) * t := fun t j => by
    simp [c_poly, ratC, SLC.IntegerHull.ratC]
  let d_dim : ℕ := 2 * s' + 1
  let obj_v : Fin d_dim → ℝ := fun _ => -1
  let E0_v : Matrix (Fin 0) (Fin d_dim) ℝ := fun i => Fin.elim0 i
  let e0_v : Fin 0 → ℝ := fun i => Fin.elim0 i
  let I_k_of : ℕ → Matrix (Fin (s' + d_dim)) (Fin d_dim) ℝ := fun k r_i c =>
    if hr : r_i.val < s' then
      if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩)
      else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩)
      else -1
    else if r_i.val - s' = c.val then 1 else 0
  let i_rhs_of : ℕ → Fin (s' + d_dim) → ℝ := fun k r_i =>
    if hr : r_i.val < s' then (ratC P (ι ⟨r_i.val, hr⟩) : ℝ) - (M_slope : ℝ) * t_k k else 0
  let rowOf_k : ℕ → Fin 0 ⊕ Fin (s' + d_dim) ⊕ Fin d_dim → Fin d_dim → ℝ := fun k t => match t with
    | .inl i => E0_v i | .inr (.inl i) => I_k_of k i | .inr (.inr j) => Pi.single j 1
  let rhsOf_k : ℕ → Fin 0 ⊕ Fin (s' + d_dim) ⊕ Fin d_dim → ℝ := fun k t => match t with
    | .inl i => e0_v i | .inr (.inl i) => i_rhs_of k i | .inr (.inr _) => 0
  have hper_k : ∀ k : ℕ, ∃ (tag : Fin d_dim → Fin 0 ⊕ Fin (s' + d_dim) ⊕ Fin d_dim)
      (y : Fin d_dim → ℝ),
      (Matrix.of fun a => rowOf_k k (tag a)).det ≠ 0 ∧
      (Matrix.of fun a => rowOf_k k (tag a)) *ᵥ y = (fun a => rhsOf_k k (tag a)) ∧
      (∀ i, i_rhs_of k i ≤ (I_k_of k *ᵥ y) i) := by
    intro k
    have hphi_k : ∀ v ∈ SLC.Saturated.feasibleSet R₀ (t_k k),
        (fun j => (ratC P (ι j) : ℝ)) ⬝ᵥ v ≤ (M_slope : ℝ) * t_k k :=
      hslope_ball (by simpa [Real.dist_eq, abs_of_pos (ht_k_pos k)] using ht_k_lt k) (ht_k_pos k)
    obtain ⟨u_k, lam_k, hlam_k_nn, hdu_k⟩ :=
      exists_dual_true_at_point R₀ (fun j => (ratC P (ι j) : ℝ)) (M_slope : ℝ) (t_k k) hphi_k
    let y₀ : Fin d_dim → ℝ := fun a =>
      if ha : a.val < s' then max (u_k ⟨a.val, ha⟩) 0
      else if ha2 : a.val < 2 * s' then max (-u_k ⟨a.val - s', by omega⟩) 0
      else lam_k
    have hI₀ : ∀ i, i_rhs_of k i ≤ (I_k_of k *ᵥ y₀) i := fun r_i => by
      dsimp [I_k_of, i_rhs_of, Matrix.mulVec, dotProduct]
      by_cases hr : r_i.val < s'
      · simp only [hr, ↓reduceDIte]
        let g : Fin d_dim → ℝ := fun c =>
          (if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩)
            else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩)
            else -1) * y₀ c
        change _ ≤ ∑ c : Fin d_dim, g c
        rw [Fin.sum_univ_castSucc]
        have hlast : g (Fin.last (2 * s')) = -lam_k := by
          dsimp [g, y₀]
          simp [show ¬ (2 * s' < s') by omega, show ¬ (2 * s' < 2 * s') by omega]
        have hhead : ∑ c : Fin (2 * s'), g c.castSucc =
            ∑ i : Fin s', Polynomial.aeval (t_k k) (Q_int i ⟨r_i.val, hr⟩) * u_k i := by
          let f : Fin (2 * s') → ℝ := fun c => g c.castSucc
          change ∑ c : Fin (2 * s'), f c = _
          rw [← Fin.sum_congr' f (Nat.two_mul s').symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsub : max (u_k i) 0 - max (-u_k i) 0 = u_k i := by
            rcases le_total (u_k i) 0 with h | h <;> simp [h]
          have hnot : ¬ (s' + i.val < s') := by omega
          have hlt2 : s' + i.val < 2 * s' := by omega
          have hc1 : (Fin.cast (Nat.two_mul s').symm (Fin.castAdd s' i)).val = i.val := rfl
          have hc2 : (Fin.cast (Nat.two_mul s').symm (Fin.natAdd s' i)).val = s' + i.val := rfl
          dsimp [f, g, y₀]
          simp only [Fin.coe_castSucc, hc1, hc2, i.isLt, hnot, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
          calc Polynomial.aeval (t_k k) (Q_int i ⟨r_i.val, hr⟩) * max (u_k i) 0 +
                -Polynomial.aeval (t_k k) (Q_int i ⟨r_i.val, hr⟩) * max (-u_k i) 0
              = Polynomial.aeval (t_k k) (Q_int i ⟨r_i.val, hr⟩) * (max (u_k i) 0 - max (-u_k i) 0) := by ring
            _ = Polynomial.aeval (t_k k) (Q_int i ⟨r_i.val, hr⟩) * u_k i := by rw [hsub]
        rw [hhead, hlast]
        have hQT_eq : ∑ i : Fin s', Polynomial.aeval (t_k k) (Q_int i ⟨r_i.val, hr⟩) * u_k i =
            ((R₀.map (Polynomial.evalRingHom (t_k k)))ᵀ *ᵥ u_k) ⟨r_i.val, hr⟩ := by
          simp_rw [← hQ_eval_eq (t_k k)]
          rfl
        rw [hQT_eq]
        simpa [sub_eq_add_neg] using hdu_k ⟨r_i.val, hr⟩
      · simp only [hr, ↓reduceDIte]
        have hlt : r_i.val - s' < d_dim := by omega
        rw [Finset.sum_eq_single ⟨r_i.val - s', hlt⟩]
        · simp only [↓reduceIte, one_mul, y₀]
          split_ifs
          · exact le_max_right _ _
          · exact le_max_right _ _
          · exact hlam_k_nn
        · intro c _ hc; rw [if_neg (fun h => hc (Fin.ext h.symm)), zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hnn_of_I : ∀ v : Fin d_dim → ℝ, (∀ i, 0 ≤ (I_k_of k *ᵥ v) i) → ∀ c, 0 ≤ v c := by
      intro v hv c
      have h1 := hv ⟨s' + c.val, by omega⟩
      have hc_not : ¬ (s' + c.val < s') := by omega
      simp only [I_k_of, Matrix.mulVec, dotProduct, hc_not, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
      rw [Finset.sum_eq_single c] at h1
      · simpa using h1
      · intro x _ hxc; rw [if_neg (fun h => hxc (Fin.ext h.symm)), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hzero_of_I : ∀ v : Fin d_dim → ℝ, (∀ i, (I_k_of k *ᵥ v) i = 0) → v = 0 := by
      intro v hv; ext c
      have h1 := hv ⟨s' + c.val, by omega⟩
      have hc_not : ¬ (s' + c.val < s') := by omega
      simp only [I_k_of, Matrix.mulVec, dotProduct, hc_not, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
      rw [Finset.sum_eq_single c] at h1
      · simpa using h1
      · intro x _ hxc; rw [if_neg (fun h => hxc (Fin.ext h.symm)), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    obtain ⟨tag, y₁, hdet_ne, hM_eq, _, hI₁, _⟩ :=
      poly_ineq_eq_vertex E0_v e0_v (I_k_of k) (i_rhs_of k) obj_v y₀ (funext fun i => Fin.elim0 i) hI₀
        (fun v _ _ hIv _ => by
          have hnn := hnn_of_I v hIv
          have hsum : 0 ≤ ∑ c, v c := Finset.sum_nonneg fun c _ => hnn c
          simpa [obj_v, dotProduct, neg_mul] using neg_nonpos.mpr hsum)
        (fun v hv _ hIv => absurd (hzero_of_I v hIv) hv)
    refine ⟨tag, y₁, ?_, ?_, hI₁⟩
    · refine Eq.mp ?_ hdet_ne
      congr 2
      ext a c
      cases hta : tag a with
      | inl i => exact Fin.elim0 i
      | inr t => cases t <;> (dsimp only [Matrix.of_apply, rowOf_k]; rw [hta])
    · refine Eq.mp ?_ hM_eq
      congr 1
      · congr 1
        ext a c
        cases hta : tag a with
        | inl i => exact Fin.elim0 i
        | inr t => cases t <;> (dsimp only [Matrix.of_apply, rowOf_k]; rw [hta])
      · ext a
        cases hta : tag a with
        | inl i => exact Fin.elim0 i
        | inr t => cases t <;> (dsimp only [rhsOf_k]; try rw [hta])
  choose tag_k y_k hy_spec using hper_k
  obtain ⟨tag₀, hS_inf⟩ := Finite.exists_infinite_fiber tag_k
  have hinf_gt : ∀ N : ℕ, ∃ k, N ≤ k ∧ tag_k k = tag₀ := fun N => by
    have hS_set : ((fun k => tag_k k) ⁻¹' {tag₀}).Infinite := Set.infinite_coe_iff.mp hS_inf
    have hdiff : ((fun k => tag_k k) ⁻¹' {tag₀} \ ↑(Finset.range N)).Infinite :=
      hS_set.diff (Finset.finite_toSet (Finset.range N))
    obtain ⟨k, hk1, hk2⟩ := hdiff.nonempty
    refine ⟨k, ?_, hk1⟩
    by_contra hlt
    exact hk2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
  let rowPoly : Fin 0 ⊕ Fin (s' + d_dim) ⊕ Fin d_dim → Fin d_dim → ℤ[X] := fun t c =>
    match t with
    | .inl i => Fin.elim0 i
    | .inr (.inl r_i) =>
      if hr : r_i.val < s' then
        if hc : c.val < s' then Q_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩
        else if _ : c.val < 2 * s' then -Q_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩
        else -1
      else if r_i.val - s' = c.val then 1 else 0
    | .inr (.inr m_i) => if m_i = c then 1 else 0
  let rhsPoly : Fin 0 ⊕ Fin (s' + d_dim) ⊕ Fin d_dim → ℤ[X] := fun t =>
    match t with
    | .inl i => Fin.elim0 i
    | .inr (.inl r_i) => if hr : r_i.val < s' then c_poly ⟨r_i.val, hr⟩ else 0
    | .inr (.inr _) => 0
  let M_int : Matrix (Fin d_dim) (Fin d_dim) ℤ[X] := fun a c => rowPoly (tag₀ a) c
  let v_rhs_int : Fin d_dim → ℤ[X] := fun a => rhsPoly (tag₀ a)
  have hM_ev : ∀ k, tag_k k = tag₀ →
      (M_int.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (t_k k))).det ≠ 0 ∧
      (M_int.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (t_k k))) *ᵥ y_k k =
        (fun a => Polynomial.aeval (t_k k) (v_rhs_int a)) := fun k hk => by
    obtain ⟨hdet, hMeq, _⟩ := hy_spec k
    have hmat_eq : M_int.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (t_k k)) =
        Matrix.of (fun a =>
          (fun t => match t with
            | .inl i => E0_v i
            | .inr (.inl r_i) => fun c =>
              if hr : r_i.val < s' then
                if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ ⟨r_i.val, hr⟩)
                else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ ⟨r_i.val, hr⟩)
                else -1
              else if r_i.val - s' = c.val then 1 else 0
            | .inr (.inr j) => Pi.single j 1) (tag_k k a)) := by
      ext a c
      dsimp only [Matrix.of_apply, Matrix.map_apply, M_int, rowPoly, Polynomial.coe_eval₂RingHom]
      rw [← hk]
      rcases hta : tag_k k a with i | r_i | m_i
      · exact Fin.elim0 i
      · dsimp only
        by_cases hr : r_i.val < s'
        · by_cases hc : c.val < s'
          · simp [hr, hc, Polynomial.aeval_def]
          · by_cases hc2 : c.val < 2 * s' <;> simp [hr, hc, hc2, Polynomial.aeval_def]
        · by_cases hrc : r_i.val - s' = c.val <;> simp [hr, hrc]
      · dsimp only; simp only [Pi.single_apply]
        by_cases hmc : m_i = c
        · subst hmc; simp
        · simp [hmc, Ne.symm hmc]
    refine ⟨?_, ?_⟩
    · rw [hmat_eq]; exact hdet
    · rw [hmat_eq]
      rw [hMeq]
      ext a
      dsimp only [v_rhs_int, rhsPoly, rhsOf_k, i_rhs_of]
      rw [← hk]
      rcases hta : tag_k k a with i | r_i | m_i
      · exact Fin.elim0 i
      · dsimp only; by_cases hr : r_i.val < s' <;> simp [hr, hc_eval_eq]
      · simp
  have hM_det_ne : M_int.det ≠ 0 := by
    obtain ⟨k0, _, hk0⟩ := hinf_gt 0
    have hdet0 := (hM_ev k0 hk0).1
    intro h0
    apply hdet0
    have hd : (M_int.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (t_k k0))).det =
        Polynomial.aeval (t_k k0) M_int.det := by
      simpa [Polynomial.aeval_def] using
        (RingHom.map_det (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (t_k k0)) M_int).symm
    rw [hd, h0, map_zero]
  let sgn : ℤ := if 0 < M_int.det.coeff M_int.det.natTrailingDegree then 1 else -1
  let Den_int : ℤ[X] := Polynomial.C sgn * M_int.det
  let Sol_int : Fin d_dim → ℤ[X] := fun c => Polynomial.C sgn * (M_int.adjugate *ᵥ v_rhs_int) c
  let U_int : Fin s' → ℤ[X] := fun i => Sol_int ⟨i.val, by omega⟩ - Sol_int ⟨s' + i.val, by omega⟩
  let Lam_int : ℤ[X] := -Sol_int ⟨2 * s', by omega⟩
  let QTu_int : Fin s' → ℤ[X] := Q_intᵀ *ᵥ U_int
  let CProd_int : Fin s' → ℤ[X] := fun j => Den_int * c_poly j
  have hDen_ne : Den_int ≠ 0 := by
    have hsgn : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> decide
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hsgn) hM_det_ne
  have hDen_trail : 0 < Den_int.coeff Den_int.natTrailingDegree := by
    have hnz : M_int.det.coeff M_int.det.natTrailingDegree ≠ 0 :=
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr hM_det_ne
    have hsgn_ne : Polynomial.C sgn ≠ 0 := by
      apply Polynomial.C_ne_zero.mpr; dsimp [sgn]; split_ifs <;> decide
    have htd : Den_int.natTrailingDegree = M_int.det.natTrailingDegree := by
      dsimp [Den_int]
      rw [Polynomial.natTrailingDegree_mul hsgn_ne hM_det_ne, Polynomial.natTrailingDegree_C, zero_add]
    rw [htd]
    dsimp [Den_int]; rw [Polynomial.coeff_C_mul]
    dsimp [sgn]; split_ifs with hlt
    · simpa using hlt
    · have hneg : M_int.det.coeff M_int.det.natTrailingDegree < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
      linarith
  have hDen_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Polynomial.aeval t Den_int := by
    have hL_eq : SLC.PencilBasis.liftQ Den_int ≠ 0 := by
      intro h0; exact hDen_ne (SLC.PencilBasis.liftQ_injective (by simpa using h0))
    have hL_trail : 0 < (SLC.PencilBasis.liftQ Den_int).coeff (SLC.PencilBasis.liftQ Den_int).natTrailingDegree := by
      have htd : (SLC.PencilBasis.liftQ Den_int).natTrailingDegree = Den_int.natTrailingDegree := by
        refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ?_) ?_
        · simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            eq_intCast, Int.cast_ne_zero]
          exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hDen_ne
        · refine Polynomial.le_natTrailingDegree hL_eq fun m hm => ?_
          simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
          rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm, Int.cast_zero]
      rw [htd]
      simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
      exact_mod_cast hDen_trail
    have hev := eventually_pos_of_isPosTrailing hL_eq hL_trail
    filter_upwards [hev] with t ht
    change 0 < Polynomial.eval₂ (Int.castRingHom ℝ) t Den_int
    rw [show Int.castRingHom ℝ = (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) from RingHom.ext_int _ _]
    simpa [SLC.PencilBasis.liftQ, Polynomial.aeval_def, Polynomial.eval₂_map] using ht
  have hSol_eq_k : ∀ k, tag_k k = tag₀ → ∀ c : Fin d_dim,
      Polynomial.aeval (t_k k) (Sol_int c) = Polynomial.aeval (t_k k) Den_int * y_k k c := by
    intro k hk c
    obtain ⟨hdet, hMeq⟩ := hM_ev k hk
    let evk := Polynomial.eval₂RingHom (Int.castRingHom ℝ) (t_k k)
    have hM_sol : M_int *ᵥ Sol_int = fun a => Den_int * v_rhs_int a := by
      dsimp [Sol_int, Den_int]
      have h1 : M_int *ᵥ (Polynomial.C sgn • (M_int.adjugate *ᵥ v_rhs_int)) =
          Polynomial.C sgn • (M_int *ᵥ (M_int.adjugate *ᵥ v_rhs_int)) := Matrix.mulVec_smul _ _ _
      change M_int *ᵥ (fun c => Polynomial.C sgn * (M_int.adjugate *ᵥ v_rhs_int) c) = _
      rw [show (fun c => Polynomial.C sgn * (M_int.adjugate *ᵥ v_rhs_int) c) =
        Polynomial.C sgn • (M_int.adjugate *ᵥ v_rhs_int) from rfl, h1, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext a; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hLHS : (M_int.map evk) *ᵥ (fun c => evk (Sol_int c)) =
        (evk Den_int) • ((M_int.map evk) *ᵥ y_k k) := by
      ext a
      have ha1 := congrArg evk (congrFun hM_sol a)
      rw [map_mul] at ha1
      have hmv : (M_int.map evk *ᵥ fun c => evk (Sol_int c)) a = evk ((M_int *ᵥ Sol_int) a) := by
        simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      have ha2 := congrFun hMeq a
      simpa [evk, Polynomial.aeval_def, Matrix.mulVec, dotProduct, smul_eq_mul] using
        hmv.trans (ha1.trans (congrArg (evk Den_int * ·) ha2.symm))
    have hRHS : (evk Den_int) • ((M_int.map evk) *ᵥ y_k k) =
        (M_int.map evk) *ᵥ ((evk Den_int) • y_k k) := (Matrix.mulVec_smul _ _ _).symm
    have hunit : IsUnit (M_int.map evk).det := isUnit_iff_ne_zero.mpr hdet
    have hinj : Function.Injective (M_int.map evk).mulVec := fun x₁ x₂ h => by
      have hsub : (M_int.map evk) *ᵥ (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
      have hmul := congrArg ((M_int.map evk)⁻¹ *ᵥ ·) hsub
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact sub_eq_zero.mp hmul
    have hvec := congrFun (hinj (hLHS.trans hRHS)) c
    simpa [evk, Polynomial.aeval_def] using hvec
  have hfreq_k : ∀ ε > 0, ∃ k, t_k k ∈ Set.Ioo (0 : ℝ) ε ∧ tag_k k = tag₀ ∧
      0 < Polynomial.aeval (t_k k) Den_int := by
    intro ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hDen_pos_ev
    obtain ⟨ε₁, hε₁, hball₁⟩ := hDen_pos_ev
    let ε' := min ε ε₁
    have hε' : 0 < ε' := lt_min hε hε₁
    obtain ⟨N, hN⟩ := exists_nat_gt (δ / ε')
    obtain ⟨k, hkN, htagk⟩ := hinf_gt N
    have hk_pos : (0 : ℝ) < k + 2 := by positivity
    have htk_lt : t_k k < ε' := by
      dsimp [t_k]; rw [div_lt_iff₀ hk_pos]
      have h1 : (N : ℝ) ≤ k := by exact_mod_cast hkN
      have h2 : δ / ε' < k + 2 := hN.trans (by linarith)
      have h3 : δ < ε' * (k + 2) := mul_comm (k + 2 : ℝ) ε' ▸ (div_lt_iff₀ hε').mp h2
      linarith
    refine ⟨k, ⟨ht_k_pos k, htk_lt.trans_le (min_le_left _ _)⟩, htagk, ?_⟩
    exact hball₁ (by simpa [Real.dist_eq, abs_of_pos (ht_k_pos k)] using htk_lt.trans_le (min_le_right _ _)) (ht_k_pos k)
  have hDen_freq : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t Den_int := fun ε hε => by
    obtain ⟨k, htk_mem, _, hDenk⟩ := hfreq_k ε hε
    exact ⟨t_k k, htk_mem, hDenk.le⟩
  have hLam_freq : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε, 0 ≤ Polynomial.aeval t (-Lam_int) := by
    intro ε hε
    obtain ⟨k, htk_mem, htagk, hDenk⟩ := hfreq_k ε hε
    refine ⟨t_k k, htk_mem, ?_⟩
    have hlam_nn : 0 ≤ y_k k ⟨2 * s', by omega⟩ := by
      obtain ⟨_, _, hIk⟩ := hy_spec k
      have h1 := hIk ⟨s' + 2 * s', by omega⟩
      have hc_not : ¬ (s' + 2 * s' < s') := by omega
      simp only [I_k_of, i_rhs_of, Matrix.mulVec, dotProduct, hc_not, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
      rw [Finset.sum_eq_single ⟨2 * s', by omega⟩] at h1
      · simpa using h1
      · intro c _ hc; rw [if_neg (fun h => hc (Fin.ext h.symm)), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hnl : -Lam_int = Sol_int ⟨2 * s', by omega⟩ := neg_neg _
    rw [hnl, hSol_eq_k k htagk ⟨2 * s', by omega⟩]
    exact mul_nonneg hDenk.le hlam_nn
  have hDiff_freq : ∀ j : Fin s', ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) ε,
      0 ≤ Polynomial.aeval t (QTu_int j + Lam_int - CProd_int j) := by
    intro j ε hε
    obtain ⟨k, htk_mem, htagk, hDenk⟩ := hfreq_k ε hε
    refine ⟨t_k k, htk_mem, ?_⟩
    obtain ⟨_, _, hIk⟩ := hy_spec k
    have hrow := hIk ⟨j.val, by omega⟩
    simp only [I_k_of, i_rhs_of, j.isLt, ↓reduceDIte] at hrow
    have hrow_eq : ∑ c : Fin d_dim,
          (if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ j)
            else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ j)
            else -1) * y_k k c =
        (∑ i : Fin s', Polynomial.aeval (t_k k) (Q_int i j) *
          (y_k k ⟨i.val, by omega⟩ - y_k k ⟨s' + i.val, by omega⟩)) - y_k k ⟨2 * s', by omega⟩ := by
      let g : Fin d_dim → ℝ := fun c =>
        (if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ j)
          else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ j)
          else -1) * y_k k c
      change ∑ c : Fin d_dim, g c = _
      rw [Fin.sum_univ_castSucc]
      have hlast : g (Fin.last (2 * s')) = -y_k k ⟨2 * s', by omega⟩ := by
        dsimp [g]
        simp only [Fin.val_last, show ¬ (2 * s' < s') by omega, show ¬ (2 * s' < 2 * s') by omega, ↓reduceDIte]
        have hfl2 : Fin.last (2 * s') = (⟨2 * s', by omega⟩ : Fin d_dim) := rfl
        rw [hfl2]; ring
      have hhead : ∑ c : Fin (2 * s'), g c.castSucc =
          ∑ i : Fin s', Polynomial.aeval (t_k k) (Q_int i j) *
            (y_k k ⟨i.val, by omega⟩ - y_k k ⟨s' + i.val, by omega⟩) := by
        let f : Fin (2 * s') → ℝ := fun c => g c.castSucc
        change ∑ c : Fin (2 * s'), f c = _
        rw [← Fin.sum_congr' f (Nat.two_mul s').symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (s' + i.val < s') := by omega
        have hlt2 : s' + i.val < 2 * s' := by omega
        have hc1 : Fin.cast (Nat.two_mul s').symm (Fin.castAdd s' i) = ⟨i.val, by omega⟩ := Fin.ext rfl
        have hc2 : Fin.cast (Nat.two_mul s').symm (Fin.natAdd s' i) = ⟨s' + i.val, by omega⟩ := Fin.ext rfl
        have hc1s : (⟨i.val, by omega⟩ : Fin d_dim) = (⟨i.val, by omega⟩ : Fin (2 * s')).castSucc := rfl
        have hc2s : (⟨s' + i.val, by omega⟩ : Fin d_dim) = (⟨s' + i.val, by omega⟩ : Fin (2 * s')).castSucc := rfl
        dsimp [f, g]
        simp only [Fin.coe_castSucc, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, Fin.eta,
          i.isLt, hnot, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hc1, hc2, ← hc1s, ← hc2s]
        ring
      rw [hhead, hlast, sub_eq_add_neg]
    have hprod_eq : Polynomial.aeval (t_k k) (QTu_int j + Lam_int - CProd_int j) =
        Polynomial.aeval (t_k k) Den_int *
          ((∑ c : Fin d_dim,
            (if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ j)
              else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ j)
              else -1) * y_k k c) - ((ratC P (ι j) : ℝ) - (M_slope : ℝ) * t_k k)) := by
      rw [hrow_eq]
      simp only [map_sub, map_add, QTu_int, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        map_sum, map_mul, U_int, hSol_eq_k k htagk, Lam_int, map_neg, CProd_int, hc_eval_eq]
      have hsum_fac : ∑ x : Fin s', Polynomial.aeval (t_k k) (Q_int x j) *
          (Polynomial.aeval (t_k k) Den_int * y_k k ⟨x.val, by omega⟩ -
            Polynomial.aeval (t_k k) Den_int * y_k k ⟨s' + x.val, by omega⟩) =
          Polynomial.aeval (t_k k) Den_int *
            ∑ x : Fin s', Polynomial.aeval (t_k k) (Q_int x j) *
              (y_k k ⟨x.val, by omega⟩ - y_k k ⟨s' + x.val, by omega⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum_fac]
      ring
    rw [hprod_eq]
    have hsub_nn : 0 ≤ (∑ c : Fin d_dim,
        (if hc : c.val < s' then Polynomial.aeval (t_k k) (Q_int ⟨c.val, hc⟩ j)
          else if hc2 : c.val < 2 * s' then -Polynomial.aeval (t_k k) (Q_int ⟨c.val - s', by omega⟩ j)
          else -1) * y_k k c) - ((ratC P (ι j) : ℝ) - (M_slope : ℝ) * t_k k) :=
      sub_nonneg.mpr (by simpa [Matrix.mulVec, dotProduct] using hrow)
    exact mul_nonneg hDenk.le hsub_nn
  let DObj : ℕ := (2 * w.length + 1) * (2 * w.length) + 4 * w.length + 4
  have hM_deg : SLC.Uniform.Degrees M_int (2 * wa_w.rk) := fun a c => by
    dsimp [M_int, rowPoly]; rcases tag₀ a with i | r_i | m_i
    · exact Fin.elim0 i
    · by_cases hr : r_i.val < s'
      · by_cases hc : c.val < s'
        · simp [hr, hc, hQ_deg]
        · by_cases hc2 : c.val < 2 * s'
          · simp [hr, hc, hc2, hQ_deg]
          · simp [hr, hc, hc2]
      · by_cases hrc : r_i.val - s' = c.val <;> simp [hr, hrc]
    · by_cases hmc : m_i = c <;> simp [hmc]
  have hM_ht : SLC.Uniform.Heights M_int (2 ^ (m + 1)) := fun a c k => by
    dsimp [M_int, rowPoly]; rcases tag₀ a with i | r_i | m_i
    · exact Fin.elim0 i
    · by_cases hr : r_i.val < s'
      · by_cases hc : c.val < s'
        · simp only [hr, hc, ↓reduceDIte]
          rw [← Int.natCast_natAbs]; exact_mod_cast hQ_ht _ _ k
        · by_cases hc2 : c.val < 2 * s'
          · simp only [hr, hc, hc2, ↓reduceDIte, Polynomial.coeff_neg, abs_neg]
            rw [← Int.natCast_natAbs]; exact_mod_cast hQ_ht _ _ k
          · simp only [hr, hc, hc2, ↓reduceDIte, Polynomial.coeff_neg, Polynomial.coeff_one]
            rcases k with _ | _
            · simp only [↓reduceIte]
              rw [show |(-1 : ℤ)| = (1 : ℤ) from rfl]
              exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (m + 1))
            · simp
      · by_cases hrc : r_i.val - s' = c.val
        · simp only [hr, hrc, ↓reduceDIte, ↓reduceIte, Polynomial.coeff_one]
          rcases k with _ | _
          · simp only [↓reduceIte]
            rw [show |(1 : ℤ)| = (1 : ℤ) from rfl]
            exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (m + 1))
          · simp
        · simp [hr, hrc]
    · by_cases hmc : m_i = c
      · simp only [hmc, ↓reduceIte, Polynomial.coeff_one]
        rcases k with _ | _
        · simp only [↓reduceIte]
          rw [show |(1 : ℤ)| = (1 : ℤ) from rfl]
          exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (m + 1))
        · simp
      · simp [hmc]
  let tbVal := theorem27TestBitsPoly.eval w.length
  let B_det : ℕ := SLC.Uniform.detBits d_dim (2 * wa_w.rk) (m + 1)
  have hDet_ht : SLC.Uniform.Height M_int.det (2 ^ B_det) :=
    (hM_ht.det hM_deg).mono (detHeight_le_two_pow_3b d_dim (2 * wa_w.rk) (m + 1))
  have hAdj_ht : SLC.Uniform.Heights M_int.adjugate (2 ^ B_det) := fun i j => by
    have hle : SLC.Uniform.detHeight (d_dim - 1) (2 * wa_w.rk) (2 ^ (m + 1)) ≤
        SLC.Uniform.detHeight d_dim (2 * wa_w.rk) (2 ^ (m + 1)) := by
      unfold SLC.Uniform.detHeight
      have hm_pos : 0 < 2 ^ (m + 1) := Nat.pow_pos (by decide)
      exact Nat.mul_le_mul (Nat.factorial_le (Nat.sub_le d_dim 1))
        (Nat.pow_le_pow_right (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hm_pos)) (Nat.sub_le d_dim 1))
    exact (hM_ht.adj hM_deg i j).mono (hle.trans (detHeight_le_two_pow_3b d_dim (2 * wa_w.rk) (m + 1)))
  have hc_deg : ∀ j, (c_poly j).natDegree ≤ 1 := fun j =>
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)))
  have hc_ht : SLC.Uniform.Heights (fun _ : Fin 1 => c_poly) (2 ^ (w.length + tbVal + 1)) := fun _ j k => by
    simp only [c_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X]
    have hPr : |P.rhs (ι j)| ≤ (2 : ℤ) ^ w.length := by
      rw [← Int.natCast_natAbs]; exact_mod_cast (hconv.2.2.2.1 (ι j)).1
    have hMbd : (M_slope : ℤ) ≤ (2 : ℤ) ^ (tbVal + 1) := by
      dsimp [M_slope, tbVal]
      have h1 : (2 : ℕ) ^ tbVal + 1 ≤ 2 ^ (tbVal + 1) := by
        rw [pow_succ, mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
      exact_mod_cast h1
    rcases k with _ | _ | _
    · simp only [↓reduceIte, if_neg (by decide : ¬ (0 : ℕ) = 1), mul_zero, sub_zero]
      exact hPr.trans (pow_le_pow_right₀ (by norm_num) (by omega : w.length ≤ w.length + tbVal + 1))
    · simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one, zero_sub, abs_neg]
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact hMbd.trans (pow_le_pow_right₀ (by norm_num) (by omega : tbVal + 1 ≤ w.length + tbVal + 1))
    · simp
  have hv_deg : ∀ a, (v_rhs_int a).natDegree ≤ 1 := fun a => by
    dsimp [v_rhs_int, rhsPoly]; rcases tag₀ a with i | r_i | m_i
    · exact Fin.elim0 i
    · by_cases hr : r_i.val < s' <;> simp [hr, hc_deg]
    · simp
  have hv_ht : ∀ a, SLC.Uniform.Height (v_rhs_int a) (2 ^ (w.length + tbVal + 1)) := fun a k => by
    dsimp [v_rhs_int, rhsPoly]; rcases tag₀ a with i | r_i | m_i
    · exact Fin.elim0 i
    · by_cases hr : r_i.val < s'
      · simp only [hr, ↓reduceDIte]; exact hc_ht 0 ⟨r_i.val, hr⟩ k
      · simp [hr]
    · simp
  let B_obj := B_det + 4 * w.length + m + tbVal + 8
  have hd_prod : d_dim * (2 * wa_w.rk) ≤ (2 * w.length + 1) * (2 * w.length) :=
    Nat.mul_le_mul (by dsimp [d_dim]; omega) (Nat.mul_le_mul_left 2 hrk_w)
  have hs1_abs : sgn.natAbs = 1 := by dsimp [sgn]; split_ifs <;> decide
  have hDen_deg : Den_int.natDegree ≤ DObj :=
    (Polynomial.natDegree_C_mul_le sgn M_int.det).trans (hM_deg.det.trans (by dsimp [DObj]; omega))
  have hDen_ht : ∀ k, (Den_int.coeff k).natAbs ≤ 2 ^ B_obj := fun k => by
    dsimp [Den_int]; rw [Polynomial.coeff_C_mul, Int.natAbs_mul, hs1_abs, one_mul]
    have h1 : (M_int.det.coeff k).natAbs ≤ 2 ^ B_det := by
      have := hDet_ht k; rw [← Int.natCast_natAbs] at this; exact_mod_cast this
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by dsimp [B_obj]; omega))
  have hSol_deg : ∀ c, (Sol_int c).natDegree ≤ (d_dim - 1) * (2 * wa_w.rk) + 1 := fun c => by
    dsimp [Sol_int]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hM_deg.adj c a) (hv_deg a))
  have hSol_deg_DObj : ∀ c, (Sol_int c).natDegree ≤ DObj := fun c =>
    (hSol_deg c).trans (by
      have hsub : (d_dim - 1) * (2 * wa_w.rk) ≤ d_dim * (2 * wa_w.rk) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      dsimp [DObj]; omega)
  have hSol_ht : ∀ c k, ((Sol_int c).coeff k).natAbs ≤ 2 ^ (B_det + 2 * w.length + tbVal + 4) := fun c k => by
    dsimp [Sol_int]; rw [Polynomial.coeff_C_mul, Int.natAbs_mul, hs1_abs, one_mul]
    have hsum_h : SLC.Uniform.Height (∑ a, M_int.adjugate c a * v_rhs_int a)
        ((Finset.univ : Finset (Fin d_dim)).card * ((1 + 1) * 2 ^ B_det * 2 ^ (w.length + tbVal + 1))) := by
      apply SLC.Uniform.sum_height
      intro a _
      rw [mul_comm (M_int.adjugate c a) (v_rhs_int a)]
      exact ((hv_ht a).mul (hAdj_ht c a) (hv_deg a)).mono (by rw [mul_right_comm])
    have hnat : ((∑ a, M_int.adjugate c a * v_rhs_int a).coeff k).natAbs ≤
        d_dim * (2 * 2 ^ B_det * 2 ^ (w.length + tbVal + 1)) := by
      have := hsum_h k; rw [Finset.card_univ, Fintype.card_fin, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    have hd_pow : d_dim ≤ 2 ^ (w.length + 2) := by
      have hlt : w.length < 2 ^ w.length := Nat.lt_two_pow_self
      have h1 : d_dim ≤ 2 * w.length + 1 := by dsimp [d_dim]; omega
      have h2 : 2 * w.length + 1 ≤ 4 * 2 ^ w.length := by omega
      have h3 : 4 * 2 ^ w.length = 2 ^ (w.length + 2) := by rw [pow_add]; ring
      exact h1.trans (h2.trans h3.le)
    calc ((∑ a, M_int.adjugate c a * v_rhs_int a).coeff k).natAbs
        ≤ 2 ^ (w.length + 2) * (2 ^ 1 * 2 ^ B_det * 2 ^ (w.length + tbVal + 1)) :=
          hnat.trans (Nat.mul_le_mul_right _ hd_pow)
      _ = 2 ^ (w.length + 2 + (1 + B_det + (w.length + tbVal + 1))) := by simp only [← pow_add, mul_assoc]
      _ ≤ 2 ^ (B_det + 2 * w.length + tbVal + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hU_deg : ∀ i, (U_int i).natDegree ≤ (d_dim - 1) * (2 * wa_w.rk) + 1 := fun i =>
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hSol_deg _) (hSol_deg _))
  have hU_deg_DObj : ∀ i, (U_int i).natDegree ≤ DObj := fun i =>
    (hU_deg i).trans (by
      have hsub : (d_dim - 1) * (2 * wa_w.rk) ≤ d_dim * (2 * wa_w.rk) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      dsimp [DObj]; omega)
  have hU_ht : ∀ i k, ((U_int i).coeff k).natAbs ≤ 2 ^ (B_det + 2 * w.length + tbVal + 5) := fun i k => by
    simp only [U_int, Polynomial.coeff_sub]
    calc ((Sol_int ⟨i.val, by omega⟩).coeff k - (Sol_int ⟨s' + i.val, by omega⟩).coeff k).natAbs
        ≤ ((Sol_int ⟨i.val, by omega⟩).coeff k).natAbs + ((Sol_int ⟨s' + i.val, by omega⟩).coeff k).natAbs :=
          Int.natAbs_sub_le _ _
      _ ≤ 2 ^ (B_det + 2 * w.length + tbVal + 4) + 2 ^ (B_det + 2 * w.length + tbVal + 4) :=
          Nat.add_le_add (hSol_ht _ k) (hSol_ht _ k)
      _ = 2 ^ (B_det + 2 * w.length + tbVal + 5) := by ring
  have hU_ht_obj : ∀ i k, ((U_int i).coeff k).natAbs ≤ 2 ^ B_obj := fun i k =>
    (hU_ht i k).trans (Nat.pow_le_pow_right (by decide) (by dsimp [B_obj]; omega))
  have hLam_deg : Lam_int.natDegree ≤ DObj := by
    rw [show Lam_int = -Sol_int ⟨2 * s', by omega⟩ from rfl, Polynomial.natDegree_neg]
    exact hSol_deg_DObj _
  have hLam_ht : ∀ k, (Lam_int.coeff k).natAbs ≤ 2 ^ B_obj := fun k => by
    simp only [Lam_int, Polynomial.coeff_neg, Int.natAbs_neg]
    exact (hSol_ht _ k).trans (Nat.pow_le_pow_right (by decide) (by dsimp [B_obj]; omega))
  have hQTu_deg : ∀ j, (QTu_int j).natDegree ≤ DObj := fun j => by
    dsimp [QTu_int, Matrix.mulVec, dotProduct]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hQ_deg i j) (hU_deg i) |>.trans ?_)
    have hsum : 2 * wa_w.rk + (d_dim - 1) * (2 * wa_w.rk) = d_dim * (2 * wa_w.rk) := by
      have h1 : 1 ≤ d_dim := Nat.succ_pos _
      calc 2 * wa_w.rk + (d_dim - 1) * (2 * wa_w.rk) = (1 + (d_dim - 1)) * (2 * wa_w.rk) := by ring
        _ = d_dim * (2 * wa_w.rk) := by rw [Nat.add_sub_of_le h1]
    dsimp [DObj]; omega
  have hQTu_ht : ∀ j k, ((QTu_int j).coeff k).natAbs ≤ 2 ^ B_obj := fun j k => by
    dsimp [QTu_int, Matrix.mulVec, dotProduct]
    have hsum_h : SLC.Uniform.Height (∑ i : Fin s', (Q_int i j) * U_int i)
        ((Finset.univ : Finset (Fin s')).card * ((2 * wa_w.rk + 1) * 2 ^ (m + 1) * 2 ^ (B_det + 2 * w.length + tbVal + 5))) := by
      apply SLC.Uniform.sum_height
      intro i _
      exact (show SLC.Uniform.Height (Q_int i j) (2 ^ (m + 1)) from fun k' => by
        rw [← Int.natCast_natAbs]; exact_mod_cast hQ_ht i j k').mul
        (fun k' => by rw [← Int.natCast_natAbs]; exact_mod_cast hU_ht i k') (hQ_deg i j)
    have hnat : ((∑ i : Fin s', Q_int i j * U_int i).coeff k).natAbs ≤
        s' * ((2 * wa_w.rk + 1) * 2 ^ (m + 1) * 2 ^ (B_det + 2 * w.length + tbVal + 5)) := by
      have := hsum_h k; rw [Finset.card_univ, Fintype.card_fin, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    have hs'_pow : s' ≤ 2 ^ w.length := hs'_w.trans Nat.lt_two_pow_self.le
    have h2rk_pow : 2 * wa_w.rk + 1 ≤ 2 ^ (w.length + 2) := by
      have h1 : 2 * wa_w.rk + 1 ≤ 2 * w.length + 1 := by omega
      have hlt : w.length < 2 ^ w.length := Nat.lt_two_pow_self
      have h2 : 2 * w.length + 1 ≤ 4 * 2 ^ w.length := by omega
      have h3 : 4 * 2 ^ w.length = 2 ^ (w.length + 2) := by rw [pow_add]; ring
      exact h1.trans (h2.trans h3.le)
    calc ((∑ i : Fin s', Q_int i j * U_int i).coeff k).natAbs
        ≤ 2 ^ w.length * (2 ^ (w.length + 2) * 2 ^ (m + 1) * 2 ^ (B_det + 2 * w.length + tbVal + 5)) :=
          hnat.trans (Nat.mul_le_mul hs'_pow (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2rk_pow)))
      _ = 2 ^ (w.length + (w.length + 2 + (m + 1) + (B_det + 2 * w.length + tbVal + 5))) := by
          simp only [← pow_add, mul_assoc]
      _ ≤ 2 ^ B_obj := Nat.pow_le_pow_right (by decide) (by dsimp [B_obj]; omega)
  have hCProd_deg : ∀ j, (CProd_int j).natDegree ≤ DObj := fun j => by
    dsimp [CProd_int]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans hM_deg.det) (hc_deg j) |>.trans ?_)
    dsimp [DObj]; omega
  have hCProd_ht : ∀ j k, ((CProd_int j).coeff k).natAbs ≤ 2 ^ B_obj := fun j k => by
    dsimp [CProd_int]
    have hD_h : SLC.Uniform.Height Den_int (2 ^ B_det) := fun k' => by
      dsimp [Den_int]; rw [Polynomial.coeff_C_mul, abs_mul]
      have ha1 : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> decide
      rw [ha1, one_mul]; exact hDet_ht k'
    have hmul := (hc_ht 0 j).mul hD_h (hc_deg j)
    have hnat : ((Den_int * c_poly j).coeff k).natAbs ≤ 2 * 2 ^ (w.length + tbVal + 1) * 2 ^ B_det := by
      have := hmul k; rw [mul_comm (c_poly j), ← Int.natCast_natAbs] at this
      exact_mod_cast this
    calc ((Den_int * c_poly j).coeff k).natAbs
        ≤ 2 ^ 1 * 2 ^ (w.length + tbVal + 1) * 2 ^ B_det := hnat
      _ = 2 ^ (1 + (w.length + tbVal + 1) + B_det) := by simp only [← pow_add, mul_assoc]
      _ ≤ 2 ^ B_obj := Nat.pow_le_pow_right (by decide) (by dsimp [B_obj]; omega)
  have hB_le : B_obj ≤ ((2 * (encodePackedRows ⟨n, r, P⟩).length + 1) * (encodePackedRows ⟨n, r, P⟩).length +
      (4 * (encodePackedRows ⟨n, r, P⟩).length + 4 +
        lemma25TestBitsPoly.eval (3 * (encodePackedRows ⟨n, r, P⟩).length + 1) +
        theorem27TestBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length) *
      (2 * (encodePackedRows ⟨n, r, P⟩).length + 1)) * (2 * (encodePackedRows ⟨n, r, P⟩).length + 4) +
      4 * (encodePackedRows ⟨n, r, P⟩).length +
      lemma25TestBitsPoly.eval (3 * (encodePackedRows ⟨n, r, P⟩).length + 1) +
      theorem27TestBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length + 20 := by
    let m_val := lemma25TestBitsPoly.eval (3 * w.length + 1)
    have hdet_bd : B_det ≤ (4 * w.length + m_val + 3) * (2 * w.length + 1) := by
      dsimp only [B_det, SLC.Uniform.detBits, d_dim]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h1 : B_det + 4 * w.length + m + tbVal + 8 ≤
        (4 * w.length + 4 + m_val + tbVal) * (2 * w.length + 1) * 4 +
          4 * w.length + m_val + tbVal + 20 := by
      have hmul1 : B_det ≤ (4 * w.length + 4 + m_val + tbVal) * (2 * w.length + 1) :=
        hdet_bd.trans (Nat.mul_le_mul_right _ (by omega))
      have hmul2 : B_det ≤ (4 * w.length + 4 + m_val + tbVal) * (2 * w.length + 1) * 4 :=
        hmul1.trans (Nat.le_mul_of_pos_right _ (by decide))
      have hm_le' : m ≤ m_val := hm_le
      omega
    have h2 : (4 * w.length + 4 + m_val + tbVal) * (2 * w.length + 1) * 4 ≤
        ((2 * w.length + 1) * w.length + (4 * w.length + 4 + m_val + tbVal) *
          (2 * w.length + 1)) * (2 * w.length + 4) :=
      Nat.mul_le_mul (Nat.le_add_left _ _) (by omega)
    have h_all : B_obj ≤ ((2 * w.length + 1) * w.length + (4 * w.length + 4 + m_val + tbVal) *
        (2 * w.length + 1)) * (2 * w.length + 4) + 4 * w.length + m_val + tbVal + 20 := by
      have hB_def : B_obj = B_det + 4 * w.length + m + tbVal + 8 := rfl
      omega
    exact h_all
  have hm_B : m + 1 ≤ B_obj := by
    have hB_def : B_obj = B_det + 4 * w.length + m + tbVal + 8 := rfl
    omega
  have hM_B : M_slope ≤ 2 ^ B_obj := by
    dsimp [M_slope]
    have h1 : 2 ^ theorem27TestBitsPoly.eval w.length + 1 ≤ 2 ^ (tbVal + 1) := by
      dsimp [tbVal]; rw [pow_succ, mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    have htb_le : tbVal + 1 ≤ B_obj := by
      have hB_def : B_obj = B_det + 4 * w.length + m + tbVal + 8 := rfl
      omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) htb_le)
  exact ⟨⟨M_slope, rfl, Den_int, U_int, Lam_int, QTu_int, CProd_int, B_obj, hB_le, hm_B, hM_B, hDen_ne,
    hDen_deg, hDen_ht, hU_deg_DObj, hU_ht_obj, hLam_deg, hLam_ht, hQTu_deg, hQTu_ht,
    hCProd_deg, hCProd_ht, rfl, fun _ => rfl, hDen_freq, hLam_freq, hDiff_freq⟩⟩

private theorem exists_short_reject_cert_true {n r s' : ℕ} (P : Rows n r)
    (ι : Fin s' → Fin r) (hs' : s' ≤ r) (wa_w : ShortActsWitness P true ι)
    (hmiss : ¬ SLC.Saturated.Objective
      (SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat)
      (fun j => (ratC P (ι j) : ℝ)) true) :
    ∃ wEnd : Word,
      (!(thm27RejectEndOkWord true (thd3 (encodePackedRows ⟨n, r, P⟩))
        (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val))
        (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
          (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val)) (boolWord true))
        (unary n) (unary s') wEnd).isEmpty) = true ∧
      wEnd.length ≤ thm27RejectEndBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length := by
  classical
  set w := encodePackedRows ⟨n, r, P⟩
  have hconv := encodePackedRows_converse_bounds P
  have hn_w : n ≤ w.length := hconv.1
  have hr_w : r ≤ w.length := hconv.2.1
  have hs'_w : s' ≤ w.length := hs'.trans hr_w
  have hrk_w : wa_w.rk ≤ w.length := wa_w.hrk.trans hn_w
  obtain ⟨rtp⟩ := exists_short_reject_true_polys P ι hs' wa_w hmiss
  let m := SLC.Uniform.normalizedBits wa_w.rk (w.length + 2) (s'.log2 + 1)
  let M_slope := rtp.M_slope
  let Den_int := rtp.Den_int
  let U_int := rtp.U_int
  let Lam_int := rtp.Lam_int
  let QTu_int := rtp.QTu_int
  let CProd_int := rtp.CProd_int
  let B_obj := rtp.B_obj
  let Q_rat : Matrix (Fin s') (Fin s') ℚ[X] := SLC.Saturated.Q wa_w.K_rat wa_w.h_rat
  let Q_int : Matrix (Fin s') (Fin s') ℤ[X] := rejectTrueQInt P ι wa_w
  have hQ_eq : Q_rat = Q_int.map SLC.PencilBasis.liftQ := by
    ext i j : 1
    simp only [Q_rat, SLC.Saturated.Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Q_int, rejectTrueQInt, Matrix.map_apply, map_add, map_neg, wa_w.hK_eq, wa_w.hh_eq]
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  let DObj : ℕ := (2 * w.length + 1) * (2 * w.length) + 4 * w.length + 4
  have hQ_deg_DObj : ∀ i j, (Q_int i j).natDegree ≤ DObj := fun i j => by
    have h1 : (Q_int i j).natDegree ≤ 2 * wa_w.rk := by
      dsimp [Q_int, rejectTrueQInt]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        (by rw [Polynomial.natDegree_neg]; exact wa_w.hU_deg i j)
        (by split_ifs <;> simp [wa_w.ha_deg]))
    have h2 : 2 * wa_w.rk ≤ 2 * w.length := Nat.mul_le_mul_left 2 hrk_w
    dsimp [DObj]; omega
  have hQ_ht_obj : ∀ i j k, ((Q_int i j).coeff k).natAbs ≤ 2 ^ B_obj := fun i j k => by
    have h1 : ((Q_int i j).coeff k).natAbs ≤ 2 ^ (m + 1) := by
      simp only [Q_int, rejectTrueQInt, Polynomial.coeff_add, Polynomial.coeff_neg]
      have ha : ((wa_w.U_int i j).coeff k).natAbs ≤ 2 ^ m := wa_w.hU_ht i j k
      have hb : ((if i = j then wa_w.a_int else 0).coeff k).natAbs ≤ 2 ^ m := by
        by_cases hij : i = j
        · rw [if_pos hij]; exact wa_w.ha_ht k
        · simp [hij]
      calc (-(wa_w.U_int i j).coeff k + (if i = j then wa_w.a_int else 0).coeff k).natAbs
          ≤ ((wa_w.U_int i j).coeff k).natAbs + ((if i = j then wa_w.a_int else 0).coeff k).natAbs := by
            simpa [Int.natAbs_neg] using Int.natAbs_add_le (-(wa_w.U_int i j).coeff k) _
        _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ha hb
        _ = 2 ^ (m + 1) := by rw [pow_succ, mul_two]
    exact h1.trans (Nat.pow_le_pow_right (by decide) rtp.hm_B)
  let c_poly : Fin s' → ℤ[X] := fun j =>
    Polynomial.C (P.rhs (ι j)) - Polynomial.C (M_slope : ℤ) * Polynomial.X
  let Q_list : Fin s' → Fin s' → List ℚ := fun i j => ratListOfPoly DObj (Q_rat i j)
  let U_list : Fin s' → Fin 1 → List ℚ := fun i _ => ratListOfPoly DObj (SLC.PencilBasis.liftQ (U_int i))
  let QTu_list : Fin s' → Fin 1 → List ℚ := fun j _ => ratListOfPoly DObj (SLC.PencilBasis.liftQ (QTu_int j))
  let Den_list : List ℚ := ratListOfPoly DObj (SLC.PencilBasis.liftQ Den_int)
  let Lam_list : List ℚ := ratListOfPoly DObj (SLC.PencilBasis.liftQ Lam_int)
  let CProd_list : Fin s' → Fin 1 → List ℚ := fun j _ => ratListOfPoly DObj (SLC.PencilBasis.liftQ (CProd_int j))
  let wQ := encodeRatPolyMat Q_list
  let wU := encodeRatPolyMat U_list
  let wQTu := encodeRatPolyMat QTu_list
  let wDen := encodeRatPolyList Den_list
  let wLam := encodeRatPolyList Lam_list
  let wM := encodeRat (M_slope : ℚ)
  let wCProd := encodeRatPolyMat CProd_list
  let uDObj := unary DObj
  let wObj := pair (pair wQ wU) (pair (pair wQTu wDen) (pair (pair wLam wM) (pair wCProd uDObj)))
  let wEnd := pair wa_w.wActs wObj
  have hQ_deg_DObj' : ∀ i j, (Q_rat i j).natDegree ≤ DObj := fun i j => by
    rw [hQ_eq, Matrix.map_apply, SLC.PencilBasis.liftQ_degree]; exact hQ_deg_DObj i j
  have hDen_deg' : (SLC.PencilBasis.liftQ Den_int).natDegree ≤ DObj :=
    (SLC.PencilBasis.liftQ_degree _).trans_le rtp.hDen_deg
  have hLam_deg' : (SLC.PencilBasis.liftQ Lam_int).natDegree ≤ DObj :=
    (SLC.PencilBasis.liftQ_degree _).trans_le rtp.hLam_deg
  have hU_deg' : ∀ i, (SLC.PencilBasis.liftQ (U_int i)).natDegree ≤ DObj := fun i =>
    (SLC.PencilBasis.liftQ_degree _).trans_le (rtp.hU_deg i)
  have hQTu_deg' : ∀ j, (SLC.PencilBasis.liftQ (QTu_int j)).natDegree ≤ DObj := fun j =>
    (SLC.PencilBasis.liftQ_degree _).trans_le (rtp.hQTu_deg j)
  have hCProd_deg' : ∀ j, (SLC.PencilBasis.liftQ (CProd_int j)).natDegree ≤ DObj := fun j =>
    (SLC.PencilBasis.liftQ_degree _).trans_le (rtp.hCProd_deg j)
  have hcomp_alg : ∀ (t : ℝ) (p : ℤ[X]), Polynomial.aeval t (SLC.PencilBasis.liftQ p) = Polynomial.aeval t p :=
    fun t p => by
      simp only [SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.aeval_def,
        Polynomial.eval₂_map, RingHom.comp_apply]
      rfl
  have hwEnd_ok : (!(thm27RejectEndOkWord true (thd3 w)
      (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val))
      (pencilSubMatWord (thd3 w) (unary n)
        (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val)) (boolWord true))
      (unary n) (unary s') wEnd).isEmpty) = true := by
    unfold thm27RejectEndOkWord
    dsimp only
    rw [fst_pair, sndWord_pair]
    rw [if_pos wa_w.hwActs_ok, wa_w.hwActs_K, wa_w.hwActs_h, wa_w.hwActs_DMax, rhsSubVecWord_encode]
    simp only [↓reduceIte]
    have hp1 : fst (fst wObj) = wQ := by simp [wObj, fst_pair, sndWord_pair]
    have hp2 : sndWord (fst wObj) = wU := by simp [wObj, fst_pair, sndWord_pair]
    have hp3 : fst (fst (sndWord wObj)) = wQTu := by simp [wObj, fst_pair, sndWord_pair]
    have hp4 : sndWord (fst (sndWord wObj)) = wDen := by simp [wObj, fst_pair, sndWord_pair]
    have hp5 : fst (fst (sndWord (sndWord wObj))) = wLam := by simp [wObj, fst_pair, sndWord_pair]
    have hp6 : sndWord (fst (sndWord (sndWord wObj))) = wM := by simp [wObj, fst_pair, sndWord_pair]
    have hp7 : fst (sndWord (sndWord (sndWord wObj))) = wCProd := by simp [wObj, fst_pair, sndWord_pair]
    have hp8 : sndWord (sndWord (sndWord (sndWord wObj))) = uDObj := by simp [wObj, fst_pair, sndWord_pair]
    rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
    have hc1 : (!(isValidUnaryWord uDObj).isEmpty) = true := (isValidUnaryWord_eq_true_iff _).mpr (by simp [uDObj])
    have hc2 : (!(isMatPolyLenLeWord wQ (unary s') (unary s') uDObj).isEmpty) = true :=
      (isMatPolyLenLeWord_iff Q_list).mpr fun i j => by simp only [Q_list, length_ratListOfPoly, le_refl]
    have hc3 : (!(isMatPolyLenLeWord wU (unary s') [true] uDObj).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro i _; simp only [U_list, length_ratListOfPoly, le_refl]
    have hc4 : (!(isMatPolyLenLeWord wQTu (unary s') [true] uDObj).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro j _; simp only [QTu_list, length_ratListOfPoly, le_refl]
    have hc5 : (!(isMatPolyLenLeWord wCProd (unary s') [true] uDObj).isEmpty) = true := by
      rw [show ([true] : Word) = unary 1 from rfl, isMatPolyLenLeWord_iff]
      intro j _; simp only [CProd_list, length_ratListOfPoly, le_refl]
    have hc6 : (!(isPosTrailingWord wDen).isEmpty) = true := by
      refine isPosTrailingWord_of_frequently_pos hDen_deg' ?_ ?_
      · intro h0; exact rtp.hDen_ne (SLC.PencilBasis.liftQ_injective (by simpa using h0))
      · intro ε hε
        obtain ⟨t, htm, hpos⟩ := rtp.hDen_freq ε hε
        exact ⟨t, htm, by rw [hcomp_alg]; exact hpos⟩
    have hc7 : (!(isValidListWord isValidRatWord wLam).isEmpty) = true :=
      (isValidRatPolyList_iff _).mpr ⟨Lam_list, rfl⟩
    have hc8 : (!(isValidRatWord wM).isEmpty) = true :=
      (isValidRatWord_eq_true_iff _).mpr (by simp [wM])
    have hc9 : (!(ratLeWord (encodeRat 0) wM).isEmpty) = true := by
      simp [wM, ratLeWord_encodeRat, boolWord]
    have hc10 : (!(isZeroOrPosTrailingWord (ratPolySubWord [] wLam)).isEmpty) = true := by
      obtain ⟨nl, hnl_eq, hnl_poly⟩ := ratPolySubWord_encode ([] : List ℚ) Lam_list
      have hnl_eq' : ratPolySubWord [] wLam = encodeRatPolyList nl := hnl_eq
      rw [hnl_eq']
      refine isZeroOrPosTrailingWord_of_frequently_nonneg_list ?_
      rw [hnl_poly, polyOfRatList_nil, zero_sub, polyOfRatList_ratListOfPoly hLam_deg']
      intro ε hε
      obtain ⟨t, htm, htpos⟩ := rtp.hLam_freq ε hε
      exact ⟨t, htm, by simpa [map_neg, hcomp_alg] using htpos⟩
    have hlen_dl : ∀ cs : List ℚ, cs.length ≤ DObj + 1 →
        (unaryLtWord (true :: uDObj) (listLengthUnaryWord (encodeRatPolyList cs))).isEmpty = true := fun cs hcs => by
      rw [encodeRatPolyList, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList,
        List.length_map, show true :: uDObj = unary (DObj + 1) from List.replicate_succ.symm,
        unaryLtWord_unary, decide_eq_false (Nat.not_lt.mpr hcs), boolWord]; rfl
    have hc11 : (unaryLtWord (true :: uDObj) (listLengthUnaryWord wDen)).isEmpty = true :=
      hlen_dl Den_list (by simp only [Den_list, length_ratListOfPoly, le_refl])
    have hc12 : (unaryLtWord (true :: uDObj) (listLengthUnaryWord wLam)).isEmpty = true :=
      hlen_dl Lam_list (by simp only [Lam_list, length_ratListOfPoly, le_refl])
    have hcond1 : ((!(isValidUnaryWord uDObj).isEmpty) &&
        (!(isMatPolyLenLeWord wQ (unary s') (unary s') uDObj).isEmpty) &&
        (!(isMatPolyLenLeWord wU (unary s') [true] uDObj).isEmpty) &&
        (!(isMatPolyLenLeWord wQTu (unary s') [true] uDObj).isEmpty) &&
        (!(isMatPolyLenLeWord wCProd (unary s') [true] uDObj).isEmpty) &&
        (!(isPosTrailingWord wDen).isEmpty) &&
        (!(isValidListWord isValidRatWord wLam).isEmpty) &&
        (!(isValidRatWord wM).isEmpty) &&
        (!(ratLeWord (encodeRat 0) wM).isEmpty) &&
        (!(isZeroOrPosTrailingWord (ratPolySubWord [] wLam)).isEmpty) &&
        (unaryLtWord (true :: uDObj) (listLengthUnaryWord wDen)).isEmpty &&
        (unaryLtWord (true :: uDObj) (listLengthUnaryWord wLam)).isEmpty) = true := by
      simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, Bool.and_self]
    rw [if_pos hcond1]
    let DObj2 : ℕ := (DObj + 1) + (wa_w.DMax + 1) + (DObj + 1)
    have hDObj2_eq : (true :: uDObj) ++ (true :: unary wa_w.DMax) ++ (true :: uDObj) = unary DObj2 := by
      dsimp only [DObj2, uDObj, unary]
      rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add, ← List.replicate_add]
    have hK_deg : ∀ i j, (wa_w.K_rat i j).natDegree ≤ wa_w.DMax := fun i j => by
      rw [wa_w.hK_eq, Matrix.map_apply, SLC.PencilBasis.liftQ_degree]
      exact (wa_w.hU_deg i j).trans (by rw [wa_w.hDMax]; have := wa_w.hrk; omega)
    have hh_deg : wa_w.h_rat.natDegree ≤ wa_w.DMax := by
      rw [wa_w.hh_eq, SLC.PencilBasis.liftQ_degree]
      exact wa_w.ha_deg.trans (by rw [wa_w.hDMax]; have := wa_w.hrk; omega)
    have hadd_ok : (!(ratPolyMatAddEqWord wQ
        (encodeRatPolyMat fun i j => ratListOfPoly wa_w.DMax (wa_w.K_rat i j))
        (diagScalarPolyMatWord (encodeRatPolyList (ratListOfPoly wa_w.DMax wa_w.h_rat)) (unary s'))
        (unary s') (unary s') ((true :: uDObj) ++ (true :: unary wa_w.DMax) ++ (true :: uDObj))).isEmpty) = true := by
      rw [diagScalarPolyMatWord_encode, hDObj2_eq, ratPolyMatAddEqWord_iff]
      · ext i j : 1
        simp only [Matrix.add_apply, Matrix.of_apply]
        dsimp only [Q_list]
        rw [polyOfRatList_ratListOfPoly (hQ_deg_DObj' i j), polyOfRatList_ratListOfPoly (hK_deg i j)]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, polyOfRatList_ratListOfPoly hh_deg]; simp [Q_rat, SLC.Saturated.Q]
        · rw [if_neg hij, polyOfRatList_nil]; simp [Q_rat, SLC.Saturated.Q, hij]
      · intro i j
        refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le
            ((polyOfRatList_natDegree_le _).trans (by simp [Q_list, ratListOfPoly, DObj2]; omega))
            ((polyOfRatList_natDegree_le _).trans (by simp [ratListOfPoly, DObj2]; omega))), ?_⟩
        by_cases hij : i = j
        · rw [if_pos hij]; exact (polyOfRatList_natDegree_le _).trans (by simp [ratListOfPoly, DObj2]; omega)
        · rw [if_neg hij, polyOfRatList_nil]; simp
    let QT_list : Fin s' → Fin s' → List ℚ := fun i j => Q_list j i
    have hQT_eq : matTransposeWord (unary s') wQ = encodeRatPolyMat QT_list := by
      dsimp only [wQ]
      rw [encodeRatPolyMat_eq_encodeFinMatrix Q_list, encodeRatPolyMat_eq_encodeFinMatrix QT_list]
      exact matTransposeWord_encode encodeRatPolyList (Matrix.of Q_list)
    have hmul_ok : (!(ratPolyMatMulEqWord (matTransposeWord (unary s') wQ) wU wQTu
        (unary s') [true] (unary s') ((true :: uDObj) ++ (true :: unary wa_w.DMax) ++ (true :: uDObj))).isEmpty) = true := by
      rw [hQT_eq, hDObj2_eq, show ([true] : Word) = unary 1 from rfl, ratPolyMatMulEqWord_iff]
      · ext j k : 1
        rw [Fin.eq_zero k]
        simp only [Matrix.mul_apply, Matrix.of_apply, QT_list, Q_list, U_list, QTu_list,
          polyOfRatList_ratListOfPoly (hQ_deg_DObj' _ _),
          polyOfRatList_ratListOfPoly (hU_deg' _),
          polyOfRatList_ratListOfPoly (hQTu_deg' j)]
        rw [hQ_eq]
        simpa only [Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul] using
          (congrArg (fun v => SLC.PencilBasis.liftQ (v j)) rtp.hQTu_eq).symm
      · intro j k
        rw [Fin.eq_zero k]
        constructor
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
          dsimp only [QT_list, Q_list, U_list]
          rw [polyOfRatList_ratListOfPoly (hQ_deg_DObj' i j), polyOfRatList_ratListOfPoly (hU_deg' i)]
          exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hQ_deg_DObj' i j) (hU_deg' i)).trans
            (by dsimp [DObj2]; omega))
        · dsimp only [QTu_list]
          rw [polyOfRatList_ratListOfPoly (hQTu_deg' j)]
          exact (hQTu_deg' j).trans (by dsimp [DObj2]; omega)
    have hperJ_ok : (ofFnUnaryWithWord (fun q =>
        let rp := fst q; let ju := sndWord q
        let wCvec' := fst (fst rp); let wDen' := sndWord (fst rp)
        let wM' := fst (fst (sndWord rp)); let wLam' := sndWord (fst (sndWord rp))
        let wQTu' := fst (sndWord (sndWord rp)); let wCProd' := sndWord (sndWord (sndWord rp))
        let wCj := listGetWord ju wCvec'
        let wRHSj := pair wCj (pair (ratNegWord wM') [])
        let wSum := ratPolySubWord (matEntryWord wQTu' ju []) (ratPolySubWord [] wLam')
        let wDiff := ratPolySubWord wSum (matEntryWord wCProd' ju [])
        boolWord (!(ratPolyEqMulWord (matEntryWord wCProd' ju []) wDen' wRHSj).isEmpty &&
          !(isZeroOrPosTrailingWord wDiff).isEmpty))
        (unary s') (pair (pair (encodeFinVec encodeRat fun i : Fin s' => ratC P (ι i)) wDen)
          (pair (pair wM wLam) (pair wQTu wCProd))) ==
        ofFnUnaryWord (fun _ => [true]) (unary s')) = true := by
      rw [beq_iff_eq, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro j _
      simp only [fst_pair, sndWord_pair]
      rw [encodeFinVec_eq_encodeList_id, listGetWord_encodeList _ _ (by simp), List.getElem_ofFn,
        show ([] : Word) = unary (0 : Fin 1).val from rfl,
        show (unary (0 : Fin 1).val : Word) = [] from rfl]
      dsimp only [wQTu, wCProd]
      rw [show ([] : Word) = unary (0 : Fin 1).val from rfl,
        matEntryWord_encodeRatPolyMat_top QTu_list j 0,
        matEntryWord_encodeRatPolyMat_top CProd_list j 0,
        show (unary (0 : Fin 1).val : Word) = [] from rfl]
      have hM_neg : ratNegWord wM = encodeRat (-(M_slope : ℚ)) := ratNegWord_encodeRat _
      rw [hM_neg]
      have hRHS_eq : pair (encodeRat (ratC P (ι j))) (pair (encodeRat (-(M_slope : ℚ))) []) =
          encodeRatPolyList [ratC P (ι j), -(M_slope : ℚ)] := rfl
      rw [hRHS_eq]
      have hcprod_mul : (!(ratPolyEqMulWord (encodeRatPolyList (CProd_list j 0)) wDen
          (encodeRatPolyList [ratC P (ι j), -(M_slope : ℚ)])).isEmpty) = true := by
        rw [show wDen = encodeRatPolyList Den_list from rfl, ratPolyEqMulWord_encodeRatPolyList]
        dsimp only [CProd_list, Den_list]
        rw [polyOfRatList_ratListOfPoly (hCProd_deg' j), polyOfRatList_ratListOfPoly hDen_deg']
        have hc_rat : polyOfRatList [ratC P (ι j), -(M_slope : ℚ)] =
            SLC.PencilBasis.liftQ (c_poly j) := by
          simp only [polyOfRatList_cons, polyOfRatList_nil, zero_mul, add_zero, c_poly,
            SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, map_sub, map_mul, Polynomial.map_C,
            Polynomial.map_X, ratC, SLC.IntegerHull.ratC, Rat.cast_intCast, Rat.cast_natCast,
            Rat.cast_neg, Int.coe_castRingHom, Int.cast_natCast, map_neg]
          ring
        rw [hc_rat, ← map_mul]
        change SLC.PencilBasis.liftQ (rtp.CProd_int j) = SLC.PencilBasis.liftQ (rtp.Den_int * c_poly j)
        rw [rtp.hCProd_eq j]
      have hdiff_ok : (!(isZeroOrPosTrailingWord (ratPolySubWord
          (ratPolySubWord (encodeRatPolyList (QTu_list j 0)) (ratPolySubWord [] wLam))
          (encodeRatPolyList (CProd_list j 0)))).isEmpty) = true := by
        obtain ⟨nl, hnl_eq, hnl_poly⟩ := ratPolySubWord_encode ([] : List ℚ) Lam_list
        obtain ⟨sm, hsm_eq, hsm_poly⟩ := ratPolySubWord_encode (QTu_list j 0) nl
        obtain ⟨df, hdf_eq, hdf_poly⟩ := ratPolySubWord_encode sm (CProd_list j 0)
        change (!(isZeroOrPosTrailingWord (ratPolySubWord
          (ratPolySubWord (encodeRatPolyList (QTu_list j 0))
            (ratPolySubWord (encodeRatPolyList []) (encodeRatPolyList Lam_list)))
          (encodeRatPolyList (CProd_list j 0)))).isEmpty) = true
        rw [hnl_eq, hsm_eq, hdf_eq]
        refine isZeroOrPosTrailingWord_of_frequently_nonneg_list ?_
        rw [hdf_poly, hsm_poly, hnl_poly, polyOfRatList_nil, zero_sub, sub_neg_eq_add]
        dsimp only [QTu_list, CProd_list, Lam_list]
        rw [polyOfRatList_ratListOfPoly (hQTu_deg' j), polyOfRatList_ratListOfPoly hLam_deg',
          polyOfRatList_ratListOfPoly (hCProd_deg' j)]
        rw [← map_add, ← map_sub]
        intro ε hε
        obtain ⟨t, htm, hpos⟩ := rtp.hDiff_freq j ε hε
        exact ⟨t, htm, by rw [hcomp_alg]; exact hpos⟩
      rw [hcprod_mul, hdiff_ok]
      rfl
    have hcond2 : (!(ratPolyMatAddEqWord wQ
          (encodeRatPolyMat fun i j => ratListOfPoly wa_w.DMax (wa_w.K_rat i j))
          (diagScalarPolyMatWord (encodeRatPolyList (ratListOfPoly wa_w.DMax wa_w.h_rat)) (unary s'))
          (unary s') (unary s') ((true :: uDObj) ++ (true :: unary wa_w.DMax) ++ (true :: uDObj))).isEmpty &&
        !(ratPolyMatMulEqWord (matTransposeWord (unary s') wQ) wU wQTu
          (unary s') [true] (unary s') ((true :: uDObj) ++ (true :: unary wa_w.DMax) ++ (true :: uDObj))).isEmpty &&
        (ofFnUnaryWithWord (fun q =>
          boolWord (!(ratPolyEqMulWord (matEntryWord (sndWord (sndWord (sndWord (fst q)))) (sndWord q) [])
              (sndWord (fst (fst q)))
              (pair (listGetWord (sndWord q) (fst (fst (fst q))))
                (pair (ratNegWord (fst (fst (sndWord (fst q))))) []))).isEmpty &&
            !(isZeroOrPosTrailingWord (ratPolySubWord
              (ratPolySubWord (matEntryWord (fst (sndWord (sndWord (fst q)))) (sndWord q) [])
                (ratPolySubWord [] (sndWord (fst (sndWord (fst q))))))
              (matEntryWord (sndWord (sndWord (sndWord (fst q)))) (sndWord q) []))).isEmpty))
          (unary s') (pair (pair (encodeFinVec encodeRat fun i : Fin s' => ratC P (ι i)) wDen)
            (pair (pair wM wLam) (pair wQTu wCProd))) ==
          ofFnUnaryWord (fun _ => [true]) (unary s'))) = true := by
      rw [hadd_ok, hmul_ok]
      simpa only [Bool.true_and, fst_pair, sndWord_pair] using hperJ_ok
    rw [if_pos hcond2]; rfl
  -- Length bound
  refine ⟨wEnd, hwEnd_ok, ?_⟩
  have hwQ_len : wQ.length ≤ s' * (2 * (s' * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2) := by
    refine length_encodeRatPolyMat_of_bounds (D := DObj + 1) (B := B_obj) Q_list
      (fun i j => by simp only [Q_list, length_ratListOfPoly, le_refl]) fun i j q hq => ?_
    simp only [Q_list, ratListOfPoly, List.mem_ofFn, hQ_eq, Matrix.map_apply, SLC.PencilBasis.liftQ,
      Polynomial.coeff_map, eq_intCast] at hq
    obtain ⟨k, rfl⟩ := hq
    simpa using ⟨hQ_ht_obj i j k.val, Nat.one_le_two_pow⟩
  have hwU_len : wU.length ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2) := by
    refine length_encodeRatPolyMat_of_bounds (D := DObj + 1) (B := B_obj) U_list
      (fun i _ => by simp only [U_list, length_ratListOfPoly, le_refl]) fun i _ q hq => ?_
    simp only [U_list, ratListOfPoly, List.mem_ofFn, SLC.PencilBasis.liftQ,
      Polynomial.coeff_map, eq_intCast] at hq
    obtain ⟨k, rfl⟩ := hq
    simpa using ⟨rtp.hU_ht i k.val, Nat.one_le_two_pow⟩
  have hwQTu_len : wQTu.length ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2) := by
    refine length_encodeRatPolyMat_of_bounds (D := DObj + 1) (B := B_obj) QTu_list
      (fun j _ => by simp only [QTu_list, length_ratListOfPoly, le_refl]) fun j _ q hq => ?_
    simp only [QTu_list, ratListOfPoly, List.mem_ofFn, SLC.PencilBasis.liftQ,
      Polynomial.coeff_map, eq_intCast] at hq
    obtain ⟨k, rfl⟩ := hq
    simpa using ⟨rtp.hQTu_ht j k.val, Nat.one_le_two_pow⟩
  have hwDen_len : wDen.length ≤ (DObj + 1) * (2 * (3 * B_obj + 7) + 2) :=
    length_ratListOfPoly_encode_of_int rtp.hDen_ht
  have hwLam_len : wLam.length ≤ (DObj + 1) * (2 * (3 * B_obj + 7) + 2) :=
    length_ratListOfPoly_encode_of_int rtp.hLam_ht
  have hwM_len : wM.length ≤ 3 * B_obj + 7 := by
    have hM_nat : (M_slope : ℤ).natAbs ≤ 2 ^ B_obj := by
      simpa using rtp.hM_B
    exact Decision.length_encodeRat_le_of_le (z := (M_slope : ℤ)) (d := (1 : ℤ)) (by decide) (by simp)
      hM_nat (by simpa using Nat.one_le_two_pow)
  have hwCProd_len : wCProd.length ≤ s' * (2 * (1 * (2 * ((DObj + 1) * (2 * (3 * B_obj + 7) + 2)) + 2)) + 2) := by
    refine length_encodeRatPolyMat_of_bounds (D := DObj + 1) (B := B_obj) CProd_list
      (fun j _ => by simp only [CProd_list, length_ratListOfPoly, le_refl]) fun j _ q hq => ?_
    simp only [CProd_list, ratListOfPoly, List.mem_ofFn, SLC.PencilBasis.liftQ,
      Polynomial.coeff_map, eq_intCast] at hq
    obtain ⟨k, rfl⟩ := hq
    simpa using ⟨rtp.hCProd_ht j k.val, Nat.one_le_two_pow⟩
  have hwEnd_len : wEnd.length ≤ 2 * wa_w.wActs.length + 4 * wQ.length + 4 * wU.length + 8 * wQTu.length +
      8 * wDen.length + 16 * wLam.length + 16 * wM.length + 16 * wCProd.length + 16 * DObj + 64 := by
    dsimp [wEnd, wObj, uDObj]
    simp only [length_pair, length_unary]
    omega
  exact thm27RejectTrue_len_bound hs'_w rfl rtp.hB_le wa_w.hwActs_len
    hwQ_len hwU_len hwQTu_len hwDen_len hwLam_len hwM_len hwCProd_len hwEnd_len

private theorem exists_short_reject_cert {n r s' : ℕ} (P : Rows n r) (ranking : Bool)
    (ι : Fin s' → Fin r) (hs' : s' ≤ r)
    (hlt : SLC.Saturated.genericRank (SLC.Saturated.pencil
      (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
      (fun j => ratB P (ι j))) < s')
    (P_sat : SLC.Saturated.Projector (Rat.castHom ℝ)
      (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
      (fun j => ratB P (ι j)))
    (hmiss : ¬ SLC.Saturated.Objective P_sat.R (fun j => (ratC P (ι j) : ℝ)) ranking) :
    ∃ wEnd : Word,
      (!(thm27RejectEndOkWord ranking (thd3 (encodePackedRows ⟨n, r, P⟩))
        (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val))
        (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
          (encodeList unary (List.ofFn fun i : Fin s' => (ι i).val)) (boolWord ranking))
        (unary n) (unary s') wEnd).isEmpty) = true ∧
      wEnd.length ≤ thm27RejectEndBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length := by
  classical
  obtain ⟨wa_w⟩ := exists_short_acts_cert P ranking ι hs' hlt
  let A_rat : Fin s' → Fin n → ℚ := fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i
  let B_rat : Fin s' → Fin n → ℚ := fun j => ratB P (ι j)
  let L := SLC.Saturated.pencil A_rat B_rat
  let R₀ := SLC.Saturated.realQ (Rat.castHom ℝ) wa_w.K_rat wa_w.h_rat
  have hfib_P : ∀ t, SLC.Saturated.Fiber L (SLC.Saturated.genericRank L) P_sat.K P_sat.h (Rat.castHom ℝ) t :=
    fun t => by simpa [L, A_rat, B_rat] using P_sat.fiber t
  have hfs_eq : ∀ t, SLC.Saturated.feasibleSet R₀ t = SLC.Saturated.feasibleSet P_sat.R t :=
    fun t => feasibleSet_eq_of_fibers L wa_w.fib hfib_P t
  have hphi_eq : ∀ t, SLC.Saturated.phi R₀ (fun j => (ratC P (ι j) : ℝ)) t =
      SLC.Saturated.phi P_sat.R (fun j => (ratC P (ι j) : ℝ)) t := by
    intro t
    unfold SLC.Saturated.phi
    rw [hfs_eq t]
  have hmiss₀ : ¬ SLC.Saturated.Objective R₀ (fun j => (ratC P (ι j) : ℝ)) ranking := by
    cases ranking
    · change ¬ 0 < SLC.Saturated.phi R₀ (fun j => (ratC P (ι j) : ℝ)) (1 / 2)
      rw [hphi_eq (1 / 2)]
      exact hmiss
    · rintro ⟨y, hy, htend⟩
      exact hmiss ⟨y, hy, htend.congr (fun t => hphi_eq t)⟩
  cases ranking with
  | false => exact exists_short_reject_cert_false P ι hs' wa_w hmiss₀
  | true => exact exists_short_reject_cert_true P ι hs' wa_w hmiss₀

end Thm27EraseAndReject

section Thm27CompletenessAndExports

private theorem separator_transfer_of_fibers {n s' rk₁ rk₂ : ℕ}
    (L : Matrix (Fin n) (Fin s') ℚ[X])
    {K₁ : Matrix (Fin s') (Fin s') ℚ[X]} {h₁ : ℚ[X]}
    {K₂ : Matrix (Fin s') (Fin s') ℚ[X]} {h₂ : ℚ[X]}
    (fib₁ : ∀ t, SLC.Saturated.Fiber L rk₁ K₁ h₁ (Rat.castHom ℝ) t)
    (fib₂ : ∀ t, SLC.Saturated.Fiber L rk₂ K₂ h₂ (Rat.castHom ℝ) t)
    {t : ℝ} {w₀ : Fin s' → ℝ}
    (hsep : SLC.Saturated.Separator (K₁.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t)) w₀) :
    SLC.Saturated.Separator (K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t)) w₀ := by
  refine ⟨hsep.nonnegative, hsep.total, ?_⟩
  ext j
  change ((K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t))ᵀ *ᵥ w₀) j = 0
  have him2 : ∃ x, K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) *ᵥ x =
      K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) *ᵥ Pi.single j 1 := ⟨Pi.single j 1, rfl⟩
  obtain ⟨x, hx⟩ := ((fib₁ t).values _).mp (((fib₂ t).values _).mpr him2)
  have hdot : w₀ ⬝ᵥ (K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) *ᵥ Pi.single j 1) =
      w₀ ⬝ᵥ (K₁.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) *ᵥ x) := by rw [hx]
  have hl : w₀ ⬝ᵥ (K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) *ᵥ Pi.single j 1) =
      ((K₂.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t))ᵀ *ᵥ w₀) j := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]
  have hr : w₀ ⬝ᵥ (K₁.map (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsep.annihilate, zero_dotProduct]
  linarith

private structure TraceCertData {n r : ℕ} (P : Rows n r) (ranking : Bool)
    (s' : ℕ) (ι : Fin s' → Fin r) where
  k : ℕ
  hk : k ≤ s'
  sels : List (List ℕ)
  idxs : List ℕ
  wSteps : List Word
  wEndKind : Word
  wEnd : Word
  hsels_len : sels.length = k + 1
  hidxs_len : idxs.length = k
  hwSteps_len : wSteps.length = k
  hsels_hd : sels[0]'(by omega) = List.ofFn (fun j : Fin s' => (ι j).val)
  hsels_bounds : ∀ t (ht : t ≤ k),
    (sels[t]'(by rw [hsels_len]; omega)).length = s' - t ∧
    ∀ x ∈ sels[t]'(by rw [hsels_len]; omega), x < r
  hidxs_lt : ∀ t (ht : t < k), idxs[t]'(by rw [hidxs_len]; exact ht) < s' - t
  hsels_step : ∀ t (ht : t < k),
    encodeList unary (sels[t + 1]'(by rw [hsels_len]; omega)) =
      removeAtWord (unary (idxs[t]'(by rw [hidxs_len]; exact ht)))
        (unary (s' - (t + 1))) (encodeList unary (sels[t]'(by rw [hsels_len]; omega)))
  hwSteps_ok : ∀ t (ht : t < k),
    thm27EraseSingleOk
      (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
        (encodeList unary (sels[t]'(by rw [hsels_len]; omega))) (boolWord ranking))
      (unary n) (unary (s' - t)) (unary (idxs[t]'(by rw [hidxs_len]; exact ht)))
      (wSteps[t]'(by rw [hwSteps_len]; exact ht)) = [true]
  hwSteps_len_le : ∀ wStep ∈ wSteps,
    wStep.length ≤ thm27EraseStepBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length
  hend_kind_ok : wEndKind = [] ∨ wEndKind = [true]
  hend_ok :
    (!(if wEndKind.isEmpty then
        thm27FullEndOkWord
          (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
            (encodeList unary (sels[k]'(by rw [hsels_len]; omega))) (boolWord ranking))
          (unary n) (unary (s' - k)) wEnd
      else
        thm27RejectEndOkWord ranking (thd3 (encodePackedRows ⟨n, r, P⟩))
          (encodeList unary (sels[k]'(by rw [hsels_len]; omega)))
          (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
            (encodeList unary (sels[k]'(by rw [hsels_len]; omega))) (boolWord ranking))
          (unary n) (unary (s' - k)) wEnd).isEmpty) = true
  hwEnd_len : wEnd.length ≤
    thm27FullEndBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length +
      thm27RejectEndBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length

private theorem exists_short_trace_cert {n r : ℕ} (P : Rows n r) (ranking : Bool) :
    ∀ {s' : ℕ} (ι : Fin s' → Fin r) (_hs' : s' ≤ r)
      (tr : SLC.Quantitative24.DeletionTrace s'),
      tr.Valid (Rat.castHom ℝ) n ranking
        (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
        (fun j => ratB P (ι j)) (fun j => ratC P (ι j)) →
      tr.result = false →
      Nonempty (TraceCertData P ranking s' ι)
  | s', ι, hs', .stop .full, hvalid, _ => by
    cases hvalid with
    | full hbad =>
      obtain ⟨wEnd, hwEnd_ok, hwEnd_len⟩ := exists_short_full_cert P ranking ι hs' hbad
      refine ⟨{
        k := 0, hk := Nat.zero_le _
        sels := [List.ofFn (fun j : Fin s' => (ι j).val)]
        idxs := [], wSteps := [], wEndKind := [], wEnd := wEnd
        hsels_len := rfl, hidxs_len := rfl, hwSteps_len := rfl, hsels_hd := rfl
        hsels_bounds := fun t ht => by
          obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
          refine ⟨by simp, fun x hx => ?_⟩
          dsimp only [List.getElem_cons_zero] at hx
          rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (ι j).isLt
        hidxs_lt := fun t ht => by omega
        hsels_step := fun t ht => by omega
        hwSteps_ok := fun t ht => by omega
        hwSteps_len_le := fun _ hw => by simp at hw
        hend_kind_ok := Or.inl rfl
        hend_ok := by simpa using hwEnd_ok
        hwEnd_len := hwEnd_len.trans (Nat.le_add_right _ _) }⟩
  | s', ι, hs', .stop .reject, hvalid, _ => by
    cases hvalid with
    | reject P_sat hmiss =>
      by_cases hlt : SLC.Saturated.genericRank (SLC.Saturated.pencil
          (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
          (fun j => ratB P (ι j))) < s'
      · have hmiss' : ¬ SLC.Saturated.Objective P_sat.R (fun j => (ratC P (ι j) : ℝ)) ranking := by
          simpa [Function.comp_def] using hmiss
        obtain ⟨wEnd, hwEnd_ok, hwEnd_len⟩ := exists_short_reject_cert P ranking ι hs' hlt P_sat hmiss'
        refine ⟨{
          k := 0, hk := Nat.zero_le _
          sels := [List.ofFn (fun j : Fin s' => (ι j).val)]
          idxs := [], wSteps := [], wEndKind := [true], wEnd := wEnd
          hsels_len := rfl, hidxs_len := rfl, hwSteps_len := rfl, hsels_hd := rfl
          hsels_bounds := fun t ht => by
            obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
            refine ⟨by simp, fun x hx => ?_⟩
            dsimp only [List.getElem_cons_zero] at hx
            rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (ι j).isLt
          hidxs_lt := fun t ht => by omega
          hsels_step := fun t ht => by omega
          hwSteps_ok := fun t ht => by omega
          hwSteps_len_le := fun _ hw => by simp at hw
          hend_kind_ok := Or.inr rfl
          hend_ok := by simpa using hwEnd_ok
          hwEnd_len := hwEnd_len.trans (Nat.le_add_left _ _) }⟩
      · have hbad : s' ≤ SLC.Saturated.genericRank (SLC.Saturated.pencil
            (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
            (fun j => ratB P (ι j))) := le_of_not_gt hlt
        obtain ⟨wEnd, hwEnd_ok, hwEnd_len⟩ := exists_short_full_cert P ranking ι hs' hbad
        refine ⟨{
          k := 0, hk := Nat.zero_le _
          sels := [List.ofFn (fun j : Fin s' => (ι j).val)]
          idxs := [], wSteps := [], wEndKind := [], wEnd := wEnd
          hsels_len := rfl, hidxs_len := rfl, hwSteps_len := rfl, hsels_hd := rfl
          hsels_bounds := fun t ht => by
            obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
            refine ⟨by simp, fun x hx => ?_⟩
            dsimp only [List.getElem_cons_zero] at hx
            rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (ι j).isLt
          hidxs_lt := fun t ht => by omega
          hsels_step := fun t ht => by omega
          hwSteps_ok := fun t ht => by omega
          hwSteps_len_le := fun _ hw => by simp at hw
          hend_kind_ok := Or.inl rfl
          hend_ok := by simpa using hwEnd_ok
          hwEnd_len := hwEnd_len.trans (Nat.le_add_right _ _) }⟩
  | _, _, _, .stop .accept, _, hres => by simp [SLC.Quantitative24.DeletionTrace.result] at hres
  | s + 1, ι, hs1, .erase idx next, hvalid, hres => by
    cases hvalid with
    | erase P_sat _ step hnext =>
      by_cases hlt : SLC.Saturated.genericRank (SLC.Saturated.pencil
          (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
          (fun j => ratB P (ι j))) < s + 1
      · have hnext' : next.Valid (Rat.castHom ℝ) n ranking
            (fun j i => if ranking then ratA P (ι (idx.succAbove j)) i + ratB P (ι (idx.succAbove j)) i
              else ratA P (ι (idx.succAbove j)) i)
            (fun j => ratB P (ι (idx.succAbove j)))
            (fun j => ratC P (ι (idx.succAbove j))) := by
          simpa only [Function.comp_def] using hnext
        obtain ⟨ih⟩ := exists_short_trace_cert P ranking (ι ∘ idx.succAbove) (by omega) next hnext'
          (by simpa [SLC.Quantitative24.DeletionTrace.result] using hres)
        obtain ⟨wa_w⟩ := exists_short_acts_cert P ranking ι hs1 hlt
        obtain ⟨t₀, ht₀, w₀, hsep_P, hw₀_pos⟩ := step
        let A_rat : Fin (s + 1) → Fin n → ℚ := fun j i =>
          if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i
        let B_rat : Fin (s + 1) → Fin n → ℚ := fun j => ratB P (ι j)
        let L := SLC.Saturated.pencil A_rat B_rat
        have hfib_P : ∀ t, SLC.Saturated.Fiber L (SLC.Saturated.genericRank L) P_sat.K P_sat.h (Rat.castHom ℝ) t :=
          fun t => by simpa [L, A_rat, B_rat] using P_sat.fiber t
        have hsep_wa := separator_transfer_of_fibers L hfib_P wa_w.fib hsep_P
        obtain ⟨wStep, hwStep_ok, hwStep_len⟩ := exists_short_erase_cert P ranking ι hs1 wa_w ht₀ hsep_wa hw₀_pos
        have hwStep_eq : thm27EraseSingleOk
            (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
              (encodeList unary (List.ofFn fun j : Fin (s + 1) => (ι j).val)) (boolWord ranking))
            (unary n) (unary (s + 1)) (unary idx.val) wStep = [true] := by
          unfold thm27EraseSingleOk at hwStep_ok ⊢
          dsimp only at hwStep_ok ⊢
          split_ifs at hwStep_ok with hc1 hc2
          · rw [if_pos hc1, if_pos hc2]
          · simp at hwStep_ok
          · simp at hwStep_ok
        refine ⟨{
          k := ih.k + 1
          hk := Nat.succ_le_succ ih.hk
          sels := (List.ofFn (fun j : Fin (s + 1) => (ι j).val)) :: ih.sels
          idxs := idx.val :: ih.idxs
          wSteps := wStep :: ih.wSteps
          wEndKind := ih.wEndKind
          wEnd := ih.wEnd
          hsels_len := by simp [ih.hsels_len]
          hidxs_len := by simp [ih.hidxs_len]
          hwSteps_len := by simp [ih.hwSteps_len]
          hsels_hd := rfl
          hsels_bounds := fun t ht => by
            cases t with
            | zero =>
              refine ⟨by simp, fun x hx => ?_⟩
              dsimp only [List.getElem_cons_zero] at hx
              rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (ι j).isLt
            | succ t =>
              simpa using ih.hsels_bounds t (Nat.le_of_succ_le_succ ht)
          hidxs_lt := fun t ht => by
            cases t with
            | zero => simpa using idx.isLt
            | succ t => simpa using ih.hidxs_lt t (Nat.lt_of_succ_lt_succ ht)
          hsels_step := fun t ht => by
            cases t with
            | zero =>
              change encodeList unary (ih.sels[0]'(by rw [ih.hsels_len]; omega)) =
                removeAtWord (unary idx.val) (unary s)
                  (encodeList unary (List.ofFn fun j : Fin (s + 1) => (ι j).val))
              rw [ih.hsels_hd, removeAtWord_encodeList unary idx _ (by simp)]
              congr 1; apply List.ext_getElem
              · simp
              · intro i hi _; rw [List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]; rfl
            | succ t =>
              simpa [show s + 1 - (t + 1 + 1) = s - (t + 1) by omega] using
                ih.hsels_step t (Nat.lt_of_succ_lt_succ ht)
          hwSteps_ok := fun t ht => by
            cases t with
            | zero => simpa using hwStep_eq
            | succ t =>
              simpa [show s + 1 - (t + 1) = s - t by omega] using
                ih.hwSteps_ok t (Nat.lt_of_succ_lt_succ ht)
          hwSteps_len_le := fun w' hw' => by
            rcases List.mem_cons.mp hw' with rfl | hmem
            · exact hwStep_len
            · exact ih.hwSteps_len_le w' hmem
          hend_kind_ok := ih.hend_kind_ok
          hend_ok := by
            simpa [show s + 1 - (ih.k + 1) = s - ih.k by omega] using ih.hend_ok
          hwEnd_len := ih.hwEnd_len }⟩
      · have hbad : s + 1 ≤ SLC.Saturated.genericRank (SLC.Saturated.pencil
            (fun j i => if ranking then ratA P (ι j) i + ratB P (ι j) i else ratA P (ι j) i)
            (fun j => ratB P (ι j))) := le_of_not_gt hlt
        obtain ⟨wEnd, hwEnd_ok, hwEnd_len⟩ := exists_short_full_cert P ranking ι hs1 hbad
        refine ⟨{
          k := 0, hk := Nat.zero_le _
          sels := [List.ofFn (fun j : Fin (s + 1) => (ι j).val)]
          idxs := [], wSteps := [], wEndKind := [], wEnd := wEnd
          hsels_len := rfl, hidxs_len := rfl, hwSteps_len := rfl, hsels_hd := rfl
          hsels_bounds := fun t ht => by
            obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
            refine ⟨by simp, fun x hx => ?_⟩
            dsimp only [List.getElem_cons_zero] at hx
            rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (ι j).isLt
          hidxs_lt := fun t ht => by omega
          hsels_step := fun t ht => by omega
          hwSteps_ok := fun t ht => by omega
          hwSteps_len_le := fun _ hw => by simp at hw
          hend_kind_ok := Or.inl rfl
          hend_ok := by simpa using hwEnd_ok
          hwEnd_len := hwEnd_len.trans (Nat.le_add_right _ _) }⟩

noncomputable def thm27CertBitsPoly : Polynomial ℕ :=
  let L := Polynomial.X
  let wSelsB := (L + Polynomial.C 1) * (Polynomial.C 2 * (L * (Polynomial.C 2 * L + Polynomial.C 2)) + Polynomial.C 2)
  let wIdxsB := L * (Polynomial.C 2 * L + Polynomial.C 2)
  let wStepsB := L * (Polynomial.C 2 * thm27EraseStepBitsPoly + Polynomial.C 2)
  let wEndB := thm27FullEndBitsPoly + thm27RejectEndBitsPoly
  Polynomial.C 4 + Polynomial.C 8 * wSelsB + Polynomial.C 8 * wIdxsB + Polynomial.C 2 * wStepsB + wEndB + Polynomial.C 32

theorem thm27CertOkWord_complete (ranking : Bool) (x : Word)
    (hco : co (fieldTestRatLang ranking) x) :
    ∃ w : Word, w.length ≤ thm27CertBitsPoly.eval x.length ∧
      (!(thm27CertOkWord ranking (pair x w)).isEmpty) = true := by
  cases hx : decodePackedRows x with
  | none =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    have hnot : (isValidPackedRowsWord x).isEmpty = true := by
      cases h0 : (isValidPackedRowsWord x).isEmpty
      · exfalso
        obtain ⟨n, r, P, hdec⟩ := (isValidPackedRowsWord_iff_exists x).mp (by simp [h0])
        rw [(decodePackedRows_eq_some_iff x ⟨n, r, P⟩).mpr hdec] at hx
        simp at hx
      · rfl
    unfold thm27CertOkWord
    simp [fst_pair, hnot]
  | some X =>
    rcases X with ⟨n, r, P⟩
    have hx_eq : x = encodePackedRows ⟨n, r, P⟩ := (decodePackedRows_eq_some_iff x ⟨n, r, P⟩).mp hx
    subst hx_eq
    set wlen := (encodePackedRows ⟨n, r, P⟩).length
    have hconv := encodePackedRows_converse_bounds P
    have hr_w : r ≤ wlen := hconv.2.1
    have hnot_test : ¬ SLC.Saturated.Test (ratA P) (ratB P) (ratC P) ranking := by
      rw [mem_co] at hco
      intro htest
      exact hco ⟨n, r, P, decodePackedRows_encodePackedRows n r P, htest⟩
    obtain ⟨tr, hvalid, _, _, hrat_iff, _⟩ :=
      SLC.Quantitative24.DeletionTrace.theorem27_deletion_trace_rat P ranking
    have hres : tr.result = false := by
      cases htr : tr.result
      · rfl
      · exact False.elim (hnot_test (hrat_iff.mpr htr))
    have hvalid' : tr.Valid (Rat.castHom ℝ) n ranking
        (fun j i => if ranking then ratA P j i + ratB P j i else ratA P j i)
        (fun j => ratB P j) (fun j => ratC P j) := by
      convert hvalid using 1
      cases ranking <;> rfl
    obtain ⟨cert⟩ := exists_short_trace_cert P ranking id (le_refl r) tr hvalid' hres
    let wSels := encodeList (encodeList unary) cert.sels
    let wIdxs := encodeList unary cert.idxs
    let wSteps := encodeList id cert.wSteps
    let w := pair (pair cert.wEndKind (pair wSels wIdxs)) (pair wSteps cert.wEnd)
    have hid := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
    have hsels_ok : (!(selChainOkWord (unary r) wSels wIdxs).isEmpty) = true := by
      unfold selChainOkWord
      have h1 : (!(isValidUnaryWord (unary r)).isEmpty) = true :=
        (isValidUnaryWord_eq_true_iff _).mpr (by simp)
      have h2 : (!(isValidListWord (isValidListWord isValidUnaryWord) wSels).isEmpty) = true :=
        (isValidListWord_eq_true_iff _ _).mpr ⟨cert.sels.map (encodeList unary),
          encodeList_eq_encodeList_id _ _, fun sw hsw => by
            rw [List.mem_map] at hsw; obtain ⟨js, _, rfl⟩ := hsw
            exact (isValidListWord_eq_true_iff _ _).mpr ⟨js.map unary,
              encodeList_eq_encodeList_id _ _, fun u hu => by
                rw [List.mem_map] at hu; obtain ⟨j, _, rfl⟩ := hu
                exact (isValidUnaryWord_eq_true_iff _).mpr (by simp)⟩⟩
      have h3 : (!(isValidListWord isValidUnaryWord wIdxs).isEmpty) = true :=
        (isValidListWord_eq_true_iff _ _).mpr ⟨cert.idxs.map unary,
          encodeList_eq_encodeList_id _ _, fun u hu => by
            rw [List.mem_map] at hu; obtain ⟨j, _, rfl⟩ := hu
            exact (isValidUnaryWord_eq_true_iff _).mpr (by simp)⟩
      have huk : listLengthUnaryWord wIdxs = unary cert.k := by
        dsimp [wIdxs]
        rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, cert.hidxs_len]
      have hc1 : (unaryLtWord (unary r) (unary cert.k)).isEmpty = true := by
        rw [unaryLtWord_unary]
        simp [boolWord, Nat.not_lt.mpr cert.hk]
      have hc2 : (listLengthUnaryWord wSels == true :: unary cert.k) = true := by
        dsimp [wSels]
        rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
          cert.hsels_len, beq_iff_eq]
        rfl
      have hc3 : (listGetWord [] wSels == ofFnUnaryWord (fun x => x) (unary r)) = true := by
        dsimp [wSels]
        rw [encodeList_eq_encodeList_id, show ([] : Word) = unary 0 from rfl,
          listGetWord_encodeList _ _ (by simp [cert.hsels_len]), List.getElem_map,
          cert.hsels_hd, ofFnUnaryWord_eq, beq_iff_eq, encodeList_eq_encodeList_id unary]
        congr 1
        apply List.ext_getElem <;> simp
      have hcks : ofFnUnaryWithWord
            (fun p => boolWord (!(isValidUnaryWord (listGetWord (sndWord p) (sndWord (fst p)))).isEmpty &&
              !(unaryLtWord (listGetWord (sndWord p) (sndWord (fst p)))
                (unarySubWord (fst (fst (fst p))) (sndWord p))).isEmpty &&
              (listGetWord (true :: sndWord p) (sndWord (fst (fst p))) ==
                removeAtWord (listGetWord (sndWord p) (sndWord (fst p)))
                  (unarySubWord (fst (fst (fst p))) (true :: sndWord p))
                  (listGetWord (sndWord p) (sndWord (fst (fst p)))))))
            (unary cert.k) (pair (pair (unary r) wSels) wIdxs) =
          ofFnUnaryWord (fun _ => [true]) (unary cert.k) := by
        rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro t _
        dsimp only [wSels, wIdxs]
        simp only [fst_pair, sndWord_pair]
        rw [show (true :: unary t.val) = unary (t.val + 1) from List.replicate_succ.symm,
          unarySubWord_unary, unarySubWord_unary,
          encodeList_eq_encodeList_id (encodeList unary) cert.sels,
          listGetWord_encodeList (t.val + 1) _ (by simp [cert.hsels_len]), List.getElem_map,
          listGetWord_encodeList t.val _ (by simp [cert.hsels_len]), List.getElem_map,
          encodeList_eq_encodeList_id unary cert.idxs,
          listGetWord_encodeList t.val _ (by simp [cert.hidxs_len]), List.getElem_map]
        have hiu_v : (!(isValidUnaryWord (unary (cert.idxs[t.val]'(by rw [cert.hidxs_len]; exact t.isLt)))).isEmpty) = true :=
          (isValidUnaryWord_eq_true_iff _).mpr (by simp)
        have hlt_v : (!(unaryLtWord (unary (cert.idxs[t.val]'(by rw [cert.hidxs_len]; exact t.isLt)))
            (unary (r - t.val))).isEmpty) = true := by
          rw [unaryLtWord_unary, not_isEmpty_boolWord, decide_eq_true_eq]
          exact cert.hidxs_lt t.val t.isLt
        have hrem_v : encodeList unary (cert.sels[t.val + 1]'(by rw [cert.hsels_len]; omega)) =
            removeAtWord (unary (cert.idxs[t.val]'(by rw [cert.hidxs_len]; exact t.isLt)))
              (unary (r - (t.val + 1)))
              (encodeList unary (cert.sels[t.val]'(by rw [cert.hsels_len]; omega))) :=
          cert.hsels_step t.val t.isLt
        simp only [hiu_v, hlt_v, Bool.and_true, beq_iff_eq.mpr hrem_v, boolWord_true]
      rw [if_pos (by simp [h1, h2, h3]), huk, if_pos (by simp [hc1, hc2, hc3])]
      change (!(boolWord (ofFnUnaryWithWord
          (fun p => boolWord (!(isValidUnaryWord (listGetWord (sndWord p) (sndWord (fst p)))).isEmpty &&
            !(unaryLtWord (listGetWord (sndWord p) (sndWord (fst p)))
              (unarySubWord (fst (fst (fst p))) (sndWord p))).isEmpty &&
            (listGetWord (true :: sndWord p) (sndWord (fst (fst p))) ==
              removeAtWord (listGetWord (sndWord p) (sndWord (fst p)))
                (unarySubWord (fst (fst (fst p))) (true :: sndWord p))
                (listGetWord (sndWord p) (sndWord (fst (fst p)))))))
          (unary cert.k) (pair (pair (unary r) wSels) wIdxs) ==
        ofFnUnaryWord (fun _ => [true]) (unary cert.k))).isEmpty) = true
      rw [not_isEmpty_boolWord, beq_iff_eq]
      exact hcks
    have hok : (!(thm27CertOkWord ranking (pair (encodePackedRows ⟨n, r, P⟩) w)).isEmpty) = true := by
      unfold thm27CertOkWord
      dsimp only
      have hv_x : (!(isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
        (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
      have hnot_emp : (isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty = false := by
        cases h0 : (isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty <;> simp_all
      rw [fst_pair, sndWord_pair, hnot_emp, if_neg (by decide)]
      have huN_eq : fst (encodePackedRows ⟨n, r, P⟩) = unary n := by unfold encodePackedRows; rw [fst_pair]
      have huR_eq : fst (sndWord (encodePackedRows ⟨n, r, P⟩)) = unary r := by
        unfold encodePackedRows; rw [sndWord_pair, fst_pair]
      rw [huN_eq, huR_eq, fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        fst_pair, sndWord_pair]
      have huk : listLengthUnaryWord wIdxs = unary cert.k := by
        dsimp [wIdxs]
        rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, cert.hidxs_len]
      have hsteps_v : (!(isValidListWord (fun _ => [true]) wSteps).isEmpty) = true :=
        (isValidListWord_eq_true_iff _ _).mpr ⟨cert.wSteps, rfl, fun _ _ => rfl⟩
      have hsteps_len : (listLengthUnaryWord wSteps == listLengthUnaryWord wIdxs) = true := by
        have h1 : listLengthUnaryWord wSteps = unary cert.k := by
          dsimp [wSteps]; rw [listLengthUnaryWord_encodeList, cert.hwSteps_len]
        rw [h1, huk, beq_self_eq_true]
      have hkind : ((cert.wEndKind == []) || (cert.wEndKind == [true])) = true := by
        rcases cert.hend_kind_ok with hk0 | hk0 <;> simp [hk0]
      rw [if_pos (by simp only [Bool.and_eq_true, hsels_ok, hsteps_v, hsteps_len, hkind, and_self]), huk]
      have hsteps_all : ofFnUnaryWithWord (thm27EraseStepCand ranking) (unary cert.k)
          (pair (pair (pair (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)) (pair (unary r) wSels))
            (pair wIdxs wSteps)) = ofFnUnaryWord (fun _ => [true]) (unary cert.k) := by
        rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro t _
        rw [thm27EraseStepCand_eq_singleOk]
        simp only [fst_pair, sndWord_pair]
        rw [unarySubWord_unary,
          show wSels = encodeList (encodeList unary) cert.sels from rfl,
          encodeList_eq_encodeList_id (encodeList unary) cert.sels,
          listGetWord_encodeList t.val _ (by simp [cert.hsels_len]), List.getElem_map,
          show wIdxs = encodeList unary cert.idxs from rfl,
          encodeList_eq_encodeList_id unary cert.idxs,
          listGetWord_encodeList t.val _ (by simp [cert.hidxs_len]), List.getElem_map,
          show wSteps = encodeList id cert.wSteps from rfl,
          listGetWord_encodeList t.val _ (by simp [cert.hwSteps_len])]
        exact cert.hwSteps_ok t.val t.isLt
      have hend_eq : (!(if cert.wEndKind.isEmpty then
          thm27FullEndOkWord (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
            (listGetWord (unary cert.k) wSels) (boolWord ranking)) (unary n)
            (unarySubWord (unary r) (unary cert.k)) cert.wEnd
        else
          thm27RejectEndOkWord ranking (thd3 (encodePackedRows ⟨n, r, P⟩))
            (listGetWord (unary cert.k) wSels)
            (pencilSubMatWord (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary n)
              (listGetWord (unary cert.k) wSels) (boolWord ranking))
            (unary n) (unarySubWord (unary r) (unary cert.k)) cert.wEnd).isEmpty) = true := by
        rw [unarySubWord_unary,
          show wSels = encodeList (encodeList unary) cert.sels from rfl,
          encodeList_eq_encodeList_id (encodeList unary) cert.sels,
          listGetWord_encodeList _ _ (by simp [cert.hsels_len]), List.getElem_map]
        exact cert.hend_ok
      simp only [List.isEmpty_iff] at hend_eq
      rw [if_pos (by simp [hsteps_all, hend_eq])]
      rfl
    have hw_len : w.length ≤ thm27CertBitsPoly.eval wlen := by
      have hkind_len : cert.wEndKind.length ≤ 1 := by
        rcases cert.hend_kind_ok with hk0 | hk0 <;> simp [hk0]
      have hsels_len_b : wSels.length ≤
          (wlen + 1) * (2 * (wlen * (2 * wlen + 2)) + 2) := by
        have hmem_s : ∀ s ∈ cert.sels, (encodeList unary s).length ≤ wlen * (2 * wlen + 2) := by
          intro s hs
          rw [List.mem_iff_getElem] at hs
          obtain ⟨t, ht_len, rfl⟩ := hs
          have ht_le : t ≤ cert.k := by rw [cert.hsels_len] at ht_len; omega
          obtain ⟨hsl, hsb⟩ := cert.hsels_bounds t ht_le
          have hent : ∀ u ∈ (cert.sels[t]'ht_len).map unary, u.length ≤ wlen := by
            intro u hu
            rw [List.mem_map] at hu; obtain ⟨j, hj, rfl⟩ := hu
            rw [length_unary]
            exact (hsb j hj).le.trans hr_w
          have hl := Decision.length_encodeList_le (enc := id) hent
          rw [← encodeList_eq_encodeList_id unary, List.length_map] at hl
          have hs_w : (cert.sels[t]'ht_len).length ≤ wlen := by rw [hsl]; omega
          exact hl.trans (Nat.mul_le_mul_right _ hs_w)
        have hl := Decision.length_encodeList_le (enc := id) (xs := cert.sels.map (encodeList unary))
          (fun w' hw' => by rw [List.mem_map] at hw'; obtain ⟨s, hs, rfl⟩ := hw'; exact hmem_s s hs)
        rw [← encodeList_eq_encodeList_id (encodeList unary), List.length_map, cert.hsels_len] at hl
        exact hl.trans (Nat.mul_le_mul_right _ (by have := cert.hk; omega))
      have hidxs_len_b : wIdxs.length ≤ wlen * (2 * wlen + 2) := by
        have hent : ∀ u ∈ cert.idxs.map unary, u.length ≤ wlen := by
          intro u hu
          rw [List.mem_map] at hu; obtain ⟨j, hj, rfl⟩ := hu
          rw [List.mem_iff_getElem] at hj
          obtain ⟨t, ht_len, rfl⟩ := hj
          have ht_lt : t < cert.k := by rw [cert.hidxs_len] at ht_len; exact ht_len
          rw [length_unary]
          exact ((cert.hidxs_lt t ht_lt).le.trans (Nat.sub_le _ _)).trans hr_w
        have hl := Decision.length_encodeList_le (enc := id) hent
        rw [← encodeList_eq_encodeList_id unary, List.length_map, cert.hidxs_len] at hl
        have hk_w : cert.k ≤ wlen := cert.hk.trans hr_w
        exact hl.trans (Nat.mul_le_mul_right _ hk_w)
      have hwSteps_len_b : wSteps.length ≤ wlen * (2 * thm27EraseStepBitsPoly.eval wlen + 2) := by
        have hl := Decision.length_encodeList_le (enc := id) cert.hwSteps_len_le
        rw [cert.hwSteps_len] at hl
        have hk_w : cert.k ≤ wlen := cert.hk.trans hr_w
        exact hl.trans (Nat.mul_le_mul_right _ hk_w)
      have hpair_len : w.length ≤
          4 * cert.wEndKind.length + 8 * wSels.length + 8 * wIdxs.length +
          2 * wSteps.length + cert.wEnd.length + 32 := by
        dsimp [w]
        simp only [length_pair]
        omega
      have hEnd_b : cert.wEnd.length ≤
          thm27FullEndBitsPoly.eval wlen + thm27RejectEndBitsPoly.eval wlen := cert.hwEnd_len
      simp only [thm27CertBitsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
    exact ⟨w, hw_len, hok⟩

theorem fieldTestRatLang_inCoNP (ranking : Bool) :
    InCoNP Turing.turingCostModel (fieldTestRatLang ranking) :=
  inCoNP_of_polyTimeVerifier
    (V := fun z => !(thm27CertOkWord ranking z).isEmpty) (q := thm27CertBitsPoly)
    (by
      refine tmpoly_congr (fun z => ?_)
        (RegDSL.regDSL_kit.ite
          (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
            (polyTime_thm27CertOk RegDSL.regDSL_kit ranking))
          (RegDSL.regDSL_kit.const []) (RegDSL.regDSL_kit.const [true]))
      cases (thm27CertOkWord ranking z).isEmpty <;> rfl)
    fun x => ⟨fun hco => thm27CertOkWord_complete ranking x hco,
      fun ⟨_, _, hok⟩ => thm27CertOkWord_sound hok⟩

theorem fieldFiniteDepthRatLang_inCoNP :
    InCoNP Turing.turingCostModel fieldFiniteDepthRatLang := by
  rw [← fieldTestRatLang_true]
  exact fieldTestRatLang_inCoNP true

theorem fieldFiniteDepthRealLang_inCoNP :
    InCoNP Turing.turingCostModel fieldFiniteDepthRealLang := by
  rw [← fieldFiniteDepthRatLang_eq_real]
  exact fieldFiniteDepthRatLang_inCoNP

theorem fieldFiniteTimeRatLang_inCoNP :
    InCoNP Turing.turingCostModel fieldFiniteTimeRatLang := by
  rw [← fieldTestRatLang_false]
  exact fieldTestRatLang_inCoNP false

theorem fieldFiniteTimeRealLang_inCoNP :
    InCoNP Turing.turingCostModel fieldFiniteTimeRealLang := by
  rw [← fieldFiniteTimeRatLang_eq_real]
  exact fieldFiniteTimeRatLang_inCoNP

theorem ratCoverLang_inCoNP : InCoNP Turing.turingCostModel ratCoverLang := by
  rw [prop21_domain_equiv.2.2.1]
  exact fieldFiniteDepthRatLang_inCoNP

theorem realCoverLang_inCoNP : InCoNP Turing.turingCostModel realCoverLang := by
  rw [← prop21_domain_equiv.1]
  exact ratCoverLang_inCoNP

theorem ratDTILang_inCoNP : InCoNP Turing.turingCostModel ratDTILang := by
  rw [prop21_domain_equiv.2.2.2]
  exact fieldFiniteDepthRatLang_inCoNP

theorem realDTILang_inCoNP : InCoNP Turing.turingCostModel realDTILang := by
  rw [← prop21_domain_equiv.2.1]
  exact ratDTILang_inCoNP

theorem ratTermLang_inCoNP : InCoNP Turing.turingCostModel SLC.Master.ratTermLang := by
  simpa [InCoNP, SLC.Master.ratTermLang, co_co] using ratNontermLang_inNP

theorem realTermLang_inCoNP : InCoNP Turing.turingCostModel SLC.Master.realTermLang := by
  simpa [InCoNP, SLC.Master.realTermLang, co_co] using realNontermLang_inNP

theorem ratTermInfDepthLang_inDP : InDP Turing.turingCostModel SLC.Master.ratTermInfDepthLang :=
  SLC.Master.ratTermInfDepthLang_inDP Turing.turingCostModel ratNontermLang_inNP fieldFiniteDepthRatLang_inCoNP

theorem realTermInfDepthLang_inDP : InDP Turing.turingCostModel SLC.Master.realTermInfDepthLang :=
  SLC.Master.realTermInfDepthLang_inDP Turing.turingCostModel realNontermLang_inNP fieldFiniteDepthRealLang_inCoNP

end Thm27CompletenessAndExports

section Chunk3C_CoNPAndDP

/-! ## Section 3C: `levelLang` (`C₁, C₂, C₃, C₅`), `diffLang` (`#39`), Theorem 31 (`#31`), and Corollary 41 (`#41`) -/

private def zeroRows11 : Rows 1 1 where
  lhs := 0
  rhs := fun _ => 0

private theorem zeroRows11_nonterm_real : Nontermination (SLC.Separations.Over ℝ zeroRows11) := by
  refine ⟨0, fun _ => 0, rfl, fun _ i => ?_⟩
  simp [SLC.Separations.Over, zeroRows11]

private theorem zeroRows11_nonterm_grid : ∃ q : ℕ, 0 < q ∧ Nontermination (SLC.Grid.OnGrid zeroRows11 q) := by
  refine ⟨1, one_pos, 0, fun _ => 0, rfl, fun _ i => ?_⟩
  simp [SLC.Grid.OnGrid, zeroRows11]

private theorem polyReducible_of_tmpoly {A B : Lang} (g : Word → Word) (hg : TMPolyTime g)
    (hcorr : ∀ x, A x ↔ B (g x)) : PolyReducible Turing.turingCostModel A B := by
  obtain ⟨p, t, ht, hp⟩ := Turing.computes_of_polyTime hg
  exact ⟨g, p, t, ht, hp, hcorr⟩

private theorem not_isEmpty_ite_boolWord (b : Bool) :
    (!(if b = true then ([true] : Word) else []).isEmpty) = b := by
  cases b <;> rfl

private theorem isPair2_iff (w : Word) : isPair2 w = true ↔ ∃ a b, w = pair a b := by
  unfold isPair2
  constructor
  · intro h
    cases hu : unpair w with
    | none => simp [hu] at h
    | some p => exact ⟨p.1, p.2, pair_of_unpair hu⟩
  · rintro ⟨a, b, rfl⟩
    simp [unpair_pair]

theorem levelLang_zero_inCoNP :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang 0) := by
  rw [SLC.Complexity.Separations.levelLang_zero_eq]
  exact fieldFiniteTimeRatLang_inCoNP

theorem levelLang_one_inCoNP :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang 1) := by
  rw [SLC.Complexity.Separations.levelLang_one_eq]
  exact fieldFiniteDepthRatLang_inCoNP

theorem realTerminationLang_inCoNP :
    InCoNP Turing.turingCostModel SLC.Complexity.Separations.realTerminationLang := by
  let fallback := encodePackedRows ⟨1, 1, zeroRows11⟩
  let g : Word → Word := fun w => if (isValidPackedRowsWord w).isEmpty then fallback else w
  have hg : TMPolyTime g := by
    refine tmpoly_congr (fun w => ?_)
      (RegDSL.regDSL_kit.ite (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
          (polyTime_isValidPackedRows RegDSL.regDSL_kit RegDSL.regDSL_kit.id))
        (RegDSL.regDSL_kit.const fallback) RegDSL.regDSL_kit.id)
    dsimp only [g]
    rw [not_isEmpty_ite_boolWord]
  have hred : PolyReducible Turing.turingCostModel
      (co SLC.Complexity.Separations.realTerminationLang) SLC.Master.realNontermLang := by
    refine polyReducible_of_tmpoly g hg fun w => ?_
    rw [mem_co]
    dsimp only [g]
    cases hdec : decodePackedRows w with
    | none =>
      have hemp : (isValidPackedRowsWord w).isEmpty = true := by
        cases h0 : (isValidPackedRowsWord w).isEmpty
        · have hs := (isValidPackedRowsWord_eq_true_iff w).mp (by simp [h0])
          rw [hdec] at hs; simp at hs
        · rfl
      rw [if_pos hemp]
      constructor
      · intro _; exact ⟨1, 1, zeroRows11, decodePackedRows_encodePackedRows 1 1 zeroRows11, zeroRows11_nonterm_real⟩
      · rintro _ ⟨n, r, P, hbad, _⟩; rw [hdec] at hbad; simp at hbad
    | some X =>
      rcases X with ⟨n, r, P⟩
      have hne : (isValidPackedRowsWord w).isEmpty = false := by
        have ht := (isValidPackedRowsWord_eq_true_iff w).mpr (by rw [hdec]; rfl)
        cases h0 : (isValidPackedRowsWord w).isEmpty <;> simp_all
      rw [if_neg (by simp [hne])]
      simp only [SLC.Complexity.Separations.realTerminationLang, SLC.Master.realNontermLang]
      constructor
      · intro hnot
        refine ⟨n, r, P, hdec, ?_⟩
        by_contra hnt
        exact hnot ⟨n, r, P, hdec, hnt⟩
      · rintro ⟨n', r', P', hdec', hnt⟩ ⟨n'', r'', P'', hdec'', hnot⟩
        rw [hdec] at hdec' hdec''
        cases Option.some.inj hdec'
        cases Option.some.inj hdec''
        exact hnot hnt
  exact inNP_of_reducible Turing.turingCostModel hred realNontermLang_inNP

theorem levelLang_two_inCoNP :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang 2) := by
  rw [SLC.Complexity.Separations.levelLang_two_eq]
  exact realTerminationLang_inCoNP

theorem gridTerminationLang_inCoNP :
    InCoNP Turing.turingCostModel SLC.Complexity.Separations.gridTerminationLang := by
  let fallback := encodePackedRows ⟨1, 1, zeroRows11⟩
  let g : Word → Word := fun w => if (isValidPackedRowsWord w).isEmpty then fallback else w
  have hg : TMPolyTime g := by
    refine tmpoly_congr (fun w => ?_)
      (RegDSL.regDSL_kit.ite (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
          (polyTime_isValidPackedRows RegDSL.regDSL_kit RegDSL.regDSL_kit.id))
        (RegDSL.regDSL_kit.const fallback) RegDSL.regDSL_kit.id)
    dsimp only [g]
    rw [not_isEmpty_ite_boolWord]
  have hred : PolyReducible Turing.turingCostModel
      (co SLC.Complexity.Separations.gridTerminationLang)
      SLC.Routes.ConjugateCertificate.fieldNontermGridLang := by
    refine polyReducible_of_tmpoly g hg fun w => ?_
    rw [mem_co]
    dsimp only [g]
    cases hdec : decodePackedRows w with
    | none =>
      have hemp : (isValidPackedRowsWord w).isEmpty = true := by
        cases h0 : (isValidPackedRowsWord w).isEmpty
        · have hs := (isValidPackedRowsWord_eq_true_iff w).mp (by simp [h0])
          rw [hdec] at hs; simp at hs
        · rfl
      rw [if_pos hemp]
      constructor
      · intro _
        exact ⟨1, 1, zeroRows11, decodePackedRows_encodePackedRows 1 1 zeroRows11, zeroRows11_nonterm_grid⟩
      · rintro _ ⟨n, r, P, hbad, _⟩; rw [hdec] at hbad; simp at hbad
    | some X =>
      rcases X with ⟨n, r, P⟩
      have hne : (isValidPackedRowsWord w).isEmpty = false := by
        have ht := (isValidPackedRowsWord_eq_true_iff w).mpr (by rw [hdec]; rfl)
        cases h0 : (isValidPackedRowsWord w).isEmpty <;> simp_all
      rw [if_neg (by simp [hne])]
      simp only [SLC.Complexity.Separations.gridTerminationLang,
        SLC.Routes.ConjugateCertificate.fieldNontermGridLang]
      constructor
      · intro hnot
        refine ⟨n, r, P, hdec, ?_⟩
        by_contra hgrid
        push Not at hgrid
        exact hnot ⟨n, r, P, hdec, hgrid⟩
      · rintro ⟨n', r', P', hdec', hnt⟩ ⟨n'', r'', P'', hdec'', hnot⟩
        rw [hdec] at hdec' hdec''
        cases Option.some.inj hdec'
        cases Option.some.inj hdec''
        obtain ⟨q, hq, hqnt⟩ := hnt
        exact hnot q hq hqnt
  exact inNP_of_reducible Turing.turingCostModel hred fieldNontermGridLang_inNP

theorem levelLang_four_inCoNP :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang 4) := by
  rw [SLC.Complexity.Separations.levelLang_four_eq]
  exact gridTerminationLang_inCoNP

theorem levelLang_inCoNP {i : Fin 5} (hi : i ≠ 3) :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang i) := by
  fin_cases i
  · exact levelLang_zero_inCoNP
  · exact levelLang_one_inCoNP
  · exact levelLang_two_inCoNP
  · exact (hi rfl).elim
  · exact levelLang_four_inCoNP

theorem diffLang_inDP {i j : Fin 5} (hi : i ≠ 3) (hj : j ≠ 3) :
    InDP Turing.turingCostModel (SLC.Complexity.Separations.diffLang i j) :=
  SLC.Complexity.Separations.diffLang_inDP Turing.turingCostModel (levelLang_inCoNP hi) (levelLang_inCoNP hj)

/-! ### Direct `InCoNP` Verifier for `integerFiniteDepthLang` (Theorem 31) and Corollary 41 -/

private def intDotWord (wa wb : Word) : Word :=
  fst (ratDotWord (listMapWord (fun z => pair z [true]) wa) (listMapWord (fun z => pair z [true]) wb))

private theorem polyTime_intDot (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intDotWord (fa x) (fb x)) :=
  kit.comp kit.fst (polyTime_ratDot kit
    (polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) ha)
    (polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) hb))

private theorem encodeRat_intCast (z : ℤ) : encodeRat (z : ℚ) = pair (encodeInt z) [true] := by
  have h1 : encodeNat 1 = [true] := by decide
  simp [encodeRat, h1]

private theorem intDotWord_encodeFinVec {n : ℕ} (u v : Fin n → ℤ) :
    intDotWord (encodeList encodeInt (List.ofFn u)) (encodeList encodeInt (List.ofFn v)) =
      encodeInt (∑ i : Fin n, u i * v i) := by
  unfold intDotWord
  rw [encodeList_eq_encodeList_id encodeInt, listMapWord_encodeList,
    encodeList_eq_encodeList_id encodeInt, listMapWord_encodeList]
  have hmap : ∀ (f : Fin n → ℤ),
      encodeList id ((List.ofFn f).map (fun z => pair (encodeInt z) [true])) =
        encodeFinVec encodeRat (fun i => (f i : ℚ)) := by
    intro f
    rw [encodeFinVec_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn, encodeRat_intCast]
  have hcomp : ((fun z => pair z [true]) ∘ encodeInt) = fun z => pair (encodeInt z) [true] := rfl
  rw [List.map_map, hcomp, hmap u, List.map_map, hcomp, hmap v, ratDotWord_encodeFinVec]
  have hsum : (∑ i : Fin n, (u i : ℚ) * (v i : ℚ)) = ((∑ i : Fin n, u i * v i : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hsum, encodeRat_intCast, fst_pair]

private def edgeBitsBinWord (uN uX : Word) : Word :=
  let wn := unaryToEncodeNatWord uN
  let wx := unaryToEncodeNatWord uX
  let w4 := encodeNat 4
  let w2 := encodeNat 2
  let w4n1 := natAddWord (natMulWord w4 wn) [true]
  let w2_4n_x := natAddWord w2 (natAddWord (natMulWord w4 wn) wx)
  natAddWord (natAddWord w4n1 wx) (natMulWord w2_4n_x w4n1)

private theorem polyTime_edgeBitsBin (kit : PolyTimeKit) {fn fx : Word → Word}
    (hn : TMPolyTime fn) (hx : TMPolyTime fx) :
    TMPolyTime (fun z => edgeBitsBinWord (fn z) (fx z)) := by
  have hwn := polyTime_unaryToEncodeNat kit hn
  have hwx := polyTime_unaryToEncodeNat kit hx
  have hw4n := polyTime_natMul kit (kit.const (encodeNat 4)) hwn
  have hw4n1 := polyTime_natAdd kit hw4n (kit.const [true])
  have hw2_4n_x := polyTime_natAdd kit (kit.const (encodeNat 2)) (polyTime_natAdd kit hw4n hwx)
  exact polyTime_natAdd kit (polyTime_natAdd kit hw4n1 hwx) (polyTime_natMul kit hw2_4n_x hw4n1)

private theorem edgeBitsBinWord_unary (n b : ℕ) :
    edgeBitsBinWord (unary n) (unary b) = encodeNat (SLC.IntegerHull.Box.edgeBits n b b) := by
  have h1 : ([true] : Word) = encodeNat 1 := by decide
  unfold edgeBitsBinWord SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  dsimp only
  simp only [unaryToEncodeNatWord_unary, h1, natMulWord_encodeNat, natAddWord_encodeNat]
  congr 1; ring

private theorem z_natAbs_lt_two_pow_iff_encodeInt_len {z : ℤ} {b : ℕ} (hb : 1 ≤ b) :
    z.natAbs < 2 ^ b ↔ (encodeInt z).length ≤ b + 1 := by
  rw [Decision.length_encodeInt]
  by_cases hz : z.natAbs = 0
  · simp [hz]; omega
  · constructor
    · intro hlt
      have hlog := Decision.log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz) hlt
      omega
    · intro hle
      have hlog : z.natAbs.log2 < b := by omega
      exact (Nat.log2_lt hz).mp hlog

private def intFitsEdgeBitsWord (wEdgeBound wz : Word) : Word :=
  natLeWord (unaryToEncodeNatWord (unary wz.length)) wEdgeBound

private theorem polyTime_intFitsEdgeBits (kit : PolyTimeKit) {fb fz : Word → Word}
    (hb : TMPolyTime fb) (hz : TMPolyTime fz) :
    TMPolyTime (fun x => intFitsEdgeBitsWord (fb x) (fz x)) :=
  polyTime_natLe kit (polyTime_unaryToEncodeNat kit (kit.comp kit.unaryLen hz)) hb

private theorem intFitsEdgeBitsWord_iff (z : ℤ) (b : ℕ) (hb : 1 ≤ b) :
    (!(intFitsEdgeBitsWord (encodeNat (b + 1)) (encodeInt z)).isEmpty) = true ↔
      z.natAbs < 2 ^ b := by
  unfold intFitsEdgeBitsWord
  rw [unaryToEncodeNatWord_unary, natLeWord_encodeNat,
    not_isEmpty_boolWord, decide_eq_true_eq]
  exact (z_natAbs_lt_two_pow_iff_encodeInt_len hb).symm

private def thm31EdgeFitsCoordCand (q : Word) : Word :=
  intFitsEdgeBitsWord (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))

private theorem polyTime_thm31EdgeFitsCoordCand (kit : PolyTimeKit) :
    TMPolyTime thm31EdgeFitsCoordCand :=
  polyTime_intFitsEdgeBits kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))

private def thm31EdgeValidRowCand (p : Word) : Word :=
  let wPair := fst p
  let wEdge := fst wPair
  let wRows := sndWord wPair
  let ui := sndWord p
  let wRow := listGetWord ui wRows
  let wc := fst3 wRow
  let wa := snd3 wRow
  let wb := thd3 wRow
  let wa_e := fst wEdge
  let wb_e := sndWord wEdge
  intLeWord wc (intAddWord (intDotWord wa wa_e) (intDotWord wb wb_e))

private theorem polyTime_thm31EdgeValidRowCand (kit : PolyTimeKit) :
    TMPolyTime thm31EdgeValidRowCand := by
  have hwPair := kit.fst
  have wEdge := kit.comp kit.fst hwPair
  have wRows := kit.comp kit.snd hwPair
  have ui := kit.snd
  have wRow := polyTime_listGet kit ui wRows
  have wc := polyTime_fst3 kit wRow
  have wa := polyTime_snd3 kit wRow
  have wb := polyTime_thd3 kit wRow
  have wa_e := kit.comp kit.fst wEdge
  have wb_e := kit.comp kit.snd wEdge
  exact polyTime_intLe kit wc (polyTime_intAdd kit (polyTime_intDot kit wa wa_e) (polyTime_intDot kit wb wb_e))

private def thm31EdgeOkCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst st)
  let uR := sndWord (fst st)
  let wRows := fst (sndWord st)
  let wEdgeBound := fst (sndWord (sndWord st))
  let wv := sndWord (sndWord (sndWord st))
  let ui := sndWord p
  let wEdge := listGetWord ui wv
  if isPair2 wEdge then
    let wa_e := fst wEdge
    let wb_e := sndWord wEdge
    if !(isValidListWord isValidIntWord wa_e).isEmpty &&
       !(isValidListWord isValidIntWord wb_e).isEmpty &&
       (listLengthUnaryWord wa_e == uN) &&
       (listLengthUnaryWord wb_e == uN) &&
       (ofFnUnaryWithWord thm31EdgeFitsCoordCand uN (pair wEdgeBound wa_e) ==
          ofFnUnaryWord (fun _ => [true]) uN) &&
       (ofFnUnaryWithWord thm31EdgeFitsCoordCand uN (pair wEdgeBound wb_e) ==
          ofFnUnaryWord (fun _ => [true]) uN) then
      let rowChecks := ofFnUnaryWithWord thm31EdgeValidRowCand uR (pair wEdge wRows)
      boolWord (rowChecks == ofFnUnaryWord (fun _ => [true]) uR)
    else []
  else []

private theorem polyTime_thm31EdgeOkCand (kit : PolyTimeKit) : TMPolyTime thm31EdgeOkCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst st)
  have uR := kit.comp kit.snd (kit.comp kit.fst st)
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have wEdgeBound := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd st))
  have wv := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd st))
  have ui := kit.snd
  have wEdge := polyTime_listGet kit ui wv
  have wa_e := kit.comp kit.fst wEdge
  have wb_e := kit.comp kit.snd wEdge
  have honesN := polyTime_ofFnUnary kit (kit.const [true]) uN
  have hcond := polyTime_and kit
    (polyTime_and kit
      (polyTime_and kit
        (polyTime_and kit
          (polyTime_and kit
            (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) wa_e)
            (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) wb_e))
          (kit.wordEq (polyTime_listLengthUnary kit wa_e) uN))
        (kit.wordEq (polyTime_listLengthUnary kit wb_e) uN))
      (kit.wordEq (polyTime_ofFnUnaryWith2 kit (polyTime_thm31EdgeFitsCoordCand kit) uN (kit.pair_fun wEdgeBound wa_e)) honesN))
    (kit.wordEq (polyTime_ofFnUnaryWith2 kit (polyTime_thm31EdgeFitsCoordCand kit) uN (kit.pair_fun wEdgeBound wb_e)) honesN)
  have hrows := kit.wordEq
    (polyTime_ofFnUnaryWith2 kit (polyTime_thm31EdgeValidRowCand kit) uR (kit.pair_fun wEdge wRows))
    (polyTime_ofFnUnary kit (kit.const [true]) uR)
  refine tmpoly_congr (fun p => ?_)
    (kit.ite (kit.comp kit.isPair wEdge) (kit.ite hcond hrows (kit.const [])) (kit.const []))
  unfold thm31EdgeOkCand boolWord isPair2
  dsimp only
  simp only [not_isEmpty_ite_boolWord, Bool.and_assoc]

private def thm31BuildQAColCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst (fst st))
  let uS := sndWord (fst (fst st))
  let ui := fst (sndWord (fst st))
  let wRows := fst (sndWord st)
  let wv := sndWord (sndWord st)
  let uj := sndWord p
  let u2s2 := true :: true :: (uS ++ uS)
  let u3s2 := true :: true :: (uS ++ uS ++ uS)
  if !(unaryLtWord ui uS).isEmpty then
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == ui) then [false, true] else [false, false]
  else if (ui == uS) then
    if !(unaryLtWord uj uN).isEmpty then [false, false] else [false, true]
  else if (ui == true :: uS) then
    if !(unaryLtWord uj uN).isEmpty then [false, false] else [true, true]
  else if !(unaryLtWord ui u2s2).isEmpty then
    let uk := unarySubWord ui (true :: true :: uS)
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [false, true] else [false, false]
  else if !(unaryLtWord ui u3s2).isEmpty then
    let uk := unarySubWord ui u2s2
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [true, true] else [false, false]
  else
    let upi := unarySubWord ui u3s2
    let wRow := listGetWord upi wRows
    let wa := snd3 wRow
    let wb := thd3 wRow
    if !(unaryLtWord uj uN).isEmpty then listGetWord uj wa
    else
      let uk := unarySubWord uj uN
      let wEdge := listGetWord uk wv
      intNegWord (intAddWord (intDotWord wa (fst wEdge)) (intDotWord wb (sndWord wEdge)))

private theorem polyTime_thm31BuildQAColCand (kit : PolyTimeKit) :
    TMPolyTime thm31BuildQAColCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst st))
  have uS := kit.comp kit.snd (kit.comp kit.fst (kit.comp kit.fst st))
  have ui := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.fst st))
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have wv := kit.comp kit.snd (kit.comp kit.snd st)
  have uj := kit.snd
  have uS1 := kit.comp (kit.cons true) uS
  have uS2 := kit.comp (kit.cons true) uS1
  have u2S := kit.append uS uS
  have u2s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u2S)
  have u3S := kit.append u2S uS
  have u3s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u3S)
  have hjN := polyTime_unaryLt kit uj uN
  have hjk := polyTime_unarySub kit uj uN
  have hb0 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk ui) (kit.const [false, true]) (kit.const [false, false]))
  have hb1 := kit.ite hjN (kit.const [false, false]) (kit.const [false, true])
  have hb2 := kit.ite hjN (kit.const [false, false]) (kit.const [true, true])
  have uk3 := polyTime_unarySub kit ui uS2
  have hb3 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk3) (kit.const [false, true]) (kit.const [false, false]))
  have uk4 := polyTime_unarySub kit ui u2s2
  have hb4 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk4) (kit.const [true, true]) (kit.const [false, false]))
  have upi := polyTime_unarySub kit ui u3s2
  have wRow := polyTime_listGet kit upi wRows
  have wa := polyTime_snd3 kit wRow
  have wb := polyTime_thd3 kit wRow
  have wEdge := polyTime_listGet kit hjk wv
  have hdotNeg := polyTime_intNeg kit (polyTime_intAdd kit
    (polyTime_intDot kit wa (kit.comp kit.fst wEdge))
    (polyTime_intDot kit wb (kit.comp kit.snd wEdge)))
  have hb5 := kit.ite hjN (polyTime_listGet kit uj wa) hdotNeg
  have hall := kit.ite (polyTime_unaryLt kit ui uS) hb0
    (kit.ite (kit.wordEq ui uS) hb1
      (kit.ite (kit.wordEq ui uS1) hb2
        (kit.ite (polyTime_unaryLt kit ui u2s2) hb3
          (kit.ite (polyTime_unaryLt kit ui u3s2) hb4 hb5))))
  refine tmpoly_congr (fun p => ?_) hall
  unfold thm31BuildQAColCand
  dsimp only
  simp only [not_isEmpty_ite_boolWord]

private def thm31BuildQBColCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst (fst st))
  let uS := sndWord (fst (fst st))
  let ui := fst (sndWord (fst st))
  let wRows := fst (sndWord st)
  let uj := sndWord p
  let u2s2 := true :: true :: (uS ++ uS)
  let u3s2 := true :: true :: (uS ++ uS ++ uS)
  if !(unaryLtWord ui (true :: true :: uS)).isEmpty then [false, false]
  else if !(unaryLtWord ui u2s2).isEmpty then
    let uk := unarySubWord ui (true :: true :: uS)
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [true, true] else [false, false]
  else if !(unaryLtWord ui u3s2).isEmpty then
    let uk := unarySubWord ui u2s2
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [false, true] else [false, false]
  else
    let upi := unarySubWord ui u3s2
    let wRow := listGetWord upi wRows
    let wb := thd3 wRow
    if !(unaryLtWord uj uN).isEmpty then listGetWord uj wb else [false, false]

private theorem polyTime_thm31BuildQBColCand (kit : PolyTimeKit) :
    TMPolyTime thm31BuildQBColCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst st))
  have uS := kit.comp kit.snd (kit.comp kit.fst (kit.comp kit.fst st))
  have ui := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.fst st))
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have uj := kit.snd
  have uS2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) uS)
  have u2S := kit.append uS uS
  have u2s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u2S)
  have u3S := kit.append u2S uS
  have u3s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u3S)
  have hjN := polyTime_unaryLt kit uj uN
  have hjk := polyTime_unarySub kit uj uN
  have uk3 := polyTime_unarySub kit ui uS2
  have hb3 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk3) (kit.const [true, true]) (kit.const [false, false]))
  have uk4 := polyTime_unarySub kit ui u2s2
  have hb4 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk4) (kit.const [false, true]) (kit.const [false, false]))
  have upi := polyTime_unarySub kit ui u3s2
  have wRow := polyTime_listGet kit upi wRows
  have wb := polyTime_thd3 kit wRow
  have hb5 := kit.ite hjN (polyTime_listGet kit uj wb) (kit.const [false, false])
  have hall := kit.ite (polyTime_unaryLt kit ui uS2) (kit.const [false, false])
    (kit.ite (polyTime_unaryLt kit ui u2s2) hb3
      (kit.ite (polyTime_unaryLt kit ui u3s2) hb4 hb5))
  refine tmpoly_congr (fun p => ?_) hall
  unfold thm31BuildQBColCand
  dsimp only
  simp only [not_isEmpty_ite_boolWord]

private def thm31BuildQRowCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst st)
  let uS := sndWord (fst st)
  let wRows := fst (sndWord st)
  let wv := sndWord (sndWord st)
  let ui := sndWord p
  let uNS := uN ++ uS
  let wc := if (ui == uS) then [false, true]
    else if (ui == true :: uS) then [true, true]
    else [false, false]
  let stRow := pair (pair (pair uN uS) (pair ui uNS)) (pair wRows wv)
  let wa := ofFnUnaryWithWord thm31BuildQAColCand uNS stRow
  let wb := ofFnUnaryWithWord thm31BuildQBColCand uNS stRow
  pair wc (pair wa wb)

private theorem polyTime_thm31BuildQRowCand (kit : PolyTimeKit) :
    TMPolyTime thm31BuildQRowCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst st)
  have uS := kit.comp kit.snd (kit.comp kit.fst st)
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have wv := kit.comp kit.snd (kit.comp kit.snd st)
  have ui := kit.snd
  have uNS := kit.append uN uS
  have uS1 := kit.comp (kit.cons true) uS
  have wc := kit.ite (kit.wordEq ui uS) (kit.const [false, true])
    (kit.ite (kit.wordEq ui uS1) (kit.const [true, true]) (kit.const [false, false]))
  have stRow := kit.pair_fun (kit.pair_fun (kit.pair_fun uN uS) (kit.pair_fun ui uNS))
    (kit.pair_fun wRows wv)
  have wa := polyTime_ofFnUnaryWith2 kit (polyTime_thm31BuildQAColCand kit) uNS stRow
  have wb := polyTime_ofFnUnaryWith2 kit (polyTime_thm31BuildQBColCand kit) uNS stRow
  refine tmpoly_congr (fun p => ?_) (kit.pair_fun wc (kit.pair_fun wa wb))
  unfold thm31BuildQRowCand
  dsimp only
  simp only [not_isEmpty_ite_boolWord]

def thm31BuildQWord (uN uR wRows uS wv : Word) : Word :=
  let uNS := uN ++ uS
  let u3s_r_2 := true :: true :: (uS ++ uS ++ uS ++ uR)
  let wRowsQ := ofFnUnaryWithWord thm31BuildQRowCand u3s_r_2
    (pair (pair uN uS) (pair wRows wv))
  pair uNS (pair u3s_r_2 wRowsQ)

theorem polyTime_thm31BuildQ (kit : PolyTimeKit) {fN fR fRows fS fv : Word → Word}
    (hN : TMPolyTime fN) (hR : TMPolyTime fR) (hRows : TMPolyTime fRows)
    (hS : TMPolyTime fS) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => thm31BuildQWord (fN x) (fR x) (fRows x) (fS x) (fv x)) := by
  have uNS := kit.append hN hS
  have u3sr := kit.append (kit.append (kit.append hS hS) hS) hR
  have u3s_r_2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u3sr)
  have st := kit.pair_fun (kit.pair_fun hN hS) (kit.pair_fun hRows hv)
  have wRowsQ := polyTime_ofFnUnaryWith2 kit (polyTime_thm31BuildQRowCand kit) u3s_r_2 st
  exact kit.pair_fun uNS (kit.pair_fun u3s_r_2 wRowsQ)

def thm31CertOkWord (z : Word) : Word :=
  let x := fst z
  let w := sndWord z
  if (isValidPackedRowsWord x).isEmpty then [true]
  else
    let uN := fst3 x
    let uR := snd3 x
    let wRows := thd3 x
    if isPair2 w && isPair2 (fst w) then
      let wGen := fst w
      let wCert := sndWord w
      let uS := fst wGen
      let wv := sndWord wGen
      if !(isValidUnaryWord uS).isEmpty &&
         (unaryLtWord (true :: (uN ++ uN)) uS).isEmpty &&
         !(isValidListWord (fun _ => [true]) wv).isEmpty &&
         (listLengthUnaryWord wv == uS) then
        let uX := unary x.length
        let edgeBitsB := edgeBitsBinWord uN uX
        let edgeBitsB1 := natAddWord edgeBitsB [true]
        let edgesOk := ofFnUnaryWithWord thm31EdgeOkCand uS
          (pair (pair uN uR) (pair wRows (pair edgeBitsB1 wv)))
        if (edgesOk == ofFnUnaryWord (fun _ => [true]) uS) then
          let wQ := thm31BuildQWord uN uR wRows uS wv
          thm27CertOkWord true (pair wQ wCert)
        else []
      else []
    else []

theorem polyTime_thm31CertOk (kit : PolyTimeKit) : TMPolyTime thm31CertOkWord := by
  have hx := kit.fst
  have hw := kit.snd
  have uN := polyTime_fst3 kit hx
  have uR := polyTime_snd3 kit hx
  have wRows := polyTime_thd3 kit hx
  have wGen := kit.comp kit.fst hw
  have wCert := kit.comp kit.snd hw
  have uS := kit.comp kit.fst wGen
  have wv := kit.comp kit.snd wGen
  have hv0 := polyTime_and kit (kit.comp kit.isPair hw) (kit.comp kit.isPair wGen)
  have u2n1 := kit.comp (kit.cons true) (kit.append uN uN)
  have hv1 := polyTime_and kit
    (polyTime_and kit
      (polyTime_and kit (polyTime_isValidUnary kit uS) (polyTime_not kit (polyTime_unaryLt kit u2n1 uS)))
      (polyTime_isValidList kit (kit.const [true]) wv))
    (kit.wordEq (polyTime_listLengthUnary kit wv) uS)
  have uX := kit.comp kit.unaryLen hx
  have edgeB1 := polyTime_natAdd kit (polyTime_edgeBitsBin kit uN uX) (kit.const [true])
  have edgesOk := polyTime_ofFnUnaryWith2 kit (polyTime_thm31EdgeOkCand kit) uS
    (kit.pair_fun (kit.pair_fun uN uR) (kit.pair_fun wRows (kit.pair_fun edgeB1 wv)))
  have hedges := kit.wordEq edgesOk (polyTime_ofFnUnary kit (kit.const [true]) uS)
  have wQ := polyTime_thm31BuildQ kit uN uR wRows uS wv
  have hcert := RegDSL.regDSL_kit.comp (polyTime_thm27CertOk kit true) (kit.pair_fun wQ wCert)
  have hbody := kit.ite hv0 (kit.ite hv1 (kit.ite hedges hcert (kit.const [])) (kit.const [])) (kit.const [])
  refine tmpoly_congr (fun z => ?_)
    (kit.ite (kit.comp kit.isEmpty (polyTime_isValidPackedRows kit hx)) (kit.const [true]) hbody)
  unfold thm31CertOkWord isPair2
  dsimp only
  simp only [not_isEmpty_ite_boolWord, Bool.and_assoc]

private def stdColEquiv (n s : ℕ) : Fin n ⊕ Fin s ≃ Fin (n + s) where
  toFun
    | .inl j => ⟨j.val, by omega⟩
    | .inr k => ⟨n + k.val, by omega⟩
  invFun j := if h : j.val < n then .inl ⟨j.val, h⟩ else .inr ⟨j.val - n, by omega⟩
  left_inv x := by cases x with | inl j => simp | inr k => simp [show ¬ n + k.val < n by omega]
  right_inv j := by
    by_cases h : j.val < n
    · simp [h]
    · simp [h]; ext; dsimp; omega

private def stdRowEquiv (r s : ℕ) : SLC.IntegerHull.Aux.Index r (Fin s) ≃ Fin (3 * s + r + 2) where
  toFun
    | .inl k => ⟨k.val, by omega⟩
    | .inr (.inl ()) => ⟨s, by omega⟩
    | .inr (.inr (.inl ())) => ⟨s + 1, by omega⟩
    | .inr (.inr (.inr (.inl k))) => ⟨s + 2 + k.val, by omega⟩
    | .inr (.inr (.inr (.inr (.inl k)))) => ⟨2 * s + 2 + k.val, by omega⟩
    | .inr (.inr (.inr (.inr (.inr i)))) => ⟨3 * s + 2 + i.val, by omega⟩
  invFun i :=
    if h1 : i.val < s then .inl ⟨i.val, h1⟩
    else if h2 : i.val = s then .inr (.inl ())
    else if h3 : i.val = s + 1 then .inr (.inr (.inl ()))
    else if h4 : i.val < 2 * s + 2 then .inr (.inr (.inr (.inl ⟨i.val - (s + 2), by omega⟩)))
    else if h5 : i.val < 3 * s + 2 then .inr (.inr (.inr (.inr (.inl ⟨i.val - (2 * s + 2), by omega⟩))))
    else .inr (.inr (.inr (.inr (.inr ⟨i.val - (3 * s + 2), by omega⟩))))
  left_inv x := by
    rcases x with k | ⟨⟩ | ⟨⟩ | k | k | i
    · simp
    · simp
    · simp [show ¬ s + 1 < s by omega]
    · simp [show ¬ s + 2 + k.val < s by omega, show s + 2 + k.val ≠ s by omega,
        show s + 2 + k.val ≠ s + 1 by omega, show s + 2 + k.val < 2 * s + 2 by omega]
    · simp [show ¬ 2 * s + 2 + k.val < s by omega, show 2 * s + 2 + k.val ≠ s by omega,
        show 2 * s + 2 + k.val ≠ s + 1 by omega, show ¬ 2 * s + 2 + k.val < 2 * s + 2 by omega,
        show 2 * s + 2 + k.val < 3 * s + 2 by omega]
    · simp [show ¬ 3 * s + 2 + i.val < s by omega, show 3 * s + 2 + i.val ≠ s by omega,
        show 3 * s + 2 + i.val ≠ s + 1 by omega, show ¬ 3 * s + 2 + i.val < 2 * s + 2 by omega,
        show ¬ 3 * s + 2 + i.val < 3 * s + 2 by omega]
  right_inv i := by
    by_cases h1 : i.val < s
    · simp [h1]
    · by_cases h2 : i.val = s
      · simp [h1, h2]; ext; exact h2.symm
      · by_cases h3 : i.val = s + 1
        · simp [h1, h2, h3]; ext; exact h3.symm
        · by_cases h4 : i.val < 2 * s + 2
          · simp [h1, h2, h3, h4]; ext; dsimp; omega
          · by_cases h5 : i.val < 3 * s + 2
            · simp [h1, h2, h3, h4, h5]; ext; dsimp; omega
            · simp [h1, h2, h3, h4, h5]; ext; dsimp; omega

private def stdQA {n r s : ℕ} (P : Rows n r) (v : Fin s → SLC.IntegerHull.ZEdge n)
    (i : Fin (3 * s + r + 2)) (j : Fin (n + s)) : ℤ :=
  if _ : i.val < s then
    if _ : j.val < n then 0 else if j.val - n = i.val then 1 else 0
  else if _ : i.val = s then
    if _ : j.val < n then 0 else 1
  else if _ : i.val = s + 1 then
    if _ : j.val < n then 0 else -1
  else if _ : i.val < 2 * s + 2 then
    let k := i.val - (s + 2)
    if _ : j.val < n then 0 else if j.val - n = k then 1 else 0
  else if _ : i.val < 3 * s + 2 then
    let k := i.val - (2 * s + 2)
    if _ : j.val < n then 0 else if j.val - n = k then -1 else 0
  else
    let pi : Fin r := ⟨i.val - (3 * s + 2), by omega⟩
    if hj : j.val < n then P.A pi ⟨j.val, hj⟩
    else
      let k : Fin s := ⟨j.val - n, by omega⟩
      (-P.lhs pi (v k))

private def stdQB {n r s : ℕ} (P : Rows n r)
    (i : Fin (3 * s + r + 2)) (j : Fin (n + s)) : ℤ :=
  if _ : i.val < s + 2 then 0
  else if _ : i.val < 2 * s + 2 then
    let k := i.val - (s + 2)
    if _ : j.val < n then 0 else if j.val - n = k then -1 else 0
  else if _ : i.val < 3 * s + 2 then
    let k := i.val - (2 * s + 2)
    if _ : j.val < n then 0 else if j.val - n = k then 1 else 0
  else
    let pi : Fin r := ⟨i.val - (3 * s + 2), by omega⟩
    if hj : j.val < n then P.B pi ⟨j.val, hj⟩ else 0

private def stdQc (r s : ℕ) (i : Fin (3 * s + r + 2)) : ℤ :=
  if i.val = s then 1
  else if i.val = s + 1 then -1
  else 0

private def stdQRows {n r s : ℕ} (P : Rows n r) (v : Fin s → SLC.IntegerHull.ZEdge n) :
    Rows (n + s) (3 * s + r + 2) :=
  SLC.Separations.Sync.rows (stdQA P v) (stdQB P) (stdQc r s)

private theorem stdQRows_height {n r s b : ℕ} (P : Rows n r)
    (height : SLC.IntegerHull.Box.Height P (2 ^ b))
    (v : Fin s → SLC.IntegerHull.ZEdge n)
    (fits : ∀ i, SLC.IntegerHull.Box.Fits (SLC.IntegerHull.Box.edgeBits n b b) (v i)) :
    SLC.IntegerHull.Box.Height (stdQRows P v) (2 ^ SLC.IntegerHull.matrixExponent n b b) := by
  have h1pow : 1 ≤ 2 ^ SLC.IntegerHull.matrixExponent n b b := Nat.one_le_two_pow
  have hbp : 2 ^ b ≤ 2 ^ SLC.IntegerHull.matrixExponent n b b := by
    refine Nat.pow_le_pow_right (by decide) ?_
    unfold SLC.IntegerHull.matrixExponent SLC.IntegerHull.Box.auxExponent
    omega
  intro i
  refine ⟨?_, ?_, ?_⟩
  · unfold stdQRows
    rw [SLC.Separations.Sync.rows_rhs]
    dsimp [stdQc]
    split_ifs <;> simp [h1pow]
  · intro j
    unfold stdQRows
    rw [SLC.Separations.Sync.rows_A]
    dsimp [stdQA]
    split_ifs
    · simp
    · simp [h1pow]
    · simp
    · simp
    · simp [h1pow]
    · simp
    · simp [h1pow]
    · simp
    · simp [h1pow]
    · simp
    · simp
    · simp [h1pow]
    · simp
    · exact ((height _).2.1 _).trans hbp
    · rw [Int.natAbs_neg]
      exact SLC.IntegerHull.Box.lhs_bound P height (fits _) _
  · intro j
    unfold stdQRows
    rw [SLC.Separations.Sync.rows_B]
    dsimp [stdQB]
    split_ifs
    · simp
    · simp
    · simp [h1pow]
    · simp
    · simp
    · simp [h1pow]
    · simp
    · exact ((height _).2.2 _).trans hbp
    · simp

private theorem stdQRows_over_iff {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n)
    (x y : SLC.IntegerHull.QVec (n + s)) :
    SLC.Separations.Over ℚ (stdQRows P v) x y ↔
      SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1
        (SLC.IntegerHull.Box.decode (stdColEquiv n s) x)
        (SLC.IntegerHull.Box.decode (stdColEquiv n s) y) := by
  rw [SLC.IntegerHull.Aux.edge_iff]
  let x1 : Fin n → ℚ := fun j => x ⟨j.val, by omega⟩
  let x2 : Fin s → ℚ := fun k => x ⟨n + k.val, by omega⟩
  let y1 : Fin n → ℚ := fun j => y ⟨j.val, by omega⟩
  let y2 : Fin s → ℚ := fun k => y ⟨n + k.val, by omega⟩
  have hdecx : SLC.IntegerHull.Box.decode (stdColEquiv n s) x = (x1, x2) := rfl
  have hdecy : SLC.IntegerHull.Box.decode (stdColEquiv n s) y = (y1, y2) := rfl
  rw [hdecx, hdecy]
  dsimp only
  have hsum_split : ∀ (f : Fin (n + s) → ℚ),
      ∑ j : Fin (n + s), f j =
        (∑ j : Fin n, f ⟨j.val, by omega⟩) + ∑ k : Fin s, f ⟨n + k.val, by omega⟩ := fun f => by
    rw [Fin.sum_univ_add]; rfl
  have hrow_eval : ∀ (i : Fin (3 * s + r + 2)),
      (∑ j : Fin (n + s), (stdQA P v i j : ℚ) * x j) +
        (∑ j : Fin (n + s), (stdQB P i j : ℚ) * y j) =
      if h1 : i.val < s then x2 ⟨i.val, h1⟩
      else if h2 : i.val = s then ∑ k : Fin s, x2 k
      else if h3 : i.val = s + 1 then -(∑ k : Fin s, x2 k)
      else if h4 : i.val < 2 * s + 2 then x2 ⟨i.val - (s + 2), by omega⟩ - y2 ⟨i.val - (s + 2), by omega⟩
      else if h5 : i.val < 3 * s + 2 then -x2 ⟨i.val - (2 * s + 2), by omega⟩ + y2 ⟨i.val - (2 * s + 2), by omega⟩
      else
        let pi : Fin r := ⟨i.val - (3 * s + 2), by omega⟩
        (∑ j : Fin n, ((P.A pi j : ℚ) * x1 j + (P.B pi j : ℚ) * y1 j)) -
          ∑ k : Fin s, x2 k * (P.lhs pi (v k) : ℚ) := by
    intro i
    rw [hsum_split, hsum_split]
    by_cases h1 : i.val < s
    · have h1B : i.val < s + 2 := by omega
      simp only [stdQA, stdQB, h1, h1B, ↓reduceDIte,
        show ∀ j : Fin n, j.val < n from fun j => j.isLt,
        show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
        Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single ⟨i.val, h1⟩]
      · simp [x2]
      · intro k _ hk
        have hne : k.val ≠ i.val := fun heq => hk (Fin.ext heq)
        simp [Nat.add_sub_cancel_left, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · by_cases h2 : i.val = s
      · have h2B : i.val < s + 2 := by omega
        simp only [stdQA, stdQB, h1, h2B, ↓reduceDIte, dif_pos h2,
          show ∀ j : Fin n, j.val < n from fun j => j.isLt,
          show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
          Int.cast_zero, Int.cast_one, zero_mul, one_mul, Finset.sum_const_zero,
          add_zero, zero_add, x2]
      · by_cases h3 : i.val = s + 1
        · have h3B : i.val < s + 2 := by omega
          simp only [stdQA, stdQB, h1, h2, h3B, ↓reduceDIte, dif_pos h3,
            show ∀ j : Fin n, j.val < n from fun j => j.isLt,
            show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
            Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, neg_mul, one_mul,
            Finset.sum_const_zero, add_zero, zero_add, x2, Finset.sum_neg_distrib]
        · by_cases h4 : i.val < 2 * s + 2
          · have hnB : ¬ i.val < s + 2 := by omega
            simp only [stdQA, stdQB, h1, h2, h3, h4, hnB, ↓reduceDIte,
              show ∀ j : Fin n, j.val < n from fun j => j.isLt,
              show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
              Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
            rw [Finset.sum_eq_single ⟨i.val - (s + 2), by omega⟩,
              Finset.sum_eq_single ⟨i.val - (s + 2), by omega⟩]
            · simp [x2, y2, sub_eq_add_neg]
            · intro k _ hk
              have hne : k.val ≠ i.val - (s + 2) := fun heq => hk (Fin.ext heq)
              simp [Nat.add_sub_cancel_left, hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro k _ hk
              have hne : k.val ≠ i.val - (s + 2) := fun heq => hk (Fin.ext heq)
              simp [Nat.add_sub_cancel_left, hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · by_cases h5 : i.val < 3 * s + 2
            · have hnB : ¬ i.val < s + 2 := by omega
              simp only [stdQA, stdQB, h1, h2, h3, h4, h5, hnB, ↓reduceDIte,
                show ∀ j : Fin n, j.val < n from fun j => j.isLt,
                show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
                Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
              rw [Finset.sum_eq_single ⟨i.val - (2 * s + 2), by omega⟩,
                Finset.sum_eq_single ⟨i.val - (2 * s + 2), by omega⟩]
              · simp [x2, y2]
              · intro k _ hk
                have hne : k.val ≠ i.val - (2 * s + 2) := fun heq => hk (Fin.ext heq)
                simp [Nat.add_sub_cancel_left, hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro k _ hk
                have hne : k.val ≠ i.val - (2 * s + 2) := fun heq => hk (Fin.ext heq)
                simp [Nat.add_sub_cancel_left, hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · have hnB : ¬ i.val < s + 2 := by omega
              simp only [stdQA, stdQB, h1, h2, h3, h4, h5, hnB, ↓reduceDIte, Int.cast_zero, zero_mul,
                Finset.sum_const_zero, add_zero, Nat.add_sub_cancel_left]
              simp only [show ∀ j : Fin n, j.val < n from fun j => j.isLt, ↓reduceDIte,
                show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
                Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_zero, zero_mul,
                Finset.sum_const_zero, add_zero]
              have hsumAB :
                  (∑ j : Fin n, (P.A ⟨i.val - (3 * s + 2), by omega⟩ ⟨j.val, j.isLt⟩ : ℚ) * x1 j) +
                  (∑ j : Fin n, (P.B ⟨i.val - (3 * s + 2), by omega⟩ ⟨j.val, j.isLt⟩ : ℚ) * y1 j) =
                  ∑ j : Fin n, ((P.A ⟨i.val - (3 * s + 2), by omega⟩ j : ℚ) * x1 j +
                    (P.B ⟨i.val - (3 * s + 2), by omega⟩ j : ℚ) * y1 j) := by
                rw [← Finset.sum_add_distrib]
              have hsumL :
                  (∑ k : Fin s, (P.lhs ⟨i.val - (3 * s + 2), by omega⟩ (v k) : ℚ) * x2 k) =
                  ∑ k : Fin s, x2 k * (P.lhs ⟨i.val - (3 * s + 2), by omega⟩ (v k) : ℚ) :=
                Finset.sum_congr rfl fun k _ => mul_comm _ _
              dsimp only [x1, x2, y1] at hsumAB hsumL
              rw [← hsumAB, hsumL]
              ring
  constructor
  · intro hover
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hk := hover ⟨k.val, by omega⟩
      unfold stdQRows at hk
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hk
      rw [hrow_eval] at hk
      simp [stdQc, k.isLt, show ¬ k.val = s by omega, show ¬ k.val = s + 1 by omega] at hk
      exact hk
    · have hs_lo := hover ⟨s, by omega⟩
      have hs_hi := hover ⟨s + 1, by omega⟩
      unfold stdQRows at hs_lo hs_hi
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hs_lo hs_hi
      rw [hrow_eval] at hs_lo hs_hi
      simp only [stdQc, ↓reduceIte, ↓reduceDIte, show ¬ s < s by omega, show s + 1 ≠ s by omega,
        show ¬ s + 1 < s by omega, Int.cast_one, Int.cast_neg] at hs_lo hs_hi
      linarith
    · ext k
      have hlo := hover ⟨s + 2 + k.val, by omega⟩
      have hhi := hover ⟨2 * s + 2 + k.val, by omega⟩
      unfold stdQRows at hlo hhi
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hlo hhi
      rw [hrow_eval] at hlo hhi
      simp only [stdQc, show s + 2 + k.val ≠ s by omega, show s + 2 + k.val ≠ s + 1 by omega,
        show ¬ s + 2 + k.val < s by omega, show s + 2 + k.val < 2 * s + 2 by omega,
        show 2 * s + 2 + k.val ≠ s by omega, show 2 * s + 2 + k.val ≠ s + 1 by omega,
        show ¬ 2 * s + 2 + k.val < s by omega, show ¬ 2 * s + 2 + k.val < 2 * s + 2 by omega,
        show 2 * s + 2 + k.val < 3 * s + 2 by omega,
        ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Int.cast_zero] at hlo hhi
      linarith
    · intro pi
      have hpi := hover ⟨3 * s + 2 + pi.val, by omega⟩
      unfold stdQRows at hpi
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hpi
      rw [hrow_eval] at hpi
      simp only [stdQc, show 3 * s + 2 + pi.val ≠ s by omega, show 3 * s + 2 + pi.val ≠ s + 1 by omega,
        show ¬ 3 * s + 2 + pi.val < s by omega, show ¬ 3 * s + 2 + pi.val < 2 * s + 2 by omega,
        show ¬ 3 * s + 2 + pi.val < 3 * s + 2 by omega, ↓reduceIte, ↓reduceDIte,
        Nat.add_sub_cancel_left, Int.cast_zero] at hpi
      change 0 ≤ SLC.IntegerHull.form P pi (((x1, y1) - ∑ k : Fin s, x2 k • SLC.IntegerHull.liftPair (v k)))
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, SLC.IntegerHull.form_lift]
      change 0 ≤ (SLC.Chain.row (fun j => (P.A pi j : ℚ)) x1 +
          SLC.Chain.row (fun j => (P.B pi j : ℚ)) y1) -
        ∑ k : Fin s, x2 k * (P.lhs pi (v k) : ℚ)
      simp only [SLC.Chain.row_apply, ← Finset.sum_add_distrib]
      exact hpi
  · rintro ⟨hnn, hmass, hstay, hray⟩ i
    unfold stdQRows
    rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B]
    rw [hrow_eval]
    by_cases h1 : i.val < s
    · simpa [stdQc, h1, show i.val ≠ s by omega, show i.val ≠ s + 1 by omega] using hnn ⟨i.val, h1⟩
    · by_cases h2 : i.val = s
      · simpa [stdQc, h1, h2] using hmass.ge
      · by_cases h3 : i.val = s + 1
        · simp [stdQc, h1, h2, h3, hmass]
        · by_cases h4 : i.val < 2 * s + 2
          · have hk := congrFun hstay ⟨i.val - (s + 2), by omega⟩
            simp only [stdQc, h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Int.cast_zero]
            change 0 ≤ x2 ⟨i.val - (s + 2), _⟩ - y2 ⟨i.val - (s + 2), _⟩
            linarith
          · by_cases h5 : i.val < 3 * s + 2
            · have hk := congrFun hstay ⟨i.val - (2 * s + 2), by omega⟩
              simp only [stdQc, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte, Int.cast_zero]
              change 0 ≤ -x2 ⟨i.val - (2 * s + 2), _⟩ + y2 ⟨i.val - (2 * s + 2), _⟩
              linarith
            · have hpi := hray ⟨i.val - (3 * s + 2), by omega⟩
              change 0 ≤ SLC.IntegerHull.form P ⟨i.val - (3 * s + 2), _⟩
                (((x1, y1) - ∑ k : Fin s, x2 k • SLC.IntegerHull.liftPair (v k))) at hpi
              rw [map_sub, map_sum] at hpi
              simp only [map_smul, smul_eq_mul, SLC.IntegerHull.form_lift] at hpi
              change 0 ≤ (SLC.Chain.row (fun j => (P.A ⟨i.val - (3 * s + 2), _⟩ j : ℚ)) x1 +
                  SLC.Chain.row (fun j => (P.B ⟨i.val - (3 * s + 2), _⟩ j : ℚ)) y1) -
                ∑ k : Fin s, x2 k * (P.lhs ⟨i.val - (3 * s + 2), _⟩ (v k) : ℚ) at hpi
              simp only [SLC.Chain.row_apply, ← Finset.sum_add_distrib] at hpi
              simp only [stdQc, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte, Int.cast_zero]
              exact hpi

private theorem stdQRows_depth_iff {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n) (k : ℕ) :
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ (stdQRows P v)) k ↔
      ∃ a b, SLC.Chain.Rank (K := ℚ)
        (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1) k a b := by
  constructor
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp (SLC.IntegerHull.Box.encodeAux (stdColEquiv n s)), b, fun x y hx => ?_⟩
    apply rk _ _
    rw [stdQRows_over_iff, SLC.IntegerHull.Box.decode_encode, SLC.IntegerHull.Box.decode_encode]
    exact hx
  · rintro ⟨a, b, rk⟩
    exact ⟨fun i => (a i).comp (SLC.IntegerHull.Box.decode (stdColEquiv n s)), b,
      fun x y hx => rk _ _ ((stdQRows_over_iff P v x y).mp hx)⟩

private theorem thm31BuildQWord_encode {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n) :
    thm31BuildQWord (unary n) (unary r) (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary s)
        (encodeList encodeZEdge (List.ofFn v)) =
      encodePackedRows ⟨n + s, 3 * s + r + 2, stdQRows P v⟩ := by
  have h0 : encodeInt 0 = [false, false] := by decide
  have h1 : encodeInt 1 = [false, true] := by decide
  have hm1 : encodeInt (-1) = [true, true] := by decide
  unfold thm31BuildQWord encodePackedRows
  dsimp only
  have huNS : unary n ++ unary s = unary (n + s) := (List.replicate_add n s true).symm
  have hu3sr2 : true :: true :: (unary s ++ unary s ++ unary s ++ unary r) = unary (3 * s + r + 2) := by
    change true :: true :: (List.replicate s true ++ List.replicate s true ++ List.replicate s true ++ List.replicate r true) =
      List.replicate (3 * s + r + 2) true
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
      ← List.replicate_succ, ← List.replicate_succ]
    congr 1; omega
  have hwRows : thd3 (pair (unary n) (pair (unary r)
      (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))))) =
      encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) := by
    simp [thd3, fst_pair, sndWord_pair]
  have hu2s : unary s ++ unary s = unary (2 * s) := by
    change List.replicate s true ++ List.replicate s true = List.replicate (2 * s) true
    rw [← List.replicate_add]; congr 1; omega
  have hu2s2 : true :: true :: unary (2 * s) = unary (2 * s + 2) := by
    change true :: true :: List.replicate (2 * s) true = List.replicate (2 * s + 2) true
    rw [← List.replicate_succ, ← List.replicate_succ]
  have hu3s : unary s ++ unary s ++ unary s = unary (3 * s) := by
    change List.replicate s true ++ List.replicate s true ++ List.replicate s true = List.replicate (3 * s) true
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
  have hu3s2 : true :: true :: unary (3 * s) = unary (3 * s + 2) := by
    change true :: true :: List.replicate (3 * s) true = List.replicate (3 * s + 2) true
    rw [← List.replicate_succ, ← List.replicate_succ]
  have hus1 : true :: unary s = unary (s + 1) := List.replicate_succ.symm
  have hus2 : true :: unary (s + 1) = unary (s + 2) := List.replicate_succ.symm
  rw [huNS, hu3sr2, hwRows, ofFnUnaryWithWord_eq]
  congr 2
  rw [encodeList_eq_encodeList_id (fun t : (Fin (n + s) → ℤ) × (Fin (n + s) → ℤ) × ℤ =>
    encodeRow (n + s) t.1 t.2.1 t.2.2)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_lt : i < 3 * s + r + 2 := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
    let i_fin : Fin (3 * s + r + 2) := ⟨i, hi_lt⟩
    change thm31BuildQRowCand _ =
      encodeRow (n + s) ((stdQRows P v).A i_fin) ((stdQRows P v).B i_fin) ((stdQRows P v).rhs i_fin)
    unfold thm31BuildQRowCand
    rw [show encodeRow (n + s) ((stdQRows P v).A i_fin) ((stdQRows P v).B i_fin) ((stdQRows P v).rhs i_fin) =
      pair (encodeInt ((stdQRows P v).rhs i_fin))
        (pair (encodeList encodeInt (List.ofFn ((stdQRows P v).A i_fin)))
          (encodeList encodeInt (List.ofFn ((stdQRows P v).B i_fin)))) from rfl]
    simp only [fst_pair, sndWord_pair]
    rw [huNS, ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
    have hwc : (if (unary i == unary s) then [false, true]
        else if (unary i == true :: unary s) then [true, true] else [false, false]) =
        encodeInt ((stdQRows P v).rhs i_fin) := by
      unfold stdQRows
      rw [SLC.Separations.Sync.rows_rhs]
      dsimp only [stdQc, i_fin]
      rw [hus1]
      by_cases his : i = s
      · simp [his, h1]
      · have hne : (unary i == unary s) = false := beq_false_of_ne (fun h => his (unary_injective h))
        by_cases his1 : i = s + 1
        · rw [hne, if_neg (by decide), if_pos (by simp [his1]), if_neg his, if_pos his1, hm1]
        · have hne1 : (unary i == unary (s + 1)) = false := beq_false_of_ne (fun h => his1 (unary_injective h))
          simp [hne, hne1, his, his1, h0]
    rw [hwc]
    apply congrArg (pair (encodeInt ((stdQRows P v).rhs i_fin)))
    congr 1
    · rw [encodeList_eq_encodeList_id encodeInt]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_lt : j < n + s := by simpa using hj
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
        let j_fin : Fin (n + s) := ⟨j, hj_lt⟩
        change thm31BuildQAColCand _ = encodeInt ((stdQRows P v).A i_fin j_fin)
        unfold thm31BuildQAColCand stdQRows
        rw [SLC.Separations.Sync.rows_A]
        simp only [fst_pair, sndWord_pair]
        rw [hu3s, hu3s2, hu2s, hu2s2, hus1, hus2,
          unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary]
        dsimp only [stdQA, i_fin, j_fin]
        by_cases hi1 : i < s
        · simp only [hi1, decide_true, not_isEmpty_boolWord, ↓reduceIte, ↓reduceDIte]
          by_cases hj1 : j < n
          · simp [hj1, h0]
          · rw [if_neg (by simp [hj1]), unarySubWord_unary]
            by_cases hji : j - n = i
            · simp [hj1, hji, h1]
            · have hne : (unary (j - n) == unary i) = false := beq_false_of_ne (fun h => hji (unary_injective h))
              simp [hj1, hne, hji, h0]
        · by_cases hi2 : i = s
          · simp only [hi1, hi2, decide_false, not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, ↓reduceDIte]
            by_cases hj1 : j < n <;> simp [hj1, h0, h1]
          · have hne2 : (unary i == unary s) = false := beq_false_of_ne (fun h => hi2 (unary_injective h))
            by_cases hi3 : i = s + 1
            · simp only [hi1, hi3, decide_false, not_isEmpty_boolWord, Bool.false_eq_true,
                ↓reduceIte, beq_self_eq_true, ↓reduceDIte, show ¬ s + 1 < s by omega,
                show ¬ s + 1 = s by omega, show (unary (s + 1) == unary s) = false from
                  beq_false_of_ne (fun h => by have := unary_injective h; omega)]
              by_cases hj1 : j < n <;> simp [hj1, h0, hm1]
            · have hne3 : (unary i == unary (s + 1)) = false := beq_false_of_ne (fun h => hi3 (unary_injective h))
              by_cases hi4 : i < 2 * s + 2
              · simp only [hi1, hi2, hi3, hi4, hne2, hne3, decide_false, decide_true,
                  not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
                by_cases hj1 : j < n
                · simp [hj1, h0]
                · rw [if_neg (by simp [hj1])]
                  by_cases hjk : j - n = i - (s + 2)
                  · simp [hj1, hjk, h1]
                  · have hne : (unary (j - n) == unary (i - (s + 2))) = false :=
                      beq_false_of_ne (fun h => hjk (unary_injective h))
                    simp [hj1, hne, hjk, h0]
              · by_cases hi5 : i < 3 * s + 2
                · simp only [hi1, hi2, hi3, hi4, hi5, hne2, hne3, decide_false, decide_true,
                    not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
                  by_cases hj1 : j < n
                  · simp [hj1, h0]
                  · rw [if_neg (by simp [hj1])]
                    by_cases hjk : j - n = i - (2 * s + 2)
                    · simp [hj1, hjk, hm1]
                    · have hne : (unary (j - n) == unary (i - (2 * s + 2))) = false :=
                        beq_false_of_ne (fun h => hjk (unary_injective h))
                      simp [hj1, hne, hjk, h0]
                · simp only [hi1, hi2, hi3, hi4, hi5, hne2, hne3, decide_false, not_isEmpty_boolWord,
                    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
                  have hpi_lt : i - (3 * s + 2) < r := by omega
                  rw [encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
                    listGetWord_encodeList (i - (3 * s + 2)) _ (by simp; exact hpi_lt),
                    List.getElem_map, List.getElem_ofFn]
                  unfold encodeRow
                  rw [snd3_pair3, thd3_pair3]
                  by_cases hj1 : j < n
                  · simp only [hj1, decide_true, not_isEmpty_boolWord, ↓reduceIte, ↓reduceDIte]
                    rw [encodeList_eq_encodeList_id encodeInt, listGetWord_encodeList j _ (by simp; exact hj1),
                      List.getElem_map, List.getElem_ofFn]
                  · simp only [hj1, decide_false, not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte,
                      ↓reduceDIte, unarySubWord_unary]
                    have hk_lt : j - n < s := by omega
                    rw [encodeList_eq_encodeList_id encodeZEdge,
                      listGetWord_encodeList (j - n) _ (by simp; exact hk_lt), List.getElem_map,
                      List.getElem_ofFn]
                    unfold Decision.encodeZEdge
                    rw [fst_pair, sndWord_pair, intDotWord_encodeFinVec, intDotWord_encodeFinVec,
                      intAddWord_encodeInt, intNegWord_encodeInt]
                    apply congrArg encodeInt
                    apply congrArg Neg.neg
                    rw [Rows.lhs_eq]
    · rw [encodeList_eq_encodeList_id encodeInt]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_lt : j < n + s := by simpa using hj
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
        let j_fin : Fin (n + s) := ⟨j, hj_lt⟩
        change thm31BuildQBColCand _ = encodeInt ((stdQRows P v).B i_fin j_fin)
        unfold thm31BuildQBColCand stdQRows
        rw [SLC.Separations.Sync.rows_B]
        simp only [fst_pair, sndWord_pair]
        rw [hu3s, hu3s2, hu2s, hu2s2, hus1, hus2,
          unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary]
        dsimp only [stdQB, i_fin, j_fin]
        by_cases hi12 : i < s + 2
        · simp [hi12, h0]
        · by_cases hi4 : i < 2 * s + 2
          · simp only [hi12, hi4, decide_false, decide_true, not_isEmpty_boolWord, Bool.false_eq_true,
              ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
            by_cases hj1 : j < n
            · simp [hj1, h0]
            · rw [if_neg (by simp [hj1])]
              by_cases hjk : j - n = i - (s + 2)
              · simp [hj1, hjk, hm1]
              · have hne : (unary (j - n) == unary (i - (s + 2))) = false :=
                  beq_false_of_ne (fun h => hjk (unary_injective h))
                simp [hj1, hne, hjk, h0]
          · by_cases hi5 : i < 3 * s + 2
            · simp only [hi12, hi4, hi5, decide_false, decide_true, not_isEmpty_boolWord, Bool.false_eq_true,
                ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
              by_cases hj1 : j < n
              · simp [hj1, h0]
              · rw [if_neg (by simp [hj1])]
                by_cases hjk : j - n = i - (2 * s + 2)
                · simp [hj1, hjk, h1]
                · have hne : (unary (j - n) == unary (i - (2 * s + 2))) = false :=
                    beq_false_of_ne (fun h => hjk (unary_injective h))
                  simp [hj1, hne, hjk, h0]
            · simp only [hi12, hi4, hi5, decide_false, not_isEmpty_boolWord, Bool.false_eq_true,
                ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
              have hpi_lt : i - (3 * s + 2) < r := by omega
              rw [encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
                listGetWord_encodeList (i - (3 * s + 2)) _ (by simp; exact hpi_lt),
                List.getElem_map, List.getElem_ofFn]
              unfold encodeRow
              rw [thd3_pair3]
              by_cases hj1 : j < n
              · simp only [hj1, decide_true, not_isEmpty_boolWord, ↓reduceIte, ↓reduceDIte]
                rw [encodeList_eq_encodeList_id encodeInt, listGetWord_encodeList j _ (by simp; exact hj1),
                  List.getElem_map, List.getElem_ofFn]
              · simp [hj1, h0]

theorem thm31CertOkWord_sound {x w : Word}
    (h : (!(thm31CertOkWord (pair x w)).isEmpty) = true) :
    co integerFiniteDepthLang x := by
  cases hx : decodePackedRows x with
  | none =>
    rw [mem_co]
    rintro ⟨n, r, P, hbad, _⟩
    rw [hx] at hbad; simp at hbad
  | some X =>
    rcases X with ⟨n, r, P⟩
    have hx_eq : x = encodePackedRows ⟨n, r, P⟩ := (decodePackedRows_eq_some_iff x ⟨n, r, P⟩).mp hx
    subst hx_eq
    unfold thm31CertOkWord at h
    dsimp only at h
    have hv_x : (!(isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hnot_emp : (isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty = false := by
      cases h0 : (isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty <;> simp_all
    rw [fst_pair, sndWord_pair, hnot_emp, if_neg (by decide)] at h
    have huN_eq : fst3 (encodePackedRows ⟨n, r, P⟩) = unary n := by
      unfold encodePackedRows; rw [fst3_pair3]
    have huR_eq : snd3 (encodePackedRows ⟨n, r, P⟩) = unary r := by
      unfold encodePackedRows; rw [snd3_pair3]
    rw [huN_eq, huR_eq] at h
    split at h
    · rename_i hp0
      rw [Bool.and_eq_true] at hp0
      obtain ⟨wGen, wCert, rfl⟩ := (isPair2_iff w).mp hp0.1
      rw [fst_pair] at hp0
      rw [fst_pair, sndWord_pair] at h
      obtain ⟨uS, wv, rfl⟩ := (isPair2_iff wGen).mp hp0.2
      rw [fst_pair, sndWord_pair] at h
      split at h
      · rename_i hv1
        simp only [Bool.and_eq_true, beq_iff_eq] at hv1
        rcases hv1 with ⟨⟨⟨huS_v, hs_bd⟩, hwv_v⟩, hwv_len⟩
        obtain ⟨s, hs_dec⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff uS).mp huS_v)
        have huS_eq : uS = unary s := (decodeUnary_eq_some_iff uS s).mp hs_dec
        subst huS_eq
        obtain ⟨eWords, heW_eq, _⟩ := (isValidListWord_eq_true_iff _ wv).mp hwv_v
        subst heW_eq
        rw [listLengthUnaryWord_encodeList] at hwv_len
        have hs_le_2n1 : s ≤ 2 * n + 1 := by
          have h2n1 : (true :: (unary n ++ unary n)) = unary (2 * n + 1) := by
            change true :: (List.replicate n true ++ List.replicate n true) = List.replicate (2 * n + 1) true
            rw [← List.replicate_add, ← List.replicate_succ]
            congr 1; omega
          rw [h2n1, unaryLtWord_unary] at hs_bd
          by_contra hgt
          have hlt : 2 * n + 1 < s := by omega
          simp [hlt, boolWord] at hs_bd
        have heW_len : eWords.length = s := unary_injective hwv_len
        split at h
        · rename_i hedges_eq
          rw [beq_iff_eq, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hedges_eq
          have hid := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
          have hdec_e := congrArg (decodeList (some : Word → Option Word)) hedges_eq
          rw [hid, hid] at hdec_e
          have hm_e := Option.some.inj hdec_e
          have heb : 1 ≤ SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
              (encodePackedRows ⟨n, r, P⟩).length := by
            unfold SLC.IntegerHull.Box.edgeBits; omega
          have hedge_spec : ∀ i : Fin s, ∃ e : SLC.IntegerHull.ZEdge n,
              eWords[i.val]'(by omega) = Decision.encodeZEdge e ∧
              SLC.IntegerHull.valid P e ∧
              SLC.IntegerHull.Box.Fits
                (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
                  (encodePackedRows ⟨n, r, P⟩).length) e := by
            intro i
            have hi := congrArg (fun l : List Word => l[i.val]?) hm_e
            rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
              Option.some.injEq, List.getElem_map, List.getElem_finRange] at hi
            simp only [Fin.coe_cast, fst_pair, sndWord_pair] at hi
            have hok_i : (!(thm31EdgeOkCand (pair (pair (pair (unary n) (unary r))
                (pair (thd3 (encodePackedRows ⟨n, r, P⟩))
                  (pair (natAddWord (edgeBitsBinWord (unary n) (unary (encodePackedRows ⟨n, r, P⟩).length)) [true])
                    (encodeList id eWords)))) (unary i.val))).isEmpty) = true := by
              rw [List.getElem_map] at hi; rw [hi]; rfl
            unfold thm31EdgeOkCand at hok_i
            dsimp only at hok_i
            simp only [fst_pair, sndWord_pair,
              listGetWord_encodeList i.val eWords (by omega)] at hok_i
            split at hok_i
            · rename_i hp_e
              obtain ⟨wa_e, wb_e, he_pair⟩ := (isPair2_iff _).mp hp_e
              rw [he_pair, fst_pair, sndWord_pair] at hok_i
              split at hok_i
              · rename_i hcond_e
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond_e
                rcases hcond_e with ⟨⟨⟨⟨⟨ha_v, hb_v⟩, ha_len⟩, hb_len⟩, ha_fits⟩, hb_fits⟩
                obtain ⟨la, hwa_eq, hla_all⟩ := (isValidListWord_eq_true_iff isValidIntWord wa_e).mp ha_v
                obtain ⟨lb, hwb_eq, hlb_all⟩ := (isValidListWord_eq_true_iff isValidIntWord wb_e).mp hb_v
                subst hwa_eq hwb_eq
                rw [listLengthUnaryWord_encodeList] at ha_len hb_len
                have hla_len : la.length = n := unary_injective ha_len
                have hlb_len : lb.length = n := unary_injective hb_len
                have hdec_int_l : ∀ (ws : List Word) (hws : ∀ w ∈ ws, (!(isValidIntWord w).isEmpty) = true),
                    ∃ zs : List ℤ, zs.length = ws.length ∧ encodeList id ws = encodeList encodeInt zs := by
                  intro ws hws
                  have hchoose : ∀ j : Fin ws.length, ∃ z : ℤ, ws[j.val] = encodeInt z := fun j => by
                    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
                      ((isValidIntWord_eq_true_iff _).mp (hws _ (List.getElem_mem j.isLt)))
                    exact ⟨z, (decodeInt_eq_some_iff _ z).mp hz⟩
                  refine ⟨List.ofFn (fun j : Fin ws.length => (hchoose j).choose), by simp, ?_⟩
                  rw [encodeList_eq_encodeList_id encodeInt]
                  apply congrArg (encodeList id)
                  apply List.ext_getElem
                  · simp
                  · intro j hj _
                    simp only [List.getElem_map, List.getElem_ofFn]
                    exact (hchoose ⟨j, hj⟩).choose_spec
                obtain ⟨za, hza_len, hza_eq⟩ := hdec_int_l la hla_all
                obtain ⟨zb, hzb_len, hzb_eq⟩ := hdec_int_l lb hlb_all
                let va : Vec n := fun j => za[j.val]'(by omega)
                let vb : Vec n := fun j => zb[j.val]'(by omega)
                have hza_ofFn : encodeList id la = encodeList encodeInt (List.ofFn va) := by
                  rw [hza_eq]; congr 1; apply List.ext_getElem
                  · simp [hza_len, hla_len]
                  · intro j hj _; simp [va]
                have hzb_ofFn : encodeList id lb = encodeList encodeInt (List.ofFn vb) := by
                  rw [hzb_eq]; congr 1; apply List.ext_getElem
                  · simp [hzb_len, hlb_len]
                  · intro j hj _; simp [vb]
                have he_z : eWords[i.val]'(by omega) = Decision.encodeZEdge (va, vb) := by
                  rw [he_pair, hza_ofFn, hzb_ofFn]; rfl
                have h_edgeB : natAddWord (edgeBitsBinWord (unary n) (unary (encodePackedRows ⟨n, r, P⟩).length)) [true] =
                    encodeNat (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
                      (encodePackedRows ⟨n, r, P⟩).length + 1) := by
                  rw [edgeBitsBinWord_unary,
                    show ([true] : Word) = encodeNat 1 from by decide, natAddWord_encodeNat]
                have hfits_a : ∀ j : Fin n, (va j).natAbs < 2 ^ SLC.IntegerHull.Box.edgeBits n
                    (encodePackedRows ⟨n, r, P⟩).length (encodePackedRows ⟨n, r, P⟩).length := by
                  intro j
                  rw [h_edgeB, hza_ofFn, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at ha_fits
                  have hdec_f := congrArg (decodeList (some : Word → Option Word)) ha_fits
                  rw [hid, hid] at hdec_f
                  have hm_f := Option.some.inj hdec_f
                  have hfj := congrArg (fun l : List Word => l[j.val]?) hm_f
                  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
                    Option.some.injEq, List.getElem_map, List.getElem_finRange, List.getElem_map] at hfj
                  simp only [Fin.coe_cast, thm31EdgeFitsCoordCand, fst_pair, sndWord_pair] at hfj
                  rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp),
                    List.getElem_map, List.getElem_ofFn] at hfj
                  exact (intFitsEdgeBitsWord_iff (va j) _ heb).mp (by rw [hfj]; rfl)
                have hfits_b : ∀ j : Fin n, (vb j).natAbs < 2 ^ SLC.IntegerHull.Box.edgeBits n
                    (encodePackedRows ⟨n, r, P⟩).length (encodePackedRows ⟨n, r, P⟩).length := by
                  intro j
                  rw [h_edgeB, hzb_ofFn, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hb_fits
                  have hdec_f := congrArg (decodeList (some : Word → Option Word)) hb_fits
                  rw [hid, hid] at hdec_f
                  have hm_f := Option.some.inj hdec_f
                  have hfj := congrArg (fun l : List Word => l[j.val]?) hm_f
                  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
                    Option.some.injEq, List.getElem_map, List.getElem_finRange, List.getElem_map] at hfj
                  simp only [Fin.coe_cast, thm31EdgeFitsCoordCand, fst_pair, sndWord_pair] at hfj
                  rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp),
                    List.getElem_map, List.getElem_ofFn] at hfj
                  exact (intFitsEdgeBitsWord_iff (vb j) _ heb).mp (by rw [hfj]; rfl)
                rw [not_isEmpty_boolWord, beq_iff_eq, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hok_i
                have hdec_r := congrArg (decodeList (some : Word → Option Word)) hok_i
                rw [hid, hid] at hdec_r
                have hm_r := Option.some.inj hdec_r
                have hvalid_e : SLC.IntegerHull.valid P (va, vb) := fun row_j => by
                  have hrj := congrArg (fun l : List Word => l[row_j.val]?) hm_r
                  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
                    Option.some.injEq, List.getElem_map, List.getElem_finRange] at hrj
                  simp only [Fin.coe_cast, fst_pair, sndWord_pair] at hrj
                  have hr_ok : (!(thm31EdgeValidRowCand (pair (pair (pair (encodeList id la) (encodeList id lb))
                      (thd3 (encodePackedRows ⟨n, r, P⟩))) (unary row_j.val))).isEmpty) = true := by
                    rw [List.getElem_map] at hrj; rw [hrj]; rfl
                  unfold thm31EdgeValidRowCand at hr_ok
                  simp only [fst_pair, sndWord_pair] at hr_ok
                  rw [hza_ofFn, hzb_ofFn, show thd3 (encodePackedRows ⟨n, r, P⟩) =
                      encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
                        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) from by
                      unfold encodePackedRows; simp [thd3, fst_pair, sndWord_pair],
                    encodeList_eq_encodeList_id, listGetWord_encodeList row_j.val _ (by simp),
                    List.getElem_map, List.getElem_ofFn] at hr_ok
                  unfold encodeRow at hr_ok
                  rw [fst3_pair3, snd3_pair3, thd3_pair3, intDotWord_encodeFinVec,
                    intDotWord_encodeFinVec, intAddWord_encodeInt, intLeWord_encodeInt,
                    not_isEmpty_boolWord, decide_eq_true_eq] at hr_ok
                  change P.rhs row_j ≤ P.lhs row_j (va, vb)
                  rw [Rows.lhs_eq]
                  exact hr_ok
                exact ⟨(va, vb), he_z, hvalid_e, ⟨hfits_a, hfits_b⟩⟩
              · simp at hok_i
            · simp at hok_i
          let v : Fin s → SLC.IntegerHull.ZEdge n := fun i => (hedge_spec i).choose
          have hwv_eq : encodeList id eWords = encodeList Decision.encodeZEdge (List.ofFn v) := by
            rw [encodeList_eq_encodeList_id Decision.encodeZEdge]
            apply congrArg (encodeList id)
            apply List.ext_getElem
            · simp [heW_len]
            · intro i hi _
              simp only [List.getElem_map, List.getElem_ofFn]
              exact (hedge_spec ⟨i, by omega⟩).choose_spec.1
          rw [hwv_eq, thm31BuildQWord_encode P v] at h
          have hcoQ := thm27CertOkWord_sound h
          rw [fieldTestRatLang_true] at hcoQ
          have hconv := encodePackedRows_converse_bounds P
          have hfits_v : ∀ i, SLC.IntegerHull.Box.Fits
              (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
                (encodePackedRows ⟨n, r, P⟩).length) (v i) :=
            fun i => (hedge_spec i).choose_spec.2.2
          have hvalid_v : ∀ i, SLC.IntegerHull.valid P (v i) :=
            fun i => (hedge_spec i).choose_spec.2.1
          have hQ_ht := stdQRows_height P hconv.2.2.2.1 v hfits_v
          have hdepQ := stdQRows_depth_iff P v
          have hlen_v := Decision.length_encodeZEdgeSigma_le_q31 P v hs_le_2n1 hfits_v
          have hlenQ := Decision.length_numbered_le_p31 P hs_le_2n1 (stdQRows P v) hQ_ht
          rw [Decision.theorem31_certificate_reduction (encodePackedRows ⟨n, r, P⟩),
            decodePackedRows_encodePackedRows]
          exact ⟨s, v, stdQRows P v, hs_le_2n1, fun i => ⟨hvalid_v i, hfits_v i⟩,
            hQ_ht, hlen_v, hlenQ, hdepQ, hcoQ⟩
        · simp at h
      · simp at h
    · simp at h

noncomputable def thm31TotalBitsPoly : Polynomial ℕ :=
  Polynomial.C 2 * Decision.q31 + Polynomial.C 2 + thm27CertBitsPoly.comp Decision.p31Numbered

theorem thm31CertOkWord_complete (x : Word) (hco : co integerFiniteDepthLang x) :
    ∃ w : Word, w.length ≤ thm31TotalBitsPoly.eval x.length ∧
      (!(thm31CertOkWord (pair x w)).isEmpty) = true := by
  cases hx : decodePackedRows x with
  | none =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    have hemp : (isValidPackedRowsWord x).isEmpty = true := by
      cases h0 : (isValidPackedRowsWord x).isEmpty
      · have hs := (isValidPackedRowsWord_eq_true_iff x).mp (by simp [h0])
        rw [hx] at hs; simp at hs
      · rfl
    unfold thm31CertOkWord
    simp [fst_pair, hemp]
  | some X =>
    rcases X with ⟨n, r, P⟩
    have hx_eq : x = encodePackedRows ⟨n, r, P⟩ := (decodePackedRows_eq_some_iff x ⟨n, r, P⟩).mp hx
    subst hx_eq
    have hred := (Decision.theorem31_certificate_reduction (encodePackedRows ⟨n, r, P⟩)).mp hco
    rw [decodePackedRows_encodePackedRows] at hred
    obtain ⟨s, v, Q', hs, hok, _, hlen_v, _, hdepQ', hcoQ'⟩ := hred
    have hconv := encodePackedRows_converse_bounds P
    have hfits_v : ∀ i, SLC.IntegerHull.Box.Fits
        (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
          (encodePackedRows ⟨n, r, P⟩).length) (v i) := fun i => (hok i).2
    have hQ_ht := stdQRows_height P hconv.2.2.2.1 v hfits_v
    have hdepQ := stdQRows_depth_iff P v
    have hlenQ := Decision.length_numbered_le_p31 P hs (stdQRows P v) hQ_ht
    have hcoQ : co (fieldTestRatLang true) (encodePackedRows ⟨n + s, 3 * s + r + 2, stdQRows P v⟩) := by
      rw [fieldTestRatLang_true, mem_co]
      rintro ⟨n', r', Q_dec, hdec, hfin⟩
      rw [decodePackedRows_encodePackedRows] at hdec
      cases Option.some.inj hdec
      obtain ⟨k₀, hk₀⟩ := (SLC.IntegerHull.depth_exists_iff_finiteDepth (stdQRows P v)).mpr hfin
      have haux := (hdepQ (k₀ + 1)).mp hk₀
      have hfinQ' := (SLC.IntegerHull.depth_exists_iff_finiteDepth Q').mp ⟨k₀, (hdepQ' (k₀ + 1)).mpr haux⟩
      rw [mem_co] at hcoQ'
      exact hcoQ' ⟨n + s, 3 * s + r + 2, Q', decodePackedRows_encodePackedRows _ _ Q', hfinQ'⟩
    obtain ⟨wCert, hwCert_len, hwCert_ok⟩ := thm27CertOkWord_complete true _ hcoQ
    let wGen := Decision.encodeZEdgeSigma ⟨s, v⟩
    let w := pair wGen wCert
    have hnot_emp : (isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty = false := by
      have ht := (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
      cases h0 : (isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty <;> simp_all
    have huN_eq : fst3 (encodePackedRows ⟨n, r, P⟩) = unary n := by unfold encodePackedRows; rw [fst3_pair3]
    have huR_eq : snd3 (encodePackedRows ⟨n, r, P⟩) = unary r := by unfold encodePackedRows; rw [snd3_pair3]
    have hth3_eq : thd3 (encodePackedRows ⟨n, r, P⟩) =
        encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
          (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) := by
      unfold encodePackedRows; simp [thd3, fst_pair, sndWord_pair]
    have hid := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
    have hok_w : (!(thm31CertOkWord (pair (encodePackedRows ⟨n, r, P⟩) w)).isEmpty) = true := by
      unfold thm31CertOkWord
      dsimp only
      rw [fst_pair, sndWord_pair, hnot_emp, if_neg (by decide), huN_eq, huR_eq]
      have hp_w : (isPair2 w && isPair2 (fst w)) = true := by
        rw [Bool.and_eq_true]
        refine ⟨(isPair2_iff _).mpr ⟨wGen, wCert, rfl⟩, ?_⟩
        rw [fst_pair]
        exact (isPair2_iff _).mpr ⟨unary s, _, rfl⟩
      rw [if_pos hp_w, fst_pair, sndWord_pair]
      simp only [wGen, Decision.encodeZEdgeSigma, fst_pair, sndWord_pair]
      have huS_v : (!(isValidUnaryWord (unary s)).isEmpty) = true :=
        (isValidUnaryWord_eq_true_iff _).mpr (by simp)
      have hs_bd : (unaryLtWord (true :: (unary n ++ unary n)) (unary s)).isEmpty = true := by
        have h2n1 : (true :: (unary n ++ unary n)) = unary (2 * n + 1) := by
          change true :: (List.replicate n true ++ List.replicate n true) = List.replicate (2 * n + 1) true
          rw [← List.replicate_add, ← List.replicate_succ]
          congr 1; omega
        rw [h2n1, unaryLtWord_unary]
        simp [boolWord, Nat.not_lt.mpr hs]
      have hwv_v : (!(isValidListWord (fun _ => [true]) (encodeList Decision.encodeZEdge (List.ofFn v))).isEmpty) = true :=
        (isValidListWord_eq_true_iff _ _).mpr ⟨(List.ofFn v).map Decision.encodeZEdge,
          encodeList_eq_encodeList_id _ _, fun _ _ => rfl⟩
      have hwv_len : (listLengthUnaryWord (encodeList Decision.encodeZEdge (List.ofFn v)) == unary s) = true := by
        rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
          List.length_ofFn, beq_self_eq_true]
      rw [if_pos (by simp only [huS_v, hs_bd, hwv_v, hwv_len, Bool.and_true])]
      have hedges : ofFnUnaryWithWord thm31EdgeOkCand (unary s)
          (pair (pair (unary n) (unary r)) (pair (thd3 (encodePackedRows ⟨n, r, P⟩))
            (pair (natAddWord (edgeBitsBinWord (unary n) (unary (encodePackedRows ⟨n, r, P⟩).length)) [true])
              (encodeList Decision.encodeZEdge (List.ofFn v))))) =
          ofFnUnaryWord (fun _ => [true]) (unary s) := by
        rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro i _
        unfold thm31EdgeOkCand
        dsimp only
        simp only [fst_pair, sndWord_pair]
        rw [encodeList_eq_encodeList_id Decision.encodeZEdge (List.ofFn v),
          listGetWord_encodeList i.val _ (by simp), List.getElem_map, List.getElem_ofFn]
        unfold Decision.encodeZEdge
        have hp_e : isPair2 (pair (encodeList encodeInt (List.ofFn (v i).1))
            (encodeList encodeInt (List.ofFn (v i).2))) = true :=
          (isPair2_iff _).mpr ⟨_, _, rfl⟩
        rw [if_pos hp_e, fst_pair, sndWord_pair]
        have ha_v : (!(isValidListWord isValidIntWord (encodeList encodeInt (List.ofFn (v i).1))).isEmpty) = true :=
          (isValidListWord_eq_true_iff _ _).mpr ⟨(List.ofFn (v i).1).map encodeInt,
            encodeList_eq_encodeList_id _ _, fun w' hw' => by
              rw [List.mem_map] at hw'; obtain ⟨z, _, rfl⟩ := hw'
              exact (isValidIntWord_eq_true_iff _).mpr (by simp)⟩
        have hb_v : (!(isValidListWord isValidIntWord (encodeList encodeInt (List.ofFn (v i).2))).isEmpty) = true :=
          (isValidListWord_eq_true_iff _ _).mpr ⟨(List.ofFn (v i).2).map encodeInt,
            encodeList_eq_encodeList_id _ _, fun w' hw' => by
              rw [List.mem_map] at hw'; obtain ⟨z, _, rfl⟩ := hw'
              exact (isValidIntWord_eq_true_iff _).mpr (by simp)⟩
        have ha_len : (listLengthUnaryWord (encodeList encodeInt (List.ofFn (v i).1)) == unary n) = true := by
          rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
            List.length_ofFn, beq_self_eq_true]
        have hb_len : (listLengthUnaryWord (encodeList encodeInt (List.ofFn (v i).2)) == unary n) = true := by
          rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
            List.length_ofFn, beq_self_eq_true]
        have heb : 1 ≤ SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
            (encodePackedRows ⟨n, r, P⟩).length := by
          unfold SLC.IntegerHull.Box.edgeBits; omega
        have h_edgeB : natAddWord (edgeBitsBinWord (unary n) (unary (encodePackedRows ⟨n, r, P⟩).length)) [true] =
            encodeNat (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
              (encodePackedRows ⟨n, r, P⟩).length + 1) := by
          rw [edgeBitsBinWord_unary,
            show ([true] : Word) = encodeNat 1 from by decide, natAddWord_encodeNat]
        have ha_fits : (ofFnUnaryWithWord thm31EdgeFitsCoordCand (unary n)
            (pair (natAddWord (edgeBitsBinWord (unary n) (unary (encodePackedRows ⟨n, r, P⟩).length)) [true])
              (encodeList encodeInt (List.ofFn (v i).1))) ==
            ofFnUnaryWord (fun _ => [true]) (unary n)) = true := by
          rw [h_edgeB, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq, beq_iff_eq]
          apply congrArg (encodeList id)
          apply List.map_congr_left
          intro j _
          unfold thm31EdgeFitsCoordCand intFitsEdgeBitsWord
          simp only [fst_pair, sndWord_pair]
          rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp),
            List.getElem_map, List.getElem_ofFn, unaryToEncodeNatWord_unary, natLeWord_encodeNat]
          have hlt := (z_natAbs_lt_two_pow_iff_encodeInt_len heb).mp ((hfits_v i).1 j)
          simp only [hlt, decide_true, boolWord_true]
        have hb_fits : (ofFnUnaryWithWord thm31EdgeFitsCoordCand (unary n)
            (pair (natAddWord (edgeBitsBinWord (unary n) (unary (encodePackedRows ⟨n, r, P⟩).length)) [true])
              (encodeList encodeInt (List.ofFn (v i).2))) ==
            ofFnUnaryWord (fun _ => [true]) (unary n)) = true := by
          rw [h_edgeB, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq, beq_iff_eq]
          apply congrArg (encodeList id)
          apply List.map_congr_left
          intro j _
          unfold thm31EdgeFitsCoordCand intFitsEdgeBitsWord
          simp only [fst_pair, sndWord_pair]
          rw [encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp),
            List.getElem_map, List.getElem_ofFn, unaryToEncodeNatWord_unary, natLeWord_encodeNat]
          have hlt := (z_natAbs_lt_two_pow_iff_encodeInt_len heb).mp ((hfits_v i).2 j)
          simp only [hlt, decide_true, boolWord_true]
        rw [if_pos (by simp only [ha_v, hb_v, ha_len, hb_len, ha_fits, hb_fits, Bool.and_true])]
        have hrows_eq : ofFnUnaryWithWord thm31EdgeValidRowCand (unary r)
            (pair (pair (encodeList encodeInt (List.ofFn (v i).1))
              (encodeList encodeInt (List.ofFn (v i).2))) (thd3 (encodePackedRows ⟨n, r, P⟩))) =
            ofFnUnaryWord (fun _ => [true]) (unary r) := by
          rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
          apply congrArg (encodeList id)
          apply List.map_congr_left
          intro row_j _
          unfold thm31EdgeValidRowCand
          simp only [fst_pair, sndWord_pair]
          rw [hth3_eq, encodeList_eq_encodeList_id, listGetWord_encodeList row_j.val _ (by simp),
            List.getElem_map, List.getElem_ofFn]
          unfold encodeRow
          rw [fst3_pair3, snd3_pair3, thd3_pair3, intDotWord_encodeFinVec, intDotWord_encodeFinVec,
            intAddWord_encodeInt, intLeWord_encodeInt]
          have hv_row := (hok i).1 row_j
          change P.rhs row_j ≤ P.lhs row_j (v i) at hv_row
          rw [Rows.lhs_eq] at hv_row
          simp only [hv_row, decide_true, boolWord_true]
        rw [hrows_eq, beq_self_eq_true]
        rfl
      rw [if_pos (beq_iff_eq.mpr hedges), thm31BuildQWord_encode P v]
      exact hwCert_ok
    have hw_len : w.length ≤ thm31TotalBitsPoly.eval (encodePackedRows ⟨n, r, P⟩).length := by
      have hcert_le : wCert.length ≤ (thm27CertBitsPoly.comp Decision.p31Numbered).eval
          (encodePackedRows ⟨n, r, P⟩).length := by
        rw [Polynomial.eval_comp]
        exact hwCert_len.trans (monotone_eval_nat thm27CertBitsPoly hlenQ)
      simp only [w, wGen, length_pair, thm31TotalBitsPoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]
      omega
    exact ⟨w, hw_len, hok_w⟩

theorem integerFiniteDepthLang_inCoNP :
    InCoNP Turing.turingCostModel integerFiniteDepthLang :=
  inCoNP_of_polyTimeVerifier
    (V := fun z => !(thm31CertOkWord z).isEmpty) (q := thm31TotalBitsPoly)
    (by
      refine tmpoly_congr (fun z => ?_)
        (RegDSL.regDSL_kit.ite
          (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
            (polyTime_thm31CertOk RegDSL.regDSL_kit))
          (RegDSL.regDSL_kit.const []) (RegDSL.regDSL_kit.const [true]))
      cases (thm31CertOkWord z).isEmpty <;> rfl)
    fun x => ⟨fun hco => thm31CertOkWord_complete x hco,
      fun ⟨_, _, hok⟩ => thm31CertOkWord_sound hok⟩

theorem corollary41_coNPHard_and_complete_turing
    (hNP : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance))
    (g : Word → Word) (p : Turing.turingCostModel.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes Turing.turingCostModel p g t)
    (hg_valid : ∀ I : SSInstance,
      g (SLC.Master.encodeSSInstance I) = encLoopPacked (SLC.Separations.Promise.out I.toLoop))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = SLC.Master.encodeSSInstance I) →
      g x = encLoopPacked trivialC1Loop) :
    (∀ x : Word, g x ∈ SLC.Complexity.Separations.promise41Set ∪ {encLoopPacked trivialC1Loop}) ∧
    (∀ I : SSInstance, g (SLC.Master.encodeSSInstance I) ∈ SLC.Complexity.Separations.promise41Set) ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPHard Turing.turingCostModel integerFiniteDepthLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPComplete Turing.turingCostModel integerFiniteDepthLang :=
  SLC.Complexity.Separations.corollary41_coNPHard_and_complete Turing.turingCostModel
    SLC.Master.encodeSSInstance SLC.Master.encodeSSInstance_injective hNP g p t ht hcomp
    hg_valid hg_bad fieldFiniteDepthRatLang_inCoNP integerFiniteDepthLang_inCoNP

end Chunk3C_CoNPAndDP

section Chunk4A_CoNEXPTIME

/-! ## Section 4A: `InCoNEXPTIME` for Integer Binary Runtime Thresholds (`#48`) -/

private theorem nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

theorem poly_eval_le_two_pow_of_le_two_pow (p : Polynomial ℕ) {m E : ℕ} (hm : m ≤ 2 ^ E) :
    p.eval m ≤ 2 ^ (p.eval 1 + p.natDegree * (E + 1)) := by
  have h1 : p.eval m ≤ p.eval (2 ^ E) := monotone_eval_nat p hm
  have h2 : p.eval (2 ^ E) ≤ p.eval 1 * (2 ^ E + 1) ^ p.natDegree := by
    simpa [_root_.Complexity.powerBound_eq] using Turing.poly_eval_le_powerBound p (2 ^ E)
  have h3 : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by
    rw [pow_succ']
    have : 1 ≤ 2 ^ E := Nat.pow_pos (by decide)
    omega
  have h4 : (2 ^ E + 1) ^ p.natDegree ≤ 2 ^ (p.natDegree * (E + 1)) := by
    calc (2 ^ E + 1) ^ p.natDegree ≤ (2 ^ (E + 1)) ^ p.natDegree :=
        Nat.pow_le_pow_left h3 _
      _ = 2 ^ ((E + 1) * p.natDegree) := (pow_mul 2 (E + 1) p.natDegree).symm
      _ = 2 ^ (p.natDegree * (E + 1)) := by rw [Nat.mul_comm]
  have h5 : p.eval 1 ≤ 2 ^ p.eval 1 := nat_le_two_pow_self _
  calc p.eval m ≤ p.eval 1 * (2 ^ E + 1) ^ p.natDegree := h1.trans h2
    _ ≤ 2 ^ p.eval 1 * 2 ^ (p.natDegree * (E + 1)) := Nat.mul_le_mul h5 h4
    _ = 2 ^ (p.eval 1 + p.natDegree * (E + 1)) := (pow_add ..).symm

theorem inNEXPTIME_of_polyTimeVerifier {L : Lang} {V : Word → Bool} {q : Polynomial ℕ}
    (hV : TMPolyTime (fun z => if V z then [true] else []))
    (hspec : ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧ V (pair x w) = true) :
    InNEXPTIME Turing.turingCostModel L := by
  obtain ⟨v, t, ht, hdec⟩ := Turing.inP_of_polyTimeBool hV
  obtain ⟨pt, hpt⟩ := ht.poly
  let q_pair : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + q + Polynomial.C 1
  let p_time : Polynomial ℕ := Polynomial.C (pt.eval 1) + Polynomial.C pt.natDegree * (q_pair + Polynomial.C 1)
  refine ⟨fun z => V z = true, v, p_time, q, ?_, hspec⟩
  intro x w hw
  have hpair_le : (pair x w).length ≤ 2 ^ q_pair.eval x.length := by
    have hx : 2 * x.length + 2 ≤ 2 ^ (2 * x.length + 2) := nat_le_two_pow_self _
    have hpow1 : 2 ^ (2 * x.length + 2) ≤ 2 ^ (2 * x.length + 2 + q.eval x.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ q.eval x.length ≤ 2 ^ (2 * x.length + 2 + q.eval x.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [length_pair]
    simp only [q_pair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_add 2 (2 * x.length + 2 + q.eval x.length) 1, pow_one]
    omega
  have ht_le : t (pair x w).length ≤ 2 ^ p_time.eval x.length := by
    have h1 := hpt (pair x w).length
    have h2 := poly_eval_le_two_pow_of_le_two_pow pt hpair_le
    simpa [p_time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h1.trans h2
  obtain ⟨out, hhalt, hiff⟩ := hdec (pair x w)
  exact ⟨out, fun w' => Turing.turingCostModel.halts_mono (hhalt w') ht_le, hiff⟩

theorem inCoNEXPTIME_of_polyTimeVerifier {L : Lang} {V : Word → Bool} {q : Polynomial ℕ}
    (hV : TMPolyTime (fun z => if V z then [true] else []))
    (hspec : ∀ x : Word, co L x ↔ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧ V (pair x w) = true) :
    InCoNEXPTIME Turing.turingCostModel L :=
  inNEXPTIME_of_polyTimeVerifier hV hspec

private def thm48VecOkCand (p : Word) : Word :=
  let st := fst p
  let uN := fst st
  let w := sndWord st
  let ui := sndWord p
  let u := listGetWord ui w
  boolWord (!(isValidListWord isValidIntWord u).isEmpty && (listLengthUnaryWord u == uN))

private theorem polyTime_thm48VecOkCand (kit : PolyTimeKit) :
    TMPolyTime thm48VecOkCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst st
  have w := kit.comp kit.snd st
  have ui := kit.snd
  have u := polyTime_listGet kit ui w
  have hc := polyTime_and kit
    (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) u)
    (kit.wordEq (polyTime_listLengthUnary kit u) uN)
  refine tmpoly_congr (fun p => ?_) hc
  unfold thm48VecOkCand boolWord
  dsimp only
  simp only [not_isEmpty_ite_boolWord, Bool.and_assoc]

private def thm48StepOkCand (p : Word) : Word :=
  let st := fst p
  let uR := fst st
  let wRows := fst (sndWord st)
  let w := sndWord (sndWord st)
  let ui := sndWord p
  let u := listGetWord ui w
  let v := listGetWord (true :: ui) w
  let rowChecks := ofFnUnaryWithWord thm31EdgeValidRowCand uR (pair (pair u v) wRows)
  boolWord (rowChecks == ofFnUnaryWord (fun _ => [true]) uR)

private theorem polyTime_thm48StepOkCand (kit : PolyTimeKit) :
    TMPolyTime thm48StepOkCand := by
  have st := kit.fst
  have uR := kit.comp kit.fst st
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have w := kit.comp kit.snd (kit.comp kit.snd st)
  have ui := kit.snd
  have u := polyTime_listGet kit ui w
  have v := polyTime_listGet kit (kit.comp (kit.cons true) ui) w
  have rowChecks := polyTime_ofFnUnaryWith2 kit (polyTime_thm31EdgeValidRowCand kit) uR
    (kit.pair_fun (kit.pair_fun u v) wRows)
  have hc := kit.wordEq rowChecks (polyTime_ofFnUnary kit (kit.const [true]) uR)
  refine tmpoly_congr (fun p => ?_) hc
  unfold thm48StepOkCand boolWord
  dsimp only

def thm48PathOkWord (invalidAccept : Bool) (extra : ℕ) (z : Word) : Word :=
  let x := fst z
  let w := sndWord z
  if isPair2 x && !(isValidPackedRowsWord (fst x)).isEmpty && !(isValidNatWord (sndWord x)).isEmpty then
    let wp := fst x
    let wk := sndWord x
    let uN := fst3 wp
    let uR := snd3 wp
    let wRows := thd3 wp
    let wNumStates := natAddWord (natAddWord wk (encodeNat extra)) [true]
    if !(isValidListWord (fun _ => [true]) w).isEmpty &&
       (unaryToEncodeNatWord (listLengthUnaryWord w) == wNumStates) then
      let uWLen := listLengthUnaryWord w
      let uSteps := uWLen.tail
      boolWord
        ((ofFnUnaryWithWord thm48VecOkCand uWLen (pair uN w) ==
            ofFnUnaryWord (fun _ => [true]) uWLen) &&
          (ofFnUnaryWithWord thm48StepOkCand uSteps (pair uR (pair wRows w)) ==
            ofFnUnaryWord (fun _ => [true]) uSteps))
    else []
  else if invalidAccept then [true] else []

theorem polyTime_thm48PathOk (invalidAccept : Bool) (extra : ℕ) (kit : PolyTimeKit) :
    TMPolyTime (thm48PathOkWord invalidAccept extra) := by
  have x := kit.fst
  have w := kit.snd
  have wp := kit.comp kit.fst x
  have wk := kit.comp kit.snd x
  have hvx := polyTime_and kit
    (polyTime_and kit (kit.comp kit.isPair x) (polyTime_isValidPackedRows kit wp))
    (polyTime_isValidNat kit wk)
  have uN := polyTime_fst3 kit wp
  have uR := polyTime_snd3 kit wp
  have wRows := polyTime_thd3 kit wp
  have wNumStates := polyTime_natAdd kit (polyTime_natAdd kit wk (kit.const (encodeNat extra))) (kit.const [true])
  have uWLen := polyTime_listLengthUnary kit w
  have uSteps := kit.comp kit.tail uWLen
  have hvw := polyTime_and kit
    (polyTime_isValidList kit (kit.const [true]) w)
    (kit.wordEq (polyTime_unaryToEncodeNat kit uWLen) wNumStates)
  have hvecs := kit.wordEq
    (polyTime_ofFnUnaryWith2 kit (polyTime_thm48VecOkCand kit) uWLen (kit.pair_fun uN w))
    (polyTime_ofFnUnary kit (kit.const [true]) uWLen)
  have hsteps := kit.wordEq
    (polyTime_ofFnUnaryWith2 kit (polyTime_thm48StepOkCand kit) uSteps (kit.pair_fun uR (kit.pair_fun wRows w)))
    (polyTime_ofFnUnary kit (kit.const [true]) uSteps)
  have hbody := kit.ite hvw (polyTime_and kit hvecs hsteps) (kit.const [])
  have hinv := kit.const (if invalidAccept then [true] else [])
  refine tmpoly_congr (fun z => ?_) (kit.ite hvx hbody hinv)
  unfold thm48PathOkWord boolWord isPair2
  dsimp only
  simp only [not_isEmpty_ite_boolWord, Bool.and_assoc]

private theorem thm48PathOkWord_sound_valid {invalidAccept : Bool} {extra n r k : ℕ}
    (P : Rows n r) {w : Word}
    (h : (!(thm48PathOkWord invalidAccept extra
      (pair (SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)) w)).isEmpty) = true) :
    ∃ z : Vec n, PathFrom P.Step z (k + extra) := by
  let x := SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)
  have h1 : ([true] : Word) = encodeNat 1 := by decide
  have hx_pair : isPair2 x = true := (isPair2_iff x).mpr ⟨_, _, rfl⟩
  have hfst_x : fst x = encodePackedRows ⟨n, r, P⟩ := fst_pair _ _
  have hsnd_x : sndWord x = encodeNat k := sndWord_pair _ _
  have hv_p : (!(isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
    (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
  have hv_k : (!(isValidNatWord (encodeNat k)).isEmpty) = true :=
    (isValidNatWord_eq_true_iff _).mpr (by simp)
  unfold thm48PathOkWord at h
  dsimp only at h
  rw [fst_pair, sndWord_pair, hfst_x, hsnd_x, hx_pair, hv_p, hv_k] at h
  simp only [Bool.and_self, ↓reduceIte] at h
  have huN_eq : fst3 (encodePackedRows ⟨n, r, P⟩) = unary n := by unfold encodePackedRows; rw [fst3_pair3]
  have huR_eq : snd3 (encodePackedRows ⟨n, r, P⟩) = unary r := by unfold encodePackedRows; rw [snd3_pair3]
  have hth3_eq : thd3 (encodePackedRows ⟨n, r, P⟩) =
      encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) := by
    unfold encodePackedRows; simp [thd3, fst_pair, sndWord_pair]
  rw [huN_eq, huR_eq] at h
  split at h
  · rename_i hvw
    rw [Bool.and_eq_true, beq_iff_eq] at hvw
    obtain ⟨uWords, huW_eq, _⟩ := (isValidListWord_eq_true_iff _ w).mp hvw.1
    subst huW_eq
    have hlen_u : uWords.length = k + extra + 1 := by
      have hlen_e := hvw.2
      rw [listLengthUnaryWord_encodeList, unaryToEncodeNatWord_unary, h1,
        natAddWord_encodeNat, natAddWord_encodeNat] at hlen_e
      exact encodeNat_injective hlen_e
    rw [listLengthUnaryWord_encodeList, hlen_u] at h
    have htail_u : (unary (k + extra + 1)).tail = unary (k + extra) := by
      rw [unary, List.replicate_succ]; rfl
    rw [htail_u, not_isEmpty_boolWord, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    have hid := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
    have hvecs_eq := h.1
    rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hvecs_eq
    have hdec_v := congrArg (decodeList (some : Word → Option Word)) hvecs_eq
    rw [hid, hid] at hdec_v
    have hm_v := Option.some.inj hdec_v
    have hvec_spec : ∀ t : Fin (k + extra + 1), ∃ u : Vec n,
        uWords[t.val]'(by omega) = encodeList encodeInt (List.ofFn u) := by
      intro t
      have ht := congrArg (fun l : List Word => l[t.val]?) hm_v
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
        Option.some.injEq, List.getElem_map, List.getElem_finRange, List.getElem_map] at ht
      simp only [Fin.coe_cast, fst_pair, sndWord_pair] at ht
      have hok_t : (!(thm48VecOkCand (pair (pair (unary n) (encodeList id uWords)) (unary t.val))).isEmpty) = true := by
        rw [ht]; rfl
      unfold thm48VecOkCand at hok_t
      dsimp only at hok_t
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        listGetWord_encodeList t.val uWords (by omega), not_isEmpty_boolWord,
        Bool.and_eq_true, beq_iff_eq] at hok_t
      obtain ⟨ls, hls_eq, hls_all⟩ := (isValidListWord_eq_true_iff isValidIntWord _).mp hok_t.1
      have hls_len : ls.length = n := by
        rw [hls_eq, listLengthUnaryWord_encodeList] at hok_t
        exact unary_injective hok_t.2
      have hchoose : ∀ j : Fin n, ∃ z : ℤ, ls[j.val]'(by omega) = encodeInt z := fun j => by
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
          ((isValidIntWord_eq_true_iff _).mp (hls_all _ (List.getElem_mem (l := ls) (n := j.val) (by omega))))
        exact ⟨z, (decodeInt_eq_some_iff _ z).mp hz⟩
      refine ⟨fun j => (hchoose j).choose, ?_⟩
      rw [hls_eq, encodeList_eq_encodeList_id encodeInt]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp [hls_len]
      · intro j hj _
        simp only [List.getElem_map, List.getElem_ofFn]
        exact (hchoose ⟨j, by omega⟩).choose_spec
    let seq : ℕ → Vec n := fun t =>
      if ht : t < k + extra + 1 then (hvec_spec ⟨t, ht⟩).choose else 0
    have hsteps_eq := h.2
    rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hsteps_eq
    have hdec_s := congrArg (decodeList (some : Word → Option Word)) hsteps_eq
    rw [hid, hid] at hdec_s
    have hm_s := Option.some.inj hdec_s
    refine ⟨seq 0, seq, rfl, fun t ht => ?_⟩
    have hs := congrArg (fun l : List Word => l[t]?) hm_s
    rw [List.getElem?_eq_getElem (by simp; exact ht), List.getElem?_eq_getElem (by simp; exact ht),
      Option.some.injEq, List.getElem_map, List.getElem_finRange, List.getElem_map] at hs
    simp only [Fin.coe_cast, fst_pair, sndWord_pair] at hs
    have hok_s : (!(thm48StepOkCand (pair (pair (unary r)
        (pair (thd3 (encodePackedRows ⟨n, r, P⟩)) (encodeList id uWords))) (unary t))).isEmpty) = true := by
      rw [hs]; rfl
    unfold thm48StepOkCand at hok_s
    dsimp only at hok_s
    rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
      show (true :: unary t) = unary (t + 1) from List.replicate_succ.symm,
      listGetWord_encodeList t uWords (by omega),
      listGetWord_encodeList (t + 1) uWords (by omega),
      not_isEmpty_boolWord, beq_iff_eq, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hok_s
    have hdec_r := congrArg (decodeList (some : Word → Option Word)) hok_s
    rw [hid, hid] at hdec_r
    have hm_r := Option.some.inj hdec_r
    intro row_j
    have hrj := congrArg (fun l : List Word => l[row_j.val]?) hm_r
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      Option.some.injEq, List.getElem_map, List.getElem_finRange, List.getElem_map] at hrj
    simp only [Fin.coe_cast, fst_pair, sndWord_pair] at hrj
    have hrow_ok : (!(thm31EdgeValidRowCand (pair (pair (pair (uWords[t]'(by omega))
        (uWords[t + 1]'(by omega))) (thd3 (encodePackedRows ⟨n, r, P⟩))) (unary row_j.val))).isEmpty) = true := by
      rw [hrj]; rfl
    have hu_t : uWords[t]'(by omega) = encodeList encodeInt (List.ofFn (seq t)) := by
      dsimp only [seq]
      rw [dif_pos (by omega)]
      exact (hvec_spec ⟨t, by omega⟩).choose_spec
    have hu_t1 : uWords[t + 1]'(by omega) = encodeList encodeInt (List.ofFn (seq (t + 1))) := by
      dsimp only [seq]
      rw [dif_pos (by omega)]
      exact (hvec_spec ⟨t + 1, by omega⟩).choose_spec
    unfold thm31EdgeValidRowCand at hrow_ok
    simp only [fst_pair, sndWord_pair] at hrow_ok
    rw [hu_t, hu_t1, hth3_eq,
      encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
      listGetWord_encodeList row_j.val _ (by simp), List.getElem_map, List.getElem_ofFn] at hrow_ok
    unfold encodeRow at hrow_ok
    rw [fst3_pair3, snd3_pair3, thd3_pair3, intDotWord_encodeFinVec, intDotWord_encodeFinVec,
      intAddWord_encodeInt, intLeWord_encodeInt, not_isEmpty_boolWord, decide_eq_true_eq] at hrow_ok
    change P.rhs row_j ≤ P.lhs row_j (seq t, seq (t + 1))
    rw [Rows.lhs_eq]
    exact hrow_ok
  · simp at h

private theorem short_path_of_path {n r m b : ℕ} (P : Rows n r)
    (hH : SLC.IntegerHull.Box.Height P (2 ^ b))
    {z0 : Vec n} (hp : PathFrom P.Step z0 m) :
    ∃ u : Fin (m + 1) → Vec n,
      (∀ t : Fin m, P.Step (u t.castSucc) (u t.succ)) ∧
      ∀ t j, (u t j).natAbs < 2 ^ SLC.Branching.Short.bits ((m + 1) * n) (b + 1) := by
  let N := (m + 1) * n
  let eqv : Fin (m + 1) × Fin n ≃ Fin N := finProdFinEquiv
  let a : (Fin m × Fin r) → Fin N → ℤ := fun p col =>
    let q := eqv.symm col
    if q.1 = p.1.castSucc then P.A p.2 q.2
    else if q.1 = p.1.succ then P.B p.2 q.2
    else 0
  let c : (Fin m × Fin r) → ℤ := fun p => P.rhs p.2
  have ha : ∀ p col, (a p col).natAbs ≤ 2 ^ (b + 1) := fun p col => by
    have h2 : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [a]
    split_ifs
    · exact ((hH p.2).2.1 _).trans h2
    · exact ((hH p.2).2.2 _).trans h2
    · simp
  have hc : ∀ p, (c p).natAbs ≤ 2 ^ (b + 1) := fun p =>
    (hH p.2).1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hgood_iff : ∀ v : Vec N,
      SLC.Branching.Short.Good a c v ↔
        ∀ t : Fin m, P.Step (fun j => v (eqv (t.castSucc, j))) (fun j => v (eqv (t.succ, j))) := by
    intro v
    have hsum_eq : ∀ (p : Fin m × Fin r),
        ∑ col : Fin N, a p col * v col =
          P.lhs p.2 (fun j => v (eqv (p.1.castSucc, j)), fun j => v (eqv (p.1.succ, j))) := by
      intro p
      rw [Rows.lhs_eq, ← eqv.sum_comp, Fintype.sum_prod_type]
      have hne_succ : p.1.succ ≠ p.1.castSucc := fun heq => by
        have hv := congrArg Fin.val heq
        simp at hv
      have hs : (∑ s : Fin (m + 1), ∑ j : Fin n, a p (eqv (s, j)) * v (eqv (s, j))) =
          (∑ j : Fin n, P.A p.2 j * v (eqv (p.1.castSucc, j))) +
            ∑ j : Fin n, P.B p.2 j * v (eqv (p.1.succ, j)) := by
        have hterm : ∀ s : Fin (m + 1),
            ∑ j : Fin n, a p (eqv (s, j)) * v (eqv (s, j)) =
              if s = p.1.castSucc then ∑ j : Fin n, P.A p.2 j * v (eqv (p.1.castSucc, j))
              else if s = p.1.succ then ∑ j : Fin n, P.B p.2 j * v (eqv (p.1.succ, j))
              else 0 := fun s => by
          by_cases h1 : s = p.1.castSucc
          · subst h1
            simp only [a, Equiv.symm_apply_apply, ↓reduceIte]
          · by_cases h2 : s = p.1.succ
            · subst h2
              simp only [a, Equiv.symm_apply_apply, hne_succ, ↓reduceIte]
            · simp only [a, Equiv.symm_apply_apply, h1, h2, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        simp_rw [hterm]
        have hsub : (∑ s ∈ Finset.univ.erase p.1.castSucc,
            if s = p.1.succ then ∑ j : Fin n, P.B p.2 j * v (eqv (p.1.succ, j)) else 0) =
            ∑ j : Fin n, P.B p.2 j * v (eqv (p.1.succ, j)) := by
          rw [Finset.sum_ite_eq']
          simp [hne_succ]
        have hsplit : (∑ s : Fin (m + 1),
            if s = p.1.castSucc then ∑ j : Fin n, P.A p.2 j * v (eqv (p.1.castSucc, j))
            else if s = p.1.succ then ∑ j : Fin n, P.B p.2 j * v (eqv (p.1.succ, j)) else 0) =
            (∑ j : Fin n, P.A p.2 j * v (eqv (p.1.castSucc, j))) +
            ∑ s ∈ Finset.univ.erase p.1.castSucc,
              if s = p.1.succ then ∑ j : Fin n, P.B p.2 j * v (eqv (p.1.succ, j)) else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1.castSucc)]
          simp only [↓reduceIte, add_right_inj]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [if_neg (Finset.mem_erase.mp hs).1]
        rw [hsplit, hsub]
      exact hs
    constructor
    · intro hg t row_i
      have hgt := hg (t, row_i)
      dsimp only [c] at hgt
      rw [hsum_eq (t, row_i)] at hgt
      exact hgt
    · intro hstep ⟨t, row_i⟩
      dsimp only [c]
      rw [hsum_eq (t, row_i)]
      exact hstep t row_i
  obtain ⟨z, _, hz⟩ := hp
  have ok : ∃ v : Vec N, SLC.Branching.Short.Good a c v := by
    refine ⟨fun col => z (eqv.symm col).1.val (eqv.symm col).2, (hgood_iff _).mpr fun t => ?_⟩
    simpa [Equiv.symm_apply_apply] using hz t.val t.isLt
  obtain ⟨v, hvg, hvb⟩ := SLC.Branching.Short.integer a c ha hc ok
  refine ⟨fun t j => v (eqv (t, j)), (hgood_iff v).mp hvg, fun t j => hvb (eqv (t, j))⟩

private theorem length_encodeList_le_const {α : Type} (f : α → Word) (xs : List α) (M : ℕ)
    (hM : ∀ y ∈ xs, (f y).length ≤ M) :
    (encodeList f xs).length ≤ xs.length * (2 * M + 2) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [encodeList_cons, length_pair, List.length_cons]
    rw [Nat.add_mul, one_mul]
    have hy : (f y).length ≤ M := hM y (by simp)
    have hys := ih (fun z hz => hM z (by simp [hz]))
    omega

private noncomputable def thm48WitExpPoly : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X + Polynomial.C 18

private theorem thm48PathOkWord_complete_valid {invalidAccept : Bool} {extra n r k : ℕ}
    (hextra : extra ≤ 1) (P : Rows n r) {z0 : Vec n} (hp : PathFrom P.Step z0 (k + extra)) :
    let x := SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)
    ∃ w : Word, w.length ≤ 2 ^ thm48WitExpPoly.eval x.length ∧
      (!(thm48PathOkWord invalidAccept extra (pair x w)).isEmpty) = true := by
  intro x
  have hconv := SLC.Complexity.Thresholds.encodeThresholdInput_converse_bounds P k
  have hk_lt : k < 2 ^ x.length := hconv.1
  have hn_le : n ≤ x.length := hconv.2.2.2.1
  have hH : SLC.IntegerHull.Box.Height P (2 ^ x.length) := hconv.2.2.2.2.2.2.1
  obtain ⟨u, hu_step, hu_bd⟩ := short_path_of_path P hH hp
  let vecWord : Fin (k + extra + 1) → Word := fun t => encodeList encodeInt (List.ofFn (u t))
  let w := encodeList id (List.ofFn vecWord)
  have hL_pow : 1 ≤ 2 ^ x.length := Nat.pow_pos (by decide)
  have hk2 : k + extra + 1 ≤ 2 ^ (x.length + 1) := by
    rw [pow_succ']
    omega
  have hbits_le : SLC.Branching.Short.bits ((k + extra + 1) * n) (x.length + 1) ≤
      2 ^ (4 * x.length + 12) := by
    have hn2 : n ≤ 2 ^ (x.length + 1) := hn_le.trans ((nat_le_two_pow_self _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
    have hN_le : (k + extra + 1) * n ≤ 2 ^ (2 * x.length + 2) := by
      calc (k + extra + 1) * n ≤ 2 ^ (x.length + 1) * 2 ^ (x.length + 1) := Nat.mul_le_mul hk2 hn2
        _ = 2 ^ (2 * x.length + 2) := by rw [← pow_add]; congr 1; omega
    unfold SLC.Branching.Short.bits SLC.IntegerHull.Box.edgeBits
      SLC.IntegerHull.Box.rayExponent SLC.Branching.Short.widths
    set N := (k + extra + 1) * n
    set L := x.length
    have hN1 : N + 1 ≤ 2 ^ (2 * L + 3) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ (2 * L + 2) := Nat.pow_pos (by decide)
      omega
    have h4N1 : 4 * N + 1 ≤ 2 ^ (2 * L + 5) := by
      have hp5 : 2 ^ (2 * L + 5) = 8 * 2 ^ (2 * L + 2) := by ring
      have : 1 ≤ 2 ^ (2 * L + 2) := Nat.pow_pos (by decide)
      omega
    have hb3 : (L + 1) + 2 ≤ 2 ^ (L + 2) := by
      have hL : L ≤ 2 ^ L := nat_le_two_pow_self _
      have hp2 : 2 ^ (L + 2) = 4 * 2 ^ L := by ring
      omega
    have hbig : 1 + (4 * N + 1) + (L + 1) ≤ 2 ^ (2 * L + 6) := by
      have hL : L ≤ 2 ^ (2 * L + 2) := (nat_le_two_pow_self L).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hp6 : 2 ^ (2 * L + 6) = 16 * 2 ^ (2 * L + 2) := by ring
      have : 1 ≤ 2 ^ (2 * L + 2) := Nat.pow_pos (by decide)
      omega
    have hmul1 : ((L + 1) + 2) * (N + 1) ≤ 2 ^ (3 * L + 5) := by
      calc ((L + 1) + 2) * (N + 1) ≤ 2 ^ (L + 2) * 2 ^ (2 * L + 3) := Nat.mul_le_mul hb3 hN1
        _ = 2 ^ (3 * L + 5) := by rw [← pow_add]; congr 1; omega
    have hmul2 : (1 + (4 * N + 1) + (L + 1)) * (4 * N + 1) ≤ 2 ^ (4 * L + 11) := by
      calc (1 + (4 * N + 1) + (L + 1)) * (4 * N + 1) ≤ 2 ^ (2 * L + 6) * 2 ^ (2 * L + 5) :=
          Nat.mul_le_mul hbig h4N1
        _ = 2 ^ (4 * L + 11) := by rw [← pow_add]; congr 1; omega
    have h1 : 4 * N + 1 ≤ 2 ^ (4 * L + 10) := h4N1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : ((L + 1) + 2) * (N + 1) + 1 ≤ 2 ^ (4 * L + 10) := by
      have hp : 1 ≤ 2 ^ (4 * L + 9) := Nat.pow_pos (by decide)
      have h2'' := hmul1.trans (Nat.pow_le_pow_right (by decide) (by omega : 3 * L + 5 ≤ 4 * L + 9))
      have hp10 : 2 ^ (4 * L + 10) = 2 * 2 ^ (4 * L + 9) := by ring
      omega
    have hp11 : 2 ^ (4 * L + 11) = 2 * 2 ^ (4 * L + 10) := by ring
    have hp12 : 2 ^ (4 * L + 12) = 4 * 2 ^ (4 * L + 10) := by ring
    omega
  have hw_len : w.length ≤ 2 ^ thm48WitExpPoly.eval x.length := by
    have hcoord : ∀ t j, (encodeInt (u t j)).length ≤ 2 ^ (4 * x.length + 12) + 2 := by
      intro t j
      have hlt : (u t j).natAbs < 2 ^ (2 ^ (4 * x.length + 12)) :=
        (hu_bd t j).trans_le (Nat.pow_le_pow_right (by decide) hbits_le)
      exact Decision.length_encodeInt_le_of_lt hlt
    have hvec_len : ∀ t, (vecWord t).length ≤ 2 ^ (5 * x.length + 15) := by
      intro t
      have hl := length_encodeList_le_const encodeInt (List.ofFn (u t)) (2 ^ (4 * x.length + 12) + 2)
        (fun z hz => by rw [List.mem_ofFn] at hz; obtain ⟨j, rfl⟩ := hz; exact hcoord t j)
      rw [List.length_ofFn] at hl
      have hn2 : n ≤ 2 ^ x.length := hn_le.trans (nat_le_two_pow_self _)
      have hpow1 : 1 ≤ 2 ^ (4 * x.length + 12) := Nat.pow_pos (by decide)
      have h2m2 : 2 * (2 ^ (4 * x.length + 12) + 2) + 2 ≤ 2 ^ (4 * x.length + 15) := by
        have hp15 : 2 ^ (4 * x.length + 15) = 8 * 2 ^ (4 * x.length + 12) := by ring
        omega
      calc (vecWord t).length ≤ n * (2 * (2 ^ (4 * x.length + 12) + 2) + 2) := hl
        _ ≤ 2 ^ x.length * 2 ^ (4 * x.length + 15) := Nat.mul_le_mul hn2 h2m2
        _ = 2 ^ (5 * x.length + 15) := by rw [← pow_add]; congr 1; omega
    have htot := length_encodeList_le_const id (List.ofFn vecWord) (2 ^ (5 * x.length + 15))
      (fun v' hv' => by rw [List.mem_ofFn] at hv'; obtain ⟨t, rfl⟩ := hv'; exact hvec_len t)
    rw [List.length_ofFn] at htot
    have hpow2 : 1 ≤ 2 ^ (5 * x.length + 15) := Nat.pow_pos (by decide)
    have h2v : 2 * 2 ^ (5 * x.length + 15) + 2 ≤ 2 ^ (5 * x.length + 17) := by
      have hp17 : 2 ^ (5 * x.length + 17) = 4 * 2 ^ (5 * x.length + 15) := by ring
      omega
    have heval : thm48WitExpPoly.eval x.length = 6 * x.length + 18 := by
      simp [thm48WitExpPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [heval]
    calc w.length ≤ (k + extra + 1) * (2 * 2 ^ (5 * x.length + 15) + 2) := htot
      _ ≤ 2 ^ (x.length + 1) * 2 ^ (5 * x.length + 17) := Nat.mul_le_mul hk2 h2v
      _ = 2 ^ (6 * x.length + 18) := by rw [← pow_add]; congr 1; omega
  have hok_w : (!(thm48PathOkWord invalidAccept extra (pair x w)).isEmpty) = true := by
    have h1 : ([true] : Word) = encodeNat 1 := by decide
    have hx_pair : isPair2 x = true := (isPair2_iff x).mpr ⟨_, _, rfl⟩
    have hfst_x : fst x = encodePackedRows ⟨n, r, P⟩ := fst_pair _ _
    have hsnd_x : sndWord x = encodeNat k := sndWord_pair _ _
    have hv_p : (!(isValidPackedRowsWord (encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hv_k : (!(isValidNatWord (encodeNat k)).isEmpty) = true :=
      (isValidNatWord_eq_true_iff _).mpr (by simp)
    have huN_eq : fst3 (encodePackedRows ⟨n, r, P⟩) = unary n := by unfold encodePackedRows; rw [fst3_pair3]
    have huR_eq : snd3 (encodePackedRows ⟨n, r, P⟩) = unary r := by unfold encodePackedRows; rw [snd3_pair3]
    have hth3_eq : thd3 (encodePackedRows ⟨n, r, P⟩) =
        encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
          (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) := by
      unfold encodePackedRows; simp [thd3, fst_pair, sndWord_pair]
    unfold thm48PathOkWord
    dsimp only
    rw [fst_pair, sndWord_pair, hfst_x, hsnd_x, hx_pair, hv_p, hv_k]
    simp only [Bool.and_self, ↓reduceIte, huN_eq, huR_eq]
    have hw_v : (!(isValidListWord (fun _ => [true]) w).isEmpty) = true :=
      (isValidListWord_eq_true_iff _ _).mpr ⟨List.ofFn vecWord, rfl, fun _ _ => rfl⟩
    have hw_ulen : listLengthUnaryWord w = unary (k + extra + 1) := by
      dsimp only [w]
      rw [listLengthUnaryWord_encodeList, List.length_ofFn]
    have hw_len_ok : (unaryToEncodeNatWord (listLengthUnaryWord w) ==
        natAddWord (natAddWord (encodeNat k) (encodeNat extra)) [true]) = true := by
      rw [hw_ulen, unaryToEncodeNatWord_unary, h1, natAddWord_encodeNat, natAddWord_encodeNat,
        beq_self_eq_true]
    rw [if_pos (by simp only [hw_v, hw_len_ok, Bool.and_self]), hw_ulen]
    have htail_u : (unary (k + extra + 1)).tail = unary (k + extra) := by
      rw [unary, List.replicate_succ]; rfl
    rw [htail_u, not_isEmpty_boolWord, Bool.and_eq_true]
    constructor
    · rw [beq_iff_eq, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro t _
      unfold thm48VecOkCand
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      dsimp only [w]
      rw [listGetWord_encodeList t.val _ (by simp; omega), List.getElem_ofFn]
      dsimp only [vecWord]
      have hv_t : (!(isValidListWord isValidIntWord (encodeList encodeInt (List.ofFn (u t)))).isEmpty) = true :=
        (isValidListWord_eq_true_iff _ _).mpr ⟨(List.ofFn (u t)).map encodeInt,
          encodeList_eq_encodeList_id _ _, fun w' hw' => by
            rw [List.mem_map] at hw'; obtain ⟨z, _, rfl⟩ := hw'
            exact (isValidIntWord_eq_true_iff _).mpr (by simp)⟩
      have hl_t : (listLengthUnaryWord (encodeList encodeInt (List.ofFn (u t))) == unary n) = true := by
        rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
          List.length_ofFn, beq_self_eq_true]
      simp only [hv_t, hl_t, Bool.and_self, boolWord_true]
    · rw [beq_iff_eq, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro t _
      unfold thm48StepOkCand
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        show (true :: unary t.val) = unary (t.val + 1) from List.replicate_succ.symm]
      dsimp only [w]
      rw [listGetWord_encodeList t.val _ (by simp),
        listGetWord_encodeList (t.val + 1) _ (by simp),
        List.getElem_ofFn, List.getElem_ofFn]
      have hrows_eq : ofFnUnaryWithWord thm31EdgeValidRowCand (unary r)
          (pair (pair (vecWord ⟨t.val, by omega⟩) (vecWord ⟨t.val + 1, by omega⟩))
            (thd3 (encodePackedRows ⟨n, r, P⟩))) =
          ofFnUnaryWord (fun _ => [true]) (unary r) := by
        rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro row_j _
        unfold thm31EdgeValidRowCand
        simp only [fst_pair, sndWord_pair]
        rw [hth3_eq,
          encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
          listGetWord_encodeList row_j.val _ (by simp), List.getElem_map, List.getElem_ofFn]
        unfold encodeRow
        dsimp only [vecWord]
        rw [fst3_pair3, snd3_pair3, thd3_pair3, intDotWord_encodeFinVec, intDotWord_encodeFinVec,
          intAddWord_encodeInt, intLeWord_encodeInt]
        have hv_row := hu_step t row_j
        change P.rhs row_j ≤ P.lhs row_j (u t.castSucc, u t.succ) at hv_row
        rw [Rows.lhs_eq] at hv_row
        have hcast : t.castSucc = ⟨t.val, by omega⟩ := rfl
        have hsucc : t.succ = ⟨t.val + 1, by omega⟩ := rfl
        rw [hcast, hsucc] at hv_row
        simp only [hv_row, decide_true, boolWord_true]
      rw [hrows_eq, beq_self_eq_true]
      rfl
  exact ⟨w, hw_len, hok_w⟩

private theorem intTimeLeLang_eq_threshold :
    SLC.Master.intTimeLeLang = SLC.Complexity.Thresholds.integerRuntimeThresholdLang :=
  rfl

theorem integerRuntimeThresholdLang_inCoNEXPTIME :
    InCoNEXPTIME Turing.turingCostModel SLC.Complexity.Thresholds.integerRuntimeThresholdLang := by
  refine inCoNEXPTIME_of_polyTimeVerifier
    (V := fun z => !(thm48PathOkWord true 1 z).isEmpty) (q := thm48WitExpPoly) ?_ ?_
  · refine tmpoly_congr (fun z => ?_)
      (RegDSL.regDSL_kit.ite
        (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
          (polyTime_thm48PathOk true 1 RegDSL.regDSL_kit))
        (RegDSL.regDSL_kit.const []) (RegDSL.regDSL_kit.const [true]))
    cases (thm48PathOkWord true 1 z).isEmpty <;> rfl
  · intro x
    rw [mem_co]
    cases hx : SLC.Complexity.Thresholds.decodeThresholdInput x with
    | none =>
      constructor
      · intro _
        refine ⟨[], Nat.zero_le _, ?_⟩
        unfold thm48PathOkWord
        dsimp only
        rw [fst_pair]
        have hbad : (isPair2 x && !(isValidPackedRowsWord (fst x)).isEmpty && !(isValidNatWord (sndWord x)).isEmpty) = false := by
          cases hcond : (isPair2 x && !(isValidPackedRowsWord (fst x)).isEmpty && !(isValidNatWord (sndWord x)).isEmpty)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨hp, hvp⟩, hvk⟩ := hcond
            obtain ⟨wp, wk, rfl⟩ := (isPair2_iff x).mp hp
            rw [fst_pair] at hvp
            rw [sndWord_pair] at hvk
            obtain ⟨n, r, P, hdp⟩ := (isValidPackedRowsWord_iff_exists wp).mp hvp
            obtain ⟨k, hdk⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wk).mp hvk)
            have hwk := (decodeNat_eq_some_iff wk k).mp hdk
            have heq : pair wp wk = SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) := by
              rw [hdp, hwk]; rfl
            rw [heq, SLC.Complexity.Thresholds.decodeThresholdInput_encodeThresholdInput] at hx
            simp at hx
        rw [hbad]
        simp
      · rintro _ ⟨n, r, P, k, hdec, _⟩
        rw [hx] at hdec; simp at hdec
    | some X =>
      rcases X with ⟨⟨n, r, P⟩, k⟩
      have hx_eq : x = SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) :=
        (SLC.Complexity.Thresholds.decodeThresholdInput_eq_some_iff x (⟨n, r, P⟩, k)).mp hx
      subst hx_eq
      constructor
      · intro hnot
        have hex : ∃ z : Vec n, PathFrom P.Step z (k + 1) := by
          by_contra hnone
          push Not at hnone
          exact hnot ⟨n, r, P, k, SLC.Complexity.Thresholds.decodeThresholdInput_encodeThresholdInput _,
            (SLC.BoundedGraph.cap_iff (R := P.Step) (k := k)).mpr hnone⟩
        obtain ⟨z0, hp⟩ := hex
        exact thm48PathOkWord_complete_valid (invalidAccept := true) (extra := 1) le_rfl P hp
      · rintro ⟨w, _, hok⟩ ⟨n', r', P', k', hdec, hcap⟩
        rw [SLC.Complexity.Thresholds.decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        obtain ⟨z0, hp⟩ := thm48PathOkWord_sound_valid P hok
        have hle := hcap z0 (k + 1) hp
        omega

theorem intTimeLeLang_inCoNEXPTIME :
    InCoNEXPTIME Turing.turingCostModel SLC.Master.intTimeLeLang := by
  rw [intTimeLeLang_eq_threshold]
  exact integerRuntimeThresholdLang_inCoNEXPTIME

def integerExactRuntimePathLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    SLC.Complexity.Thresholds.decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    SLC.TimedRows.Path P.Step k

theorem integerExactRuntimePathLang_inNEXPTIME :
    InNEXPTIME Turing.turingCostModel integerExactRuntimePathLang := by
  refine inNEXPTIME_of_polyTimeVerifier
    (V := fun z => !(thm48PathOkWord false 0 z).isEmpty) (q := thm48WitExpPoly) ?_ ?_
  · refine tmpoly_congr (fun z => ?_)
      (RegDSL.regDSL_kit.ite
        (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
          (polyTime_thm48PathOk false 0 RegDSL.regDSL_kit))
        (RegDSL.regDSL_kit.const []) (RegDSL.regDSL_kit.const [true]))
    cases (thm48PathOkWord false 0 z).isEmpty <;> rfl
  · intro x
    cases hx : SLC.Complexity.Thresholds.decodeThresholdInput x with
    | none =>
      constructor
      · rintro ⟨n, r, P, k, hdec, _⟩; rw [hx] at hdec; simp at hdec
      · rintro ⟨w, _, hok⟩
        exfalso
        unfold thm48PathOkWord at hok
        dsimp only at hok
        rw [fst_pair] at hok
        have hbad : (isPair2 x && !(isValidPackedRowsWord (fst x)).isEmpty && !(isValidNatWord (sndWord x)).isEmpty) = false := by
          cases hcond : (isPair2 x && !(isValidPackedRowsWord (fst x)).isEmpty && !(isValidNatWord (sndWord x)).isEmpty)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨hp, hvp⟩, hvk⟩ := hcond
            obtain ⟨wp, wk, rfl⟩ := (isPair2_iff x).mp hp
            rw [fst_pair] at hvp
            rw [sndWord_pair] at hvk
            obtain ⟨n, r, P, hdp⟩ := (isValidPackedRowsWord_iff_exists wp).mp hvp
            obtain ⟨k, hdk⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wk).mp hvk)
            have heq : pair wp wk = SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) := by
              rw [hdp, (decodeNat_eq_some_iff wk k).mp hdk]; rfl
            rw [heq, SLC.Complexity.Thresholds.decodeThresholdInput_encodeThresholdInput] at hx
            simp at hx
        rw [hbad] at hok
        simp at hok
    | some X =>
      rcases X with ⟨⟨n, r, P⟩, k⟩
      have hx_eq : x = SLC.Complexity.Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) :=
        (SLC.Complexity.Thresholds.decodeThresholdInput_eq_some_iff x (⟨n, r, P⟩, k)).mp hx
      subst hx_eq
      constructor
      · rintro ⟨n', r', P', k', hdec, z, hz⟩
        rw [SLC.Complexity.Thresholds.decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        exact thm48PathOkWord_complete_valid (invalidAccept := false) (extra := 0) (by decide) P
          (by simpa using ⟨z, rfl, hz⟩ : PathFrom P.Step (z 0) (k + 0))
      · rintro ⟨w, _, hok⟩
        obtain ⟨z0, hp⟩ := thm48PathOkWord_sound_valid P hok
        obtain ⟨seq, _, hseq⟩ := hp
        exact ⟨n, r, P, k, SLC.Complexity.Thresholds.decodeThresholdInput_encodeThresholdInput _, seq,
          fun t ht => hseq t (by omega)⟩

theorem integerExactRuntimeLang_inNEXPTIME_inter_CoNEXPTIME :
    ∃ L₁ L₂ : Lang,
      InNEXPTIME Turing.turingCostModel L₁ ∧
      InCoNEXPTIME Turing.turingCostModel L₂ ∧
      ∀ w : Word, SLC.Complexity.Thresholds.integerExactRuntimeLang w ↔ L₁ w ∧ L₂ w := by
  refine ⟨integerExactRuntimePathLang, SLC.Complexity.Thresholds.integerRuntimeThresholdLang,
    integerExactRuntimePathLang_inNEXPTIME, integerRuntimeThresholdLang_inCoNEXPTIME, fun w => ?_⟩
  constructor
  · rintro ⟨n, r, P, k, hw, hpath, hmax⟩
    refine ⟨⟨n, r, P, k, hw, hpath⟩, ⟨n, r, P, k, hw, fun z t ⟨seq, _, hseq⟩ => ?_⟩⟩
    exact hmax t ⟨seq, fun i hi => hseq i hi⟩
  · rintro ⟨⟨n, r, P, k, hw, hpath⟩, ⟨n', r', P', k', hw', hcap⟩⟩
    rw [hw] at hw'
    cases Option.some.inj hw'
    exact ⟨n, r, P, k, hw, hpath, fun m ⟨seq, hseq⟩ => hcap (seq 0) m ⟨seq, rfl, hseq⟩⟩

end Chunk4A_CoNEXPTIME

/-! ## Section 4B: `EXPTIME` Infrastructure, `ratLPFeasibleWord`, and Theorem 45 -/

section Chunk4B_EXPTIME_Infra

section ExpBinLoop

open _root_.Complexity.StackMachine (Registers branch set_same set_other)
open _root_.Complexity.StackProgram
open _root_.Complexity.StackWords
open _root_.Complexity.Binary

local notation "regSet" => _root_.Complexity.StackMachine.set

private def expLoop_decOrZeroProg {k : ℕ} (D C : Fin (k + 1)) : Program k (Fin 9) where
  start := 0
  code := fun q =>
    if q = 0 then .pop D 1 2 3
    else if q = 1 then .pop C 6 5 5
    else if q = 2 then .push C false 0
    else if q = 3 then .push D false 4
    else if q = 4 then .pop C 7 8 8
    else if q = 5 then .push D false 1
    else if q = 6 then .halt false
    else if q = 7 then .halt true
    else .push D true 4

private theorem expLoop_exec_restore {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (m : ℕ) (r : Registers k) (hC : r C = List.replicate m false) :
    Exec (expLoop_decOrZeroProg D C) 1 r (2 * m + 2)
      (false, regSet (regSet r C []) D (List.replicate m false ++ r D)) := by
  induction m generalizing r with
  | zero =>
    have hset : regSet (regSet r C []) D ([] ++ r D) = r := by
      funext a
      by_cases hd : a = D
      · subst hd; simp
      · by_cases hc : a = C
        · subst hc; simp [set_other _ hd, hC]
        · simp [set_other _ hd, set_other _ hc]
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add, hset]
    apply Exec.next (q' := 6) (r' := regSet r C [])
    · simp [step, expLoop_decOrZeroProg, hC, branch]
    · have hrc : regSet r C [] = r := by
        funext a; by_cases hc : a = C
        · subst hc; simp [hC]
        · simp [set_other _ hc]
      rw [hrc]
      exact .halt (by simp [step, expLoop_decOrZeroProg])
  | succ m ih =>
    let r₁ := regSet r C (List.replicate m false)
    let r₂ := regSet r₁ D (false :: r₁ D)
    have h1 : step (expLoop_decOrZeroProg D C) 1 r = .inr (5, r₁) := by
      simp [step, expLoop_decOrZeroProg, hC, branch, List.replicate_succ, r₁]
    have h2 : step (expLoop_decOrZeroProg D C) 5 r₁ = .inr (1, r₂) := by
      simp [step, expLoop_decOrZeroProg, r₂]
    have hrec := ih r₂ (by simp [r₂, r₁, Ne.symm hDC])
    have hout : regSet (regSet r₂ C []) D (List.replicate m false ++ r₂ D) =
        regSet (regSet r C []) D (List.replicate (m + 1) false ++ r D) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₂, r₁, hDC, List.replicate_succ']
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    simpa [Nat.mul_add, Nat.add_assoc] using hh

private theorem expLoop_exec_drain {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (m : ℕ) (r : Registers k) (hC : r C = List.replicate m false) :
    Exec (expLoop_decOrZeroProg D C) 4 r (2 * m + 2)
      (true, regSet (regSet r C []) D (List.replicate m true ++ r D)) := by
  induction m generalizing r with
  | zero =>
    have hset : regSet (regSet r C []) D ([] ++ r D) = r := by
      funext a
      by_cases hd : a = D
      · subst hd; simp
      · by_cases hc : a = C
        · subst hc; simp [set_other _ hd, hC]
        · simp [set_other _ hd, set_other _ hc]
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add, hset]
    apply Exec.next (q' := 7) (r' := regSet r C [])
    · simp [step, expLoop_decOrZeroProg, hC, branch]
    · have hrc : regSet r C [] = r := by
        funext a; by_cases hc : a = C
        · subst hc; simp [hC]
        · simp [set_other _ hc]
      rw [hrc]
      exact .halt (by simp [step, expLoop_decOrZeroProg])
  | succ m ih =>
    let r₁ := regSet r C (List.replicate m false)
    let r₂ := regSet r₁ D (true :: r₁ D)
    have h1 : step (expLoop_decOrZeroProg D C) 4 r = .inr (8, r₁) := by
      simp [step, expLoop_decOrZeroProg, hC, branch, List.replicate_succ, r₁]
    have h2 : step (expLoop_decOrZeroProg D C) 8 r₁ = .inr (4, r₂) := by
      simp [step, expLoop_decOrZeroProg, r₂]
    have hrec := ih r₂ (by simp [r₂, r₁, Ne.symm hDC])
    have hout : regSet (regSet r₂ C []) D (List.replicate m true ++ r₂ D) =
        regSet (regSet r C []) D (List.replicate (m + 1) true ++ r D) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₂, r₁, hDC, List.replicate_succ']
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    simpa [Nat.mul_add, Nat.add_assoc] using hh

private theorem expLoop_exec_zero_aux {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (n m : ℕ) (r : Registers k)
    (hD : r D = List.replicate n false) (hC : r C = List.replicate m false) :
    Exec (expLoop_decOrZeroProg D C) 0 r (4 * n + 2 * m + 3)
      (false, regSet (regSet r C []) D (List.replicate (n + m) false)) := by
  induction n generalizing m r with
  | zero =>
    let r₁ := regSet r D []
    have h1 : step (expLoop_decOrZeroProg D C) 0 r = .inr (1, r₁) := by
      simp [step, expLoop_decOrZeroProg, hD, branch, r₁]
    have hrec := expLoop_exec_restore D C hDC m r₁ (by simp [r₁, Ne.symm hDC, hC])
    have hout : regSet (regSet r₁ C []) D (List.replicate m false ++ r₁ D) =
        regSet (regSet r C []) D (List.replicate (0 + m) false) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₁, hDC]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 hrec
    simpa [Nat.add_assoc] using hh
  | succ n ih =>
    let r₁ := regSet r D (List.replicate n false)
    let r₂ := regSet r₁ C (false :: r₁ C)
    have h1 : step (expLoop_decOrZeroProg D C) 0 r = .inr (2, r₁) := by
      simp [step, expLoop_decOrZeroProg, hD, branch, List.replicate_succ, r₁]
    have h2 : step (expLoop_decOrZeroProg D C) 2 r₁ = .inr (0, r₂) := by
      simp [step, expLoop_decOrZeroProg, r₂]
    have hrec := ih (m + 1) r₂ (by simp [r₂, r₁, hDC]) (by simp [r₂, r₁, Ne.symm hDC, hC, List.replicate_succ])
    have hout : regSet (regSet r₂ C []) D (List.replicate (n + (m + 1)) false) =
        regSet (regSet r C []) D (List.replicate (n + 1 + m) false) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [hDC, show n + (m + 1) = n + 1 + m by omega]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    have hcost : 4 * n + 2 * (m + 1) + 3 + 1 + 1 = 4 * (n + 1) + 2 * m + 3 := by omega
    rw [hcost] at hh
    exact hh

private theorem expLoop_exec_pos_aux {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (n m : ℕ) (tail : Word) (r : Registers k)
    (hD : r D = List.replicate n false ++ true :: tail) (hC : r C = List.replicate m false) :
    Exec (expLoop_decOrZeroProg D C) 0 r (4 * n + 2 * m + 4)
      (true, regSet (regSet r C []) D (List.replicate (n + m) true ++ false :: tail)) := by
  induction n generalizing m r with
  | zero =>
    let r₁ := regSet r D tail
    let r₂ := regSet r₁ D (false :: tail)
    have h1 : step (expLoop_decOrZeroProg D C) 0 r = .inr (3, r₁) := by
      simp [step, expLoop_decOrZeroProg, hD, branch, r₁]
    have h2 : step (expLoop_decOrZeroProg D C) 3 r₁ = .inr (4, r₂) := by
      simp [step, expLoop_decOrZeroProg, r₂, r₁]
    have hrec := expLoop_exec_drain D C hDC m r₂ (by simp [r₂, r₁, Ne.symm hDC, hC])
    have hout : regSet (regSet r₂ C []) D (List.replicate m true ++ r₂ D) =
        regSet (regSet r C []) D (List.replicate (0 + m) true ++ false :: tail) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₂]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    have hcost : 2 * m + 2 + 1 + 1 = 4 * 0 + 2 * m + 4 := by omega
    rw [hcost] at hh
    exact hh
  | succ n ih =>
    let r₁ := regSet r D (List.replicate n false ++ true :: tail)
    let r₂ := regSet r₁ C (false :: r₁ C)
    have h1 : step (expLoop_decOrZeroProg D C) 0 r = .inr (2, r₁) := by
      simp [step, expLoop_decOrZeroProg, hD, branch, List.replicate_succ, r₁]
    have h2 : step (expLoop_decOrZeroProg D C) 2 r₁ = .inr (0, r₂) := by
      simp [step, expLoop_decOrZeroProg, r₂]
    have hrec := ih (m + 1) r₂ (by simp [r₂, r₁, hDC])
      (by simp [r₂, r₁, Ne.symm hDC, hC, List.replicate_succ])
    have hout : regSet (regSet r₂ C []) D (List.replicate (n + (m + 1)) true ++ false :: tail) =
        regSet (regSet r C []) D (List.replicate (n + 1 + m) true ++ false :: tail) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [hDC, show n + (m + 1) = n + 1 + m by omega]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    have hcost : 4 * n + 2 * (m + 1) + 4 + 1 + 1 = 4 * (n + 1) + 2 * m + 4 := by omega
    rw [hcost] at hh
    exact hh

private theorem expLoop_eq_replicate_false {w : Word} (h : bitsToNat w = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have hw : bitsToNat w = 0 := by omega
      rw [List.length_cons, List.replicate_succ, ← ih hw]
    | true => simp [bitsToNat] at h

private theorem expLoop_split_true {w : Word} (h : 0 < bitsToNat w) :
    ∃ n tail, w = List.replicate n false ++ true :: tail := by
  induction w with
  | nil => simp [bitsToNat] at h
  | cons b w ih =>
    cases b with
    | true => exact ⟨0, w, rfl⟩
    | false =>
      simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨n, tail, hw⟩ := ih (by omega)
      exact ⟨n + 1, tail, by rw [List.replicate_succ, List.cons_append, hw]⟩

private theorem expLoop_bitsToNat_dec (n : ℕ) (tail : Word) :
    bitsToNat (List.replicate n true ++ false :: tail) + 1 =
      bitsToNat (List.replicate n false ++ true :: tail) := by
  induction n with
  | zero => simp [bitsToNat, Bool.false_eq_true]; omega
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, bitsToNat, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem expLoop_bitsToNat_pow2 (e : ℕ) :
    bitsToNat (List.replicate e false ++ [true]) = 2 ^ e := by
  induction e with
  | zero => simp [bitsToNat]
  | succ e ih =>
    rw [List.replicate_succ, List.cons_append, bitsToNat]
    simp [ih, pow_succ']

private def expLoop_initBinCounter : Program 4 (Sum Bool (Sum Bool Bool)) :=
  seq (push (3 : Fin 5) true) (whileCounter (0 : Fin 5) (push (3 : Fin 5) false))

private theorem expLoop_exec_initWhile :
    ∀ (k : ℕ) (r : Registers 4) (xs : Word),
      r 0 = List.replicate k true → r 3 = xs →
      Exec (whileCounter (0 : Fin 5) (push (3 : Fin 5) false)) (.inl false) r
        (3 * k + 2) (true, regSet (regSet r 0 []) 3 (List.replicate k false ++ xs)) := by
  intro k
  induction k with
  | zero =>
    intro r xs h0 h3
    have hset : regSet (regSet r 0 []) 3 ([] ++ xs) = r := by
      have hr0 : r 0 = [] := by simpa using h0
      funext a
      by_cases ha3 : a = 3
      · subst ha3; simp [h3]
      · by_cases ha0 : a = 0
        · subst ha0; simp [hr0, ha3]
        · simp [set_other _ ha0, set_other _ ha3]
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, hset]
    exact exec_whileCounter_done (0 : Fin 5) (push (3 : Fin 5) false) r (by simpa using h0)
  | succ k ih =>
    intro r xs h0 h3
    let r₁ := regSet r (0 : Fin 5) (List.replicate k true)
    let r₂ := regSet r₁ (3 : Fin 5) (false :: r₁ 3)
    have hbody : Exec (push (3 : Fin 5) false) false r₁ 2 (true, r₂) := exec_push (3 : Fin 5) false r₁
    have hr2_0 : r₂ 0 = List.replicate k true := by simp [r₂, r₁]
    have hr2_3 : r₂ 3 = false :: xs := by simp [r₂, r₁, h3]
    have hrest := ih r₂ (false :: xs) hr2_0 hr2_3
    have hout : regSet (regSet r₂ 0 []) 3 (List.replicate k false ++ (false :: xs)) =
        regSet (regSet r 0 []) 3 (List.replicate (k + 1) false ++ xs) := by
      funext a
      by_cases ha3 : a = 3
      · subst ha3; simp [List.replicate_succ']
      · by_cases ha0 : a = 0
        · subst ha0; simp [ha3]
        · simp [r₂, r₁, set_other _ ha0, set_other _ ha3]
    rw [hout] at hrest
    have hnxt := exec_whileCounter_next (0 : Fin 5) (push (3 : Fin 5) false)
      (by simpa [List.replicate_succ] using h0) hbody hrest
    have hcost : 2 + (3 * k + 2) + 1 = 3 * (k + 1) + 2 := by omega
    rw [hcost] at hnxt
    exact hnxt

private theorem expLoop_exec_init (e : ℕ) (r : Registers 4)
    (h0 : r 0 = List.replicate e true) (h3 : r 3 = []) :
    Exec expLoop_initBinCounter expLoop_initBinCounter.start r (3 * e + 4)
      (true, regSet (regSet r 0 []) 3 (List.replicate e false ++ [true])) := by
  let r₁ := regSet r (3 : Fin 5) [true]
  have hp : Exec (push (3 : Fin 5) true) false r 2 (true, r₁) := by
    simpa [h3, r₁] using exec_push (3 : Fin 5) true r
  have hw := expLoop_exec_initWhile e r₁ [true] (by simp [r₁, h0]) (by simp [r₁])
  have hout : regSet (regSet r₁ 0 []) 3 (List.replicate e false ++ [true]) =
      regSet (regSet r 0 []) 3 (List.replicate e false ++ [true]) := by
    funext a
    by_cases ha3 : a = 3
    · subst ha3; simp
    · by_cases ha0 : a = 0
      · subst ha0; simp [ha3]
      · simp [r₁, set_other _ ha0, set_other _ ha3]
  rw [hout] at hw
  have hseq := exec_seq _ _ hp hw
  have hcost : 2 + (3 * e + 2) = 3 * e + 4 := by omega
  rw [hcost] at hseq
  exact hseq

private theorem expLoop_exec_body {M_step : _root_.Complexity.Machine}
    {step : Word → Word} {c_s k_s : ℕ}
    (hstep_M : ∀ w : Word, ∃ fuel out, fuel ≤ _root_.Complexity.powerBound c_s k_s w.length ∧
      _root_.Complexity.runInput M_step fuel w = some (true, out) ∧ out.output = step w)
    {init_x : Word} {e_x B_x : ℕ}
    (hlen : ∀ i ≤ 2 ^ e_x, ((step^[i]) init_x).length ≤ B_x) :
    ∀ (m i : ℕ) (r : Registers 4),
      i + m = 2 ^ e_x →
      r 0 = (step^[i]) init_x →
      r 1 = [] → r 2 = [] →
      (r 3).length = e_x + 1 → bitsToNat (r 3) = m →
      r 4 = [] →
      ∃ t out,
        t ≤ (m + 1) * (4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2)) ∧
        Exec (loop (seq (expLoop_decOrZeroProg (3 : Fin 5) 4)
          (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step))))
          (.inl 0) r t (true, out) ∧
        out 0 = (step^[2 ^ e_x]) init_x ∧
        out 1 = [] ∧ out 2 = [] := by
  intro m
  induction m with
  | zero =>
    intro i r him hr0 hr1 hr2 hr3_len hr3_val hr4
    have hic : i = 2 ^ e_x := by omega
    subst hic
    have hrep := expLoop_eq_replicate_false hr3_val
    rw [hr3_len] at hrep
    have hdec := expLoop_exec_zero_aux (3 : Fin 5) 4 (by decide) (e_x + 1) 0 r
      hrep (by simpa using hr4)
    have hseq := exec_seq_failure (expLoop_decOrZeroProg (3 : Fin 5) 4)
      (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step)) hdec
    have hloop := exec_loop_exit _ hseq
    refine ⟨4 * (e_x + 1) + 2 * 0 + 3, _, by omega, hloop, ?_, ?_, ?_⟩
    · simp [hr0]
    · simp [hr1]
    · simp [hr2]
  | succ m ih =>
    intro i r him hr0 hr1 hr2 hr3_len hr3_val hr4
    have hi_le : i ≤ 2 ^ e_x := by omega
    have hw_le : ((step^[i]) init_x).length ≤ B_x := hlen i hi_le
    obtain ⟨n, tail, hsplit⟩ := expLoop_split_true (by omega : 0 < bitsToNat (r 3))
    have hn_le : n + 1 ≤ e_x + 1 := by
      have := congrArg List.length hsplit
      simp [hr3_len] at this
      omega
    have hdec := expLoop_exec_pos_aux (3 : Fin 5) 4 (by decide) n 0 tail r
      hsplit (by simpa using hr4)
    let r_dec := regSet (regSet r (4 : Fin 5) []) 3 (List.replicate (n + 0) true ++ false :: tail)
    have hrdec_0 : r_dec 0 = (step^[i]) init_x := by simp [r_dec, hr0]
    have hrdec_1 : r_dec 1 = [] := by simp [r_dec, hr1]
    have hrdec_2 : r_dec 2 = [] := by simp [r_dec, hr2]
    have hrdec_3_len : (r_dec 3).length = e_x + 1 := by
      have := congrArg List.length hsplit
      simp [r_dec, hr3_len] at this ⊢
      omega
    have hrdec_3_val : bitsToNat (r_dec 3) = m := by
      have hbd := expLoop_bitsToNat_dec n tail
      rw [← hsplit, hr3_val] at hbd
      have hbd' : bitsToNat (List.replicate (n + 0) true ++ false :: tail) + 1 = m + 1 := by
        simpa using hbd
      have heq : r_dec 3 = List.replicate (n + 0) true ++ false :: tail := by simp [r_dec]
      rw [heq]
      omega
    have hrdec_4 : r_dec 4 = [] := by simp [r_dec]
    obtain ⟨fuel, out_t, hfuel, hrun, hout⟩ := hstep_M ((step^[i]) init_x)
    obtain ⟨tb, htb, hbody⟩ := RegDSL.exec_embedded_normalized (k := 4) (by decide) M_step fuel
      ((step^[i]) init_x) out_t hrun r_dec hrdec_0 hrdec_1 hrdec_2
    let mid := extend (by decide : 2 ≤ 4) r_dec (_root_.Complexity.TapeToStacks.regs out_t.output [] [])
    have hmid_0 : mid 0 = (step^[i + 1]) init_x := by
      rw [Function.iterate_succ_apply']
      simp [mid, hout]
    have hmid_1 : mid 1 = [] := by simp [mid]
    have hmid_2 : mid 2 = [] := by simp [mid]
    have hmid_3_len : (mid 3).length = e_x + 1 := by simp [mid, hrdec_3_len]
    have hmid_3_val : bitsToNat (mid 3) = m := by simp [mid, hrdec_3_val]
    have hmid_4 : mid 4 = [] := by simp [mid, hrdec_4]
    obtain ⟨ts, out, hts, hrest, hout0, hout1, hout2⟩ :=
      ih (i + 1) mid (by omega) hmid_0 hmid_1 hmid_2 hmid_3_len hmid_3_val hmid_4
    have hseq := exec_seq (expLoop_decOrZeroProg (3 : Fin 5) 4)
      (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step)) hdec hbody
    have hloop := exec_loop_next _ hseq hrest
    have hpb_mono : _root_.Complexity.powerBound c_s k_s ((step^[i]) init_x).length ≤
        _root_.Complexity.powerBound c_s k_s B_x :=
      _root_.Complexity.powerBound_mono c_s k_s hw_le
    have htb' : tb ≤ 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2) := by omega
    refine ⟨4 * n + 2 * 0 + 4 + tb + ts, out, ?_, hloop, hout0, hout1, hout2⟩
    let C := 4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2)
    have hstep_cost : 4 * n + 2 * 0 + 4 + tb ≤ C := by omega
    calc 4 * n + 2 * 0 + 4 + tb + ts
        ≤ C + (m + 1) * C := Nat.add_le_add hstep_cost hts
      _ = (m + 1 + 1) * C := by ring

private theorem powerBound_two_pow_le (c k E : ℕ) :
    _root_.Complexity.powerBound c k (2 ^ E) ≤ 2 ^ (c + k * (E + 1)) := by
  rw [_root_.Complexity.powerBound_eq]
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have h1 : 1 ≤ 2 ^ E := Nat.pow_pos (by decide)
  have hbase : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by rw [pow_succ']; omega
  have hpow : (2 ^ E + 1) ^ k ≤ 2 ^ (k * (E + 1)) := by
    calc (2 ^ E + 1) ^ k ≤ (2 ^ (E + 1)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ ((E + 1) * k) := (pow_mul 2 (E + 1) k).symm
      _ = 2 ^ (k * (E + 1)) := by rw [Nat.mul_comm]
  calc c * (2 ^ E + 1) ^ k ≤ 2 ^ c * 2 ^ (k * (E + 1)) := Nat.mul_le_mul hc hpow
    _ = 2 ^ (c + k * (E + 1)) := (pow_add 2 c (k * (E + 1))).symm

theorem inEXPTIME_of_expBinaryLoop_then
    {init step finalEval : Word → Word} {expBits : Word → ℕ} {q_space : Polynomial ℕ}
    (hinit : TMPolyTime init)
    (hstep : TMPolyTime step)
    (hexp : TMPolyTime (fun x => unary (expBits x)))
    (hfinal : TMPolyTime finalEval)
    (hlen : ∀ x i, i ≤ 2 ^ expBits x → ((step^[i]) (init x)).length ≤ 2 ^ q_space.eval x.length) :
    InEXPTIME Turing.turingCostModel
      (fun x => !(finalEval ((step^[2 ^ expBits x]) (init x))).isEmpty = true) := by
  refine Turing.inEXPTIME_of_physical ?_
  obtain ⟨Mi, ci, ki, hMi⟩ := hinit
  obtain ⟨Ms, cs, ks, hMs⟩ := hstep
  obtain ⟨Me, ce, ke, hMe⟩ := hexp
  obtain ⟨Mf, cf, kf, hMf⟩ := hfinal
  let hk : 2 ≤ 4 := by decide
  let ni := _root_.Complexity.TapeToStacks.normalized Mi
  let ns := _root_.Complexity.TapeToStacks.normalized Ms
  let ne := _root_.Complexity.TapeToStacks.normalized Me
  let nf := _root_.Complexity.TapeToStacks.normalized Mf
  let loopBody := seq (expLoop_decOrZeroProg (3 : Fin 5) 4) (embed hk ns)
  let p := seq (copy (0 : Fin 5) 4 1)
    (seq (embed hk ne)
      (seq expLoop_initBinCounter
        (seq (copy (4 : Fin 5) 0 1)
          (seq (clear (4 : Fin 5))
            (seq (embed hk ni)
              (seq (loop loopBody)
                (seq (embed hk nf) (testEmpty (0 : Fin 5) false true))))))))
  let enc := Encoding.sum copyMapEncoding
    (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Me)
      (Encoding.sum (Encoding.sum Encoding.bool (Encoding.sum Encoding.bool Encoding.bool))
        (Encoding.sum copyMapEncoding
          (Encoding.sum Encoding.bool
            (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mi)
              (Encoding.sum (Encoding.sum (Encoding.fin 8) (_root_.Complexity.TapeToStacks.normalEncoding Ms))
                (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mf) (Encoding.fin 2))))))))
  let S_dec := compile p enc
  let M := _root_.Complexity.StackCompile.compile S_dec
  let expBound : ℕ → ℕ := fun n => n + 2 * _root_.Complexity.powerBound ce ke n
  let initCost : ℕ → ℕ := fun n =>
    5 * n + 6 +
    (18 * (n + _root_.Complexity.powerBound ce ke n + 2) +
    (3 * expBound n + 4 +
    (expBound n + 5 * n + 6 +
    (n + 2 +
    18 * (n + _root_.Complexity.powerBound ci ki n + 2)))))
  have hexp_poly : TMPolyBound expBound :=
    _root_.Complexity.PolynomialBound.identity.add
      ((_root_.Complexity.PolynomialBound.constant 2).mul
        (_root_.Complexity.PolynomialBound.power ce ke))
  have hinitCost_poly : TMPolyBound initCost := by
    have hid := _root_.Complexity.PolynomialBound.identity
    have hpe := _root_.Complexity.PolynomialBound.power ce ke
    have hpi := _root_.Complexity.PolynomialBound.power ci ki
    have hc (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    have ht1 := ((hc 5).mul hid).add (hc 6)
    have ht2 := (hc 18).mul ((hid.add hpe).add (hc 2))
    have ht3 := ((hc 3).mul hexp_poly).add (hc 4)
    have ht4 := ((hexp_poly.add ((hc 5).mul hid)).add (hc 6))
    have ht5 := hid.add (hc 2)
    have ht6 := (hc 18).mul ((hid.add hpi).add (hc 2))
    exact ht1.add (ht2.add (ht3.add (ht4.add (ht5.add ht6))))
  obtain ⟨p_exp, hp_exp⟩ := RegDSL.exists_polynomial_of_bound hexp_poly
  obtain ⟨p_init, hp_init⟩ := RegDSL.exists_polynomial_of_bound hinitCost_poly
  let p_stepExp : Polynomial ℕ :=
    p_exp + q_space + Polynomial.C (max cs cf + max ks kf + 10) * (q_space + 1) + Polynomial.C 12
  let e_stack : Polynomial ℕ := p_exp + p_init + p_stepExp + Polynomial.C 4
  let e_total : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * e_stack +
      Polynomial.C (2 * S_dec.stacks + 4 * (S_dec.stacks + 1) + 32)
  refine ⟨M, e_total, fun x => ?_⟩
  obtain ⟨fe, oute, hfe, hrune, houte⟩ := hMe x
  obtain ⟨fi, outi, hfi, hruni, houti⟩ := hMi x
  have he_le : expBits x ≤ expBound x.length := by
    have hlen_e := _root_.Complexity.runInput_output_length_le Me fe x (true, oute) hrune
    dsimp at hlen_e
    have hee : oute.output.length = expBits x := by simp [houte, unary]
    have hp := _root_.Complexity.powerBound ce ke x.length
    simp only [expBound]
    omega
  let r0 : Registers 4 := RegDSL.initRegs 4 x
  let r1 := regSet r0 (4 : Fin 5) x
  have h1 : Exec (copy (0 : Fin 5) 4 1) (.inl false) r0 (5 * x.length + 6) (true, r1) := by
    simpa [r0, r1] using exec_copy (0 : Fin 5) 4 1 (by decide) (by decide) (by decide) r0 (by simp [r0])
  obtain ⟨t2, ht2, h2⟩ := RegDSL.exec_embedded_normalized hk Me fe x oute hrune r1
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
  let r2 := extend hk r1 (_root_.Complexity.TapeToStacks.regs oute.output [] [])
  have hr2_0 : r2 0 = List.replicate (expBits x) true := by simp [r2, houte, unary]
  have hr2_3 : r2 3 = [] := by simp [r2, r1, r0]
  have h3 := expLoop_exec_init (expBits x) r2 hr2_0 hr2_3
  let r3 := regSet (regSet r2 0 []) 3 (List.replicate (expBits x) false ++ [true])
  have hr3_0 : r3 0 = [] := by simp [r3]
  have hr3_1 : r3 1 = [] := by simp [r3, r2]
  have hr3_2 : r3 2 = [] := by simp [r3, r2]
  have hr3_3 : r3 3 = List.replicate (expBits x) false ++ [true] := by simp [r3]
  have hr3_4 : r3 4 = x := by simp [r3, r2, r1]
  let r4 := regSet r3 (0 : Fin 5) x
  have h4 : Exec (copy (4 : Fin 5) 0 1) (.inl false) r3 (0 + 5 * x.length + 6) (true, r4) := by
    have := exec_copy (4 : Fin 5) 0 1 (by decide) (by decide) (by decide) r3 hr3_1
    simpa [hr3_0, hr3_4, r4] using this
  let r5 := regSet r4 (4 : Fin 5) []
  have h5 : Exec (clear (4 : Fin 5)) false r4 (x.length + 2) (true, r5) := by
    have := exec_clear (4 : Fin 5) r4
    simpa [r4, hr3_4, r5] using this
  obtain ⟨t6, ht6, h6⟩ := RegDSL.exec_embedded_normalized hk Mi fi x outi hruni r5
    (by simp [r5, r4]) (by simp [r5, r4, hr3_1]) (by simp [r5, r4, hr3_2])
  let r6 := extend hk r5 (_root_.Complexity.TapeToStacks.regs outi.output [] [])
  have hr6_0 : r6 0 = (step^[0]) (init x) := by simp [r6, houti]
  have hr6_1 : r6 1 = [] := by simp [r6]
  have hr6_2 : r6 2 = [] := by simp [r6]
  have hr6_3_len : (r6 3).length = expBits x + 1 := by simp [r6, r5, r4, hr3_3]
  have hr6_3_val : bitsToNat (r6 3) = 2 ^ expBits x := by
    simpa [r6, r5, r4, hr3_3] using expLoop_bitsToNat_pow2 (expBits x)
  have hr6_4 : r6 4 = [] := by simp [r6, r5]
  let B_x := 2 ^ q_space.eval x.length
  obtain ⟨t7, out7, ht7, h7, hout7_0, hout7_1, hout7_2⟩ :=
    expLoop_exec_body hMs (hlen x) (2 ^ expBits x) 0 r6
      (by omega) hr6_0 hr6_1 hr6_2 hr6_3_len hr6_3_val hr6_4
  obtain ⟨ff, outf, hff, hrunf, houtf⟩ := hMf ((step^[2 ^ expBits x]) (init x))
  obtain ⟨tf, htf, h8⟩ := RegDSL.exec_embedded_normalized hk Mf ff
    ((step^[2 ^ expBits x]) (init x)) outf hrunf out7 hout7_0 hout7_1 hout7_2
  let r8 := extend hk out7 (_root_.Complexity.TapeToStacks.regs outf.output [] [])
  have h9 := exec_testEmpty (0 : Fin 5) false true r8
  have h_full := exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3
    (exec_seq _ _ h4 (exec_seq _ _ h5 (exec_seq _ _ h6 (exec_seq _ _ h7 (exec_seq _ _ h8 h9)))))))
  let res := !(finalEval ((step^[2 ^ expBits x]) (init x))).isEmpty
  have hb_eq : (if (r8 0).isEmpty then false else true) = res := by
    have hr8_0 : r8 0 = finalEval ((step^[2 ^ expBits x]) (init x)) := by simp [r8, houtf]
    rw [hr8_0]
    cases he : (finalEval ((step^[2 ^ expBits x]) (init x))).isEmpty <;> simp [res, he]
  let t_total := 5 * x.length + 6 + (t2 + (3 * expBits x + 4 + (0 + 5 * x.length + 6 +
    (x.length + 2 + (t6 + (t7 + (tf + 2)))))))
  have hrun_stack : _root_.Complexity.StackMachine.runInput S_dec t_total x = some (res, r8) := by
    have hc := compile_exec enc h_full
    rw [hb_eq] at hc
    exact hc
  have ht_total_le : t_total ≤ 2 ^ e_stack.eval x.length := by
    have h2' : t2 ≤ 18 * (x.length + _root_.Complexity.powerBound ce ke x.length + 2) := by omega
    have h6' : t6 ≤ 18 * (x.length + _root_.Complexity.powerBound ci ki x.length + 2) := by omega
    have ht_init_le : 5 * x.length + 6 + (t2 + (3 * expBits x + 4 + (0 + 5 * x.length + 6 +
        (x.length + 2 + t6)))) ≤ initCost x.length := by
      simp only [initCost]; omega
    have hinit_pow : initCost x.length ≤ 2 ^ p_init.eval x.length :=
      (hp_init x.length).trans Nat.lt_two_pow_self.le
    have hpow_exp : 2 ^ expBits x ≤ 2 ^ p_exp.eval x.length :=
      Nat.pow_le_pow_right (by decide) (he_le.trans (hp_exp x.length))
    have hBx_len : ((step^[2 ^ expBits x]) (init x)).length ≤ B_x := hlen x (2 ^ expBits x) le_rfl
    have hpb_s : _root_.Complexity.powerBound cs ks B_x ≤
        2 ^ (cs + ks * (q_space.eval x.length + 1)) :=
      powerBound_two_pow_le cs ks (q_space.eval x.length)
    have hpb_f : _root_.Complexity.powerBound cf kf ((step^[2 ^ expBits x]) (init x)).length ≤
        2 ^ (cf + kf * (q_space.eval x.length + 1)) :=
      (_root_.Complexity.powerBound_mono cf kf hBx_len).trans
        (powerBound_two_pow_le cf kf (q_space.eval x.length))
    have hE_q_le : B_x ≤ 2 ^ q_space.eval x.length := le_rfl
    have he_x_le : expBits x + 1 ≤ 2 ^ (p_exp.eval x.length + 1) := by
      have h1_p : 1 ≤ 2 ^ p_exp.eval x.length := Nat.pow_pos (by decide)
      have := (he_le.trans (hp_exp x.length)).trans Nat.lt_two_pow_self.le
      rw [pow_succ']; omega
    have hstep_exp_le : 4 * (expBits x + 1) + 4 +
        18 * (B_x + _root_.Complexity.powerBound cs ks B_x + 2) ≤ 2 ^ p_stepExp.eval x.length := by
      have hp_eval : p_stepExp.eval x.length =
          p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 12 := by
        simp [p_stepExp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one]
      rw [hp_eval]
      have h_a : expBits x + 1 ≤ 2 ^ (p_exp.eval x.length + q_space.eval x.length +
          (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) :=
        he_x_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h_b : B_x ≤ 2 ^ (p_exp.eval x.length + q_space.eval x.length +
          (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h_c : _root_.Complexity.powerBound cs ks B_x ≤
          2 ^ (p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) := by
        refine hpb_s.trans (Nat.pow_le_pow_right (by decide) ?_)
        have hm1 : cs ≤ max cs cf := le_max_left _ _
        have hm2 : ks ≤ max ks kf := le_max_left _ _
        nlinarith
      have h_1 : 1 ≤ 2 ^ (p_exp.eval x.length + q_space.eval x.length +
          (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) := Nat.pow_pos (by decide)
      have hp_split : 2 ^ (p_exp.eval x.length + q_space.eval x.length +
          (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 12) =
          2048 * 2 ^ (p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) := by ring
      omega
    have htf_le : tf + 2 ≤ 2 ^ p_stepExp.eval x.length := by
      have hp_eval : p_stepExp.eval x.length =
          p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 12 := by
        simp [p_stepExp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one]
      rw [hp_eval]
      have h_b : ((step^[2 ^ expBits x]) (init x)).length ≤
          2 ^ (p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) :=
        hBx_len.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h_f : _root_.Complexity.powerBound cf kf ((step^[2 ^ expBits x]) (init x)).length ≤
          2 ^ (p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) := by
        refine hpb_f.trans (Nat.pow_le_pow_right (by decide) ?_)
        have hm1 : cf ≤ max cs cf := le_max_right _ _
        have hm2 : kf ≤ max ks kf := le_max_right _ _
        nlinarith
      have h_ff : ff ≤ _root_.Complexity.powerBound cf kf ((step^[2 ^ expBits x]) (init x)).length := hff
      have h_1 : 1 ≤ 2 ^ (p_exp.eval x.length + q_space.eval x.length +
          (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) := Nat.pow_pos (by decide)
      have hp_split : 2 ^ (p_exp.eval x.length + q_space.eval x.length +
          (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 12) =
          2048 * 2 ^ (p_exp.eval x.length + q_space.eval x.length +
            (max cs cf + max ks kf + 10) * (q_space.eval x.length + 1) + 1) := by ring
      omega
    have ht7_le : t7 ≤ 2 ^ (p_exp.eval x.length + p_stepExp.eval x.length + 1) := by
      have ht7_1 := ht7.trans (Nat.mul_le_mul_left _ hstep_exp_le)
      have hmul : (2 ^ expBits x + 1) * 2 ^ p_stepExp.eval x.length ≤
          (2 ^ p_exp.eval x.length + 2 ^ p_exp.eval x.length) * 2 ^ p_stepExp.eval x.length := by
        have hp1 : 1 ≤ 2 ^ p_exp.eval x.length := Nat.pow_pos (by decide)
        gcongr
      calc t7 ≤ (2 ^ p_exp.eval x.length + 2 ^ p_exp.eval x.length) * 2 ^ p_stepExp.eval x.length :=
            ht7_1.trans hmul
        _ = 2 ^ (p_exp.eval x.length + p_stepExp.eval x.length + 1) := by ring
    have he_stack_eval : e_stack.eval x.length =
        p_exp.eval x.length + p_init.eval x.length + p_stepExp.eval x.length + 4 := by
      simp [e_stack, Polynomial.eval_add, Polynomial.eval_C]
    rw [he_stack_eval]
    have hpow_a : 2 ^ p_init.eval x.length ≤ 2 ^ (p_exp.eval x.length + p_init.eval x.length + p_stepExp.eval x.length + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_b : 2 ^ (p_exp.eval x.length + p_stepExp.eval x.length + 1) ≤
        2 ^ (p_exp.eval x.length + p_init.eval x.length + p_stepExp.eval x.length + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_c : 2 ^ p_stepExp.eval x.length ≤
        2 ^ (p_exp.eval x.length + p_init.eval x.length + p_stepExp.eval x.length + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hsplit_e : 2 ^ (p_exp.eval x.length + p_init.eval x.length + p_stepExp.eval x.length + 4) =
        4 * 2 ^ (p_exp.eval x.length + p_init.eval x.length + p_stepExp.eval x.length + 2) := by ring
    omega
  obtain ⟨time, tape, htime, hMrun, _⟩ :=
    _root_.Complexity.StackCompile.simulate S_dec t_total x (res, r8) hrun_stack
  have hbud : _root_.Complexity.StackCompile.budget S_dec x.length t_total ≤
      2 ^ e_total.eval x.length := by
    have hmono := _root_.Complexity.StackCompile.budget_mono S_dec x.length ht_total_le
    refine hmono.trans ?_
    let n := x.length
    let E := e_stack.eval n
    have h1_b : _root_.Complexity.StackInit.initBudget S_dec.stacks n ≤
        2 ^ (n + 2 * S_dec.stacks + 10) := by
      simp only [_root_.Complexity.StackInit.initBudget]
      have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have hs : 2 * S_dec.stacks + 9 ≤ 2 ^ (2 * S_dec.stacks + 9) := Nat.lt_two_pow_self.le
      have ha : 2 * n ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
      have hb1 : 2 ^ (n + 1) ≤ 2 ^ (n + 2 * S_dec.stacks + 9) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hb2 : 2 ^ (2 * S_dec.stacks + 9) ≤ 2 ^ (n + 2 * S_dec.stacks + 9) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 2 ^ (n + 2 * S_dec.stacks + 10) = 2 ^ (n + 2 * S_dec.stacks + 9) * 2 :=
        pow_succ ..
      omega
    have h2_b : _root_.Complexity.StackSimulation.instructionBudget S_dec (n + 2 ^ E) ≤
        2 ^ (n + E + 4 * (S_dec.stacks + 1) + 20) := by
      simp only [_root_.Complexity.StackSimulation.instructionBudget]
      have hn : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
      have hsum : n + 2 ^ E + 1 ≤ 2 ^ (n + E + 2) := by
        have ha : n + 1 ≤ 2 ^ (n + E + 1) :=
          hn.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hb : 2 ^ E ≤ 2 ^ (n + E + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ]; omega
      have hmul_c : 4 * (S_dec.stacks + 1) + 17 ≤ 2 ^ (4 * (S_dec.stacks + 1) + 17) :=
        Nat.lt_two_pow_self.le
      have hmul_le : 4 * ((S_dec.stacks + 1) * (n + 2 ^ E + 1) + 1) + 13 ≤
          (4 * (S_dec.stacks + 1) + 17) * 2 ^ (n + E + 2) := by
        have hpos : 1 ≤ 2 ^ (n + E + 2) := Nat.pow_pos (by decide)
        nlinarith
      calc 4 * ((S_dec.stacks + 1) * (n + 2 ^ E + 1) + 1) + 13
          ≤ (4 * (S_dec.stacks + 1) + 17) * 2 ^ (n + E + 2) := hmul_le
        _ ≤ 2 ^ (4 * (S_dec.stacks + 1) + 17) * 2 ^ (n + E + 2) :=
            Nat.mul_le_mul_right _ hmul_c
        _ = 2 ^ (4 * (S_dec.stacks + 1) + 17 + (n + E + 2)) := (pow_add ..).symm
        _ ≤ 2 ^ (n + E + 4 * (S_dec.stacks + 1) + 20) :=
            Nat.pow_le_pow_right (by decide) (by omega)
    have h3_b : 2 ^ E * _root_.Complexity.StackSimulation.instructionBudget S_dec (n + 2 ^ E) ≤
        2 ^ (n + 2 * E + 4 * (S_dec.stacks + 1) + 20) := by
      calc 2 ^ E * _root_.Complexity.StackSimulation.instructionBudget S_dec (n + 2 ^ E)
          ≤ 2 ^ E * 2 ^ (n + E + 4 * (S_dec.stacks + 1) + 20) := Nat.mul_le_mul_left _ h2_b
        _ = 2 ^ (E + (n + E + 4 * (S_dec.stacks + 1) + 20)) := (pow_add ..).symm
        _ = 2 ^ (n + 2 * E + 4 * (S_dec.stacks + 1) + 20) := by ring_nf
    let K := 2 * n + 2 * E + (2 * S_dec.stacks + 4 * (S_dec.stacks + 1) + 31)
    have hk1 : 2 ^ (n + 2 * S_dec.stacks + 10) ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hk2 : 2 ^ (n + 2 * E + 4 * (S_dec.stacks + 1) + 20) ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hK1 : 2 ^ (K + 1) = 2 ^ K * 2 := pow_succ ..
    have hKe : K + 1 = e_total.eval n := by
      simp only [e_total, K, n, E, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    simp only [_root_.Complexity.StackCompile.budget]
    rw [← hKe, hK1]
    dsimp only [n, E] at h1_b h3_b hk1 hk2
    omega
  exact ⟨time, res, tape, htime.trans hbud, hMrun, by simp [res]⟩

end ExpBinLoop

/-- `pow2Word u = encodeNat (2 ^ u.length)` in `TMPolyTime`. -/
def pow2Word (u : Word) : Word :=
  canonBitsWord ((fun acc : Word => false :: acc)^[u.length] [true])

theorem pow2Word_eq (u : Word) : pow2Word u = encodeNat (2 ^ u.length) := by
  unfold pow2Word
  have hrep : (fun acc : Word => false :: acc)^[u.length] [true] =
      List.replicate u.length false ++ [true] := by
    induction u.length with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, List.replicate_succ, List.cons_append]
  rw [hrep, canonBitsWord_eq_encodeNat]
  congr 1
  induction u.length with
  | zero => simp [bitsToNat]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, bitsToNat]
    simp [ih, pow_succ']

theorem pow2Word_unary (p : ℕ) : pow2Word (unary p) = encodeNat (2 ^ p) := by
  rw [pow2Word_eq, unary, List.length_replicate]

theorem polyTime_pow2Word (kit : PolyTimeKit) {fu : Word → Word} (hu : TMPolyTime fu) :
    TMPolyTime (fun x => pow2Word (fu x)) := by
  refine kit.comp (polyTime_canonBits kit (kit.boundedLoop
    (kit.const [true]) (kit.cons false) kit.unaryLen (polyBound_addConst polyBound_id 1) ?_)) hu
  intro x i hi
  have hrep : (fun acc : Word => false :: acc)^[i] [true] = List.replicate i false ++ [true] := by
    induction i with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih (by omega), List.replicate_succ, List.cons_append]
  rw [hrep]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Binary-search `Nat.sqrt` on `encodeNat n` in `TMPolyTime`. -/
def natSqrtStep (st : Word) : Word :=
  let wn := fst3 st
  let lo := snd3 st
  let hi := thd3 st
  let lo1 := natAddWord lo (encodeNat 1)
  if !(natLtWord lo1 hi).isEmpty then
    let mid := fst (natDivModWord (natAddWord lo hi) (encodeNat 2))
    if !(natLeWord (natMulWord mid mid) wn).isEmpty then
      pair3 wn mid hi
    else
      pair3 wn lo mid
  else
    st

def natSqrtWord (wn : Word) : Word :=
  snd3 ((natSqrtStep^[wn.length + 1])
    (if !(isValidNatWord wn).isEmpty then
        pair3 wn (encodeNat 0) (natAddWord wn (encodeNat 1))
      else
        pair3 (encodeNat 0) (encodeNat 0) (encodeNat 1)))

private theorem natSqrtStep_inv {n : ℕ} {lo hi : ℕ}
    (hle : lo ^ 2 ≤ n) (hlt : n < hi ^ 2) (hord : lo < hi) :
    let st' := natSqrtStep (pair3 (encodeNat n) (encodeNat lo) (encodeNat hi))
    ∃ lo' hi', st' = pair3 (encodeNat n) (encodeNat lo') (encodeNat hi') ∧
      lo' ^ 2 ≤ n ∧ n < hi' ^ 2 ∧ lo' < hi' ∧
      2 * (hi' - lo' - 1) ≤ hi - lo - 1 := by
  dsimp only [natSqrtStep]
  rw [fst3_pair3, snd3_pair3, thd3_pair3, natAddWord_encodeNat, natLtWord_encodeNat,
    not_isEmpty_boolWord]
  by_cases hgap : lo + 1 < hi
  · rw [if_pos (decide_eq_true hgap)]
    rw [natAddWord_encodeNat, natDivModWord_encodeNat, fst_pair,
      natMulWord_encodeNat, natLeWord_encodeNat, not_isEmpty_boolWord]
    set mid := (lo + hi) / 2
    have hmid_lo : lo < mid := by omega
    have hmid_hi : mid < hi := by omega
    by_cases hm : mid * mid ≤ n
    · rw [if_pos (decide_eq_true hm)]
      refine ⟨mid, hi, rfl, by simpa [sq] using hm, hlt, hmid_hi, by omega⟩
    · rw [if_neg (by simp [hm])]
      have hm_lt : n < mid ^ 2 := by rw [sq]; omega
      refine ⟨lo, mid, rfl, hle, hm_lt, hmid_lo, by omega⟩
  · rw [if_neg (by simp [hgap])]
    exact ⟨lo, hi, rfl, hle, hlt, hord, by omega⟩

theorem natSqrtWord_encodeNat (n : ℕ) : natSqrtWord (encodeNat n) = encodeNat (Nat.sqrt n) := by
  unfold natSqrtWord
  have hval : (!(isValidNatWord (encodeNat n)).isEmpty) = true :=
    (isValidNatWord_eq_true_iff _).mpr (by simp)
  rw [if_pos hval]
  have hinv : ∀ i : ℕ, ∃ lo hi : ℕ,
      (natSqrtStep^[i]) (pair3 (encodeNat n) (encodeNat 0) (natAddWord (encodeNat n) (encodeNat 1))) =
        pair3 (encodeNat n) (encodeNat lo) (encodeNat hi) ∧
      lo ^ 2 ≤ n ∧ n < hi ^ 2 ∧ lo < hi ∧
      (hi - lo - 1) * 2 ^ i ≤ n := by
    intro i
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, natAddWord_encodeNat]
      refine ⟨0, n + 1, rfl, by simp, ?_, by omega, by simp⟩
      have : n ≤ n * n := by nlinarith
      rw [sq]; nlinarith
    | succ i ih =>
      obtain ⟨lo, hi, hst, hle, hlt, hord, hdiv⟩ := ih
      rw [Function.iterate_succ_apply', hst]
      obtain ⟨lo', hi', hst', hle', hlt', hord', hstep⟩ := natSqrtStep_inv hle hlt hord
      refine ⟨lo', hi', hst', hle', hlt', hord', ?_⟩
      calc (hi' - lo' - 1) * 2 ^ (i + 1)
          = (2 * (hi' - lo' - 1)) * 2 ^ i := by ring
        _ ≤ (hi - lo - 1) * 2 ^ i := Nat.mul_le_mul_right _ hstep
        _ ≤ n := hdiv
  obtain ⟨lo, hi, hst, hle, hlt, hord, hdiv⟩ := hinv ((encodeNat n).length + 1)
  rw [hst, snd3_pair3]
  have hn_lt : n < 2 ^ ((encodeNat n).length + 1) := by
    rw [length_encodeNat]
    exact (lt_two_pow_log2_succ n).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hgap0 : hi - lo - 1 = 0 := by
    by_contra hne
    have h1 : 1 ≤ hi - lo - 1 := Nat.pos_of_ne_zero hne
    have h2 : 2 ^ ((encodeNat n).length + 1) ≤ (hi - lo - 1) * 2 ^ ((encodeNat n).length + 1) :=
      Nat.le_mul_of_pos_left _ h1
    omega
  have hhi : hi = lo + 1 := by omega
  rw [hhi] at hlt
  have hsq : lo = Nat.sqrt n := (Nat.eq_sqrt).mpr ⟨by simpa [sq] using hle, by simpa [sq] using hlt⟩
  rw [hsq]

theorem polyTime_natSqrtWord (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => natSqrtWord (fn x)) := by
  let initFn : Word → Word := fun w =>
    if !(isValidNatWord w).isEmpty then
      pair3 w (encodeNat 0) (natAddWord w (encodeNat 1))
    else
      pair3 (encodeNat 0) (encodeNat 0) (encodeNat 1)
  have hinit : TMPolyTime initFn :=
    kit.ite (polyTime_isValidNat kit kit.id)
      (polyTime_pair3 kit kit.id (kit.const (encodeNat 0))
        (polyTime_natAdd kit kit.id (kit.const (encodeNat 1))))
      (kit.const (pair3 (encodeNat 0) (encodeNat 0) (encodeNat 1)))
  have hstep : TMPolyTime natSqrtStep := by
    have hwn := polyTime_fst3 kit kit.id
    have hlo := polyTime_snd3 kit kit.id
    have hhi := polyTime_thd3 kit kit.id
    have hcond1 := polyTime_natLt kit (polyTime_natAdd kit hlo (kit.const (encodeNat 1))) hhi
    have hmid := kit.comp kit.fst (polyTime_natDivMod kit (polyTime_natAdd kit hlo hhi) (kit.const (encodeNat 2)))
    have hcond2 := polyTime_natLe kit (polyTime_natMul kit hmid hmid) hwn
    have hbr := kit.ite hcond2 (polyTime_pair3 kit hwn hmid hhi) (polyTime_pair3 kit hwn hlo hmid)
    exact kit.ite hcond1 hbr kit.id
  have hcnt : TMPolyTime (fun w => unary (w.length + 1)) :=
    kit.comp (kit.cons true) kit.unaryLen
  let B : ℕ → ℕ := fun L => 8 * L + 30
  have hB : TMPolyBound B :=
    polyBound_add (polyBound_constMul 8 polyBound_id) (polyBound_const 30)
  have hlen : ∀ w i, i ≤ w.length + 1 → ((natSqrtStep^[i]) (initFn w)).length ≤ B w.length := by
    intro w i _
    have hvalid_case : ∀ n j : ℕ, ∃ lo hi : ℕ, lo ≤ n + 1 ∧ hi ≤ n + 1 ∧
        (natSqrtStep^[j]) (pair3 (encodeNat n) (encodeNat 0) (natAddWord (encodeNat n) (encodeNat 1))) =
          pair3 (encodeNat n) (encodeNat lo) (encodeNat hi) := by
      intro n j
      induction j with
      | zero =>
        rw [Function.iterate_zero_apply, natAddWord_encodeNat]
        exact ⟨0, n + 1, by omega, le_rfl, rfl⟩
      | succ j ih =>
        obtain ⟨lo, hi, hlo_le, hhi_le, hst⟩ := ih
        rw [Function.iterate_succ_apply', hst]
        dsimp only [natSqrtStep]
        rw [fst3_pair3, snd3_pair3, thd3_pair3, natAddWord_encodeNat, natLtWord_encodeNat,
          not_isEmpty_boolWord]
        by_cases hgap : lo + 1 < hi
        · rw [if_pos (decide_eq_true hgap), natAddWord_encodeNat,
            natDivModWord_encodeNat, fst_pair,
            natMulWord_encodeNat, natLeWord_encodeNat, not_isEmpty_boolWord]
          set mid := (lo + hi) / 2
          by_cases hm : mid * mid ≤ n
          · rw [if_pos (decide_eq_true hm)]
            exact ⟨mid, hi, by omega, hhi_le, rfl⟩
          · rw [if_neg (by simp [hm])]
            exact ⟨lo, mid, hlo_le, by omega, rfl⟩
        · rw [if_neg (by simp [hgap])]
          exact ⟨lo, hi, hlo_le, hhi_le, rfl⟩
    by_cases hv : (!(isValidNatWord w).isEmpty) = true
    · obtain ⟨n, hdn⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff w).mp hv)
      have hwn : w = encodeNat n := (decodeNat_eq_some_iff w n).mp hdn
      have hini : initFn w =
          pair3 w (encodeNat 0) (natAddWord w (encodeNat 1)) := by
        dsimp only [initFn]; exact if_pos hv
      rw [hini, hwn]
      obtain ⟨lo, hi, hlo_le, hhi_le, hst⟩ := hvalid_case n i
      rw [hst]
      have hn_lt : n < 2 ^ (encodeNat n).length := by
        rw [length_encodeNat]; exact lt_two_pow_log2_succ n
      have h1 : 1 ≤ 2 ^ (encodeNat n).length := Nat.pow_pos (by decide)
      have hlo_len : (encodeNat lo).length ≤ (encodeNat n).length + 2 :=
        length_encodeNat_le_of_lt (by rw [pow_succ']; omega)
      have hhi_len : (encodeNat hi).length ≤ (encodeNat n).length + 2 :=
        length_encodeNat_le_of_lt (by rw [pow_succ']; omega)
      simp only [pair3, length_pair, B]
      omega
    · have hbad : (!(isValidNatWord w).isEmpty) = false := by
        cases h : (isValidNatWord w).isEmpty <;> simp_all
      have hini : initFn w = pair3 (encodeNat 0) (encodeNat 0) (encodeNat 1) := by
        dsimp only [initFn]; rw [hbad]; rfl
      rw [hini]
      have hfix : ∀ j : ℕ, (natSqrtStep^[j]) (pair3 (encodeNat 0) (encodeNat 0) (encodeNat 1)) =
          pair3 (encodeNat 0) (encodeNat 0) (encodeNat 1) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih]
          dsimp only [natSqrtStep]
          rw [fst3_pair3, snd3_pair3, thd3_pair3, natAddWord_encodeNat, natLtWord_encodeNat]
          simp
      rw [hfix i]
      have h0_len : (encodeNat 0).length = 1 := by decide
      have h1_len : (encodeNat 1).length = 1 := by decide
      simp only [pair3, length_pair, h0_len, h1_len, B]
      omega
  exact kit.comp (polyTime_snd3 kit (kit.boundedLoop hinit hstep hcnt hB hlen)) hn

/-- Floor dyadic rounding `roundRat p q = (⌊q * 2^p⌋ : ℚ) / 2^p`. -/
noncomputable def roundRat (p : ℕ) (q : ℚ) : ℚ :=
  ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ)

theorem roundRat_spec (p : ℕ) (q : ℚ) :
    0 ≤ q - roundRat p q ∧ q - roundRat p q < (((2 ^ p : ℕ) : ℚ)⁻¹) := by
  have hp : (0 : ℚ) < ((2 ^ p : ℕ) : ℚ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hfl := Int.floor_le (q * ((2 ^ p : ℕ) : ℚ))
  have hlt := Int.lt_floor_add_one (q * ((2 ^ p : ℕ) : ℚ))
  unfold roundRat
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    exact hfl
  · rw [sub_lt_iff_lt_add']
    field_simp
    linarith

theorem length_encodeRat_roundRat_le {p M : ℕ} {q : ℚ} (hq : |q| ≤ (2 ^ M : ℚ)) :
    (encodeRat (roundRat p q)).length ≤ 3 * (M + p + 2) + 7 := by
  have hnum_lt : (⌊q * ((2 ^ p : ℕ) : ℚ)⌋).natAbs < 2 ^ (M + p + 2) := by
    have hq_abs : |q * ((2 ^ p : ℕ) : ℚ)| ≤ ((2 ^ (M + p) : ℕ) : ℚ) := by
      have h2p : (0 : ℚ) ≤ ((2 ^ p : ℕ) : ℚ) := Nat.cast_nonneg (2 ^ p)
      have hq' : |q| ≤ ((2 ^ M : ℕ) : ℚ) := by push_cast; exact hq
      rw [abs_mul, abs_of_nonneg h2p, pow_add]
      push_cast
      have hqm : |q| * ((2 ^ p : ℕ) : ℚ) ≤ ((2 ^ M : ℕ) : ℚ) * ((2 ^ p : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right hq' h2p
      simpa using hqm
    have hb := abs_le.mp hq_abs
    have hfl1 : ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ) ≤ ((2 ^ (M + p) : ℕ) : ℚ) :=
      (Int.floor_le _).trans hb.2
    have hfl2 : -((2 ^ (M + p) : ℕ) : ℚ) - 1 < ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ) := by
      have := Int.lt_floor_add_one (q * ((2 ^ p : ℕ) : ℚ))
      linarith [hb.1]
    have hfl1' : ⌊q * ((2 ^ p : ℕ) : ℚ)⌋ ≤ (2 ^ (M + p) : ℕ) := by exact_mod_cast hfl1
    have hfl2' : -((2 ^ (M + p) : ℕ) : ℤ) - 1 < ⌊q * ((2 ^ p : ℕ) : ℚ)⌋ := by exact_mod_cast hfl2
    have hpow : 2 * 2 ^ (M + p) < 2 ^ (M + p + 2) := by
      have hp1 : 1 ≤ 2 ^ (M + p) := Nat.pow_pos (by decide)
      have hp2 : 2 ^ (M + p + 2) = 4 * 2 ^ (M + p) := by ring
      omega
    omega
  have hden_pos : ((2 ^ p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos (by decide : 0 < 2)).ne'
  have hden_lt : (2 ^ p : ℕ) ≤ 2 ^ (M + p + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Decision.length_encodeRat_le_of_le (z := ⌊q * ((2 ^ p : ℕ) : ℚ)⌋) (d := ((2 ^ p : ℕ) : ℤ))
    hden_pos (by unfold roundRat; push_cast; rfl) hnum_lt.le (by simpa using hden_lt)

/-- Polynomial-time dyadic rational rounding `roundRatWord (unary p) (encodeRat q)`. -/
def roundRatWord (up wq : Word) : Word :=
  let pow2p := pow2Word up
  let num := fst wq
  let den := sndWord wq
  let scaled := intMulWord num (intOfNatWord pow2p)
  let dm := natDivModWord (intAbsNatWord scaled) den
  let quo := fst dm
  let rem := sndWord dm
  let fl :=
    if !(intLeWord (encodeInt 0) scaled).isEmpty then
      intOfNatWord quo
    else if rem == encodeNat 0 then
      intNegWord (intOfNatWord quo)
    else
      intNegWord (intOfNatWord (natAddWord quo (encodeNat 1)))
  ratMakeWord fl pow2p

theorem roundRatWord_encodeRat (p : ℕ) (q : ℚ) :
    roundRatWord (unary p) (encodeRat q) = encodeRat (roundRat p q) := by
  unfold roundRatWord roundRat
  dsimp only
  rw [pow2Word_unary]
  have hnum : fst (encodeRat q) = encodeInt q.num := by simp [encodeRat]
  have hden : sndWord (encodeRat q) = encodeNat q.den := by simp [encodeRat]
  rw [hnum, hden, intOfNatWord_encodeNat, intMulWord_encodeInt, intAbsNatWord_encodeInt,
    natDivModWord_encodeNat, fst_pair, sndWord_pair, intLeWord_encodeInt,
    not_isEmpty_boolWord]
  let z : ℤ := q.num * ((2 ^ p : ℕ) : ℤ)
  have hq_eq : q * ((2 ^ p : ℕ) : ℚ) = (z : ℚ) / (q.den : ℚ) := by
    have hq_nd : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    conv_lhs => rw [hq_nd]
    push_cast [z]
    ring
  rw [hq_eq]
  have hd_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hfl_eq : (if decide ((0 : ℤ) ≤ z) = true then intOfNatWord (encodeNat (z.natAbs / q.den))
      else if encodeNat (z.natAbs % q.den) == encodeNat 0 then
        intNegWord (intOfNatWord (encodeNat (z.natAbs / q.den)))
      else intNegWord (intOfNatWord (natAddWord (encodeNat (z.natAbs / q.den)) (encodeNat 1)))) =
      encodeInt ⌊(z : ℚ) / (q.den : ℚ)⌋ := by
    by_cases hz : 0 ≤ z
    · rw [if_pos (decide_eq_true hz), intOfNatWord_encodeNat]
      congr 1
      have hz_abs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
      have hdm := Nat.div_add_mod z.natAbs q.den
      have hrm := Nat.mod_lt z.natAbs q.pos
      symm
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hd_pos]
        norm_cast
        rw [Nat.mul_comm]
        omega
      · rw [div_lt_iff₀ hd_pos]
        norm_cast
        rw [Nat.add_mul, one_mul, Nat.mul_comm]
        omega
    · rw [if_neg (by simp [hz])]
      simp only [beq_iff_eq]
      have hz_neg : z < 0 := by omega
      have hz_abs : -(z.natAbs : ℤ) = z := by omega
      have hdm := Nat.div_add_mod z.natAbs q.den
      have hrm := Nat.mod_lt z.natAbs q.pos
      by_cases hr0 : z.natAbs % q.den = 0
      · rw [if_pos (congrArg encodeNat hr0), intOfNatWord_encodeNat, intNegWord_encodeInt]
        congr 1
        have hz_eq : (z : ℚ) / (q.den : ℚ) = ((-((z.natAbs / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
          rw [div_eq_iff hd_pos.ne']
          have hz_mul : z = -(((z.natAbs / q.den : ℕ) : ℤ) * (q.den : ℤ)) := by
            have h1 : q.den * (z.natAbs / q.den) = z.natAbs := by omega
            have h2 : (z.natAbs : ℤ) = ((z.natAbs / q.den : ℕ) : ℤ) * (q.den : ℤ) := by
              exact_mod_cast (by rw [Nat.mul_comm]; exact h1.symm)
            omega
          conv_lhs => rw [hz_mul]
          push_cast; ring
        rw [hz_eq, Int.floor_intCast]
      · rw [if_neg (fun heq => hr0 (encodeNat_injective heq)), natAddWord_encodeNat,
          intOfNatWord_encodeNat, intNegWord_encodeInt]
        congr 1
        symm
        rw [Int.floor_eq_iff]
        have hrm_lo : 1 ≤ z.natAbs % q.den := Nat.pos_of_ne_zero hr0
        have hnat1 : z.natAbs ≤ (z.natAbs / q.den + 1) * q.den := by
          rw [Nat.add_mul, one_mul, Nat.mul_comm (z.natAbs / q.den) q.den]; omega
        have hnat2 : (z.natAbs / q.den) * q.den < z.natAbs := by
          rw [Nat.mul_comm]; omega
        have h1 : ((-((z.natAbs / q.den + 1 : ℕ) : ℤ) : ℤ) : ℚ) * (q.den : ℚ) ≤ (z : ℚ) := by
          exact_mod_cast (show -(((z.natAbs / q.den + 1 : ℕ) : ℤ) * (q.den : ℤ)) ≤ z by
            have : (z.natAbs : ℤ) ≤ ((z.natAbs / q.den + 1 : ℕ) : ℤ) * (q.den : ℤ) := by exact_mod_cast hnat1
            omega)
        have h2 : (z : ℚ) < (((-((z.natAbs / q.den + 1 : ℕ) : ℤ) : ℤ) : ℚ) + 1) * (q.den : ℚ) := by
          exact_mod_cast (show z < (-((z.natAbs / q.den + 1 : ℕ) : ℤ) + 1) * (q.den : ℤ) by
            have : (((z.natAbs / q.den : ℕ) : ℤ) * (q.den : ℤ)) < (z.natAbs : ℤ) := by exact_mod_cast hnat2
            have hsimp : (-((z.natAbs / q.den + 1 : ℕ) : ℤ) + 1) * (q.den : ℤ) =
                -(((z.natAbs / q.den : ℕ) : ℤ) * (q.den : ℤ)) := by push_cast; ring
            rw [hsimp]; omega)
        constructor
        · rw [le_div_iff₀ hd_pos]
          simpa using h1
        · rw [div_lt_iff₀ hd_pos]
          simpa using h2
  have hfl_eq' : (if decide (0 ≤ q.num * ((2 ^ p : ℕ) : ℤ)) = true then
        intOfNatWord (encodeNat ((q.num * ((2 ^ p : ℕ) : ℤ)).natAbs / q.den))
      else if (encodeNat ((q.num * ((2 ^ p : ℕ) : ℤ)).natAbs % q.den) == encodeNat 0) = true then
        intNegWord (intOfNatWord (encodeNat ((q.num * ((2 ^ p : ℕ) : ℤ)).natAbs / q.den)))
      else intNegWord (intOfNatWord (natAddWord (encodeNat ((q.num * ((2 ^ p : ℕ) : ℤ)).natAbs / q.den))
        (encodeNat 1)))) = encodeInt ⌊(z : ℚ) / (q.den : ℚ)⌋ := hfl_eq
  rw [hfl_eq', ratMakeWord_spec _ _ (Nat.pow_pos (by decide))]

theorem polyTime_roundRatWord (kit : PolyTimeKit) {fp fq : Word → Word}
    (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => roundRatWord (fp x) (fq x)) := by
  have hpow : TMPolyTime (fun x => pow2Word (fp x)) := polyTime_pow2Word kit hp
  have hnum : TMPolyTime (fun x => fst (fq x)) := kit.comp kit.fst hq
  have hden : TMPolyTime (fun x => sndWord (fq x)) := kit.comp kit.snd hq
  have hscaled : TMPolyTime (fun x => intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x)))) :=
    polyTime_intMul kit hnum (polyTime_intOfNat kit hpow)
  have hdm : TMPolyTime (fun x => natDivModWord
      (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))) :=
    polyTime_natDivMod kit (polyTime_intAbsNat kit hscaled) hden
  have hquo : TMPolyTime (fun x => fst (natDivModWord
      (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x)))) :=
    kit.comp kit.fst hdm
  have hrem : TMPolyTime (fun x => sndWord (natDivModWord
      (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x)))) :=
    kit.comp kit.snd hdm
  have hcond1 : TMPolyTime (fun x => intLeWord (encodeInt 0)
      (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) :=
    polyTime_intLe kit (kit.const (encodeInt 0)) hscaled
  have hbr2 : TMPolyTime (fun x => if !(if sndWord (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))) ==
        encodeNat 0 then [true] else []).isEmpty
      then intNegWord (intOfNatWord (fst (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x)))))
      else intNegWord (intOfNatWord (natAddWord (fst (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))))
        (encodeNat 1)))) :=
    kit.ite (kit.wordEq hrem (kit.const (encodeNat 0)))
      (polyTime_intNeg kit (polyTime_intOfNat kit hquo))
      (polyTime_intNeg kit (polyTime_intOfNat kit (polyTime_natAdd kit hquo (kit.const (encodeNat 1)))))
  have hfl_ite : TMPolyTime (fun x => if !(intLeWord (encodeInt 0)
        (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))).isEmpty
      then intOfNatWord (fst (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))))
      else if !(if sndWord (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))) ==
        encodeNat 0 then [true] else []).isEmpty
      then intNegWord (intOfNatWord (fst (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x)))))
      else intNegWord (intOfNatWord (natAddWord (fst (natDivModWord
        (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))))
        (encodeNat 1)))) :=
    kit.ite hcond1 (polyTime_intOfNat kit hquo) hbr2
  refine tmpoly_congr (fun x => ?_) (polyTime_ratMake kit hfl_ite hpow)
  unfold roundRatWord
  dsimp only
  cases (sndWord (natDivModWord
    (intAbsNatWord (intMulWord (fst (fq x)) (intOfNatWord (pow2Word (fp x))))) (sndWord (fq x))) ==
    encodeNat 0) <;> simp

end Chunk4B_EXPTIME_Infra

section SeparationsLevel3Complete

private theorem zeroRows11_nonterm_rat : Nontermination (SLC.Separations.Over ℚ zeroRows11) :=
  ⟨0, fun _ => 0, rfl, fun _ => by simp [SLC.Separations.Over, zeroRows11]⟩

theorem ratTerminationLang_inCoNP :
    InCoNP Turing.turingCostModel SLC.Complexity.Separations.ratTerminationLang := by
  let fallback := encodePackedRows ⟨1, 1, zeroRows11⟩
  let g : Word → Word := fun w => if (isValidPackedRowsWord w).isEmpty then fallback else w
  have hg : TMPolyTime g := by
    refine tmpoly_congr (fun w => ?_)
      (RegDSL.regDSL_kit.ite (RegDSL.regDSL_kit.comp RegDSL.regDSL_kit.isEmpty
          (polyTime_isValidPackedRows RegDSL.regDSL_kit RegDSL.regDSL_kit.id))
        (RegDSL.regDSL_kit.const fallback) RegDSL.regDSL_kit.id)
    dsimp only [g]
    rw [not_isEmpty_ite_boolWord]
  have hred : PolyReducible Turing.turingCostModel
      (co SLC.Complexity.Separations.ratTerminationLang) SLC.Master.ratNontermLang := by
    refine polyReducible_of_tmpoly g hg fun w => ?_
    rw [mem_co]
    dsimp only [g]
    cases hdec : decodePackedRows w with
    | none =>
      have hemp : (isValidPackedRowsWord w).isEmpty = true := by
        cases h0 : (isValidPackedRowsWord w).isEmpty
        · have hs := (isValidPackedRowsWord_eq_true_iff w).mp (by simp [h0])
          rw [hdec] at hs; simp at hs
        · rfl
      rw [if_pos hemp]
      constructor
      · intro _; exact ⟨1, 1, zeroRows11, decodePackedRows_encodePackedRows 1 1 zeroRows11, zeroRows11_nonterm_rat⟩
      · rintro _ ⟨n, r, P, hbad, _⟩; rw [hdec] at hbad; simp at hbad
    | some X =>
      rcases X with ⟨n, r, P⟩
      have hne : (isValidPackedRowsWord w).isEmpty = false := by
        have ht := (isValidPackedRowsWord_eq_true_iff w).mpr (by rw [hdec]; rfl)
        cases h0 : (isValidPackedRowsWord w).isEmpty <;> simp_all
      rw [if_neg (by simp [hne])]
      simp only [SLC.Complexity.Separations.ratTerminationLang, SLC.Master.ratNontermLang]
      constructor
      · intro hnot
        refine ⟨n, r, P, hdec, ?_⟩
        by_contra hnt
        exact hnot ⟨n, r, P, hdec, hnt⟩
      · rintro ⟨n', r', P', hdec', hnt⟩ ⟨n'', r'', P'', hdec'', hnot⟩
        rw [hdec] at hdec' hdec''
        cases Option.some.inj hdec'
        cases Option.some.inj hdec''
        exact hnot hnt
  exact inNP_of_reducible Turing.turingCostModel hred ratNontermLang_inNP

theorem levelLang_three_inCoNP :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang 3) := by
  rw [SLC.Complexity.Separations.levelLang_three_eq]
  exact ratTerminationLang_inCoNP

theorem levelLang_inCoNP_all (i : Fin 5) :
    InCoNP Turing.turingCostModel (SLC.Complexity.Separations.levelLang i) := by
  fin_cases i
  · exact levelLang_zero_inCoNP
  · exact levelLang_one_inCoNP
  · exact levelLang_two_inCoNP
  · exact levelLang_three_inCoNP
  · exact levelLang_four_inCoNP

theorem diffLang_inDP_all (i j : Fin 5) :
    InDP Turing.turingCostModel (SLC.Complexity.Separations.diffLang i j) :=
  SLC.Complexity.Separations.diffLang_inDP Turing.turingCostModel
    (levelLang_inCoNP_all i) (levelLang_inCoNP_all j)

end SeparationsLevel3Complete

section EllipsoidMath

private theorem det_one_sub_vecMulVec {d : ℕ} (u v : Fin d → ℝ) :
    (1 - Matrix.vecMulVec u v).det = 1 - u ⬝ᵥ v := by
  let B : Matrix (Fin d) (Fin 1) ℝ := Matrix.of (fun i _ => u i)
  let C : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ j => v j)
  letI : Invertible (1 : Matrix (Fin d) (Fin d) ℝ) := invertibleOne
  letI : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
  have h1 := Matrix.det_fromBlocks₁₁ (1 : Matrix (Fin d) (Fin d) ℝ) B C (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h2 := Matrix.det_fromBlocks₂₂ (1 : Matrix (Fin d) (Fin d) ℝ) B C (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hBC : B * ⅟(1 : Matrix (Fin 1) (Fin 1) ℝ) * C = Matrix.vecMulVec u v := by
    ext i j
    simp [B, C, invOf_one, Matrix.mul_apply, Matrix.vecMulVec]
  have hCB : C * ⅟(1 : Matrix (Fin d) (Fin d) ℝ) * B = Matrix.of (fun _ _ : Fin 1 => u ⬝ᵥ v) := by
    ext i j
    simp [B, C, invOf_one, Matrix.mul_apply, dotProduct, mul_comm]
  rw [Matrix.det_one, one_mul, hBC] at h2
  rw [Matrix.det_one, one_mul, hCB] at h1
  rw [← h2, h1, Matrix.det_fin_one]
  simp

private theorem mul_vecMulVec_left {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (a v : Fin d → ℝ) :
    Q * Matrix.vecMulVec a v = Matrix.vecMulVec (Q *ᵥ a) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem posDef_det_le_of_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ v : Fin d → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) :
    A.det ≤ B.det := by
  have hBd : 0 < B.det := hB.det_pos
  let U : Matrix (Fin d) (Fin d) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let μ := hB.isHermitian.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := hB.eigenvalues_pos
  let Dinv := Matrix.diagonal (fun i => (Real.sqrt (μ i))⁻¹)
  let P := U * Dinv
  have hU_unit : Uᵀ * U = 1 := by
    have hu := hB.isHermitian.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff'] at hu
    simpa [U, Matrix.star_eq_conjTranspose] using hu
  have hB_spec : B = U * Matrix.diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hB.isHermitian.spectral_theorem
  have hP_B : Pᵀ * B * P = 1 := by
    have hdiag : Dinv * Matrix.diagonal μ * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      have hsq : Real.sqrt (μ i) ^ 2 = μ i := Real.sq_sqrt (hμ_pos i).le
      calc (Real.sqrt (μ i))⁻¹ * μ i * (Real.sqrt (μ i))⁻¹
          = μ i / Real.sqrt (μ i) ^ 2 := by ring
        _ = 1 := by rw [hsq, div_self (hμ_pos i).ne']
    have hD_sym : Dinvᵀ = Dinv := by simp [Dinv]
    have hPT : Pᵀ = Dinv * Uᵀ := by simp [P, Matrix.transpose_mul, hD_sym]
    calc Pᵀ * B * P
        = Dinv * (Uᵀ * U) * Matrix.diagonal μ * (Uᵀ * U) * Dinv := by
            rw [hPT, hB_spec]
            simp only [P, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal μ * Dinv := by simp [hU_unit]
      _ = 1 := hdiag
  have hP_det : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hP_B
    simp [Matrix.det_mul, h0] at h1
  let M : Matrix (Fin d) (Fin d) ℝ := Pᵀ * A * P
  have hM_inj : Function.Injective (fun x : Fin d → ℝ => P *ᵥ x) :=
    Matrix.mulVec_injective_of_det_ne_zero hP_det
  have hM_pd : M.PosDef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same hM_inj
  have hM_eig_le : ∀ i, hM_pd.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    let w : Fin d → ℝ := ⇑(hM_pd.isHermitian.eigenvectorBasis i)
    have hnw : w ⬝ᵥ w = 1 := by
      have hn := (orthonormal_iff_ite.mp hM_pd.isHermitian.eigenvectorBasis.orthonormal) i i
      simp only [↓reduceIte] at hn
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hn
      simpa [w] using hn
    have heig := hM_pd.isHermitian.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heig
    rw [heig]
    have hquadA : w ⬝ᵥ (M *ᵥ w) = (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) := by
      calc w ⬝ᵥ (M *ᵥ w)
          = w ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ (P *ᵥ w))) := by simp [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (w ᵥ* Pᵀ) ⬝ᵥ (A *ᵥ (P *ᵥ w)) := by rw [Matrix.dotProduct_mulVec]
        _ = (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) := by rw [Matrix.vecMul_transpose]
    have hquadB : (P *ᵥ w) ⬝ᵥ (B *ᵥ (P *ᵥ w)) = w ⬝ᵥ ((Pᵀ * B * P) *ᵥ w) := by
      calc (P *ᵥ w) ⬝ᵥ (B *ᵥ (P *ᵥ w))
          = (w ᵥ* Pᵀ) ⬝ᵥ (B *ᵥ (P *ᵥ w)) := by rw [Matrix.vecMul_transpose]
        _ = w ⬝ᵥ (Pᵀ *ᵥ (B *ᵥ (P *ᵥ w))) := by rw [← Matrix.dotProduct_mulVec]
        _ = w ⬝ᵥ ((Pᵀ * B * P) *ᵥ w) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    calc w ⬝ᵥ (M *ᵥ w)
        = (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) := hquadA
      _ ≤ (P *ᵥ w) ⬝ᵥ (B *ᵥ (P *ᵥ w)) := hle (P *ᵥ w)
      _ = w ⬝ᵥ ((Pᵀ * B * P) *ᵥ w) := hquadB
      _ = w ⬝ᵥ w := by rw [hP_B, Matrix.one_mulVec]
      _ = 1 := hnw
  have hM_det_le : M.det ≤ 1 := by
    rw [hM_pd.isHermitian.det_eq_prod_eigenvalues]
    exact (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ => ⟨mul_nonneg ha0 hb0, mul_le_one₀ ha1 hb0 hb1⟩)
      ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨(hM_pd.eigenvalues_pos i).le, hM_eig_le i⟩)).2
  have hdet_eqA : M.det = P.det ^ 2 * A.det := by
    simp [M, Matrix.det_mul, Matrix.det_transpose]; ring
  have hdet_eqB : 1 = P.det ^ 2 * B.det := by
    have := congrArg Matrix.det hP_B
    simp [Matrix.det_mul, Matrix.det_transpose] at this
    linarith [this]
  have hp2 : 0 < P.det ^ 2 := sq_pos_of_ne_zero hP_det
  rw [hdet_eqA] at hM_det_le
  nlinarith

private theorem ellipsoid_rank1_det {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (a : Fin d → ℝ) (ha : a ≠ 0) :
    let q := a ⬝ᵥ (Q *ᵥ a)
    0 < q ∧
    (Q - ((2 : ℝ) / ((d : ℝ) + 1) / q) • Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a)).det =
      (((d : ℝ) - 1) / ((d : ℝ) + 1)) * Q.det := by
  have hq : 0 < a ⬝ᵥ (Q *ᵥ a) := hQ.dotProduct_mulVec_pos ha
  refine ⟨hq, ?_⟩
  set q := a ⬝ᵥ (Q *ᵥ a)
  set c := (2 : ℝ) / ((d : ℝ) + 1) / q
  have hfact : Q - c • Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a) =
      Q * (1 - Matrix.vecMulVec (c • a) (Q *ᵥ a)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec_left, Matrix.mulVec_smul]
    ext i j
    simp [Matrix.vecMulVec, smul_eq_mul, mul_assoc]
  rw [hfact, Matrix.det_mul, det_one_sub_vecMulVec]
  have hdot : (c • a) ⬝ᵥ (Q *ᵥ a) = (2 : ℝ) / ((d : ℝ) + 1) := by
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (c • a) ⬝ᵥ (Q *ᵥ a) = c * q := by
      simp [dotProduct, q, Finset.mul_sum, mul_assoc]
    rw [h1]
    simp only [c]
    field_simp [hq.ne', hd1]
  rw [hdot]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]
  ring

private theorem sym_quad_comm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (u v : Fin d → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : Q j i = Q i j := by simpa using hQ.apply i j
  rw [hij]
  ring

private theorem cauchy_schwarz_posDef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (u a : Fin d → ℝ) :
    (u ⬝ᵥ (Q *ᵥ a)) ^ 2 ≤ (u ⬝ᵥ (Q *ᵥ u)) * (a ⬝ᵥ (Q *ᵥ a)) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hq : 0 < a ⬝ᵥ (Q *ᵥ a) := hQ.dotProduct_mulVec_pos ha
  let σ := u ⬝ᵥ (Q *ᵥ a)
  let v := (a ⬝ᵥ (Q *ᵥ a)) • u - σ • a
  have hnn : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := hQ.posSemidef.dotProduct_mulVec_nonneg v
  have hsym : a ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ a) := sym_quad_comm hQ.isHermitian a u
  have hexp : v ⬝ᵥ (Q *ᵥ v) =
      (a ⬝ᵥ (Q *ᵥ a)) * ((u ⬝ᵥ (Q *ᵥ u)) * (a ⬝ᵥ (Q *ᵥ a)) - σ ^ 2) := by
    simp only [v, σ, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  rw [hexp] at hnn
  have hsub := (mul_nonneg_iff_of_pos_left hq).mp hnn
  linarith

private theorem real_ellipsoid_cut_quad {d : ℕ} (hd : 2 ≤ d)
    {U q σ ξ ζ : ℝ} (hq : 0 < q) (hζ0 : 0 ≤ ζ) (hζq : ζ ^ 2 ≤ q)
    (hquad : ∀ t : ℝ, (ξ + t * ζ) ^ 2 ≤ U + 2 * t * σ + t ^ 2 * q) :
    (ξ - σ / ((d + 1 : ℝ) * Real.sqrt q)) ^ 2 ≤
      ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (U - (2 / ((d : ℝ) + 1)) * (σ ^ 2 / q)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  let θ := ζ / Real.sqrt q
  let s := σ / Real.sqrt q
  have hθ0 : 0 ≤ θ := div_nonneg hζ0 hsqq.le
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one hsqq]
    exact Real.le_sqrt_of_sq_le hζq
  have hquad' : ∀ t' : ℝ, (ξ + t' * θ) ^ 2 ≤ U + 2 * t' * s + t' ^ 2 := fun t' => by
    have h := hquad (t' / Real.sqrt q)
    have h1 : t' / Real.sqrt q * ζ = t' * θ := by simp [θ]; ring
    have h2 : 2 * (t' / Real.sqrt q) * σ = 2 * t' * s := by simp [s]; ring
    have h3 : (t' / Real.sqrt q) ^ 2 * q = t' ^ 2 := by
      rw [div_pow, Real.sq_sqrt hq.le]
      field_simp [hq.ne']
    rwa [h1, h2, h3] at h
  have hdisc : (ξ - θ * s) ^ 2 ≤ (1 - θ ^ 2) * (U - s ^ 2) := by
    by_cases hθeq : θ = 1
    · rw [hθeq]
      have hlin : ∀ t' : ℝ, 0 ≤ 2 * (s - ξ) * t' + (U - ξ ^ 2) := fun t' => by
        have ht := hquad' t'
        rw [hθeq] at ht
        linarith
      have hsξ : s = ξ := by
        by_contra hne
        have hbad := hlin (-((U - ξ ^ 2 + 1) / (2 * (s - ξ))))
        have heq : 2 * (s - ξ) * (-((U - ξ ^ 2 + 1) / (2 * (s - ξ)))) = -(U - ξ ^ 2 + 1) := by
          field_simp [sub_ne_zero.mpr hne]
        linarith
      rw [hsξ]; simp
    · have hθlt : θ < 1 := lt_of_le_of_ne hθ1 hθeq
      have h1m : 0 < 1 - θ ^ 2 := by nlinarith
      let t0 := -(s - ξ * θ) / (1 - θ ^ 2)
      have hpt := hquad' t0
      have hid : (1 - θ ^ 2) * ((1 - θ ^ 2) * (U - s ^ 2) - (ξ - θ * s) ^ 2) =
          (1 - θ ^ 2) ^ 2 * (U + 2 * t0 * s + t0 ^ 2 - (ξ + t0 * θ) ^ 2) := by
        simp only [t0]
        field_simp [h1m.ne']
        ring
      have hge0 : 0 ≤ (1 - θ ^ 2) * ((1 - θ ^ 2) * (U - s ^ 2) - (ξ - θ * s) ^ 2) := by
        rw [hid]
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hpt)
      linarith [(mul_nonneg_iff_of_pos_left h1m).mp hge0]
  have hR0 : 0 ≤ U - s ^ 2 := by
    have h0 := hquad' (-s)
    have h1 : 0 ≤ (ξ - s * θ) ^ 2 := sq_nonneg _
    nlinarith
  have hd2_1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd_p1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let α : ℝ := (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)
  have hα_pos : 0 < α := div_pos (by nlinarith) hd2_1
  have hcoef : (1 - θ ^ 2) * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 +
      (θ - 1 / ((d : ℝ) + 1)) ^ 2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ 1 := by
    have hid : (1 - θ ^ 2) * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 +
        (θ - 1 / ((d : ℝ) + 1)) ^ 2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 =
        1 - 2 * θ * (1 - θ) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by
      field_simp [hd_p1.ne', show (d : ℝ) ≠ 0 by linarith]
      ring
    rw [hid]
    have hnonneg : 0 ≤ 2 * θ * (1 - θ) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by positivity
    linarith
  have hmain : (ξ - s / ((d : ℝ) + 1)) ^ 2 ≤ α * (U - s ^ 2) + ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * s ^ 2 := by
    have hrew : ξ - s / ((d : ℝ) + 1) = (ξ - θ * s) + (θ - 1 / ((d : ℝ) + 1)) * s := by ring
    rw [hrew]
    set A := ξ - θ * s
    set R := U - s ^ 2
    set w := (1 - θ ^ 2) * (((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2)
    set b := θ - 1 / ((d : ℝ) + 1)
    set c := ((d : ℝ) / ((d : ℝ) + 1)) ^ 2
    set p := α * R
    have hc_pos : 0 < c := by positivity
    have hw0 : 0 ≤ w := mul_nonneg (by nlinarith) (by positivity)
    have hp0 : 0 ≤ p := mul_nonneg hα_pos.le hR0
    have hAw : A ^ 2 ≤ w * p := by
      have hwp : w * p = (1 - θ ^ 2) * R := by
        simp only [w, p, α]
        field_simp [hd2_1.ne', show (d : ℝ) ≠ 0 by linarith]
      rw [hwp]
      exact hdisc
    have hcoef' : w + b ^ 2 / c ≤ 1 := by
      have hrew_c : w + b ^ 2 / c =
          (1 - θ ^ 2) * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 +
            (θ - 1 / ((d : ℝ) + 1)) ^ 2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 := by
        simp only [w, b, c]
        field_simp [hd_p1.ne', show (d : ℝ) ≠ 0 by linarith]
      rw [hrew_c]
      exact hcoef
    have hle_scaled : (A + b * s) ^ 2 ≤ (w + b ^ 2 / c) * (p + c * s ^ 2) := by
      by_cases hwz : w = 0
      · have hA0 : A = 0 := by
          have : A ^ 2 ≤ 0 := by simpa [hwz] using hAw
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg A))
        rw [hA0, zero_add, hwz, zero_add]
        have heq : (b * s) ^ 2 = (b ^ 2 / c) * (c * s ^ 2) := by
          field_simp [hc_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp0) (by positivity)
      · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
        have hid_diff : w * ((w + b ^ 2 / c) * (p + c * s ^ 2) - (A + b * s) ^ 2) =
            (w + b ^ 2 / c) * (w * p - A ^ 2) +
              (b * (((d : ℝ) + 1) / (d : ℝ)) * A - w * ((d : ℝ) / ((d : ℝ) + 1)) * s) ^ 2 := by
          simp only [c]
          field_simp [hd_p1.ne', show (d : ℝ) ≠ 0 by linarith]
          ring
        have hdiff_nn : 0 ≤ w * ((w + b ^ 2 / c) * (p + c * s ^ 2) - (A + b * s) ^ 2) := by
          rw [hid_diff]
          exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hAw)) (sq_nonneg _)
        linarith [(mul_nonneg_iff_of_pos_left hw_pos).mp hdiff_nn]
    calc (A + b * s) ^ 2 ≤ (w + b ^ 2 / c) * (p + c * s ^ 2) := hle_scaled
      _ ≤ 1 * (p + c * s ^ 2) := mul_le_mul_of_nonneg_right hcoef' (add_nonneg hp0 (mul_nonneg hc_pos.le (sq_nonneg s)))
      _ = α * R + ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * s ^ 2 := by simp [p, c]
  have hrhs_eq : α * (U - (2 / ((d : ℝ) + 1)) * (σ ^ 2 / q)) =
      α * (U - s ^ 2) + ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * s ^ 2 := by
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    simp only [α, s]
    field_simp [hd2_1.ne', hd_p1.ne', hq.ne', hsqq.ne']
    rw [hsq]
    ring
  have hs_eq : ξ - σ / ((d + 1 : ℝ) * Real.sqrt q) = ξ - s / ((d : ℝ) + 1) := by
    simp only [s]
    field_simp [hsqq.ne', hd_p1.ne']
  rw [hs_eq, hrhs_eq]
  exact hmain

private theorem real_ellipsoid_cut {d : ℕ} (hd : 2 ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (a x z : Fin d → ℝ) (ha : a ≠ 0)
    (hin : ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - x)) ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (hcut : 0 ≤ a ⬝ᵥ (z - x)) :
    let q := a ⬝ᵥ (Q *ᵥ a)
    let x_ideal := x + (1 / (((d : ℝ) + 1) * Real.sqrt q)) • (Q *ᵥ a)
    let Q_ideal := ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) •
      (Q - ((2 : ℝ) / (((d : ℝ) + 1) * q)) • Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a))
    0 < q ∧ Q_ideal.PosDef ∧
    (∀ u : Fin d → ℝ, (((d : ℝ) / ((d : ℝ) + 1)) ^ 2) * (u ⬝ᵥ (Q *ᵥ u)) ≤ u ⬝ᵥ (Q_ideal *ᵥ u) ∧
      u ⬝ᵥ (Q_ideal *ᵥ u) ≤ ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (Q *ᵥ u))) ∧
    (∀ u : Fin d → ℝ, (u ⬝ᵥ (z - x_ideal)) ^ 2 ≤ u ⬝ᵥ (Q_ideal *ᵥ u)) ∧
    Q_ideal.det ≤ Real.exp (- 1 / ((d : ℝ) + 1)) * Q.det := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd_p1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hq : 0 < a ⬝ᵥ (Q *ᵥ a) := hQ.dotProduct_mulVec_pos ha
  set q := a ⬝ᵥ (Q *ᵥ a)
  set x_ideal := x + (1 / (((d : ℝ) + 1) * Real.sqrt q)) • (Q *ᵥ a)
  set Q_ideal := ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) •
    (Q - ((2 : ℝ) / (((d : ℝ) + 1) * q)) • Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a))
  have hsym_u : ∀ u : Fin d → ℝ, u ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q *ᵥ u) :=
    fun u => sym_quad_comm hQ.isHermitian u a
  have hquad_u : ∀ u : Fin d → ℝ, u ⬝ᵥ (Q_ideal *ᵥ u) =
      ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) *
        (u ⬝ᵥ (Q *ᵥ u) - (2 / ((d : ℝ) + 1)) * ((u ⬝ᵥ (Q *ᵥ a)) ^ 2 / q)) := fun u => by
    simp only [Q_ideal, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
      smul_eq_mul]
    have hrank1 : u ⬝ᵥ (Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a) *ᵥ u) = (u ⬝ᵥ (Q *ᵥ a)) ^ 2 := by
      set v := Q *ᵥ a
      have hv : Matrix.vecMulVec v v *ᵥ u = (v ⬝ᵥ u) • v := by
        ext i
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm v u, sq]
    rw [hrank1]
    field_simp [hd2_1.ne', hd_p1.ne', hq.ne']
  have hbounds : ∀ u : Fin d → ℝ,
      (((d : ℝ) / ((d : ℝ) + 1)) ^ 2) * (u ⬝ᵥ (Q *ᵥ u)) ≤ u ⬝ᵥ (Q_ideal *ᵥ u) ∧
        u ⬝ᵥ (Q_ideal *ᵥ u) ≤ ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (Q *ᵥ u)) := by
    intro u
    rw [hquad_u]
    have hcs := cauchy_schwarz_posDef hQ u a
    have hsig : (u ⬝ᵥ (Q *ᵥ a)) ^ 2 / q ≤ u ⬝ᵥ (Q *ᵥ u) := (div_le_iff₀ hq).mpr hcs
    constructor
    · have h1 : (1 - 2 / ((d : ℝ) + 1)) * (u ⬝ᵥ (Q *ᵥ u)) ≤
          u ⬝ᵥ (Q *ᵥ u) - 2 / ((d : ℝ) + 1) * ((u ⬝ᵥ (Q *ᵥ a)) ^ 2 / q) := by
        have : 2 / ((d : ℝ) + 1) * ((u ⬝ᵥ (Q *ᵥ a)) ^ 2 / q) ≤ 2 / ((d : ℝ) + 1) * (u ⬝ᵥ (Q *ᵥ u)) :=
          mul_le_mul_of_nonneg_left hsig (by positivity)
        linarith
      have h2 : ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * ((1 - 2 / ((d : ℝ) + 1)) * (u ⬝ᵥ (Q *ᵥ u))) =
          ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := by
        field_simp [hd2_1.ne', hd_p1.ne']; ring
      nlinarith [div_nonneg (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2) hd2_1.le]
    · exact mul_le_mul_of_nonneg_left (by nlinarith [show (0 : ℝ) ≤ 2 / ((d : ℝ) + 1) * ((u ⬝ᵥ (Q *ᵥ a)) ^ 2 / q) by positivity])
        (by positivity)
  have hQ_herm : Q_ideal.IsHermitian := by
    ext i j
    simp only [Q_ideal, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1
    have hsymQ : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
    rw [hsymQ]
    ring
  have hQ_pd : Q_ideal.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_herm fun u hu => ?_
    simp only [star_trivial]
    have hlb := (hbounds u).1
    have hposQ : 0 < u ⬝ᵥ (Q *ᵥ u) := hQ.dotProduct_mulVec_pos hu
    have hcoeff : 0 < ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 := by positivity
    linarith [mul_pos hcoeff hposQ]
  have hcontain : ∀ u : Fin d → ℝ, (u ⬝ᵥ (z - x_ideal)) ^ 2 ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := by
    intro u
    rw [hquad_u]
    have hdot_eq : u ⬝ᵥ (z - x_ideal) =
        u ⬝ᵥ (z - x) - (u ⬝ᵥ (Q *ᵥ a)) / (((d : ℝ) + 1) * Real.sqrt q) := by
      have : z - x_ideal = (z - x) - (1 / (((d : ℝ) + 1) * Real.sqrt q)) • (Q *ᵥ a) := by
        simp [x_ideal]; ext i; simp; ring
      rw [this, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [hdot_eq]
    refine real_ellipsoid_cut_quad hd hq hcut (hin a) fun t => ?_
    have hv := hin (u + t • a)
    have hL : (u + t • a) ⬝ᵥ (z - x) = u ⬝ᵥ (z - x) + t * (a ⬝ᵥ (z - x)) := by
      simp [add_dotProduct, dotProduct_sub, smul_dotProduct, smul_eq_mul]; ring
    have hR : (u + t • a) ⬝ᵥ (Q *ᵥ (u + t • a)) =
        u ⬝ᵥ (Q *ᵥ u) + 2 * t * (u ⬝ᵥ (Q *ᵥ a)) + t ^ 2 * q := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym_u u, q]
      ring
    rwa [hL, hR] at hv
  have hdet_le : Q_ideal.det ≤ Real.exp (- 1 / ((d : ℝ) + 1)) * Q.det := by
    have hdet1 := (ellipsoid_rank1_det hQ a ha).2
    have hQ_ideal_eq : Q_ideal.det =
        (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) ^ d) * (((d : ℝ) - 1) / ((d : ℝ) + 1)) * Q.det := by
      simp only [Q_ideal, Matrix.det_smul, Fintype.card_fin, smul_eq_mul]
      have heq_sub : (2 : ℝ) / (((d : ℝ) + 1) * q) = (2 : ℝ) / ((d : ℝ) + 1) / q := by
        field_simp [hd_p1.ne', hq.ne']
      rw [heq_sub, hdet1]
      ring
    rw [hQ_ideal_eq]
    have hQ_det_pos : 0 < Q.det := hQ.det_pos
    refine mul_le_mul_of_nonneg_right ?_ hQ_det_pos.le
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd'_pos : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (show 1 ≤ d' by omega)
    have hpow_split : (((d' + 1 : ℕ) : ℝ) ^ 2 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ (d' + 1) *
          ((((d' + 1 : ℕ) : ℝ) - 1) / (((d' + 1 : ℕ) : ℝ) + 1)) =
        (1 - 1 / (((d' + 1 : ℕ) : ℝ) + 1)) ^ 2 *
          (1 + 1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ d' := by
      push_cast
      have h1 : (d' : ℝ) + 1 + 1 ≠ 0 := by linarith
      have h2 : ((d' : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [pow_succ']
      field_simp [h1, h2]
      ring
    rw [hpow_split]
    have hbase1 : 0 ≤ 1 - 1 / (((d' + 1 : ℕ) : ℝ) + 1) := by
      have : 1 / (((d' + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      linarith
    have hexp1 : (1 - 1 / (((d' + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
        Real.exp (- 2 / (((d' + 1 : ℕ) : ℝ) + 1)) := by
      have h1 := Real.add_one_le_exp (- (1 / (((d' + 1 : ℕ) : ℝ) + 1)))
      have h2 : (1 - 1 / (((d' + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
          (Real.exp (- (1 / (((d' + 1 : ℕ) : ℝ) + 1)))) ^ 2 := by
        nlinarith [hbase1]
      calc (1 - 1 / (((d' + 1 : ℕ) : ℝ) + 1)) ^ 2
          ≤ (Real.exp (- (1 / (((d' + 1 : ℕ) : ℝ) + 1)))) ^ 2 := h2
        _ = Real.exp (2 * (- (1 / (((d' + 1 : ℕ) : ℝ) + 1)))) := by
            rw [sq, ← Real.exp_add]; ring_nf
        _ = Real.exp (- 2 / (((d' + 1 : ℕ) : ℝ) + 1)) := by ring_nf
    have hbase2 : 0 ≤ 1 + 1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1) := by positivity
    have hexp2 : (1 + 1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ d' ≤
        Real.exp (1 / (((d' + 1 : ℕ) : ℝ) + 1)) := by
      have h1 := Real.add_one_le_exp (1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1))
      have h2 : (1 + 1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ d' ≤
          (Real.exp (1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1))) ^ d' := by
        exact pow_le_pow_left₀ hbase2 (by linarith) d'
      have h3 : (Real.exp (1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1))) ^ d' =
          Real.exp ((d' : ℝ) * (1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
        rw [← Real.exp_nat_mul]
      have h4 : (d' : ℝ) * (1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1)) =
          1 / (((d' + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have hnz1 : (d' : ℝ) + 1 + 1 ≠ 0 := by linarith
        have hnz2 : ((d' : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hnz1, hnz2]; ring
      rwa [h3, h4] at h2
    calc (1 - 1 / (((d' + 1 : ℕ) : ℝ) + 1)) ^ 2 * (1 + 1 / (((d' + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ d'
        ≤ Real.exp (- 2 / (((d' + 1 : ℕ) : ℝ) + 1)) * Real.exp (1 / (((d' + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (- 1 / (((d' + 1 : ℕ) : ℝ) + 1)) := by
          rw [← Real.exp_add]; ring_nf
  exact ⟨hq, hQ_pd, hbounds, hcontain, hdet_le⟩

private theorem fortyEight_mul_sq_le_two_pow (d : ℕ) :
    48 * (d + 1) ^ 2 ≤ 2 ^ (d + 10) := by
  induction d with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> decide
    · have hpow : 2 ^ (k + 1 + 10) = 2 * 2 ^ (k + 10) := by ring
      have hsq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      nlinarith

private theorem sum_abs_sq_le {d : ℕ} (u : Fin d → ℝ) :
    (∑ i, |u i|) ^ 2 ≤ (d : ℝ) * (u ⬝ᵥ u) := by
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|u i| - |u j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i : Fin d, ∑ j : Fin d, (|u i| - |u j|) ^ 2) =
      2 * (d : ℝ) * (u ⬝ᵥ u) - 2 * (∑ i, |u i|) ^ 2 := by
    have hsq_u : (∑ i : Fin d, |u i| ^ 2) = u ⬝ᵥ u := by
      simp [dotProduct, sq_abs, sq]
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsq_u]
    rw [sq]
    ring
  linarith

private theorem quad_abs_le_of_entry_le {d : ℕ} (E : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (hE : ∀ i j, |E i j| ≤ δ) (u : Fin d → ℝ) :
    |u ⬝ᵥ (E *ᵥ u)| ≤ (d : ℝ) * δ * (u ⬝ᵥ u) := by
  by_cases hd : 0 < d
  · have htri : |u ⬝ᵥ (E *ᵥ u)| ≤ ∑ i : Fin d, ∑ j : Fin d, |u i| * |E i j| * |u j| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_assoc, abs_mul, abs_mul]
    have hbd : (∑ i : Fin d, ∑ j : Fin d, |u i| * |E i j| * |u j|) ≤ δ * (∑ i, |u i|) ^ 2 := by
      calc (∑ i : Fin d, ∑ j : Fin d, |u i| * |E i j| * |u j|)
          ≤ ∑ i : Fin d, ∑ j : Fin d, |u i| * δ * |u j| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg _)) (abs_nonneg _)
        _ = δ * (∑ i, |u i|) ^ 2 := by
              simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    have hδ0 : 0 ≤ δ := (abs_nonneg (E ⟨0, hd⟩ ⟨0, hd⟩)).trans (hE _ _)
    calc |u ⬝ᵥ (E *ᵥ u)|
        ≤ δ * (∑ i, |u i|) ^ 2 := htri.trans hbd
      _ ≤ δ * ((d : ℝ) * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left (sum_abs_sq_le u) hδ0
      _ = (d : ℝ) * δ * (u ⬝ᵥ u) := by ring
  · have : d = 0 := by omega
    subst this
    simp

theorem ball_in_ellipsoid_lower {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (x xstar : Fin d → ℝ) (r : ℝ) (hr : 0 < r)
    (hball : ∀ z : Fin d → ℝ, (∑ j, (z j - xstar j) ^ 2 ≤ r ^ 2) →
      ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - x)) ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (u : Fin d → ℝ) :
    r ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u) := by
  by_cases hu : u = 0
  · subst hu; simp
  have hu2 : 0 < u ⬝ᵥ u := by
    have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
    refine lt_of_le_of_ne hnn fun h0 => hu (funext fun j => ?_)
    have hsum0 : ∑ i : Fin d, u i * u i = 0 := h0.symm
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp hsum0
      j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hi
  let nu := Real.sqrt (u ⬝ᵥ u)
  have hnu : 0 < nu := Real.sqrt_pos.mpr hu2
  have hnu2 : nu ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu2.le
  let sg : ℝ := if 0 ≤ u ⬝ᵥ (xstar - x) then 1 else -1
  let z : Fin d → ℝ := xstar + (sg * r / nu) • u
  have hz_ball : ∑ j, (z j - xstar j) ^ 2 ≤ r ^ 2 := by
    have h1 : ∀ j, (z j - xstar j) ^ 2 = (sg * r / nu) ^ 2 * (u j * u j) := fun j => by
      simp [z]; ring
    simp_rw [h1, ← Finset.mul_sum]
    have hsg2 : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
    change (sg * r / nu) ^ 2 * (u ⬝ᵥ u) ≤ r ^ 2
    rw [← hnu2, div_pow, mul_pow, hsg2, one_mul, div_mul_cancel₀ _ (sq_pos_of_pos hnu).ne']
  have hdot : u ⬝ᵥ (z - x) = u ⬝ᵥ (xstar - x) + sg * r * nu := by
    have hz_eq : z - x = (xstar - x) + (sg * r / nu) • u := by ext j; simp [z]; ring
    rw [hz_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, ← hnu2]
    field_simp [hnu.ne']
  have hsq_ge : r ^ 2 * (u ⬝ᵥ u) ≤ (u ⬝ᵥ (z - x)) ^ 2 := by
    rw [hdot, ← hnu2]
    dsimp [sg]
    split_ifs with hpos
    · nlinarith [mul_nonneg hr.le hnu.le]
    · have hneg : u ⬝ᵥ (xstar - x) ≤ 0 := le_of_not_ge hpos
      nlinarith [mul_nonneg hr.le hnu.le]
  exact hsq_ge.trans (hball z hz_ball u)

theorem real_ellipsoid_approx_step {d : ℕ} (hd : 2 ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (a x xstar x_next : Fin d → ℝ)
    (Q_next : Matrix (Fin d) (Fin d) ℝ)
    (ha : a ≠ 0) (r_min s ε_r : ℝ)
    (hr_pos : 0 < r_min) (hε_nn : 0 ≤ ε_r)
    (hball : ∀ z : Fin d → ℝ, (∑ j, (z j - xstar j) ^ 2 ≤ r_min ^ 2) →
      ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - x)) ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (hs_lo : Real.sqrt (a ⬝ᵥ (Q *ᵥ a)) ≤ s)
    (hs_hi : s ≤ (1 + ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹) * Real.sqrt (a ⬝ᵥ (Q *ᵥ a)))
    (hx_round : ∀ j, |x_next j - (x j + ((Q *ᵥ a) j) / (((d : ℝ) + 1) * s))| ≤ ε_r)
    (hQ_sym : Q_next.IsHermitian)
    (hQ_round : ∀ i j,
      let q := a ⬝ᵥ (Q *ᵥ a)
      let Q_ideal := ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) •
        (Q - ((2 : ℝ) / (((d : ℝ) + 1) * q)) • Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a))
      let δ_s : ℝ := ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹
      let δ_I : ℝ := (2 * (d : ℝ) + 1) * ε_r + (1 + δ_s⁻¹) * (d : ℝ) * ε_r ^ 2
      |Q_next i j - ((1 + 8 * δ_s) * Q_ideal i j + (if i = j then δ_I else 0))| ≤ ε_r)
    (hprec : 4 * (d : ℝ) * ε_r + (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) * ε_r ^ 2 ≤
      ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * r_min ^ 2) :
    Q_next.PosDef ∧
    (∀ z : Fin d → ℝ,
      (∀ v : Fin d → ℝ, (v ⬝ᵥ (z - x)) ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v)) →
      0 ≤ a ⬝ᵥ (z - x) →
      ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - x_next)) ^ 2 ≤ v ⬝ᵥ (Q_next *ᵥ v)) ∧
    Q_next.det ≤ Real.exp (- 3 / (4 * ((d : ℝ) + 1))) * Q.det ∧
    (∀ u : Fin d → ℝ, u ⬝ᵥ (Q_next *ᵥ u) ≤ 4 * (u ⬝ᵥ (Q *ᵥ u))) := by
  let δ_s : ℝ := ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹
  have hδs_pos : 0 < δ_s := by positivity
  have hδs_small : δ_s ≤ (2 ^ 12 : ℝ)⁻¹ := by
    dsimp [δ_s]
    have hpow : (2 ^ 12 : ℝ) ≤ ((2 ^ (d + 10) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    exact (inv_anti₀ (by positivity) hpow).trans_eq (by norm_num)
  let δ_I : ℝ := (2 * (d : ℝ) + 1) * ε_r + (1 + δ_s⁻¹) * (d : ℝ) * ε_r ^ 2
  set q := a ⬝ᵥ (Q *ᵥ a)
  set Q_ideal := ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) •
    (Q - ((2 : ℝ) / (((d : ℝ) + 1) * q)) • Matrix.vecMulVec (Q *ᵥ a) (Q *ᵥ a))
  have hcut0 := real_ellipsoid_cut hd hQ a x x ha
    (fun v => by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg v) (by simp)
  rcases hcut0 with ⟨hq_pos, hQ_ideal_pd, hbounds, _, hdet_ideal⟩
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hs_pos : 0 < s := hsqq.trans_le hs_lo
  let x_mid : Fin d → ℝ := x + (1 / (((d : ℝ) + 1) * s)) • (Q *ᵥ a)
  let Q_pre : Matrix (Fin d) (Fin d) ℝ := (1 + 8 * δ_s) • Q_ideal
  let E : Matrix (Fin d) (Fin d) ℝ := Q_next - (Q_pre + δ_I • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hE_bd : ∀ i j, |E i j| ≤ ε_r := fun i j => by
    have h := hQ_round i j
    dsimp only at h
    simpa only [E, Q_pre, δ_I, δ_s, Q_ideal, q, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using h
  have hE_quad : ∀ u : Fin d → ℝ, |u ⬝ᵥ (E *ᵥ u)| ≤ (d : ℝ) * ε_r * (u ⬝ᵥ u) :=
    quad_abs_le_of_entry_le E hE_bd
  have hQ_next_lb : ∀ u : Fin d → ℝ,
      (1 + 8 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) +
        (((d : ℝ) + 1) * ε_r + (1 + δ_s⁻¹) * (d : ℝ) * ε_r ^ 2) * (u ⬝ᵥ u) ≤
      u ⬝ᵥ (Q_next *ᵥ u) := fun u => by
    have hsplit : Q_next = Q_pre + δ_I • 1 + E := by simp [E]
    have hdot : u ⬝ᵥ (Q_next *ᵥ u) =
        (1 + 8 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) + δ_I * (u ⬝ᵥ u) + u ⬝ᵥ (E *ᵥ u) := by
      rw [hsplit]
      simp [Q_pre, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, add_assoc]
    have hEu := (abs_le.mp (hE_quad u)).1
    rw [hdot]
    dsimp [δ_I]
    linarith
  have hQ_next_pd : Q_next.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_sym fun u hu => ?_
    simp only [star_trivial]
    have h1 := hQ_next_lb u
    have hpos_id : 0 < u ⬝ᵥ (Q_ideal *ᵥ u) := hQ_ideal_pd.dotProduct_mulVec_pos hu
    have hu2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
    have hcoeff1 : 0 < 1 + 8 * δ_s := by positivity
    have hcoeff2 : 0 ≤ ((d : ℝ) + 1) * ε_r + (1 + δ_s⁻¹) * (d : ℝ) * ε_r ^ 2 := by positivity
    nlinarith
  have hcontain : ∀ z : Fin d → ℝ,
      (∀ v : Fin d → ℝ, (v ⬝ᵥ (z - x)) ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v)) →
      0 ≤ a ⬝ᵥ (z - x) →
      ∀ u : Fin d → ℝ, (u ⬝ᵥ (z - x_next)) ^ 2 ≤ u ⬝ᵥ (Q_next *ᵥ u) := by
    intro z hz_in hz_cut u
    have hcz := (real_ellipsoid_cut hd hQ a x z ha hz_in hz_cut).2.2.2.1 u
    let x_ideal := x + (1 / (((d : ℝ) + 1) * Real.sqrt q)) • (Q *ᵥ a)
    have hU_rel : u ⬝ᵥ (Q *ᵥ u) ≤ (9 / 4 : ℝ) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by
      have hlb := (hbounds u).1
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hrat : (4 / 9 : ℝ) ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
        have hp1 : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
        rw [div_pow, le_div_iff₀ hp1]
        nlinarith
      have hnn : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := hQ.posSemidef.dotProduct_mulVec_nonneg u
      nlinarith
    have hstep1 : (u ⬝ᵥ (z - x_mid)) ^ 2 ≤ (1 + 4 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by
      have hdiff : u ⬝ᵥ (z - x_mid) = u ⬝ᵥ (z - x_ideal) +
          (u ⬝ᵥ (Q *ᵥ a)) / ((d : ℝ) + 1) * ((Real.sqrt q)⁻¹ - s⁻¹) := by
        have : z - x_mid = (z - x_ideal) +
            ((1 / (((d : ℝ) + 1) * Real.sqrt q) - 1 / (((d : ℝ) + 1) * s))) • (Q *ᵥ a) := by
          ext j; simp [x_mid, x_ideal]; ring
        rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hdp1_nz : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hdp1_nz, hsqq.ne', hs_pos.ne']
      have hinv_diff : 0 ≤ (Real.sqrt q)⁻¹ - s⁻¹ ∧ (Real.sqrt q)⁻¹ - s⁻¹ ≤ δ_s / Real.sqrt q := by
        constructor
        · rw [sub_nonneg]; exact inv_anti₀ hsqq hs_lo
        · have h1 : (Real.sqrt q)⁻¹ - s⁻¹ = (s - Real.sqrt q) / (s * Real.sqrt q) := by
            field_simp [hsqq.ne', hs_pos.ne']
          rw [h1, div_le_div_iff₀ (mul_pos hs_pos hsqq) hsqq]
          have hs_diff : s - Real.sqrt q ≤ δ_s * Real.sqrt q := by linarith
          calc (s - Real.sqrt q) * Real.sqrt q ≤ (δ_s * Real.sqrt q) * Real.sqrt q :=
                mul_le_mul_of_nonneg_right hs_diff hsqq.le
            _ ≤ δ_s * (s * Real.sqrt q) := by
                have := mul_le_mul_of_nonneg_left hs_lo hsqq.le
                nlinarith [hδs_pos.le]
      have hB_sq : ((u ⬝ᵥ (Q *ᵥ a)) / ((d : ℝ) + 1) * ((Real.sqrt q)⁻¹ - s⁻¹)) ^ 2 ≤
          (δ_s ^ 2 / 4) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by
        have hcs := cauchy_schwarz_posDef hQ u a
        have h0 : ((Real.sqrt q)⁻¹ - s⁻¹) ^ 2 ≤ δ_s ^ 2 / q := by
          have : ((Real.sqrt q)⁻¹ - s⁻¹) ^ 2 ≤ (δ_s / Real.sqrt q) ^ 2 :=
            sq_le_sq' (by linarith [hinv_diff.1]) hinv_diff.2
          rwa [div_pow, Real.sq_sqrt hq_pos.le] at this
        have hdp1 : (3 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ d + 1)
        have huQ : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := hQ.posSemidef.dotProduct_mulVec_nonneg u
        have h9 : (9 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
        calc ((u ⬝ᵥ (Q *ᵥ a)) / ((d : ℝ) + 1) * ((Real.sqrt q)⁻¹ - s⁻¹)) ^ 2
            = ((u ⬝ᵥ (Q *ᵥ a)) ^ 2 / ((d : ℝ) + 1) ^ 2) * ((Real.sqrt q)⁻¹ - s⁻¹) ^ 2 := by
                have hdp1_nz : (d : ℝ) + 1 ≠ 0 := by linarith
                field_simp [hdp1_nz, hsqq.ne', hs_pos.ne']
          _ ≤ ((u ⬝ᵥ (Q *ᵥ u) * q) / 9) * (δ_s ^ 2 / q) := by
              refine mul_le_mul ?_ h0 (sq_nonneg _) (by positivity)
              exact div_le_div₀ (mul_nonneg huQ hq_pos.le) hcs (by norm_num) h9
          _ = (δ_s ^ 2 / 9) * (u ⬝ᵥ (Q *ᵥ u)) := by
              rw [show ((u ⬝ᵥ (Q *ᵥ u) * q) / 9) * (δ_s ^ 2 / q) =
                (δ_s ^ 2 / 9) * (u ⬝ᵥ (Q *ᵥ u)) * (q / q) by ring, div_self hq_pos.ne', mul_one]
          _ ≤ (δ_s ^ 2 / 9) * ((9 / 4 : ℝ) * (u ⬝ᵥ (Q_ideal *ᵥ u))) :=
              mul_le_mul_of_nonneg_left hU_rel (by positivity)
          _ = (δ_s ^ 2 / 4) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by ring
      have hAB : ∀ A B : ℝ, (A + B) ^ 2 ≤ (1 + 2 * δ_s) * A ^ 2 + (1 + (2 * δ_s)⁻¹) * B ^ 2 := by
        intro A B
        have hsq : 0 ≤ (Real.sqrt (2 * δ_s) * A - (Real.sqrt (2 * δ_s))⁻¹ * B) ^ 2 := sq_nonneg _
        have hs1 : Real.sqrt (2 * δ_s) ^ 2 = 2 * δ_s := Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (2 * δ_s) * (Real.sqrt (2 * δ_s))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
        calc (A + B) ^ 2
            = (1 + 2 * δ_s) * A ^ 2 + (1 + (2 * δ_s)⁻¹) * B ^ 2 -
                (Real.sqrt (2 * δ_s) * A - (Real.sqrt (2 * δ_s))⁻¹ * B) ^ 2 := by
              rw [sub_sq, mul_pow, mul_pow, inv_pow, hs1]
              have : 2 * (Real.sqrt (2 * δ_s) * A) * ((Real.sqrt (2 * δ_s))⁻¹ * B) = 2 * A * B := by
                calc 2 * (Real.sqrt (2 * δ_s) * A) * ((Real.sqrt (2 * δ_s))⁻¹ * B)
                    = 2 * (Real.sqrt (2 * δ_s) * (Real.sqrt (2 * δ_s))⁻¹) * A * B := by ring
                  _ = 2 * A * B := by rw [hs2]; ring
              linarith
          _ ≤ _ := by linarith
      rw [hdiff]
      refine (hAB _ _).trans ?_
      have hcoeff_B : (1 + (2 * δ_s)⁻¹) * (δ_s ^ 2 / 4) ≤ 2 * δ_s := by
        have : (1 + (2 * δ_s)⁻¹) * (δ_s ^ 2 / 4) = δ_s ^ 2 / 4 + δ_s / 8 := by
          field_simp [hδs_pos.ne']; ring
        rw [this]
        nlinarith [hδs_small]
      have hQid_nn : 0 ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := hQ_ideal_pd.posSemidef.dotProduct_mulVec_nonneg u
      calc (1 + 2 * δ_s) * (u ⬝ᵥ (z - x_ideal)) ^ 2 +
              (1 + (2 * δ_s)⁻¹) * ((u ⬝ᵥ (Q *ᵥ a)) / ((d : ℝ) + 1) * ((Real.sqrt q)⁻¹ - s⁻¹)) ^ 2
          ≤ (1 + 2 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) + (1 + (2 * δ_s)⁻¹) * ((δ_s ^ 2 / 4) * (u ⬝ᵥ (Q_ideal *ᵥ u))) :=
            add_le_add (mul_le_mul_of_nonneg_left hcz (by positivity))
              (mul_le_mul_of_nonneg_left hB_sq (by positivity))
        _ = (1 + 2 * δ_s + (1 + (2 * δ_s)⁻¹) * (δ_s ^ 2 / 4)) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by ring
        _ ≤ (1 + 4 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) :=
            mul_le_mul_of_nonneg_right (by linarith) hQid_nn
    have hstep2 : (u ⬝ᵥ (z - x_next)) ^ 2 ≤
        (1 + 8 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) + (1 + δ_s⁻¹) * (d : ℝ) * ε_r ^ 2 * (u ⬝ᵥ u) := by
      have hdiff : u ⬝ᵥ (z - x_next) = u ⬝ᵥ (z - x_mid) + u ⬝ᵥ (x_mid - x_next) := by
        have : z - x_next = (z - x_mid) + (x_mid - x_next) := by ext j; simp
        rw [this, dotProduct_add]
      have herr_sq : (u ⬝ᵥ (x_mid - x_next)) ^ 2 ≤ (d : ℝ) * ε_r ^ 2 * (u ⬝ᵥ u) := by
        have htri : |u ⬝ᵥ (x_mid - x_next)| ≤ ε_r * ∑ j, |u j| := by
          simp only [dotProduct, Pi.sub_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hdp1_nz : (d : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
          have hxm : x_mid j = x j + (Q *ᵥ a) j / (((d : ℝ) + 1) * s) := by
            simp only [x_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hs_pos.ne', hdp1_nz]
          rw [hxm]
          have := hx_round j
          rwa [abs_sub_comm] at this
        calc (u ⬝ᵥ (x_mid - x_next)) ^ 2
            = |u ⬝ᵥ (x_mid - x_next)| ^ 2 := (sq_abs _).symm
          _ ≤ (ε_r * ∑ j, |u j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
          _ = ε_r ^ 2 * (∑ j, |u j|) ^ 2 := by ring
          _ ≤ ε_r ^ 2 * ((d : ℝ) * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left (sum_abs_sq_le u) (sq_nonneg _)
          _ = (d : ℝ) * ε_r ^ 2 * (u ⬝ᵥ u) := by ring
      have hAB : ∀ A B : ℝ, (A + B) ^ 2 ≤ (1 + δ_s) * A ^ 2 + (1 + δ_s⁻¹) * B ^ 2 := by
        intro A B
        have hs1 : Real.sqrt δ_s ^ 2 = δ_s := Real.sq_sqrt hδs_pos.le
        have hs2 : Real.sqrt δ_s * (Real.sqrt δ_s)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hδs_pos).ne'
        have hsq : 0 ≤ (Real.sqrt δ_s * A - (Real.sqrt δ_s)⁻¹ * B) ^ 2 := sq_nonneg _
        calc (A + B) ^ 2
            = (1 + δ_s) * A ^ 2 + (1 + δ_s⁻¹) * B ^ 2 -
                (Real.sqrt δ_s * A - (Real.sqrt δ_s)⁻¹ * B) ^ 2 := by
              rw [sub_sq, mul_pow, mul_pow, inv_pow, hs1]
              have : 2 * (Real.sqrt δ_s * A) * ((Real.sqrt δ_s)⁻¹ * B) = 2 * A * B := by
                calc 2 * (Real.sqrt δ_s * A) * ((Real.sqrt δ_s)⁻¹ * B)
                    = 2 * (Real.sqrt δ_s * (Real.sqrt δ_s)⁻¹) * A * B := by ring
                  _ = 2 * A * B := by rw [hs2]; ring
              linarith
          _ ≤ _ := by linarith
      rw [hdiff]
      refine (hAB _ _).trans ?_
      have hmul_c : (1 + δ_s) * (1 + 4 * δ_s) ≤ 1 + 8 * δ_s := by nlinarith [hδs_small]
      have hQid_nn : 0 ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := hQ_ideal_pd.posSemidef.dotProduct_mulVec_nonneg u
      calc (1 + δ_s) * (u ⬝ᵥ (z - x_mid)) ^ 2 + (1 + δ_s⁻¹) * (u ⬝ᵥ (x_mid - x_next)) ^ 2
          ≤ (1 + δ_s) * ((1 + 4 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u))) +
              (1 + δ_s⁻¹) * ((d : ℝ) * ε_r ^ 2 * (u ⬝ᵥ u)) :=
            add_le_add (mul_le_mul_of_nonneg_left hstep1 (by positivity))
              (mul_le_mul_of_nonneg_left herr_sq (by positivity))
        _ ≤ (1 + 8 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) + (1 + δ_s⁻¹) * (d : ℝ) * ε_r ^ 2 * (u ⬝ᵥ u) := by
            have : (1 + δ_s) * ((1 + 4 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u))) ≤
                (1 + 8 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul_c hQid_nn
            linarith
    have hu2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
    have hrem : 0 ≤ (((d : ℝ) + 1) * ε_r) * (u ⬝ᵥ u) := mul_nonneg (by positivity) hu2
    linarith [hstep2, hQ_next_lb u]
  have hdet_and_ub : Q_next.det ≤ Real.exp (- 3 / (4 * ((d : ℝ) + 1))) * Q.det ∧
      (∀ u : Fin d → ℝ, u ⬝ᵥ (Q_next *ᵥ u) ≤ 4 * (u ⬝ᵥ (Q *ᵥ u))) := by
    have hr_lb : ∀ u : Fin d → ℝ, r_min ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u) :=
      ball_in_ellipsoid_lower x xstar r_min hr_pos hball
    have hQid_lb : ∀ u : Fin d → ℝ, (4 / 9 : ℝ) * r_min ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := by
      intro u
      have hlb := (hbounds u).1
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hrat : (4 / 9 : ℝ) ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 := by
        have hp1 : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
        rw [div_pow, le_div_iff₀ hp1]; nlinarith
      have hu2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
      calc (4 / 9 : ℝ) * r_min ^ 2 * (u ⬝ᵥ u)
          ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * (r_min ^ 2 * (u ⬝ᵥ u)) := by
            nlinarith [mul_nonneg (sq_nonneg r_min) hu2]
        _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) :=
            mul_le_mul_of_nonneg_left (hr_lb u) (by positivity)
        _ ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := hlb
    have hQ_next_ub : ∀ u : Fin d → ℝ,
        u ⬝ᵥ (Q_next *ᵥ u) ≤ u ⬝ᵥ (((1 + 12 * δ_s) • Q_ideal) *ᵥ u) := by
      intro u
      have hsplit : Q_next = Q_pre + δ_I • 1 + E := by simp [E]
      have hdot : u ⬝ᵥ (Q_next *ᵥ u) =
          (1 + 8 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) + δ_I * (u ⬝ᵥ u) + u ⬝ᵥ (E *ᵥ u) := by
        rw [hsplit]
        simp [Q_pre, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, add_assoc]
      have hEu := (abs_le.mp (hE_quad u)).2
      have hu2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
      have herr_ub : (δ_I + (d : ℝ) * ε_r) * (u ⬝ᵥ u) ≤ δ_s * r_min ^ 2 * (u ⬝ᵥ u) := by
        refine mul_le_mul_of_nonneg_right ?_ hu2
        have h1 : δ_I + (d : ℝ) * ε_r ≤
            4 * (d : ℝ) * ε_r + (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) * ε_r ^ 2 := by
          dsimp [δ_I, δ_s]
          rw [inv_inv]
          have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
          have h1e : 1 * ε_r ≤ (d : ℝ) * ε_r := mul_le_mul_of_nonneg_right hd_r hε_nn
          linarith
        exact h1.trans hprec
      have hQid_nn : 0 ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := hQ_ideal_pd.posSemidef.dotProduct_mulVec_nonneg u
      have htail : δ_s * r_min ^ 2 * (u ⬝ᵥ u) ≤ 4 * δ_s * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by
        calc δ_s * r_min ^ 2 * (u ⬝ᵥ u)
            = (9 / 4 : ℝ) * (δ_s * (4 / 9 * r_min ^ 2 * (u ⬝ᵥ u))) := by ring
          _ ≤ (9 / 4 : ℝ) * (δ_s * (u ⬝ᵥ (Q_ideal *ᵥ u))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQid_lb u) hδs_pos.le)
                (by norm_num)
          _ ≤ 4 * δ_s * (u ⬝ᵥ (Q_ideal *ᵥ u)) := by
              have hnn : 0 ≤ δ_s * (u ⬝ᵥ (Q_ideal *ᵥ u)) := mul_nonneg hδs_pos.le hQid_nn
              linarith
      rw [hdot]
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
    have hQ_scaled_pd : ((1 + 12 * δ_s) • Q_ideal).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul]
        have hsym : Q_ideal j i = Q_ideal i j := by
          simpa only [Matrix.conjTranspose_apply, star_trivial] using hQ_ideal_pd.isHermitian.apply i j
        rw [hsym]
      · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos (by positivity) (hQ_ideal_pd.dotProduct_mulVec_pos hu)
    have hdet_loew : Q_next.det ≤ ((1 + 12 * δ_s) • Q_ideal).det :=
      posDef_det_le_of_le hQ_next_pd hQ_scaled_pd hQ_next_ub
    have hexp_dil : (1 + 12 * δ_s) ^ d ≤ Real.exp (1 / (4 * ((d : ℝ) + 1))) := by
      have h1 : 1 + 12 * δ_s ≤ Real.exp (12 * δ_s) := by linarith [Real.add_one_le_exp (12 * δ_s)]
      have h2 : (1 + 12 * δ_s) ^ d ≤ (Real.exp (12 * δ_s)) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have h48 := fortyEight_mul_sq_le_two_pow d
      have h48r : (48 : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((2 ^ (d + 10) : ℕ) : ℝ) := by exact_mod_cast h48
      have h4d : (4 : ℝ) * ((d : ℝ) + 1) > 0 := by positivity
      have h2p : (0 : ℝ) < ((2 ^ (d + 10) : ℕ) : ℝ) := by positivity
      have hmul_div : (d : ℝ) * (12 * δ_s) = (12 * (d : ℝ)) / ((2 ^ (d + 10) : ℕ) : ℝ) := by
        dsimp [δ_s]; ring
      rw [hmul_div, div_le_div_iff₀ h2p h4d]
      calc 12 * (d : ℝ) * (4 * ((d : ℝ) + 1))
          = 48 * (d : ℝ) * ((d : ℝ) + 1) := by ring
        _ ≤ 48 * ((d : ℝ) + 1) * ((d : ℝ) + 1) := by
            have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_le (by positivity)) (by positivity)
        _ = 48 * ((d : ℝ) + 1) ^ 2 := by ring
        _ ≤ ((2 ^ (d + 10) : ℕ) : ℝ) := h48r
        _ = 1 * ((2 ^ (d + 10) : ℕ) : ℝ) := (one_mul _).symm
    have hQid_det_nn : 0 ≤ Q_ideal.det := hQ_ideal_pd.det_pos.le
    refine ⟨?_, fun u => ?_⟩
    · calc Q_next.det
          ≤ ((1 + 12 * δ_s) • Q_ideal).det := hdet_loew
        _ = (1 + 12 * δ_s) ^ d * Q_ideal.det := by simp [Matrix.det_smul, Fintype.card_fin]
        _ ≤ Real.exp (1 / (4 * ((d : ℝ) + 1))) * (Real.exp (- 1 / ((d : ℝ) + 1)) * Q.det) :=
            mul_le_mul hexp_dil hdet_ideal hQid_det_nn (Real.exp_pos _).le
        _ = Real.exp (- 3 / (4 * ((d : ℝ) + 1))) * Q.det := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
            ring
    · have h1 := hQ_next_ub u
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      have h2 := (hbounds u).2
      have h12 : 1 + 12 * δ_s ≤ 2 := by linarith [hδs_small]
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd2_1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
      have h43 : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hd2_1 (by norm_num)]; nlinarith
      have huQ : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := hQ.posSemidef.dotProduct_mulVec_nonneg u
      have hQid_nn : 0 ≤ u ⬝ᵥ (Q_ideal *ᵥ u) := hQ_ideal_pd.posSemidef.dotProduct_mulVec_nonneg u
      calc u ⬝ᵥ (Q_next *ᵥ u)
          ≤ (1 + 12 * δ_s) * (u ⬝ᵥ (Q_ideal *ᵥ u)) := h1
        _ ≤ 2 * (u ⬝ᵥ (Q_ideal *ᵥ u)) := mul_le_mul_of_nonneg_right h12 hQid_nn
        _ ≤ 2 * (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (Q *ᵥ u))) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 2 * ((4 / 3 : ℝ) * (u ⬝ᵥ (Q *ᵥ u))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h43 huQ) (by norm_num)
        _ ≤ 4 * (u ⬝ᵥ (Q *ᵥ u)) := by linarith
  exact ⟨hQ_next_pd, hcontain, hdet_and_ub.1, hdet_and_ub.2⟩

theorem lp_short_witness {m d L : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ L) (hc : ∀ i, (c i).natAbs ≤ 2 ^ L)
    (hsat : ∃ x : Fin d → ℚ, ∀ i, (c i : ℚ) ≤ ∑ j, (A i j : ℚ) * x j) :
    ∃ x : Fin d → ℚ, (∀ i, (c i : ℚ) ≤ ∑ j, (A i j : ℚ) * x j) ∧
      ∀ j, |x j| ≤ ((2 ^ SLC.Branching.Short.bits (d + 1) L : ℕ) : ℚ) := by
  obtain ⟨x0, hx0⟩ := hsat
  let q0 : ℕ := ∏ j : Fin d, (x0 j).den
  have hq0_pos : 0 < q0 := Finset.prod_pos fun j _ => (x0 j).pos
  have hx0_clear : ∀ j : Fin d, ∃ u : ℤ, (u : ℚ) = (q0 : ℚ) * x0 j := fun j => by
    have hdvd : (x0 j).den ∣ q0 := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(x0 j).num * (t : ℤ), ?_⟩
    have hdz : ((x0 j).den : ℚ) ≠ 0 := by exact_mod_cast (x0 j).pos.ne'
    have hnd : x0 j = ((x0 j).num : ℚ) / ((x0 j).den : ℚ) := (x0 j).num_div_den.symm
    have hcle : ((x0 j).den : ℚ) * x0 j = ((x0 j).num : ℚ) := by
      conv_lhs => rhs; rw [hnd]
      field_simp [hdz]
    rw [ht]
    push_cast
    rw [← hcle]
    ring
  choose u0 hu0 using hx0_clear
  let a' : Fin (m + 1) → Fin (d + 1) → ℤ := fun i j =>
    if hi : i.val < m then
      if hj : j.val < d then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else -c ⟨i.val, hi⟩
    else
      if j.val = d then 1 else 0
  let c' : Fin (m + 1) → ℤ := fun i => if i.val < m then 0 else 1
  have ha' : ∀ i j, (a' i j).natAbs ≤ 2 ^ L := fun i j => by
    dsimp [a']
    have h1 : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    split_ifs
    · exact hA _ _
    · simpa using hc _
    · exact h1
    · omega
  have hc' : ∀ i, (c' i).natAbs ≤ 2 ^ L := fun i => by
    dsimp [c']
    have h1 : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    split_ifs <;> omega
  let z0 : Fin (d + 1) → ℤ := fun j => if hj : j.val < d then u0 ⟨j.val, hj⟩ else (q0 : ℤ)
  have hgood0 : SLC.Branching.Short.Good a' c' z0 := by
    intro i
    by_cases hi : i.val < m
    · have hsum_split : (∑ j : Fin (d + 1), a' i j * z0 j) =
          (∑ j : Fin d, A ⟨i.val, hi⟩ j * u0 j) + (-c ⟨i.val, hi⟩) * (q0 : ℤ) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [a', z0, hi, j.isLt]
        · simp [a', z0, hi]
      have hq0_q : (0 : ℚ) < (q0 : ℚ) := by exact_mod_cast hq0_pos
      have hrow_q : (0 : ℚ) ≤ (∑ j : Fin d, (A ⟨i.val, hi⟩ j : ℚ) * (u0 j : ℚ)) +
          (-(c ⟨i.val, hi⟩ : ℚ)) * (q0 : ℚ) := by
        have h1 := hx0 ⟨i.val, hi⟩
        have h2 := mul_le_mul_of_nonneg_left h1 hq0_q.le
        simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (q0 : ℚ) (A ⟨i.val, hi⟩ _ : ℚ),
          mul_assoc, ← hu0] at h2
        linarith
      have hrow_z : 0 ≤ (∑ j : Fin d, A ⟨i.val, hi⟩ j * u0 j) + (-c ⟨i.val, hi⟩) * (q0 : ℤ) := by
        exact_mod_cast hrow_q
      simpa [c', hi, hsum_split] using hrow_z
    · have hlast : (∑ j : Fin (d + 1), a' i j * z0 j) = (q0 : ℤ) := by
        rw [Fin.sum_univ_castSucc]
        have hz_pre : ∑ j : Fin d, a' i j.castSucc * z0 j.castSucc = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [a', hi, j.isLt.ne]
        rw [hz_pre, zero_add]
        simp [a', z0, hi]
      simp only [c', if_neg hi, hlast]
      omega
  obtain ⟨z, hz_good, hz_bd⟩ := SLC.Branching.Short.integer a' c' ha' hc' ⟨z0, hgood0⟩
  let q : ℤ := z ⟨d, Nat.lt_succ_self d⟩
  have hq_ge : 1 ≤ q := by
    have hl := hz_good ⟨m, Nat.lt_succ_self m⟩
    have hsum_last : (∑ j : Fin (d + 1), a' ⟨m, Nat.lt_succ_self m⟩ j * z j) = q := by
      rw [Fin.sum_univ_castSucc]
      have hz_pre : ∑ j : Fin d, a' ⟨m, Nat.lt_succ_self m⟩ j.castSucc * z j.castSucc = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [a', j.isLt.ne]
      rw [hz_pre, zero_add]
      have hlast_fin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
      rw [hlast_fin]
      simp [a', q]
    simpa [c', hsum_last] using hl
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  refine ⟨fun j => (z j.castSucc : ℚ) / (q : ℚ), fun i => ?_, fun j => ?_⟩
  · have hi_good := hz_good i.castSucc
    have hsum_i : (∑ k : Fin (d + 1), a' i.castSucc k * z k) =
        (∑ j : Fin d, A i j * z j.castSucc) - c i * q := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [a', i.isLt, j.isLt]
      · have hlast_fin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
        rw [hlast_fin]
        simp [a', i.isLt, q]
    have hi_z : c i * q ≤ ∑ j : Fin d, A i j * z j.castSucc := by
      simp only [c', Fin.coe_castSucc, i.isLt, ↓reduceIte, hsum_i] at hi_good
      linarith
    have hi_q : (c i : ℚ) * (q : ℚ) ≤ ∑ j : Fin d, (A i j : ℚ) * (z j.castSucc : ℚ) := by
      exact_mod_cast hi_z
    have hsum_q : (∑ j : Fin d, (A i j : ℚ) * (z j.castSucc : ℚ)) =
        (∑ j : Fin d, (A i j : ℚ) * ((z j.castSucc : ℚ) / (q : ℚ))) * (q : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hq_pos.ne']
    rw [hsum_q] at hi_q
    exact le_of_mul_le_mul_right hi_q hq_pos
  · have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge
    have hzj : |(z j.castSucc : ℚ)| ≤ ((2 ^ SLC.Branching.Short.bits (d + 1) L : ℕ) : ℚ) := by
      have hzb : |(z j.castSucc : ℤ)| ≤ ((2 ^ SLC.Branching.Short.bits (d + 1) L : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (hz_bd j.castSucc).le
      exact_mod_cast hzb
    rw [abs_div, abs_of_pos hq_pos]
    exact (div_le_self (abs_nonneg _) hq1).trans hzj

theorem lp_farkas_gap {m d L : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ L) (hc : ∀ i, (c i).natAbs ≤ 2 ^ L)
    (hz : ∃ z : Fin d → ℝ, ∀ i,
      (c i : ℝ) - ((2 ^ (SLC.Branching.Short.bits m L + m + 2) : ℕ) : ℝ)⁻¹ ≤
        ∑ j, (A i j : ℝ) * z j) :
    ∃ x : Fin d → ℚ, ∀ i, (c i : ℚ) ≤ ∑ j, (A i j : ℚ) * x j := by
  by_contra hnone
  let L_form : Fin m → (Fin d → ℚ) →ₗ[ℚ] ℚ := fun i =>
    { toFun := fun x => ∑ j, (A i j : ℚ) * x j
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  obtain ⟨w, hw0, hw_ker, hw_pos⟩ := (SLC.Paper.farkas L_form (fun i => (c i : ℚ))).mp hnone
  let D : ℕ := (∏ i : Fin m, (w i).den) * (∑ i : Fin m, w i * (c i : ℚ)).den
  have hD_pos : 0 < D := by
    refine Nat.mul_pos (Finset.prod_pos fun i _ => (w i).pos) (∑ i, w i * (c i : ℚ)).pos
  have hw_clear : ∀ i : Fin m, ∃ u : ℤ, (u : ℚ) = (D : ℚ) * w i := fun i => by
    have hdvd : (w i).den ∣ D := dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(w i).num * (t : ℤ), ?_⟩
    have hdz : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).pos.ne'
    have hnd : w i = ((w i).num : ℚ) / ((w i).den : ℚ) := (w i).num_div_den.symm
    have hcle : ((w i).den : ℚ) * w i = ((w i).num : ℚ) := by
      conv_lhs => rhs; rw [hnd]
      field_simp [hdz]
    rw [ht]
    push_cast
    rw [← hcle]
    ring
  choose u0 hu0 using hw_clear
  let a' : (Fin m ⊕ Fin d ⊕ Fin d ⊕ Unit) → Fin m → ℤ := fun row i => match row with
    | .inl i0 => if i = i0 then 1 else 0
    | .inr (.inl j) => A i j
    | .inr (.inr (.inl j)) => - A i j
    | .inr (.inr (.inr _)) => c i
  let c' : (Fin m ⊕ Fin d ⊕ Fin d ⊕ Unit) → ℤ := fun row => match row with
    | .inr (.inr (.inr _)) => 1
    | _ => 0
  have ha' : ∀ row i, (a' row i).natAbs ≤ 2 ^ L := fun row i => by
    have h1 : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    rcases row with i0 | j | j | _
    · dsimp [a']; split_ifs <;> omega
    · exact hA i j
    · simpa [a'] using hA i j
    · exact hc i
  have hc' : ∀ row, (c' row).natAbs ≤ 2 ^ L := fun row => by
    have h1 : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    rcases row with _ | _ | _ | _ <;> simp [c', h1]
  have hgood0 : SLC.Branching.Short.Good a' c' u0 := by
    have hD_q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
    intro row
    rcases row with i0 | j | j | _
    · have hu_nn : 0 ≤ u0 i0 := by
        have : (0 : ℚ) ≤ (u0 i0 : ℚ) := by rw [hu0]; exact mul_nonneg hD_q.le (hw0 i0)
        exact_mod_cast this
      simpa [a', c'] using hu_nn
    · have hker_j := hw_ker (fun k => if k = j then 1 else 0)
      have hj_q : (∑ i : Fin m, (u0 i : ℚ) * (A i j : ℚ)) = 0 := by
        simp only [L_form, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hker_j
        simp_rw [hu0, mul_assoc, ← Finset.mul_sum, hker_j, mul_zero]
      have hj_z : ∑ i : Fin m, A i j * u0 i = 0 := by
        exact_mod_cast (by simpa [mul_comm] using hj_q : (∑ i : Fin m, (A i j : ℚ) * (u0 i : ℚ)) = 0)
      simp [a', c', hj_z]
    · have hker_j := hw_ker (fun k => if k = j then 1 else 0)
      have hj_q : (∑ i : Fin m, (u0 i : ℚ) * (A i j : ℚ)) = 0 := by
        simp only [L_form, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hker_j
        simp_rw [hu0, mul_assoc, ← Finset.mul_sum, hker_j, mul_zero]
      have hj_z : ∑ i : Fin m, A i j * u0 i = 0 := by
        exact_mod_cast (by simpa [mul_comm] using hj_q : (∑ i : Fin m, (A i j : ℚ) * (u0 i : ℚ)) = 0)
      simp only [a', c', neg_mul, Finset.sum_neg_distrib, hj_z, neg_zero, le_refl]
    · have hsum_q : (∑ i : Fin m, (u0 i : ℚ) * (c i : ℚ)) =
          (D : ℚ) * (∑ i : Fin m, w i * (c i : ℚ)) := by
        simp_rw [hu0, mul_assoc, ← Finset.mul_sum]
      have hpos_q : (1 : ℚ) ≤ ∑ i : Fin m, (u0 i : ℚ) * (c i : ℚ) := by
        rw [hsum_q]
        set S := ∑ i : Fin m, w i * (c i : ℚ)
        have hS_pos : 0 < S := hw_pos
        have hS_num : (S.num : ℚ) = S * (S.den : ℚ) := by
          have := S.num_div_den
          have hd : (S.den : ℚ) ≠ 0 := by exact_mod_cast S.pos.ne'
          field_simp [hd] at this ⊢
          linarith
        have hS_num_pos : 1 ≤ S.num := by
          have : (0 : ℚ) < (S.num : ℚ) := by rw [hS_num]; positivity
          exact_mod_cast this
        have hS_num_q : (1 : ℚ) ≤ (S.num : ℚ) := by exact_mod_cast hS_num_pos
        have hden_le : (S.den : ℚ) ≤ (D : ℚ) := by
          have h1 : 1 ≤ ∏ i : Fin m, (w i).den := Finset.prod_pos fun i _ => (w i).pos
          exact_mod_cast (Nat.le_mul_of_pos_left S.den h1 : S.den ≤ D)
        calc (1 : ℚ) ≤ (S.num : ℚ) := hS_num_q
          _ = S * (S.den : ℚ) := hS_num
          _ ≤ S * (D : ℚ) := mul_le_mul_of_nonneg_left hden_le hS_pos.le
          _ = (D : ℚ) * S := mul_comm _ _
      have hpos_z : 1 ≤ ∑ i : Fin m, c i * u0 i := by
        exact_mod_cast (by simpa [mul_comm] using hpos_q : (1 : ℚ) ≤ ∑ i : Fin m, (c i : ℚ) * (u0 i : ℚ))
      simpa [a', c'] using hpos_z
  obtain ⟨v, hv_good, hv_bd⟩ := SLC.Branching.Short.integer a' c' ha' hc' ⟨u0, hgood0⟩
  have hv_nn : ∀ i, 0 ≤ v i := fun i => by simpa [a', c'] using hv_good (.inl i)
  have hv_ker : ∀ j, ∑ i, (v i : ℝ) * (A i j : ℝ) = 0 := fun j => by
    have h1 := hv_good (.inr (.inl j))
    have h2 := hv_good (.inr (.inr (.inl j)))
    simp only [a', c', neg_mul, Finset.sum_neg_distrib, neg_nonneg] at h1 h2
    have h0 : ∑ i, v i * A i j = 0 := by
      have : ∀ x : ℤ, 0 ≤ x → x ≤ 0 → x = 0 := fun x a b => le_antisymm b a
      exact this _ (by simpa [mul_comm] using h1) (by simpa [mul_comm] using h2)
    exact_mod_cast h0
  have hv_c : (1 : ℝ) ≤ ∑ i, (v i : ℝ) * (c i : ℝ) := by
    have h1 := hv_good (.inr (.inr (.inr ())))
    simp only [a', c'] at h1
    exact_mod_cast (by simpa [mul_comm] using h1 : 1 ≤ ∑ i, v i * c i)
  obtain ⟨z, hz_i⟩ := hz
  set ε : ℝ := ((2 ^ (SLC.Branching.Short.bits m L + m + 2) : ℕ) : ℝ)⁻¹
  have hcomb : ∑ i, (v i : ℝ) * ((c i : ℝ) - ε) ≤
      ∑ i, (v i : ℝ) * ∑ j, (A i j : ℝ) * z j :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz_i i) (by exact_mod_cast hv_nn i)
  have hRHS0 : (∑ i, (v i : ℝ) * ∑ j, (A i j : ℝ) * z j) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, hv_ker j, zero_mul]
  rw [hRHS0] at hcomb
  have hLHS : (∑ i, (v i : ℝ) * ((c i : ℝ) - ε)) =
      (∑ i, (v i : ℝ) * (c i : ℝ)) - ε * ∑ i, (v i : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [hLHS] at hcomb
  have hsum_v : ∑ i : Fin m, (v i : ℝ) ≤ (m : ℝ) * ((2 ^ SLC.Branching.Short.bits m L : ℕ) : ℝ) := by
    calc ∑ i : Fin m, (v i : ℝ)
        ≤ ∑ _i : Fin m, ((2 ^ SLC.Branching.Short.bits m L : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (v i).natAbs ≤ 2 ^ SLC.Branching.Short.bits m L := (hv_bd i).le
          have h2 : ((v i).natAbs : ℤ) = v i := Int.natAbs_of_nonneg (hv_nn i)
          have hvi : v i ≤ ((2 ^ SLC.Branching.Short.bits m L : ℕ) : ℤ) := by
            rw [← h2]; exact_mod_cast h1
          exact_mod_cast hvi
      _ = (m : ℝ) * ((2 ^ SLC.Branching.Short.bits m L : ℕ) : ℝ) := by
          simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm_lt : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hε_pos : 0 < ε := by positivity
  have hprod_lt : ε * ∑ i : Fin m, (v i : ℝ) < 1 := by
    calc ε * ∑ i : Fin m, (v i : ℝ)
        ≤ ε * ((m : ℝ) * ((2 ^ SLC.Branching.Short.bits m L : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_v hε_pos.le
      _ < ε * (((2 ^ m : ℕ) : ℝ) * ((2 ^ SLC.Branching.Short.bits m L : ℕ) : ℝ)) := by
          refine mul_lt_mul_of_pos_left ?_ hε_pos
          exact mul_lt_mul_of_pos_right hm_lt (by positivity)
      _ = ((2 ^ (SLC.Branching.Short.bits m L + m) : ℕ) : ℝ) /
            ((2 ^ (SLC.Branching.Short.bits m L + m + 2) : ℕ) : ℝ) := by
          simp only [ε, pow_add]
          push_cast; ring
      _ = 1 / 4 := by
          have hpow1 : (2 ^ (SLC.Branching.Short.bits m L + m + 2) : ℕ) =
              4 * 2 ^ (SLC.Branching.Short.bits m L + m) := by rw [pow_add]; ring
          rw [hpow1]
          push_cast
          have hnz : ((2 ^ (SLC.Branching.Short.bits m L + m) : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hnz]
      _ < 1 := by norm_num
  linarith

end EllipsoidMath

section RatLPSolver

private theorem lp_unary_zero : unary 0 = [] := rfl

private theorem lp_unary_add (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

theorem length_encodeRat_roundRat_of_abs_le {p M : ℕ} {q : ℚ}
    (hr : |roundRat p q| ≤ (2 ^ M : ℚ)) :
    (encodeRat (roundRat p q)).length ≤ 3 * (M + p + 2) + 7 := by
  have hp_pos : (0 : ℚ) < ((2 ^ p : ℕ) : ℚ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hfl_abs : |((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ)| ≤ ((2 ^ (M + p) : ℕ) : ℚ) := by
    have h1 : ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ) = roundRat p q * ((2 ^ p : ℕ) : ℚ) := by
      unfold roundRat
      field_simp [hp_pos.ne']
    have hr' : |roundRat p q| ≤ (2 ^ M : ℚ) := hr
    rw [h1, abs_mul, abs_of_pos hp_pos]
    calc |roundRat p q| * ((2 ^ p : ℕ) : ℚ)
        ≤ (2 ^ M : ℚ) * ((2 ^ p : ℕ) : ℚ) := mul_le_mul_of_nonneg_right hr' hp_pos.le
      _ = ((2 ^ (M + p) : ℕ) : ℚ) := by push_cast; rw [pow_add]
  have hfl_z : (⌊q * ((2 ^ p : ℕ) : ℚ)⌋).natAbs ≤ 2 ^ (M + p) := by
    have hq : |((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ)| =
        ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋.natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hq] at hfl_abs
    exact_mod_cast hfl_abs
  have hnum_le : (⌊q * ((2 ^ p : ℕ) : ℚ)⌋).natAbs ≤ 2 ^ (M + p + 2) :=
    hfl_z.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hden_pos : ((2 ^ p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos (by decide : 0 < 2)).ne'
  have hden_le : (2 ^ p : ℕ) ≤ 2 ^ (M + p + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Decision.length_encodeRat_le_of_le (z := ⌊q * ((2 ^ p : ℕ) : ℚ)⌋) (d := ((2 ^ p : ℕ) : ℤ))
    hden_pos (by unfold roundRat; push_cast; rfl) hnum_le (by simpa using hden_le)

def lpUnaryMulStep (s : Word) : Word :=
  let acc := fst3 s
  let wb := snd3 s
  let rem := thd3 s
  if rem.isEmpty then s
  else pair3 (acc ++ wb) wb rem.tail

def lpUnaryMulWord (wa wb : Word) : Word :=
  fst3 ((lpUnaryMulStep^[wa.length]) (pair3 [] wb wa))

private theorem lpUnaryMulStep_iter_unary (b : ℕ) :
    ∀ (t k : ℕ) (acc : Word), t ≤ k →
      (lpUnaryMulStep^[t]) (pair3 acc (unary b) (unary k)) =
        pair3 (acc ++ unary (t * b)) (unary b) (unary (k - t)) := by
  intro t
  induction t with
  | zero =>
    intro k acc _
    simp only [Function.iterate_zero, id_eq, Nat.zero_mul, lp_unary_zero, List.append_nil, Nat.sub_zero]
  | succ t ih =>
    intro k acc htk
    have h1 : (lpUnaryMulStep^[t]) (pair3 acc (unary b) (unary k)) =
        pair3 (acc ++ unary (t * b)) (unary b) (unary (k - t)) := ih k acc (by omega)
    rw [Function.iterate_succ_apply', h1]
    have hkt : 0 < k - t := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkt)
    have hrep : unary (k - t) = true :: unary r := by rw [hr]; rfl
    unfold lpUnaryMulStep
    dsimp only
    rw [fst3_pair3, snd3_pair3, thd3_pair3, hrep]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.append_assoc]
    have hsub : r = k - (t + 1) := by omega
    have hmul : unary (t * b) ++ unary b = unary ((t + 1) * b) := by
      rw [lp_unary_add, Nat.add_mul, Nat.one_mul]
    rw [hmul, hsub]

theorem lpUnaryMulWord_unary (a b : ℕ) :
    lpUnaryMulWord (unary a) (unary b) = unary (a * b) := by
  unfold lpUnaryMulWord
  rw [length_unary, lpUnaryMulStep_iter_unary b a a [] le_rfl, fst3_pair3, List.nil_append]

theorem polyTime_lpUnaryMul (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => lpUnaryMulWord (fa x) (fb x)) := by
  have hinit : TMPolyTime (fun x => pair3 [] (fb x) (fa x)) :=
    polyTime_pair3 kit (kit.const []) hb ha
  have hstep : TMPolyTime lpUnaryMulStep := by
    have hacc := polyTime_fst3 kit kit.id
    have hwb := polyTime_snd3 kit kit.id
    have hrem := polyTime_thd3 kit kit.id
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hrem) kit.id
      (polyTime_pair3 kit (kit.append hacc hwb) hwb (kit.comp kit.tail hrem)))
    unfold lpUnaryMulStep
    simp only [not_isEmpty_ite_bool]
  have hcnt : TMPolyTime (fun x => unary (fa x).length) := kit.comp kit.unaryLen ha
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  let B : ℕ → ℕ := fun L =>
    2 * ((_root_.Complexity.powerBound ca ka L + 1) * (_root_.Complexity.powerBound cb kb L + 1)) +
      2 * _root_.Complexity.powerBound cb kb L + 2 * _root_.Complexity.powerBound ca ka L + 12
  have hB : TMPolyBound B := by
    have hpa := polyBound_power ca ka
    have hpb := polyBound_power cb kb
    exact polyBound_add (polyBound_add (polyBound_add
      (polyBound_constMul 2 (polyBound_mul (polyBound_addConst hpa 1) (polyBound_addConst hpb 1)))
      (polyBound_constMul 2 hpb)) (polyBound_constMul 2 hpa)) (polyBound_const 12)
  have hlen : ∀ x i, i ≤ (fa x).length →
      ((lpUnaryMulStep^[i]) (pair3 [] (fb x) (fa x))).length ≤ B x.length := by
    intro x i hi
    have hinv : ∀ j, ∃ u v : Word,
        (lpUnaryMulStep^[j]) (pair3 [] (fb x) (fa x)) = pair3 u (fb x) v ∧
        u.length ≤ j * (fb x).length ∧ v.length ≤ (fa x).length := by
      intro j
      induction j with
      | zero => exact ⟨[], fa x, rfl, by simp, le_rfl⟩
      | succ j ih =>
        obtain ⟨u, v, hst, hu, hv⟩ := ih
        rw [Function.iterate_succ_apply', hst]
        unfold lpUnaryMulStep
        dsimp only
        rw [fst3_pair3, snd3_pair3, thd3_pair3]
        by_cases he : v.isEmpty = true
        · rw [if_pos he]
          exact ⟨u, v, rfl, hu.trans (Nat.mul_le_mul_right _ (Nat.le_succ j)), hv⟩
        · have hef : v.isEmpty = false := Bool.eq_false_iff.mpr he
          rw [if_neg (by simp [hef])]
          refine ⟨u ++ fb x, v.tail, rfl, ?_, ?_⟩
          · rw [List.length_append, Nat.succ_mul]; omega
          · rw [List.length_tail]; omega
    obtain ⟨u, v, hst, hu, hv⟩ := hinv i
    rw [hst]
    simp only [pair3, length_pair]
    have ha_le := hba x
    have hb_le := hbb x
    have hmul : u.length ≤
        (_root_.Complexity.powerBound ca ka x.length + 1) * (_root_.Complexity.powerBound cb kb x.length + 1) := by
      calc u.length ≤ i * (fb x).length := hu
        _ ≤ (fa x).length * (fb x).length := Nat.mul_le_mul_right _ hi
        _ ≤ _root_.Complexity.powerBound ca ka x.length * _root_.Complexity.powerBound cb kb x.length :=
            Nat.mul_le_mul ha_le hb_le
        _ ≤ (_root_.Complexity.powerBound ca ka x.length + 1) * (_root_.Complexity.powerBound cb kb x.length + 1) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    simp only [B]
    omega
  exact kit.comp (polyTime_fst3 kit kit.id) (kit.boundedLoop hinit hstep hcnt hB hlen)

/-- `SLC.Branching.Short.bits` in unary (`unary d`, `unary b` → `unary (Short.bits d b)`). -/
def lpShortBitsWord (wd wb : Word) : Word :=
  let fourD1 := [true] ++ wd ++ wd ++ wd ++ wd
  let wD1 := [true] ++ wd
  let wB2 := [true, true] ++ wb
  let widths := [true] ++ lpUnaryMulWord wB2 wD1
  let rayExp := lpUnaryMulWord ([true] ++ fourD1 ++ wb) fourD1
  fourD1 ++ widths ++ rayExp

theorem lpShortBitsWord_unary (d b : ℕ) :
    lpShortBitsWord (unary d) (unary b) = unary (SLC.Branching.Short.bits d b) := by
  unfold lpShortBitsWord
  dsimp only
  have h1 : ([true] : Word) = unary 1 := rfl
  have h2 : ([true, true] : Word) = unary 2 := rfl
  rw [h2, h1]
  simp only [lp_unary_add, lpUnaryMulWord_unary]
  congr 1
  unfold SLC.Branching.Short.bits SLC.Branching.Short.widths
    SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  ring

theorem polyTime_lpShortBits (kit : PolyTimeKit) {fd fb : Word → Word}
    (hd : TMPolyTime fd) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => lpShortBitsWord (fd x) (fb x)) := by
  have h4 := kit.append (kit.append (kit.append (kit.append (kit.const [true]) hd) hd) hd) hd
  have hwD1 := kit.append (kit.const [true]) hd
  have hwB2 := kit.append (kit.const [true, true]) hb
  have hwidths := kit.append (kit.const [true]) (polyTime_lpUnaryMul kit hwB2 hwD1)
  have hray := polyTime_lpUnaryMul kit (kit.append (kit.append (kit.const [true]) h4) hb) h4
  exact kit.append (kit.append h4 hwidths) hray

def ellW0 (d L : ℕ) : ℕ := SLC.Branching.Short.bits (d + 1) L
def ellPeps (m L : ℕ) : ℕ := SLC.Branching.Short.bits m L + m + 2
def ellRminExp (m d L : ℕ) : ℕ := ellPeps m L + L + d + 2
def ellPs (d : ℕ) : ℕ := d + 10
def ellKsExp (m d L : ℕ) : ℕ := ellRminExp m d L + ellPs d
def ellPround (m d L : ℕ) : ℕ := 2 * ellRminExp m d L + 3 * d + 22
def ellTmax (m d L : ℕ) : ℕ :=
  2 * (d + 1) * (d * (2 * ellW0 d L + d + 2 + 2 * ellRminExp m d L) + 1)
def ellMcap (m d L : ℕ) : ℕ :=
  2 * ellTmax m d L + 2 * ellW0 d L + d + ellRminExp m d L + 20

def ellW0Word (wd wL : Word) : Word := lpShortBitsWord ([true] ++ wd) wL
def ellPepsWord (wm wL : Word) : Word := [true, true] ++ wm ++ lpShortBitsWord wm wL
def ellRminExpWord (wm wd wL : Word) : Word := [true, true] ++ wd ++ wL ++ ellPepsWord wm wL
def ellPsWord (wd : Word) : Word := unary 10 ++ wd
def ellKsExpWord (wm wd wL : Word) : Word := ellRminExpWord wm wd wL ++ ellPsWord wd
def ellProundWord (wm wd wL : Word) : Word :=
  let wr := ellRminExpWord wm wd wL
  unary 22 ++ wd ++ wd ++ wd ++ wr ++ wr
def ellTmaxWord (wm wd wL : Word) : Word :=
  let w0 := ellW0Word wd wL
  let wr := ellRminExpWord wm wd wL
  let inner := [true] ++ lpUnaryMulWord wd ([true, true] ++ wd ++ w0 ++ w0 ++ wr ++ wr)
  lpUnaryMulWord (unary 2 ++ wd ++ wd) inner
def ellMcapWord (wm wd wL : Word) : Word :=
  let wt := ellTmaxWord wm wd wL
  let w0 := ellW0Word wd wL
  let wr := ellRminExpWord wm wd wL
  unary 20 ++ wr ++ wd ++ w0 ++ w0 ++ wt ++ wt

theorem ellW0Word_unary (d L : ℕ) : ellW0Word (unary d) (unary L) = unary (ellW0 d L) := by
  unfold ellW0Word ellW0
  rw [show ([true] : Word) = unary 1 from rfl, lp_unary_add, lpShortBitsWord_unary]
  simp only [Nat.add_comm 1 d]

theorem ellPepsWord_unary (m L : ℕ) : ellPepsWord (unary m) (unary L) = unary (ellPeps m L) := by
  unfold ellPepsWord ellPeps
  rw [show ([true, true] : Word) = unary 2 from rfl, lpShortBitsWord_unary]
  simp only [lp_unary_add]; congr 1; omega

theorem ellRminExpWord_unary (m d L : ℕ) :
    ellRminExpWord (unary m) (unary d) (unary L) = unary (ellRminExp m d L) := by
  unfold ellRminExpWord ellRminExp
  rw [show ([true, true] : Word) = unary 2 from rfl, ellPepsWord_unary]
  simp only [lp_unary_add]; congr 1; omega

theorem ellPsWord_unary (d : ℕ) : ellPsWord (unary d) = unary (ellPs d) := by
  unfold ellPsWord ellPs
  rw [lp_unary_add, Nat.add_comm 10 d]

theorem ellKsExpWord_unary (m d L : ℕ) :
    ellKsExpWord (unary m) (unary d) (unary L) = unary (ellKsExp m d L) := by
  unfold ellKsExpWord ellKsExp
  rw [ellRminExpWord_unary, ellPsWord_unary, lp_unary_add]

theorem ellProundWord_unary (m d L : ℕ) :
    ellProundWord (unary m) (unary d) (unary L) = unary (ellPround m d L) := by
  unfold ellProundWord ellPround
  rw [ellRminExpWord_unary]
  simp only [lp_unary_add]; congr 1; omega

theorem ellTmaxWord_unary (m d L : ℕ) :
    ellTmaxWord (unary m) (unary d) (unary L) = unary (ellTmax m d L) := by
  unfold ellTmaxWord ellTmax
  rw [ellW0Word_unary, ellRminExpWord_unary,
    show ([true, true] : Word) = unary 2 from rfl,
    show ([true] : Word) = unary 1 from rfl]
  simp only [lp_unary_add, lpUnaryMulWord_unary]
  congr 1; ring

theorem ellMcapWord_unary (m d L : ℕ) :
    ellMcapWord (unary m) (unary d) (unary L) = unary (ellMcap m d L) := by
  unfold ellMcapWord ellMcap
  rw [ellTmaxWord_unary, ellW0Word_unary, ellRminExpWord_unary]
  simp only [lp_unary_add]; congr 1; omega

theorem polyTime_ellW0 (kit : PolyTimeKit) {fd fL : Word → Word} (hd : TMPolyTime fd) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellW0Word (fd x) (fL x)) :=
  polyTime_lpShortBits kit (kit.append (kit.const [true]) hd) hL

theorem polyTime_ellPeps (kit : PolyTimeKit) {fm fL : Word → Word} (hm : TMPolyTime fm) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellPepsWord (fm x) (fL x)) :=
  kit.append (kit.append (kit.const [true, true]) hm) (polyTime_lpShortBits kit hm hL)

theorem polyTime_ellRminExp (kit : PolyTimeKit) {fm fd fL : Word → Word}
    (hm : TMPolyTime fm) (hd : TMPolyTime fd) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellRminExpWord (fm x) (fd x) (fL x)) :=
  kit.append (kit.append (kit.append (kit.const [true, true]) hd) hL) (polyTime_ellPeps kit hm hL)

theorem polyTime_ellPs (kit : PolyTimeKit) {fd : Word → Word} (hd : TMPolyTime fd) :
    TMPolyTime (fun x => ellPsWord (fd x)) :=
  kit.append (kit.const (unary 10)) hd

theorem polyTime_ellKsExp (kit : PolyTimeKit) {fm fd fL : Word → Word}
    (hm : TMPolyTime fm) (hd : TMPolyTime fd) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellKsExpWord (fm x) (fd x) (fL x)) :=
  kit.append (polyTime_ellRminExp kit hm hd hL) (polyTime_ellPs kit hd)

theorem polyTime_ellPround (kit : PolyTimeKit) {fm fd fL : Word → Word}
    (hm : TMPolyTime fm) (hd : TMPolyTime fd) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellProundWord (fm x) (fd x) (fL x)) :=
  let wr := polyTime_ellRminExp kit hm hd hL
  kit.append (kit.append (kit.append (kit.append (kit.append (kit.const (unary 22)) hd) hd) hd) wr) wr

theorem polyTime_ellTmax (kit : PolyTimeKit) {fm fd fL : Word → Word}
    (hm : TMPolyTime fm) (hd : TMPolyTime fd) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellTmaxWord (fm x) (fd x) (fL x)) :=
  let w0 := polyTime_ellW0 kit hd hL
  let wr := polyTime_ellRminExp kit hm hd hL
  let hsum := kit.append (kit.append (kit.append (kit.append (kit.append (kit.const [true, true]) hd) w0) w0) wr) wr
  let hinner := kit.append (kit.const [true]) (polyTime_lpUnaryMul kit hd hsum)
  polyTime_lpUnaryMul kit (kit.append (kit.append (kit.const (unary 2)) hd) hd) hinner

theorem polyTime_ellMcap (kit : PolyTimeKit) {fm fd fL : Word → Word}
    (hm : TMPolyTime fm) (hd : TMPolyTime fd) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ellMcapWord (fm x) (fd x) (fL x)) :=
  let wt := polyTime_ellTmax kit hm hd hL
  let w0 := polyTime_ellW0 kit hd hL
  let wr := polyTime_ellRminExp kit hm hd hL
  kit.append (kit.append (kit.append (kit.append (kit.append (kit.append (kit.const (unary 20)) wr) hd) w0) w0) wt) wt

/-- Canonical self-delimiting encoding of an integer LP `{x : Fin d → ℚ | ∀ i : Fin m, c i ≤ ∑ j, A i j * x j}`. -/
def encodeLP {m d : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) : Word :=
  pair4 (unary d) (unary m)
    (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)))
    (encodeFinVec encodeRat (fun i => (c i : ℚ)))

def isValidIntRatWord (w : Word) : Word :=
  boolWord (!(isValidRatWord w).isEmpty && (sndWord w == encodeNat 1))

theorem isValidIntRatWord_iff (w : Word) :
    (!(isValidIntRatWord w).isEmpty) = true ↔ ∃ z : ℤ, w = encodeRat (z : ℚ) := by
  unfold isValidIntRatWord
  rw [not_isEmpty_boolWord, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hv, hden⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff w).mp hv)
    have hw := (decodeRat_eq_some_iff w q).mp hq
    rw [hw] at hden
    have hsnd : sndWord (encodeRat q) = encodeNat q.den := by simp [encodeRat]
    rw [hsnd] at hden
    have hqden : q.den = 1 := encodeNat_injective hden
    refine ⟨q.num, ?_⟩
    have hq_eq : (q.num : ℚ) = q := by
      have := q.num_div_den
      rw [hqden, Nat.cast_one, div_one] at this
      exact this
    rw [hq_eq, hw]
  · rintro ⟨z, rfl⟩
    refine ⟨(isValidRatWord_eq_true_iff _).mpr (by simp), ?_⟩
    simp [encodeRat]

theorem polyTime_isValidIntRat (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => isValidIntRatWord (f x)) := by
  have h1 := polyTime_isValidRat kit hf
  have h2 := kit.wordEq (kit.comp kit.snd hf) (kit.const (encodeNat 1))
  refine tmpoly_congr (fun x => ?_) (polyTime_and kit h1 h2)
  unfold isValidIntRatWord
  cases (isValidRatWord (f x)).isEmpty <;> cases (sndWord (f x) == encodeNat 1) <;> rfl

def isValidLPWord (w : Word) : Word :=
  boolWord
    (isPair4 w &&
     !(isValidRatMatrixWord (snd4 w) (fst4 w) (thd4 w)).isEmpty &&
     !(isValidListWord (isValidListWord isValidIntRatWord) (thd4 w)).isEmpty &&
     !(isValidListWord isValidIntRatWord (fth4 w)).isEmpty &&
     (listLengthUnaryWord (fth4 w) == snd4 w))

theorem polyTime_isValidLP (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => isValidLPWord (f x)) := by
  have hp4 := polyTime_isPair4 kit hf
  have hwd := polyTime_fst4 kit hf
  have hwm := polyTime_snd4 kit hf
  have hwA := polyTime_thd4 kit hf
  have hwc := polyTime_fth4 kit hf
  have hm := polyTime_isValidRatMatrix kit hwm hwd hwA
  have hai := polyTime_isValidList kit (polyTime_isValidList kit (polyTime_isValidIntRat kit kit.id) kit.id) hwA
  have hci := polyTime_isValidList kit (polyTime_isValidIntRat kit kit.id) hwc
  have hcl := kit.wordEq (polyTime_listLengthUnary kit hwc) hwm
  refine tmpoly_congr (fun x => ?_)
    (polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit hp4 hm) hai) hci) hcl)
  unfold isValidLPWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases isPair4 (f x) <;>
    cases (isValidRatMatrixWord (snd4 (f x)) (fst4 (f x)) (thd4 (f x))).isEmpty <;>
    cases (isValidListWord (isValidListWord isValidIntRatWord) (thd4 (f x))).isEmpty <;>
    cases (isValidListWord isValidIntRatWord (fth4 (f x))).isEmpty <;>
    cases (listLengthUnaryWord (fth4 (f x)) == snd4 (f x)) <;> rfl

theorem isValidLPWord_iff (w : Word) :
    (!(isValidLPWord w).isEmpty) = true ↔
      ∃ (m d : ℕ) (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ), w = encodeLP A c := by
  unfold isValidLPWord
  rw [not_isEmpty_boolWord]
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hp4, hm⟩, hai⟩, hci⟩, hcl⟩
    obtain ⟨wd, wm, wA, wc, rfl⟩ := (isPair4_iff w).mp hp4
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at hm hai hci hcl
    have hm_cp := hm
    unfold isValidRatMatrixWord at hm_cp
    rw [not_isEmpty_boolWord] at hm_cp
    simp only [Bool.and_eq_true] at hm_cp
    obtain ⟨m, hm_eq⟩ := Option.isSome_iff_exists.mp
      ((isValidUnaryWord_eq_true_iff wm).mp hm_cp.1.1.1.1)
    obtain ⟨d, hd_eq⟩ := Option.isSome_iff_exists.mp
      ((isValidUnaryWord_eq_true_iff wd).mp hm_cp.1.1.1.2)
    have hwm_u : wm = unary m := (Decision.decodeUnary_eq_some_iff wm m).mp hm_eq
    have hwd_u : wd = unary d := (Decision.decodeUnary_eq_some_iff wd d).mp hd_eq
    subst hwm_u; subst hwd_u
    obtain ⟨M, hwA_eq⟩ := (isValidRatMatrixWord_iff m d wA).mp hm
    have hc_rat : (!(isValidListWord isValidRatWord wc).isEmpty) = true := by
      obtain ⟨cs, hcs_eq, hcs_mem⟩ := (isValidListWord_eq_true_iff isValidIntRatWord wc).mp hci
      rw [isValidListWord_eq_true_iff]
      refine ⟨cs, hcs_eq, fun e he => ?_⟩
      obtain ⟨z, rfl⟩ := (isValidIntRatWord_iff e).mp (hcs_mem e he)
      exact (isValidRatWord_eq_true_iff _).mpr (by simp)
    obtain ⟨v, hwc_eq⟩ := (isValidRatVec_iff m wc).mp (by simp [hc_rat, hcl])
    obtain ⟨rows, hrows_eq, hrows_mem⟩ := (isValidListWord_eq_true_iff (isValidListWord isValidIntRatWord) wA).mp hai
    have hA_int : ∀ i j, ∃ a : ℤ, M i j = (a : ℚ) := by
      intro i j
      rw [encodeFinMatrix_eq_encodeList_id] at hwA_eq
      rw [hwA_eq] at hrows_eq
      have hdec := congrArg (decodeList (some : Word → Option Word)) hrows_eq
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hdec
      injection hdec with hdec_list
      have hi_mem : encodeList id (List.ofFn fun j : Fin d => encodeRat (M i j)) ∈ rows := by
        rw [← hdec_list, List.mem_ofFn]; exact ⟨i, rfl⟩
      obtain ⟨cells, hcells_eq, hcells_mem⟩ :=
        (isValidListWord_eq_true_iff isValidIntRatWord _).mp (hrows_mem _ hi_mem)
      have hdec2 := congrArg (decodeList (some : Word → Option Word)) hcells_eq
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hdec2
      injection hdec2 with hdec2_list
      have hj_mem : encodeRat (M i j) ∈ cells := by
        rw [← hdec2_list, List.mem_ofFn]; exact ⟨j, rfl⟩
      obtain ⟨a, ha⟩ := (isValidIntRatWord_iff _).mp (hcells_mem _ hj_mem)
      exact ⟨a, encodeRat_injective ha⟩
    obtain ⟨cs, hcs_eq, hcs_mem⟩ := (isValidListWord_eq_true_iff isValidIntRatWord wc).mp hci
    have hc_int : ∀ i, ∃ b : ℤ, v i = (b : ℚ) := by
      intro i
      rw [encodeFinVec_eq_encodeList_id] at hwc_eq
      rw [hwc_eq] at hcs_eq
      have hdec := congrArg (decodeList (some : Word → Option Word)) hcs_eq
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hdec
      injection hdec with hdec_list
      have hi_mem : encodeRat (v i) ∈ cs := by
        rw [← hdec_list, List.mem_ofFn]; exact ⟨i, rfl⟩
      obtain ⟨b, hb⟩ := (isValidIntRatWord_iff _).mp (hcs_mem _ hi_mem)
      exact ⟨b, encodeRat_injective hb⟩
    choose A hA_eq using hA_int
    choose c hc_eq using hc_int
    refine ⟨m, d, A, c, ?_⟩
    unfold encodeLP
    congr 2
    · rw [hwA_eq]; congr 1; ext i j; exact hA_eq i j
    · rw [hwc_eq]; congr 1; ext i; exact hc_eq i
  · rintro ⟨m, d, A, c, rfl⟩
    unfold encodeLP
    simp only [isPair4, unpair_pair, Option.isSome_some, sndWord_pair, fst4_pair4, snd4_pair4,
      thd4_pair4, fth4_pair4, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (isValidRatMatrixWord_iff m d _).mpr ⟨fun i j => (A i j : ℚ), rfl⟩
    · rw [encodeFinMatrix_eq_encodeList_id, isValidListWord_eq_true_iff]
      refine ⟨_, rfl, fun row hrow => ?_⟩
      rw [List.mem_ofFn] at hrow
      obtain ⟨i, rfl⟩ := hrow
      rw [isValidListWord_eq_true_iff]
      refine ⟨_, rfl, fun cell hcell => ?_⟩
      rw [List.mem_ofFn] at hcell
      obtain ⟨j, rfl⟩ := hcell
      exact (isValidIntRatWord_iff _).mpr ⟨A i j, rfl⟩
    · rw [encodeFinVec_eq_encodeList_id, isValidListWord_eq_true_iff]
      refine ⟨_, rfl, fun cell hcell => ?_⟩
      rw [List.mem_ofFn] at hcell
      obtain ⟨i, rfl⟩ := hcell
      exact (isValidIntRatWord_iff _).mpr ⟨c i, rfl⟩
    · rw [encodeFinVec_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn]

theorem encodeLP_bounds {m d : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) :
    let w := encodeLP A c
    d ≤ w.length ∧ m ≤ w.length ∧
    (∀ i j, (A i j).natAbs ≤ 2 ^ w.length) ∧
    (∀ i, (c i).natAbs ≤ 2 ^ w.length) := by
  intro w
  have hw_len : w.length = 2 * d + 2 + (2 * m + 2 +
      (2 * (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ))).length + 2 +
        (encodeFinVec encodeRat (fun i => (c i : ℚ))).length)) := by
    simp [w, encodeLP, pair4, pair3, length_pair, length_unary]
  refine ⟨by omega, by omega, fun i j => ?_, fun i => ?_⟩
  · have hm : encodeFinVec encodeRat (fun j => (A i j : ℚ)) ∈
        List.ofFn (fun i : Fin m => encodeFinVec encodeRat (fun j => (A i j : ℚ))) :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have hc : encodeRat (A i j : ℚ) ∈ List.ofFn (fun j : Fin d => encodeRat (A i j : ℚ)) :=
      List.mem_ofFn.mpr ⟨j, rfl⟩
    have h1 : (encodeRat (A i j : ℚ)).length ≤
        (encodeFinVec encodeRat (fun j => (A i j : ℚ))).length := by
      rw [encodeFinVec_eq_encodeList_id]; exact length_encodeList_id_mem_le hc
    have h2 : (encodeFinVec encodeRat (fun j => (A i j : ℚ))).length ≤
        (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ))).length := by
      unfold encodeFinMatrix
      rw [encodeList_eq_encodeList_id, List.map_ofFn]
      exact length_encodeList_id_mem_le hm
    have h3 : (encodeInt (A i j)).length ≤ (encodeRat (A i j : ℚ)).length := by
      simp [encodeRat, length_pair]; omega
    have h4 : (encodeRat (A i j : ℚ)).length ≤ w.length := by omega
    have h5 : (encodeInt (A i j)).length ≤ w.length := h3.trans h4
    have hlt := Decision.natAbs_lt_two_pow_encodeInt (A i j)
    exact hlt.le.trans (Nat.pow_le_pow_right (by decide) h5)
  · have hc : encodeRat (c i : ℚ) ∈ List.ofFn (fun i : Fin m => encodeRat (c i : ℚ)) :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have h1 : (encodeRat (c i : ℚ)).length ≤
        (encodeFinVec encodeRat (fun i => (c i : ℚ))).length := by
      rw [encodeFinVec_eq_encodeList_id]; exact length_encodeList_id_mem_le hc
    have h2 : (encodeInt (c i)).length ≤ (encodeRat (c i : ℚ)).length := by
      simp [encodeRat, length_pair]; omega
    have h3 : (encodeRat (c i : ℚ)).length ≤ w.length := by omega
    have h4 : (encodeInt (c i)).length ≤ w.length := h2.trans h3
    have hlt := Decision.natAbs_lt_two_pow_encodeInt (c i)
    exact hlt.le.trans (Nat.pow_le_pow_right (by decide) h4)

def lpAllZeroRowWord (row : Word) : Word :=
  listFoldlGuarded isValidRatWord (fun _ => [true])
    (fun s => boolWord (!(fst s).isEmpty && (sndWord s == encodeRat 0))) (fun x => x) row

theorem polyTime_lpAllZeroRow (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => lpAllZeroRowWord (f x)) := by
  have hstep : TMPolyTime (fun s => boolWord (!(fst s).isEmpty && (sndWord s == encodeRat 0))) := by
    refine tmpoly_congr (fun s => ?_) (polyTime_and kit kit.fst
      (kit.wordEq kit.snd (kit.const (encodeRat 0))))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases (fst s).isEmpty <;> cases (sndWord s == encodeRat 0) <;> rfl
  have h1 := polyTime_listFoldlGuarded kit (polyTime_isValidRat kit kit.id) (kit.const [true])
    hstep kit.id (polyBound_const 1) ?_
  · exact kit.comp h1 hf
  · intro x xs _ _ k _
    have hgen : ∀ (acc : Word) (ys : List Word), acc.length ≤ 1 →
        (ys.foldl (fun a e => boolWord (!(a.isEmpty) && (e == encodeRat 0))) acc).length ≤ 1 := by
      intro acc ys ha
      induction ys generalizing acc with
      | nil => exact ha
      | cons y ys ih => exact ih _ (length_boolWord_le _)
    have hfn_eq : (fun (a e : Word) =>
        boolWord (!(fst (pair a e)).isEmpty && (sndWord (pair a e) == encodeRat 0))) =
        (fun a e => boolWord (!a.isEmpty && (e == encodeRat 0))) := by
      funext a e; rw [fst_pair, sndWord_pair]
    rw [hfn_eq]; exact hgen [true] _ (by decide)

theorem lpAllZeroRowWord_encodeFinVec {d : ℕ} (v : Fin d → ℚ) :
    (!(lpAllZeroRowWord (encodeFinVec encodeRat v)).isEmpty) = true ↔ ∀ j, v j = 0 := by
  unfold lpAllZeroRowWord
  have hx : encodeFinVec encodeRat v = encodeList id (List.ofFn fun j : Fin d => encodeRat (v j)) :=
    encodeFinVec_eq_encodeList_id encodeRat v
  have hmem : ∀ e ∈ List.ofFn (fun j : Fin d => encodeRat (v j)), (!(isValidRatWord e).isEmpty) = true := by
    intro e he; rw [List.mem_ofFn] at he; obtain ⟨j, rfl⟩ := he
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  rw [listFoldlGuarded_encodeList isValidRatWord _ _ (fun x => x) (encodeFinVec encodeRat v) _ hx hmem]
  have hfn_eq : (fun a e => boolWord (!(fst (pair a e)).isEmpty && (sndWord (pair a e) == encodeRat 0))) =
      (fun a e => boolWord (!a.isEmpty && (e == encodeRat 0))) := by
    funext a e; simp only [fst_pair, sndWord_pair]
  have hfold : ∀ (b : Bool) (qs : List ℚ),
      (qs.map encodeRat).foldl (fun a e => boolWord (!a.isEmpty && (e == encodeRat 0)))
        (boolWord b) = boolWord (b && qs.all (fun q => q == 0)) := by
    intro b qs
    induction qs generalizing b with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.foldl_cons, not_isEmpty_boolWord, List.all_cons]
      have hbeq : (encodeRat q == encodeRat 0) = (q == 0) := by
        by_cases h : q = 0
        · subst h; simp
        · have : encodeRat q ≠ encodeRat 0 := fun heq => h (encodeRat_injective heq)
          simp [beq_eq_false_iff_ne.mpr this, h]
      rw [hbeq]
      simpa only [Bool.and_assoc] using ih (b && (q == 0))
  have hmap : List.ofFn (fun j : Fin d => encodeRat (v j)) = (List.ofFn v).map encodeRat := by
    rw [List.map_ofFn]; rfl
  rw [hmap, show ([true] : Word) = boolWord true from rfl, hfn_eq, hfold true (List.ofFn v),
    not_isEmpty_boolWord, Bool.true_and, List.all_eq_true]
  simp only [List.mem_ofFn, beq_iff_eq]
  exact ⟨fun h j => h _ ⟨j, rfl⟩, by rintro h _ ⟨j, rfl⟩; exact h j⟩

def lpNoPosZeroRowWord (wA wc : Word) : Word :=
  let validPair : Word → Word := fun p =>
    boolWord (isPair2 p && !(isValidListWord isValidRatWord (fst p)).isEmpty && !(isValidRatWord (sndWord p)).isEmpty)
  listFoldlGuarded validPair (fun _ => [true])
    (fun s =>
      let acc := !(fst s).isEmpty
      let row := fst (sndWord s)
      let ci := sndWord (sndWord s)
      let bad := !(lpAllZeroRowWord row).isEmpty && !(ratLtWord (encodeRat 0) ci).isEmpty
      boolWord (acc && !bad))
    (fun p => listZipWord (fst p) (sndWord p)) (pair wA wc)

theorem polyTime_lpNoPosZeroRow (kit : PolyTimeKit) {fA fc : Word → Word}
    (hA : TMPolyTime fA) (hc : TMPolyTime fc) :
    TMPolyTime (fun x => lpNoPosZeroRowWord (fA x) (fc x)) := by
  let validPair : Word → Word := fun p =>
    boolWord (isPair2 p && !(isValidListWord isValidRatWord (fst p)).isEmpty && !(isValidRatWord (sndWord p)).isEmpty)
  have hvp : TMPolyTime validPair := by
    have h1 := polyTime_isPair kit kit.id
    have h2 := polyTime_isValidList kit (polyTime_isValidRat kit kit.id) kit.fst
    have h3 := polyTime_isValidRat kit kit.snd
    refine tmpoly_congr (fun p => ?_) (polyTime_and kit (polyTime_and kit h1 h2) h3)
    dsimp only [validPair]
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases isPair2 p <;> cases (isValidListWord isValidRatWord (fst p)).isEmpty <;>
      cases (isValidRatWord (sndWord p)).isEmpty <;> rfl
  have hstepAcc : TMPolyTime (fun s =>
      boolWord (!(fst s).isEmpty && !(!(lpAllZeroRowWord (fst (sndWord s))).isEmpty &&
        !(ratLtWord (encodeRat 0) (sndWord (sndWord s))).isEmpty))) := by
    have ha := kit.fst
    have hbad := polyTime_and kit
      (polyTime_lpAllZeroRow kit (kit.comp kit.fst kit.snd))
      (polyTime_ratLt kit (kit.const (encodeRat 0)) (kit.comp kit.snd kit.snd))
    refine tmpoly_congr (fun s => ?_) (polyTime_and kit ha (polyTime_not kit hbad))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases (fst s).isEmpty <;> cases (lpAllZeroRowWord (fst (sndWord s))).isEmpty <;>
      cases (ratLtWord (encodeRat 0) (sndWord (sndWord s))).isEmpty <;> rfl
  have hzip : TMPolyTime (fun p => listZipWord (fst p) (sndWord p)) :=
    polyTime_listZip kit kit.fst kit.snd
  have hfold := polyTime_listFoldlGuarded kit hvp (kit.const [true]) hstepAcc hzip (polyBound_const 1) ?_
  · refine tmpoly_congr (fun x => ?_) (kit.comp hfold (kit.pair_fun hA hc))
    rfl
  · intro x xs _ _ k _
    have hgen : ∀ (acc : Word) (ys : List Word), acc.length ≤ 1 →
        (ys.foldl (fun a e =>
          boolWord (!(fst (pair a e)).isEmpty && !(!(lpAllZeroRowWord (fst (sndWord (pair a e)))).isEmpty &&
            !(ratLtWord (encodeRat 0) (sndWord (sndWord (pair a e)))).isEmpty))) acc).length ≤ 1 := by
      intro acc ys ha
      induction ys generalizing acc with
      | nil => exact ha
      | cons y ys ih => exact ih _ (length_boolWord_le _)
    exact hgen [true] _ (by decide)

theorem lpNoPosZeroRowWord_encode {m d : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) :
    (!(lpNoPosZeroRowWord (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)))
        (encodeFinVec encodeRat (fun i => (c i : ℚ)))).isEmpty) = true ↔
      ∀ i : Fin m, (∀ j : Fin d, A i j = 0) → c i ≤ 0 := by
  let A_q : Fin m → Fin d → ℚ := fun i j => (A i j : ℚ)
  let c_q : Fin m → ℚ := fun i => (c i : ℚ)
  change (!(lpNoPosZeroRowWord (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)).isEmpty) = true ↔ _
  unfold lpNoPosZeroRowWord
  dsimp only
  have hx : listZipWord (fst (pair (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)))
        (sndWord (pair (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q))) =
      encodeList id (List.ofFn (fun i : Fin m =>
        pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i)))) := by
    rw [fst_pair, sndWord_pair, encodeFinMatrix_eq_encodeList_id, encodeFinVec_eq_encodeList_id,
      listZipWord_encodeList]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_zipWith, List.getElem_ofFn, ← encodeFinVec_eq_encodeList_id]
  have hmem : ∀ e ∈ List.ofFn (fun i : Fin m =>
      pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i))),
      (!(boolWord (isPair2 e && !(isValidListWord isValidRatWord (fst e)).isEmpty &&
        !(isValidRatWord (sndWord e)).isEmpty)).isEmpty) = true := by
    intro e he
    rw [List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    rw [not_isEmpty_boolWord, fst_pair, sndWord_pair]
    simp only [Bool.and_eq_true]
    refine ⟨⟨(isPair2_iff _).mpr ⟨_, _, rfl⟩, ?_⟩, (isValidRatWord_eq_true_iff _).mpr (by simp)⟩
    rw [encodeFinVec_eq_encodeList_id, isValidListWord_eq_true_iff]
    refine ⟨_, rfl, fun w hw => ?_⟩
    rw [List.mem_ofFn] at hw; obtain ⟨j, rfl⟩ := hw
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  rw [listFoldlGuarded_encodeList _ (fun _ => [true]) _
    (fun p => listZipWord (fst p) (sndWord p))
    (pair (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)) _ hx hmem]
  have hfn_eq : (fun a e => boolWord (!(fst (pair a e)).isEmpty &&
        !(!(lpAllZeroRowWord (fst (sndWord (pair a e)))).isEmpty &&
          !(ratLtWord (encodeRat 0) (sndWord (sndWord (pair a e)))).isEmpty))) =
      (fun a e => boolWord (!a.isEmpty &&
        !(!(lpAllZeroRowWord (fst e)).isEmpty &&
          !(ratLtWord (encodeRat 0) (sndWord e)).isEmpty))) := by
    funext a e; simp only [fst_pair, sndWord_pair]
  have hfold : ∀ (b : Bool) (idxs : List (Fin m)),
      ((idxs.map (fun i => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i)))).foldl
        (fun a e => boolWord (!a.isEmpty &&
          !(!(lpAllZeroRowWord (fst e)).isEmpty &&
            !(ratLtWord (encodeRat 0) (sndWord e)).isEmpty)))
        (boolWord b)) =
      boolWord (b && idxs.all (fun i =>
        !((!(lpAllZeroRowWord (encodeFinVec encodeRat (A_q i))).isEmpty) &&
          !(ratLtWord (encodeRat 0) (encodeRat (c_q i))).isEmpty))) := by
    intro b idxs
    induction idxs generalizing b with
    | nil => simp
    | cons i idxs ih =>
      simp only [List.map_cons, List.foldl_cons, fst_pair, sndWord_pair, not_isEmpty_boolWord,
        List.all_cons]
      have hsub := ih (b && !((!(lpAllZeroRowWord (encodeFinVec encodeRat (A_q i))).isEmpty) &&
        !(ratLtWord (encodeRat 0) (encodeRat (c_q i))).isEmpty))
      rwa [Bool.and_assoc] at hsub
  have hmap : List.ofFn (fun i : Fin m => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i))) =
      (List.finRange m).map (fun i => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i))) := by
    apply List.ext_getElem <;> simp
  rw [hmap, show ([true] : Word) = boolWord true from rfl, hfn_eq, hfold true (List.finRange m),
    not_isEmpty_boolWord, Bool.true_and, List.all_eq_true]
  simp only [List.mem_finRange, forall_true_left, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.not_eq_true]
  constructor
  · intro h i hzero
    rcases h i with hz | hlt
    · exfalso
      have h0 : (!(lpAllZeroRowWord (encodeFinVec encodeRat (A_q i))).isEmpty) = true :=
        (lpAllZeroRowWord_encodeFinVec (A_q i)).mpr (fun j => by simp [A_q, hzero j])
      rw [h0] at hz; contradiction
    · have hfalse : (!(ratLtWord (encodeRat 0) (encodeRat (c_q i))).isEmpty) = false := by
        simp [hlt]
      rw [ratLtWord_encodeRat, not_isEmpty_boolWord] at hfalse
      have hle : (c i : ℚ) ≤ 0 := by simpa [c_q] using hfalse
      exact_mod_cast hle
  · intro h i
    by_cases hzero : ∀ j : Fin d, A i j = 0
    · right
      have hle : (c_q i : ℚ) ≤ 0 := by dsimp [c_q]; exact_mod_cast h i hzero
      have hlt : ¬ (0 : ℚ) < c_q i := not_lt.mpr hle
      rw [ratLtWord_encodeRat, not_isEmpty_boolWord]
      simp [hlt]
    · left
      by_contra hne
      have h0 : (!(lpAllZeroRowWord (encodeFinVec encodeRat (A_q i))).isEmpty) = true := by
        cases h' : (lpAllZeroRowWord (encodeFinVec encodeRat (A_q i))).isEmpty <;> simp_all
      have hall := (lpAllZeroRowWord_encodeFinVec (A_q i)).mp h0
      exact hzero fun j => by exact_mod_cast (show (A i j : ℚ) = 0 from hall j)

def lpDimOneStep (s : Word) : Word :=
  let st := fst s
  let row := fst (sndWord s)
  let ci := sndWord (sndWord s)
  let hasLo := fst4 st
  let lo := snd4 st
  let hasHi := thd4 st
  let hi := fth4 st
  let a := listGetWord [] row
  if !(ratLtWord (encodeRat 0) a).isEmpty then
    let bnd := ratDivWord ci a
    let lo' := if hasLo.isEmpty then bnd else if !(ratLtWord lo bnd).isEmpty then bnd else lo
    pair4 [true] lo' hasHi hi
  else if !(ratLtWord a (encodeRat 0)).isEmpty then
    let bnd := ratDivWord ci a
    let hi' := if hasHi.isEmpty then bnd else if !(ratLtWord bnd hi).isEmpty then bnd else hi
    pair4 hasLo lo [true] hi'
  else st

private theorem length_encodeRat_div_le {M : ℕ} {c0 a0 : ℚ}
    (hc : (encodeRat c0).length ≤ M) (ha : (encodeRat a0).length ≤ M) :
    (encodeRat (c0 / a0)).length ≤ 6 * M + 15 := by
  by_cases ha0 : a0 = 0
  · subst ha0; simp only [div_zero]; exact (by decide : (encodeRat 0).length ≤ 15).trans (by omega)
  · have han_nz : a0.num ≠ 0 := Rat.num_ne_zero.mpr ha0
    have hac_len : (encodeInt c0.num).length ≤ M := by
      have : (encodeInt c0.num).length ≤ (encodeRat c0).length := by
        simp [encodeRat, length_pair]; omega
      omega
    have hcd_len : (encodeNat c0.den).length ≤ M := by
      have : (encodeNat c0.den).length ≤ (encodeRat c0).length := by
        rw [encodeRat, length_pair]; omega
      omega
    have haa_len : (encodeInt a0.num).length ≤ M := by
      have : (encodeInt a0.num).length ≤ (encodeRat a0).length := by
        simp [encodeRat, length_pair]; omega
      omega
    have had_len : (encodeNat a0.den).length ≤ M := by
      have : (encodeNat a0.den).length ≤ (encodeRat a0).length := by
        rw [encodeRat, length_pair]; omega
      omega
    have hcn := (Decision.natAbs_lt_two_pow_encodeInt c0.num).trans_le
      (Nat.pow_le_pow_right (by decide) hac_len)
    have hcd := (Decision.lt_two_pow_length_encodeNat c0.den).trans_le
      (Nat.pow_le_pow_right (by decide) hcd_len)
    have han := (Decision.natAbs_lt_two_pow_encodeInt a0.num).trans_le
      (Nat.pow_le_pow_right (by decide) haa_len)
    have had := (Decision.lt_two_pow_length_encodeNat a0.den).trans_le
      (Nat.pow_le_pow_right (by decide) had_len)
    let sg : ℤ := if a0.num < 0 then -1 else 1
    let z : ℤ := c0.num * sg * (a0.den : ℤ)
    let d_z : ℤ := (c0.den : ℤ) * (a0.num.natAbs : ℤ)
    have hdz_pos : 0 < c0.den * a0.num.natAbs := Nat.mul_pos c0.pos (Int.natAbs_pos.mpr han_nz)
    have hdz_ne : d_z ≠ 0 := by
      dsimp [d_z]
      intro h0
      have : (c0.den : ℤ) = 0 ∨ (a0.num.natAbs : ℤ) = 0 := mul_eq_zero.mp h0
      rcases this with h | h <;> omega
    have heq : c0 / a0 = (z : ℚ) / (d_z : ℚ) := by
      have hc_eq : c0 = (c0.num : ℚ) / (c0.den : ℚ) := c0.num_div_den.symm
      have ha_eq : a0 = (a0.num : ℚ) / (a0.den : ℚ) := a0.num_div_den.symm
      have ha_sgn : (a0.num : ℚ) = (sg : ℚ) * (a0.num.natAbs : ℚ) := by
        dsimp [sg]
        by_cases hneg : a0.num < 0
        · rw [if_pos hneg]
          have h1 : a0.num = -(a0.num.natAbs : ℤ) := by omega
          have h1q : (a0.num : ℚ) = -((a0.num.natAbs : ℕ) : ℚ) := by exact_mod_cast h1
          rw [h1q]; norm_num
        · rw [if_neg hneg]
          have h1q : (a0.num : ℚ) = ((a0.num.natAbs : ℕ) : ℚ) := by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg (by omega)]
          rw [h1q]; norm_num
      have hsg2 : (sg : ℚ) * (sg : ℚ) = 1 := by dsimp [sg]; split_ifs <;> norm_num
      have hcdq : (c0.den : ℚ) ≠ 0 := by exact_mod_cast c0.pos.ne'
      have hadq : (a0.den : ℚ) ≠ 0 := by exact_mod_cast a0.pos.ne'
      have hanq : (a0.num.natAbs : ℚ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mpr han_nz).ne'
      have hsgnq : (sg : ℚ) ≠ 0 := by dsimp [sg]; split_ifs <;> norm_num
      calc c0 / a0
          = ((c0.num : ℚ) / (c0.den : ℚ)) / ((a0.num : ℚ) / (a0.den : ℚ)) := by
            conv_lhs => rw [hc_eq, ha_eq]
        _ = ((c0.num : ℚ) * (a0.den : ℚ)) / ((c0.den : ℚ) * ((sg : ℚ) * (a0.num.natAbs : ℚ))) := by
            rw [← ha_sgn]; field_simp [hcdq, hadq, hanq, hsgnq]
        _ = ((c0.num : ℚ) * (sg : ℚ) * (a0.den : ℚ)) / ((c0.den : ℚ) * (a0.num.natAbs : ℚ)) := by
            have hnum_eq : (c0.num : ℚ) * (a0.den : ℚ) =
                ((c0.num : ℚ) * (sg : ℚ) * (a0.den : ℚ)) * (sg : ℚ) := by
              calc (c0.num : ℚ) * (a0.den : ℚ)
                  = (c0.num : ℚ) * (a0.den : ℚ) * ((sg : ℚ) * (sg : ℚ)) := by rw [hsg2, mul_one]
                _ = ((c0.num : ℚ) * (sg : ℚ) * (a0.den : ℚ)) * (sg : ℚ) := by ring
            rw [hnum_eq]
            field_simp [hcdq, hanq, hsgnq]
        _ = (z : ℚ) / (d_z : ℚ) := by simp [z, d_z]
    have hz_abs : z.natAbs ≤ 2 ^ (2 * M + 2) := by
      have h1 : z.natAbs = c0.num.natAbs * a0.den := by
        dsimp [z, sg]; split_ifs <;> simp [Int.natAbs_mul, mul_comm, mul_assoc]
      rw [h1, show 2 * M + 2 = M + M + 2 by omega, pow_add, pow_add]
      exact (Nat.mul_le_mul hcn.le had.le).trans (Nat.le_mul_of_pos_right _ (by decide))
    have hd_abs : d_z.natAbs ≤ 2 ^ (2 * M + 2) := by
      have h1 : d_z.natAbs = c0.den * a0.num.natAbs := by
        have : d_z = ((c0.den * a0.num.natAbs : ℕ) : ℤ) := by simp [d_z]
        rw [this, Int.natAbs_natCast]
      rw [h1, show 2 * M + 2 = M + M + 2 by omega, pow_add, pow_add]
      exact (Nat.mul_le_mul hcd.le han.le).trans (Nat.le_mul_of_pos_right _ (by decide))
    exact (Decision.length_encodeRat_le_of_le hdz_ne heq hz_abs hd_abs).trans (by omega)

def lpDimOneFeasibleWord (wA wc : Word) : Word :=
  let validPair : Word → Word := fun p =>
    boolWord (isPair2 p && !(fst p).isEmpty &&
      !(isValidListWord isValidRatWord (fst p)).isEmpty && !(isValidRatWord (sndWord p)).isEmpty)
  let st := listFoldlGuarded validPair (fun _ => pair4 [] (encodeRat 0) [] (encodeRat 0))
    lpDimOneStep (fun p => listZipWord (fst p) (sndWord p)) (pair wA wc)
  boolWord ((fst4 st).isEmpty || (thd4 st).isEmpty || !(ratLeWord (snd4 st) (fth4 st)).isEmpty)

theorem polyTime_lpDimOneFeasible (kit : PolyTimeKit) {fA fc : Word → Word}
    (hA : TMPolyTime fA) (hc : TMPolyTime fc) :
    TMPolyTime (fun x => lpDimOneFeasibleWord (fA x) (fc x)) := by
  let validPair : Word → Word := fun p =>
    boolWord (isPair2 p && !(fst p).isEmpty &&
      !(isValidListWord isValidRatWord (fst p)).isEmpty && !(isValidRatWord (sndWord p)).isEmpty)
  have hvp : TMPolyTime validPair := by
    have h1 := polyTime_isPair kit kit.id
    have hne := polyTime_not kit (kit.comp kit.isEmpty kit.fst)
    have h2 := polyTime_isValidList kit (polyTime_isValidRat kit kit.id) kit.fst
    have h3 := polyTime_isValidRat kit kit.snd
    refine tmpoly_congr (fun p => ?_) (polyTime_and kit (polyTime_and kit (polyTime_and kit h1 hne) h2) h3)
    dsimp only [validPair]
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases isPair2 p <;> cases (fst p).isEmpty <;>
      cases (isValidListWord isValidRatWord (fst p)).isEmpty <;>
      cases (isValidRatWord (sndWord p)).isEmpty <;> rfl
  have hstep : TMPolyTime lpDimOneStep := by
    have hst := kit.fst
    have hrow := kit.comp kit.fst kit.snd
    have hci := kit.comp kit.snd kit.snd
    have hhasLo := polyTime_fst4 kit hst
    have hlo := polyTime_snd4 kit hst
    have hhasHi := polyTime_thd4 kit hst
    have hhi := polyTime_fth4 kit hst
    have ha := polyTime_listGet kit (kit.const []) hrow
    have hbnd := polyTime_ratDiv kit hci ha
    have hlo' := kit.ite (kit.comp kit.isEmpty hhasLo) hbnd
      (kit.ite (polyTime_ratLt kit hlo hbnd) hbnd hlo)
    have hhi' := kit.ite (kit.comp kit.isEmpty hhasHi) hbnd
      (kit.ite (polyTime_ratLt kit hbnd hhi) hbnd hhi)
    have hbr1 := polyTime_pair4 kit (kit.const [true]) hlo' hhasHi hhi
    have hbr2 := polyTime_pair4 kit hhasLo hlo (kit.const [true]) hhi'
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (polyTime_ratLt kit (kit.const (encodeRat 0)) ha) hbr1
        (kit.ite (polyTime_ratLt kit ha (kit.const (encodeRat 0))) hbr2 hst))
    unfold lpDimOneStep
    simp only [not_isEmpty_ite_bool]
  have hinit : TMPolyTime (fun (_ : Word) => pair4 [] (encodeRat 0) [] (encodeRat 0)) :=
    kit.const (pair4 [] (encodeRat 0) [] (encodeRat 0))
  have hzip : TMPolyTime (fun p => listZipWord (fst p) (sndWord p)) :=
    polyTime_listZip kit kit.fst kit.snd
  obtain ⟨cz, kz, hbz⟩ := tmpoly_length_bound hzip
  let B : ℕ → ℕ := fun L => 24 * (_root_.Complexity.powerBound cz kz L + 4) + 80
  have hB : TMPolyBound B :=
    polyBound_add (polyBound_constMul 24 (polyBound_addConst (polyBound_power cz kz) 4))
      (polyBound_const 80)
  have hfold : TMPolyTime (listFoldlGuarded validPair (fun _ => pair4 [] (encodeRat 0) [] (encodeRat 0))
      lpDimOneStep (fun p => listZipWord (fst p) (sndWord p))) := by
    refine polyTime_listFoldlGuarded kit hvp hinit hstep hzip hB ?_
    intro x xs hxs hmem k _
    have hinv : ∀ ys : List Word, (∀ e ∈ ys, e ∈ xs) →
        ∃ (bLo bHi : Bool) (lo hi : ℚ),
          ys.foldl (fun a e => lpDimOneStep (pair a e)) (pair4 [] (encodeRat 0) [] (encodeRat 0)) =
            pair4 (boolWord bLo) (encodeRat lo) (boolWord bHi) (encodeRat hi) ∧
          (encodeRat lo).length ≤ 6 * _root_.Complexity.powerBound cz kz x.length + 15 ∧
          (encodeRat hi).length ≤ 6 * _root_.Complexity.powerBound cz kz x.length + 15 := by
      intro ys hys
      induction ys using List.reverseRecOn with
      | nil =>
        refine ⟨false, false, 0, 0, rfl, ?_, ?_⟩
        · have : (encodeRat 0).length ≤ 15 := by decide
          omega
        · have : (encodeRat 0).length ≤ 15 := by decide
          omega
      | append_singleton ys y ih =>
        obtain ⟨bLo, bHi, lo, hi, hst, hlo_l, hhi_l⟩ := ih (fun e he => hys e (by simp [he]))
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hst]
        have hy_mem : y ∈ xs := hys y (by simp)
        have hvp_y := hmem y hy_mem
        dsimp only [validPair] at hvp_y
        rw [not_isEmpty_boolWord] at hvp_y
        simp only [Bool.and_eq_true] at hvp_y
        obtain ⟨⟨⟨hp2, hne_wrow⟩, hrow_ok⟩, hci_ok⟩ := hvp_y
        obtain ⟨wrow, wc0, rfl⟩ := (isPair2_iff y).mp hp2
        simp only [fst_pair, sndWord_pair] at hne_wrow hrow_ok hci_ok
        obtain ⟨c0, hc0_d⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff _).mp hci_ok)
        have hwc0 : wc0 = encodeRat c0 := (decodeRat_eq_some_iff _ c0).mp hc0_d
        obtain ⟨rws, hrws_eq, hrws_mem⟩ := (isValidListWord_eq_true_iff isValidRatWord wrow).mp hrow_ok
        have hget0_rat : ∃ a0 : ℚ, listGetWord [] wrow = encodeRat a0 ∧
            (encodeRat a0).length ≤ _root_.Complexity.powerBound cz kz x.length ∧
            (encodeRat c0).length ≤ _root_.Complexity.powerBound cz kz x.length := by
          have hl_y := length_encodeList_id_mem_le hy_mem
          rw [← hxs] at hl_y
          have hxz := hbz x
          rw [length_pair, hwc0] at hl_y
          cases hrws : rws with
          | nil =>
            rw [hrws, encodeList_nil] at hrws_eq
            rw [hrws_eq] at hne_wrow
            simp at hne_wrow
          | cons r0 rs =>
            have hr0_ok := hrws_mem r0 (by rw [hrws]; simp)
            obtain ⟨a0, ha0_d⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff _).mp hr0_ok)
            have hr0_eq : r0 = encodeRat a0 := (decodeRat_eq_some_iff _ a0).mp ha0_d
            have hget0 : listGetWord [] wrow = r0 := by
              rw [hrws_eq, hrws, show ([] : Word) = unary 0 from rfl,
                listGetWord_encodeList 0 (r0 :: rs) (by simp)]
              rfl
            have hr0_len : r0.length ≤ wrow.length := by
              rw [hrws_eq, hrws]; exact length_encodeList_id_mem_le (by simp)
            refine ⟨a0, by rw [hget0, hr0_eq], ?_, by omega⟩
            rw [← hr0_eq]
            omega
        obtain ⟨a0, ha0_get, ha0_len, hc0_len⟩ := hget0_rat
        unfold lpDimOneStep
        dsimp only
        rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
          ha0_get, hwc0, ratLtWord_encodeRat, not_isEmpty_boolWord]
        by_cases hpos : 0 < a0
        · rw [if_pos (decide_eq_true hpos), ratDivWord_encodeRat]
          have hbnd_len := length_encodeRat_div_le hc0_len ha0_len
          cases bLo
          · simp only [boolWord_false, List.isEmpty_nil, ↓reduceIte]
            exact ⟨true, bHi, c0 / a0, hi, rfl, hbnd_len, hhi_l⟩
          · simp only [boolWord_true, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              ratLtWord_encodeRat, not_isEmpty_boolWord]
            split_ifs
            · exact ⟨true, bHi, c0 / a0, hi, rfl, hbnd_len, hhi_l⟩
            · exact ⟨true, bHi, lo, hi, rfl, hlo_l, hhi_l⟩
        · rw [if_neg (by simp [hpos]), ratLtWord_encodeRat, not_isEmpty_boolWord]
          by_cases hneg : a0 < 0
          · rw [if_pos (decide_eq_true hneg), ratDivWord_encodeRat]
            have hbnd_len := length_encodeRat_div_le hc0_len ha0_len
            cases bHi
            · simp only [boolWord_false, List.isEmpty_nil, ↓reduceIte]
              exact ⟨bLo, true, lo, c0 / a0, rfl, hlo_l, hbnd_len⟩
            · simp only [boolWord_true, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                ratLtWord_encodeRat, not_isEmpty_boolWord]
              split_ifs
              · exact ⟨bLo, true, lo, c0 / a0, rfl, hlo_l, hbnd_len⟩
              · exact ⟨bLo, true, lo, hi, rfl, hlo_l, hhi_l⟩
          · rw [if_neg (by simp [hneg])]
            exact ⟨bLo, bHi, lo, hi, rfl, hlo_l, hhi_l⟩
    obtain ⟨bLo, bHi, lo, hi, hst, hlo_l, hhi_l⟩ := hinv (xs.take k) (fun e he => List.take_subset k xs he)
    rw [hst]
    simp only [pair4, pair3, length_pair]
    have hl1 : (boolWord bLo).length ≤ 1 := length_boolWord_le _
    have hl2 : (boolWord bHi).length ≤ 1 := length_boolWord_le _
    simp only [B]
    omega
  have hst_fn := kit.comp hfold (kit.pair_fun hA hc)
  refine tmpoly_congr (fun x => ?_)
    (polyTime_or kit (polyTime_or kit (kit.comp kit.isEmpty (polyTime_fst4 kit hst_fn))
      (kit.comp kit.isEmpty (polyTime_thd4 kit hst_fn)))
      (polyTime_ratLe kit (polyTime_snd4 kit hst_fn) (polyTime_fth4 kit hst_fn)))
  unfold lpDimOneFeasibleWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases (fst4 _).isEmpty <;> cases (thd4 _).isEmpty <;>
    cases (ratLeWord (snd4 _) (fth4 _)).isEmpty <;> rfl

theorem lpDimOneFeasibleWord_encode {m : ℕ} (A : Fin m → Fin 1 → ℤ) (c : Fin m → ℤ) :
    ((!(lpNoPosZeroRowWord (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)))
        (encodeFinVec encodeRat (fun i => (c i : ℚ)))).isEmpty) &&
     !(lpDimOneFeasibleWord (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)))
        (encodeFinVec encodeRat (fun i => (c i : ℚ)))).isEmpty) = true ↔
      ∃ x : Fin 1 → ℚ, ∀ i : Fin m, (c i : ℚ) ≤ ∑ j : Fin 1, (A i j : ℚ) * x j := by
  let A_q : Matrix (Fin m) (Fin 1) ℚ := fun i j => (A i j : ℚ)
  let c_q : Fin m → ℚ := fun i => (c i : ℚ)
  have hno := lpNoPosZeroRowWord_encode A c
  change ((!(lpNoPosZeroRowWord (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)).isEmpty) &&
     !(lpDimOneFeasibleWord (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)).isEmpty) = true ↔ _
  unfold lpDimOneFeasibleWord
  dsimp only
  have hx : listZipWord (fst (pair (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)))
        (sndWord (pair (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q))) =
      encodeList id (List.ofFn (fun i : Fin m =>
        pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i)))) := by
    rw [fst_pair, sndWord_pair, encodeFinMatrix_eq_encodeList_id, encodeFinVec_eq_encodeList_id,
      listZipWord_encodeList]
    congr 1; apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_zipWith, List.getElem_ofFn, ← encodeFinVec_eq_encodeList_id]
  have hmem : ∀ e ∈ List.ofFn (fun i : Fin m => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i))),
      (!(boolWord (isPair2 e && !(fst e).isEmpty &&
        !(isValidListWord isValidRatWord (fst e)).isEmpty && !(isValidRatWord (sndWord e)).isEmpty)).isEmpty) = true := by
    intro e he; rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
    rw [not_isEmpty_boolWord, fst_pair, sndWord_pair]
    simp only [Bool.and_eq_true]
    have hne : (encodeFinVec encodeRat (A_q i)).isEmpty = false := by
      rw [encodeFinVec_eq_encodeList_id, List.ofFn_succ, encodeList_cons]
      exact List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
    refine ⟨⟨⟨(isPair2_iff _).mpr ⟨_, _, rfl⟩, by simp [hne]⟩, ?_⟩, (isValidRatWord_eq_true_iff _).mpr (by simp)⟩
    rw [encodeFinVec_eq_encodeList_id, isValidListWord_eq_true_iff]
    refine ⟨_, rfl, fun w hw => ?_⟩
    rw [List.mem_ofFn] at hw; obtain ⟨j, rfl⟩ := hw
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  rw [listFoldlGuarded_encodeList _ (fun _ => pair4 [] (encodeRat 0) [] (encodeRat 0)) lpDimOneStep
    (fun p => listZipWord (fst p) (sndWord p))
    (pair (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat c_q)) _ hx hmem]
  have hmap : List.ofFn (fun i : Fin m => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i))) =
      (List.finRange m).map (fun i => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i))) := by
    apply List.ext_getElem <;> simp
  rw [hmap]
  have hfold_spec : ∀ (idxs : List (Fin m)),
      ∃ (bLo bHi : Bool) (lo hi : ℚ),
        (idxs.map (fun i => pair (encodeFinVec encodeRat (A_q i)) (encodeRat (c_q i)))).foldl
            (fun a e => lpDimOneStep (pair a e)) (pair4 [] (encodeRat 0) [] (encodeRat 0)) =
          pair4 (boolWord bLo) (encodeRat lo) (boolWord bHi) (encodeRat hi) ∧
        (∀ x0 : ℚ, ((bLo = true → lo ≤ x0) ∧ (bHi = true → x0 ≤ hi)) ↔
          ∀ i ∈ idxs, 0 ≠ A i 0 → (c i : ℚ) ≤ (A i 0 : ℚ) * x0) := by
    intro idxs
    induction idxs using List.reverseRecOn with
    | nil =>
      refine ⟨false, false, 0, 0, rfl, fun x0 => by simp⟩
    | append_singleton idxs i ih =>
      obtain ⟨bLo, bHi, lo, hi, hst, hiff⟩ := ih
      simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hst]
      have hget : listGetWord [] (encodeFinVec encodeRat (A_q i)) = encodeRat (A_q i 0) := by
        rw [encodeFinVec_eq_encodeList_id, show ([] : Word) = unary 0 from rfl,
          listGetWord_encodeList 0 _ (by simp)]
        simp [List.ofFn_succ]
      unfold lpDimOneStep
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
        hget, ratLtWord_encodeRat, not_isEmpty_boolWord]
      by_cases hpos : (0 : ℚ) < A_q i 0
      · rw [if_pos (decide_eq_true hpos), ratDivWord_encodeRat]
        have hrow_i : ∀ x0 : ℚ, c_q i / A_q i 0 ≤ x0 ↔ (c i : ℚ) ≤ (A i 0 : ℚ) * x0 := fun x0 => by
          simpa [A_q, c_q, mul_comm] using div_le_iff₀ hpos
        cases bLo
        · simp only [boolWord_false, List.isEmpty_nil, ↓reduceIte]
          refine ⟨true, bHi, c_q i / A_q i 0, hi, rfl, fun x0 => ?_⟩
          have := hiff x0
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩ j (hj | rfl) hnz
            · exact (this.mp ⟨fun h => absurd h (by decide), h2⟩) j hj hnz
            · exact (hrow_i x0).mp (h1 trivial)
          · intro hj
            refine ⟨fun _ => (hrow_i x0).mpr (hj i (Or.inr rfl) (by exact_mod_cast (show (0 : ℚ) ≠ A i 0 from hpos.ne))), ?_⟩
            exact (this.mpr fun k hk => hj k (Or.inl hk)).2
        · simp only [boolWord_true, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            ratLtWord_encodeRat, not_isEmpty_boolWord]
          split_ifs with hlt
          · refine ⟨true, bHi, c_q i / A_q i 0, hi, rfl, fun x0 => ?_⟩
            have hlt' : lo < c_q i / A_q i 0 := by simpa using hlt
            have := hiff x0
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩ j (hj | rfl) hnz
              · exact (this.mp ⟨fun _ => hlt'.le.trans (h1 trivial), h2⟩) j hj hnz
              · exact (hrow_i x0).mp (h1 trivial)
            · intro hj
              refine ⟨fun _ => (hrow_i x0).mpr (hj i (Or.inr rfl) (by exact_mod_cast (show (0 : ℚ) ≠ A i 0 from hpos.ne))), ?_⟩
              exact (this.mpr fun k hk => hj k (Or.inl hk)).2
          · refine ⟨true, bHi, lo, hi, rfl, fun x0 => ?_⟩
            have hge' : c_q i / A_q i 0 ≤ lo := by simpa using hlt
            have := hiff x0
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩ j (hj | rfl) hnz
              · exact (this.mp ⟨fun _ => h1 trivial, h2⟩) j hj hnz
              · exact (hrow_i x0).mp (hge'.trans (h1 trivial))
            · intro hj
              simpa using this.mpr fun k hk => hj k (Or.inl hk)
      · rw [if_neg (by simp [hpos]), ratLtWord_encodeRat, not_isEmpty_boolWord]
        by_cases hneg : A_q i 0 < 0
        · rw [if_pos (decide_eq_true hneg), ratDivWord_encodeRat]
          have hrow_i : ∀ x0 : ℚ, x0 ≤ c_q i / A_q i 0 ↔ (c i : ℚ) ≤ (A i 0 : ℚ) * x0 := fun x0 => by
            rw [le_div_iff_of_neg hneg]
            simp [A_q, c_q, mul_comm]
          cases bHi
          · simp only [boolWord_false, List.isEmpty_nil, ↓reduceIte]
            refine ⟨bLo, true, lo, c_q i / A_q i 0, rfl, fun x0 => ?_⟩
            have := hiff x0
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩ j (hj | rfl) hnz
              · exact (this.mp ⟨h1, fun h => absurd h (by decide)⟩) j hj hnz
              · exact (hrow_i x0).mp (h2 trivial)
            · intro hj
              refine ⟨(this.mpr fun k hk => hj k (Or.inl hk)).1, ?_⟩
              exact fun _ => (hrow_i x0).mpr (hj i (Or.inr rfl) (by exact_mod_cast (show (0 : ℚ) ≠ A i 0 from hneg.ne')))
          · simp only [boolWord_true, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              ratLtWord_encodeRat, not_isEmpty_boolWord]
            split_ifs with hlt
            · refine ⟨bLo, true, lo, c_q i / A_q i 0, rfl, fun x0 => ?_⟩
              have hlt' : c_q i / A_q i 0 < hi := by simpa using hlt
              have := hiff x0
              simp only [List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨h1, h2⟩ j (hj | rfl) hnz
                · exact (this.mp ⟨h1, fun _ => (h2 trivial).trans hlt'.le⟩) j hj hnz
                · exact (hrow_i x0).mp (h2 trivial)
              · intro hj
                refine ⟨(this.mpr fun k hk => hj k (Or.inl hk)).1, ?_⟩
                exact fun _ => (hrow_i x0).mpr (hj i (Or.inr rfl) (by exact_mod_cast (show (0 : ℚ) ≠ A i 0 from hneg.ne')))
            · refine ⟨bLo, true, lo, hi, rfl, fun x0 => ?_⟩
              have hle' : hi ≤ c_q i / A_q i 0 := by simpa using hlt
              have := hiff x0
              simp only [List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨h1, h2⟩ j (hj | rfl) hnz
                · exact (this.mp ⟨h1, fun _ => h2 trivial⟩) j hj hnz
                · exact (hrow_i x0).mp ((h2 trivial).trans hle')
              · intro hj
                simpa using this.mpr fun k hk => hj k (Or.inl hk)
        · rw [if_neg (by simp [hneg])]
          refine ⟨bLo, bHi, lo, hi, rfl, fun x0 => ?_⟩
          have ha0 : A i 0 = 0 := by
            have : (A i 0 : ℚ) = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
            exact_mod_cast this
          have := hiff x0
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro h j (hj | rfl) hnz
            · exact (this.mp h) j hj hnz
            · exact absurd ha0.symm hnz
          · intro hj; exact this.mpr fun k hk => hj k (Or.inl hk)
  obtain ⟨bLo, bHi, lo, hi, hst, hiff⟩ := hfold_spec (List.finRange m)
  rw [hst, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, ratLeWord_encodeRat,
    not_isEmpty_boolWord, Bool.and_eq_true, not_isEmpty_boolWord]
  simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_one, dif_pos (by decide : 0 < 1),
    Fin.zero_eta]
  have hno_simp : ((!(lpNoPosZeroRowWord (encodeFinMatrix encodeRat A_q)
        (encodeFinVec encodeRat c_q)).isEmpty) = true) ↔
      (∀ i : Fin m, A i 0 = 0 → c i ≤ 0) := by
    rw [hno]
    exact ⟨fun h i h0 => h i (fun j => by fin_cases j; exact h0),
      fun h i h0 => h i (h0 0)⟩
  rw [hno_simp]
  constructor
  · rintro ⟨hz, hbnd⟩
    have hx0 : ∃ x0 : ℚ, (bLo = true → lo ≤ x0) ∧ (bHi = true → x0 ≤ hi) := by
      cases bLo <;> cases bHi <;> simp at hbnd ⊢
      · exact ⟨hi, le_rfl⟩
      · exact ⟨lo, le_rfl⟩
      · exact ⟨lo, le_rfl, hbnd⟩
    obtain ⟨x0, hx0_b⟩ := hx0
    refine ⟨fun _ => x0, fun i => ?_⟩
    by_cases ha0 : A i 0 = 0
    · have hci : (c i : ℚ) ≤ 0 := by exact_mod_cast hz i ha0
      simpa [ha0] using hci
    · exact (hiff x0).mp hx0_b i (List.mem_finRange i) (Ne.symm ha0)
  · rintro ⟨x, hx⟩
    have hz : ∀ i : Fin m, A i 0 = 0 → c i ≤ 0 := fun i ha0 => by
      have hi := hx i
      simp [ha0] at hi
      exact_mod_cast hi
    refine ⟨hz, ?_⟩
    have hsat : (bLo = true → lo ≤ x 0) ∧ (bHi = true → x 0 ≤ hi) :=
      (hiff (x 0)).mpr fun i _ _ => hx i
    cases bLo <;> cases bHi <;> simp at hsat ⊢
    linarith

def ellAbsLeCapVecWord (wCap wv : Word) : Word :=
  fst (listFoldlGuarded isValidRatWord (fun x => pair [true] (fst x))
    (fun s =>
      let acc := fst s
      let ok := fst acc
      let cap := sndWord acc
      let e := sndWord s
      let ncap := ratNegWord cap
      let okE := !(ok.isEmpty) && !(ratLeWord ncap e).isEmpty && !(ratLeWord e cap).isEmpty
      pair (boolWord okE) cap)
    (fun x => sndWord x) (pair wCap wv))

theorem polyTime_ellAbsLeCapVec (kit : PolyTimeKit) {fCap fv : Word → Word}
    (hCap : TMPolyTime fCap) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => ellAbsLeCapVecWord (fCap x) (fv x)) := by
  have hinit : TMPolyTime (fun x => pair [true] (fst x)) :=
    kit.pair_fun (kit.const [true]) kit.fst
  have hstep : TMPolyTime (fun s =>
      let acc := fst s
      let ok := fst acc
      let cap := sndWord acc
      let e := sndWord s
      let ncap := ratNegWord cap
      pair (boolWord (!(ok.isEmpty) && !(ratLeWord ncap e).isEmpty && !(ratLeWord e cap).isEmpty)) cap) := by
    have hok := kit.comp kit.fst kit.fst
    have hcap := kit.comp kit.snd kit.fst
    have he := kit.snd
    have hncap := polyTime_ratNeg kit hcap
    have hc1 := polyTime_and kit hok (polyTime_ratLe kit hncap he)
    have hc2 := polyTime_and kit hc1 (polyTime_ratLe kit he hcap)
    refine tmpoly_congr (fun s => ?_) (kit.pair_fun hc2 hcap)
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases (fst (fst s)).isEmpty <;>
      cases (ratLeWord (ratNegWord (sndWord (fst s))) (sndWord s)).isEmpty <;>
      cases (ratLeWord (sndWord s) (sndWord (fst s))).isEmpty <;> rfl
  obtain ⟨cc, kc, hbc⟩ := tmpoly_length_bound kit.fst
  let B : ℕ → ℕ := fun L => 2 * _root_.Complexity.powerBound cc kc L + 6
  have hB : TMPolyBound B := polyBound_add (polyBound_constMul 2 (polyBound_power cc kc)) (polyBound_const 6)
  have hfold : TMPolyTime (listFoldlGuarded isValidRatWord (fun x => pair [true] (fst x))
      (fun s =>
        let acc := fst s; let ok := fst acc; let cap := sndWord acc; let e := sndWord s
        pair (boolWord (!(ok.isEmpty) && !(ratLeWord (ratNegWord cap) e).isEmpty &&
          !(ratLeWord e cap).isEmpty)) cap)
      (fun x => sndWord x)) := by
    refine polyTime_listFoldlGuarded kit (polyTime_isValidRat kit kit.id) hinit hstep kit.snd hB ?_
    intro x xs _ _ k _
    have hinv : ∀ (ys : List Word) (b : Bool),
        ∃ b' : Bool,
          ys.foldl (fun a e =>
            pair (boolWord (!(fst a).isEmpty && !(ratLeWord (ratNegWord (sndWord a)) e).isEmpty &&
              !(ratLeWord e (sndWord a)).isEmpty)) (sndWord a)) (pair (boolWord b) (fst x)) =
            pair (boolWord b') (fst x) := by
      intro ys
      induction ys with
      | nil => intro b; exact ⟨b, rfl⟩
      | cons y ys ih =>
        intro b
        simp only [List.foldl_cons, fst_pair, sndWord_pair]
        exact ih _
    have hstep_eq : (fun (a e : Word) =>
        (let acc := fst (pair a e); let ok := fst acc; let cap := sndWord acc
         pair (boolWord (!ok.isEmpty && !(ratLeWord (ratNegWord cap) (sndWord (pair a e))).isEmpty &&
           !(ratLeWord (sndWord (pair a e)) cap).isEmpty)) cap)) =
        (fun a e => pair (boolWord (!(fst a).isEmpty && !(ratLeWord (ratNegWord (sndWord a)) e).isEmpty &&
          !(ratLeWord e (sndWord a)).isEmpty)) (sndWord a)) := by
      funext a e; simp only [fst_pair, sndWord_pair]
    dsimp only
    rw [hstep_eq]
    obtain ⟨b', hb'⟩ := hinv (xs.take k) true
    rw [show ([true] : Word) = boolWord true from rfl, hb', length_pair]
    have hl1 : (boolWord b').length ≤ 1 := length_boolWord_le _
    have hxc := hbc x
    simp only [B]; omega
  exact kit.comp kit.fst (kit.comp hfold (kit.pair_fun hCap hv))

theorem ellAbsLeCapVecWord_encode {n : ℕ} (cap : ℚ) (v : Fin n → ℚ) :
    (!(ellAbsLeCapVecWord (encodeRat cap) (encodeFinVec encodeRat v)).isEmpty) = true ↔
      ∀ j : Fin n, |v j| ≤ cap := by
  unfold ellAbsLeCapVecWord
  have hxs : sndWord (pair (encodeRat cap) (encodeFinVec encodeRat v)) =
      encodeList id (List.ofFn fun j : Fin n => encodeRat (v j)) := by
    rw [sndWord_pair, encodeFinVec_eq_encodeList_id]
  have hmem : ∀ e ∈ List.ofFn (fun j : Fin n => encodeRat (v j)), (!(isValidRatWord e).isEmpty) = true := by
    intro e he; rw [List.mem_ofFn] at he; obtain ⟨j, rfl⟩ := he
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  rw [listFoldlGuarded_encodeList isValidRatWord _ _ _ _ _ hxs hmem, fst_pair]
  have hfold : ∀ (b : Bool) (qs : List ℚ),
      (qs.map encodeRat).foldl (fun a e =>
        pair (boolWord (!(fst a).isEmpty && !(ratLeWord (ratNegWord (sndWord a)) e).isEmpty &&
          !(ratLeWord e (sndWord a)).isEmpty)) (sndWord a)) (pair (boolWord b) (encodeRat cap)) =
      pair (boolWord (b && qs.all (fun q => decide (|q| ≤ cap)))) (encodeRat cap) := by
    intro b qs
    induction qs generalizing b with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.foldl_cons, fst_pair, sndWord_pair, not_isEmpty_boolWord,
        ratNegWord_encodeRat, ratLeWord_encodeRat, List.all_cons]
      have heq : (decide (-cap ≤ q) && decide (q ≤ cap)) = decide (|q| ≤ cap) := by
        by_cases h1 : -cap ≤ q <;> by_cases h2 : q ≤ cap <;> simp [h1, h2, abs_le]
      rw [Bool.and_assoc, heq]
      simpa only [Bool.and_assoc] using ih (b && decide (|q| ≤ cap))
  have hfn_eq : (fun a e =>
      let acc := fst (pair a e); let ok := fst acc; let c := sndWord acc; let e' := sndWord (pair a e)
      pair (boolWord (!ok.isEmpty && !(ratLeWord (ratNegWord c) e').isEmpty &&
        !(ratLeWord e' c).isEmpty)) c) =
      (fun a e => pair (boolWord (!(fst a).isEmpty && !(ratLeWord (ratNegWord (sndWord a)) e).isEmpty &&
        !(ratLeWord e (sndWord a)).isEmpty)) (sndWord a)) := by
    funext a e; simp only [fst_pair, sndWord_pair]
  have hmap : List.ofFn (fun j : Fin n => encodeRat (v j)) = (List.ofFn v).map encodeRat := by
    rw [List.map_ofFn]; rfl
  rw [hmap, show ([true] : Word) = boolWord true from rfl, hfn_eq, hfold true (List.ofFn v), fst_pair,
    not_isEmpty_boolWord, Bool.true_and, List.all_eq_true]
  simp only [List.mem_ofFn, decide_eq_true_eq]
  exact ⟨fun h j => h _ ⟨j, rfl⟩, by rintro h _ ⟨j, rfl⟩; exact h j⟩

def ellAbsLeCapMatWord (wCap wM : Word) : Word :=
  fst (listFoldlGuarded (isValidListWord isValidRatWord) (fun x => pair [true] (fst x))
    (fun s =>
      let acc := fst s
      let ok := fst acc
      let cap := sndWord acc
      let row := sndWord s
      let okR := !(ok.isEmpty) && !(ellAbsLeCapVecWord cap row).isEmpty
      pair (boolWord okR) cap)
    (fun x => sndWord x) (pair wCap wM))

theorem polyTime_ellAbsLeCapMat (kit : PolyTimeKit) {fCap fM : Word → Word}
    (hCap : TMPolyTime fCap) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ellAbsLeCapMatWord (fCap x) (fM x)) := by
  have hinit : TMPolyTime (fun x => pair [true] (fst x)) :=
    kit.pair_fun (kit.const [true]) kit.fst
  have hstep : TMPolyTime (fun s =>
      let acc := fst s; let ok := fst acc; let cap := sndWord acc; let row := sndWord s
      pair (boolWord (!(ok.isEmpty) && !(ellAbsLeCapVecWord cap row).isEmpty)) cap) := by
    have hok := kit.comp kit.fst kit.fst
    have hcap := kit.comp kit.snd kit.fst
    have hrow := kit.snd
    have hc := polyTime_and kit hok (polyTime_ellAbsLeCapVec kit hcap hrow)
    refine tmpoly_congr (fun s => ?_) (kit.pair_fun hc hcap)
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases (fst (fst s)).isEmpty <;> cases (ellAbsLeCapVecWord (sndWord (fst s)) (sndWord s)).isEmpty <;> rfl
  obtain ⟨cc, kc, hbc⟩ := tmpoly_length_bound kit.fst
  let B : ℕ → ℕ := fun L => 2 * _root_.Complexity.powerBound cc kc L + 6
  have hB : TMPolyBound B := polyBound_add (polyBound_constMul 2 (polyBound_power cc kc)) (polyBound_const 6)
  have hfold : TMPolyTime (listFoldlGuarded (isValidListWord isValidRatWord) (fun x => pair [true] (fst x))
      (fun s =>
        let acc := fst s; let ok := fst acc; let cap := sndWord acc; let row := sndWord s
        pair (boolWord (!(ok.isEmpty) && !(ellAbsLeCapVecWord cap row).isEmpty)) cap)
      (fun x => sndWord x)) := by
    refine polyTime_listFoldlGuarded kit (polyTime_isValidList kit (polyTime_isValidRat kit kit.id) kit.id)
      hinit hstep kit.snd hB ?_
    intro x xs _ _ k _
    have hinv : ∀ (ys : List Word) (b : Bool),
        ∃ b' : Bool,
          ys.foldl (fun a e =>
            pair (boolWord (!(fst a).isEmpty && !(ellAbsLeCapVecWord (sndWord a) e).isEmpty)) (sndWord a))
            (pair (boolWord b) (fst x)) =
            pair (boolWord b') (fst x) := by
      intro ys; induction ys with
      | nil => intro b; exact ⟨b, rfl⟩
      | cons y ys ih => intro b; simp only [List.foldl_cons, fst_pair, sndWord_pair]; exact ih _
    have hstep_eq : (fun (a e : Word) =>
        (let acc := fst (pair a e); let ok := fst acc; let cap := sndWord acc; let row := sndWord (pair a e)
         pair (boolWord (!ok.isEmpty && !(ellAbsLeCapVecWord cap row).isEmpty)) cap)) =
        (fun a e => pair (boolWord (!(fst a).isEmpty && !(ellAbsLeCapVecWord (sndWord a) e).isEmpty))
          (sndWord a)) := by
      funext a e; simp only [fst_pair, sndWord_pair]
    dsimp only; rw [hstep_eq]
    obtain ⟨b', hb'⟩ := hinv (xs.take k) true
    rw [show ([true] : Word) = boolWord true from rfl, hb', length_pair]
    have hl1 : (boolWord b').length ≤ 1 := length_boolWord_le _
    have hxc := hbc x
    simp only [B]; omega
  exact kit.comp kit.fst (kit.comp hfold (kit.pair_fun hCap hM))

theorem ellAbsLeCapMatWord_encode {m n : ℕ} (cap : ℚ) (M : Matrix (Fin m) (Fin n) ℚ) :
    (!(ellAbsLeCapMatWord (encodeRat cap) (encodeFinMatrix encodeRat M)).isEmpty) = true ↔
      ∀ i j, |M i j| ≤ cap := by
  unfold ellAbsLeCapMatWord
  have hxs : sndWord (pair (encodeRat cap) (encodeFinMatrix encodeRat M)) =
      encodeList id (List.ofFn fun i : Fin m => encodeFinVec encodeRat (M i)) := by
    rw [sndWord_pair, encodeFinMatrix_eq_encodeList_id]
    congr 1; apply List.ext_getElem <;> simp [encodeFinVec_eq_encodeList_id]
  have hmem : ∀ e ∈ List.ofFn (fun i : Fin m => encodeFinVec encodeRat (M i)),
      (!(isValidListWord isValidRatWord e).isEmpty) = true := by
    intro e he; rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
    rw [encodeFinVec_eq_encodeList_id, isValidListWord_eq_true_iff]
    refine ⟨_, rfl, fun c hc => ?_⟩
    rw [List.mem_ofFn] at hc; obtain ⟨j, rfl⟩ := hc
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  rw [listFoldlGuarded_encodeList _ _ _ _ _ _ hxs hmem, fst_pair]
  have hfold : ∀ (b : Bool) (rows : List (Fin n → ℚ)),
      (rows.map (encodeFinVec encodeRat)).foldl (fun a e =>
        pair (boolWord (!(fst a).isEmpty && !(ellAbsLeCapVecWord (sndWord a) e).isEmpty)) (sndWord a))
        (pair (boolWord b) (encodeRat cap)) =
      pair (boolWord (b && rows.all (fun r => decide (∀ j, |r j| ≤ cap)))) (encodeRat cap) := by
    intro b rows
    induction rows generalizing b with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.foldl_cons, fst_pair, sndWord_pair, not_isEmpty_boolWord,
        List.all_cons]
      have hrv : (!(ellAbsLeCapVecWord (encodeRat cap) (encodeFinVec encodeRat r)).isEmpty) =
          decide (∀ j, |r j| ≤ cap) := by
        by_cases h : ∀ j, |r j| ≤ cap
        · rw [decide_eq_true h, (ellAbsLeCapVecWord_encode cap r).mpr h]
        · rw [decide_eq_false h]
          cases h' : (ellAbsLeCapVecWord (encodeRat cap) (encodeFinVec encodeRat r)).isEmpty
          · exfalso; exact h ((ellAbsLeCapVecWord_encode cap r).mp (by simp [h']))
          · rfl
      rw [hrv]
      simpa only [Bool.and_assoc] using ih (b && decide (∀ j, |r j| ≤ cap))
  have hfn_eq : (fun a e =>
      let acc := fst (pair a e); let ok := fst acc; let c := sndWord acc; let r := sndWord (pair a e)
      pair (boolWord (!ok.isEmpty && !(ellAbsLeCapVecWord c r).isEmpty)) c) =
      (fun a e => pair (boolWord (!(fst a).isEmpty && !(ellAbsLeCapVecWord (sndWord a) e).isEmpty))
        (sndWord a)) := by
    funext a e; simp only [fst_pair, sndWord_pair]
  have hmap : List.ofFn (fun i : Fin m => encodeFinVec encodeRat (M i)) =
      (List.ofFn M).map (encodeFinVec encodeRat) := by rw [List.map_ofFn]; rfl
  rw [hmap, show ([true] : Word) = boolWord true from rfl, hfn_eq, hfold true (List.ofFn M), fst_pair,
    not_isEmpty_boolWord, Bool.true_and, List.all_eq_true]
  simp only [List.mem_ofFn, decide_eq_true_eq]
  exact ⟨fun h i => h _ ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

def ellParamsWord (w : Word) : Word :=
  let wd := fst4 w
  let wm := snd4 w
  let wA := thd4 w
  let wc := fth4 w
  let wL := unary w.length
  let dNat := unaryToEncodeNatWord wd
  let dRat := ratMakeWord (intOfNatWord dNat) (encodeNat 1)
  let d2Rat := ratMulWord dRat dRat
  let d2m1Rat := ratSubWord d2Rat (encodeRat 1)
  let dp1Rat := ratAddWord dRat (encodeRat 1)
  let wAlpha := ratDivWord d2Rat d2m1Rat
  let wTwoDp1 := ratDivWord (encodeRat 2) dp1Rat
  let wOneDp1 := ratDivWord (encodeRat 1) dp1Rat
  let wPow2Ps := pow2Word (ellPsWord wd)
  let wOnePlus8Ds := ratAddWord (encodeRat 1) (ratMakeWord (encodeInt 8) wPow2Ps)
  let wPround := ellProundWord wm wd wL
  let wPow2Pr := pow2Word wPround
  let wEpsR := ratMakeWord (encodeInt 1) wPow2Pr
  let wTwoD1 := ratAddWord (ratMulWord (encodeRat 2) dRat) (encodeRat 1)
  let wOnePlusPs := ratAddWord (encodeRat 1) (ratMakeWord (intOfNatWord wPow2Ps) (encodeNat 1))
  let wDeltaI := ratAddWord (ratMulWord wTwoD1 wEpsR)
    (ratMulWord (ratMulWord wOnePlusPs dRat) (ratMulWord wEpsR wEpsR))
  let wEps := ratMakeWord (encodeInt 1) (pow2Word (ellPepsWord wm wL))
  let wKsExp := ellKsExpWord wm wd wL
  let wKs := pow2Word wKsExp
  let wPow2Ks := pow2Word (wKsExp ++ wKsExp)
  let wCapPow2 := ratMakeWord (intOfNatWord (pow2Word (ellMcapWord wm wd wL))) (encodeNat 1)
  let wcSubEps := ofFnUnaryWithWord (fun p => ratSubWord (listGetWord (sndWord p) (fst (fst p))) (sndWord (fst p)))
    wm (pair wc wEps)
  pair4 (pair4 wA wcSubEps wPow2Ks wKs)
    (pair4 wPround wAlpha wTwoDp1 wOneDp1)
    (pair4 wOnePlus8Ds wDeltaI wCapPow2 wm)
    wd

def ellP_A (p : Word) : Word := fst4 (fst4 p)
def ellP_cSubEps (p : Word) : Word := snd4 (fst4 p)
def ellP_pow2Ks (p : Word) : Word := thd4 (fst4 p)
def ellP_Ks (p : Word) : Word := fth4 (fst4 p)
def ellP_pround (p : Word) : Word := fst4 (snd4 p)
def ellP_alpha (p : Word) : Word := snd4 (snd4 p)
def ellP_twoDp1 (p : Word) : Word := thd4 (snd4 p)
def ellP_oneDp1 (p : Word) : Word := fth4 (snd4 p)
def ellP_onePlus8Ds (p : Word) : Word := fst4 (thd4 p)
def ellP_deltaI (p : Word) : Word := snd4 (thd4 p)
def ellP_cap (p : Word) : Word := thd4 (thd4 p)
def ellP_m (p : Word) : Word := fth4 (thd4 p)
def ellP_d (p : Word) : Word := fth4 p

theorem polyTime_ellParams (kit : PolyTimeKit) : TMPolyTime ellParamsWord := by
  have hwd := polyTime_fst4 kit kit.id
  have hwm := polyTime_snd4 kit kit.id
  have hwA := polyTime_thd4 kit kit.id
  have hwc := polyTime_fth4 kit kit.id
  have hwL := kit.unaryLen
  have hdNat := polyTime_unaryToEncodeNat kit hwd
  have hdRat := polyTime_ratMake kit (polyTime_intOfNat kit hdNat) (kit.const (encodeNat 1))
  have hd2Rat := polyTime_ratMul kit hdRat hdRat
  have hd2m1Rat := polyTime_ratSub kit hd2Rat (kit.const (encodeRat 1))
  have hdp1Rat := polyTime_ratAdd kit hdRat (kit.const (encodeRat 1))
  have hAlpha := polyTime_ratDiv kit hd2Rat hd2m1Rat
  have hTwoDp1 := polyTime_ratDiv kit (kit.const (encodeRat 2)) hdp1Rat
  have hOneDp1 := polyTime_ratDiv kit (kit.const (encodeRat 1)) hdp1Rat
  have hwPow2Ps := polyTime_pow2Word kit (polyTime_ellPs kit hwd)
  have hOnePlus8Ds := polyTime_ratAdd kit (kit.const (encodeRat 1))
    (polyTime_ratMake kit (kit.const (encodeInt 8)) hwPow2Ps)
  have hwPround := polyTime_ellPround kit hwm hwd hwL
  have hwPow2Pr := polyTime_pow2Word kit hwPround
  have hwEpsR := polyTime_ratMake kit (kit.const (encodeInt 1)) hwPow2Pr
  have hTwoD1 := polyTime_ratAdd kit (polyTime_ratMul kit (kit.const (encodeRat 2)) hdRat) (kit.const (encodeRat 1))
  have hOnePlusPs := polyTime_ratAdd kit (kit.const (encodeRat 1))
    (polyTime_ratMake kit (polyTime_intOfNat kit hwPow2Ps) (kit.const (encodeNat 1)))
  have hDeltaI := polyTime_ratAdd kit (polyTime_ratMul kit hTwoD1 hwEpsR)
    (polyTime_ratMul kit (polyTime_ratMul kit hOnePlusPs hdRat) (polyTime_ratMul kit hwEpsR hwEpsR))
  have hwEps := polyTime_ratMake kit (kit.const (encodeInt 1)) (polyTime_pow2Word kit (polyTime_ellPeps kit hwm hwL))
  have hwKsExp := polyTime_ellKsExp kit hwm hwd hwL
  have hwKs := polyTime_pow2Word kit hwKsExp
  have hwPow2Ks := polyTime_pow2Word kit (kit.append hwKsExp hwKsExp)
  have hwCapPow2 := polyTime_ratMake kit
    (polyTime_intOfNat kit (polyTime_pow2Word kit (polyTime_ellMcap kit hwm hwd hwL)))
    (kit.const (encodeNat 1))
  have hcell : TMPolyTime (fun p => ratSubWord (listGetWord (sndWord p) (fst (fst p))) (sndWord (fst p))) :=
    polyTime_ratSub kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)) (kit.comp kit.snd kit.fst)
  have hcSubEps := polyTime_ofFnUnaryWith2 kit hcell hwm (kit.pair_fun hwc hwEps)
  exact polyTime_pair4 kit
    (polyTime_pair4 kit hwA hcSubEps hwPow2Ks hwKs)
    (polyTime_pair4 kit hwPround hAlpha hTwoDp1 hOneDp1)
    (polyTime_pair4 kit hOnePlus8Ds hDeltaI hwCapPow2 hwm)
    hwd

def ellInitStateWord (w : Word) : Word :=
  let wd := fst4 w
  let wL := unary w.length
  let wRsq := ratMakeWord (intOfNatWord (pow2Word ([true, true] ++ wd ++ ellW0Word wd wL ++ ellW0Word wd wL)))
    (encodeNat 1)
  let wx0 := ofFnUnaryWord (fun _ => encodeRat 0) wd
  let wQ0 := ofFnUnaryWithWord
    (fun p => ofFnUnaryWithWord
      (fun q => if sndWord (fst q) == sndWord q then fst (fst q) else encodeRat 0)
      (sndWord (fst p)) (pair (fst (fst p)) (sndWord p)))
    wd (pair wRsq wd)
  pair3 [] wx0 wQ0

theorem polyTime_ellInitState (kit : PolyTimeKit) : TMPolyTime ellInitStateWord := by
  have hwd := polyTime_fst4 kit kit.id
  have hwL := kit.unaryLen
  have hw0 := polyTime_ellW0 kit hwd hwL
  have hwRsq := polyTime_ratMake kit
    (polyTime_intOfNat kit (polyTime_pow2Word kit
      (kit.append (kit.append (kit.append (kit.const [true, true]) hwd) hw0) hw0)))
    (kit.const (encodeNat 1))
  have hx0 := polyTime_ofFnUnary kit (kit.const (encodeRat 0)) hwd
  have hcell : TMPolyTime (fun q => if sndWord (fst q) == sndWord q then fst (fst q) else encodeRat 0) :=
    tmpoly_congr (fun q => by simp only [not_isEmpty_ite_bool])
      (kit.ite (kit.wordEq (kit.comp kit.snd kit.fst) kit.snd)
        (kit.comp kit.fst kit.fst) (kit.const (encodeRat 0)))
  have hrow : TMPolyTime (fun p => ofFnUnaryWithWord
      (fun q => if sndWord (fst q) == sndWord q then fst (fst q) else encodeRat 0)
      (sndWord (fst p)) (pair (fst (fst p)) (sndWord p))) :=
    polyTime_ofFnUnaryWith2 kit hcell (kit.comp kit.snd kit.fst)
      (kit.pair_fun (kit.comp kit.fst kit.fst) kit.snd)
  have hQ0 := polyTime_ofFnUnaryWith2 kit hrow hwd (kit.pair_fun hwRsq hwd)
  exact polyTime_pair3 kit (kit.const []) hx0 hQ0

def ellFindViolatedRowWord (params wx : Word) : Word :=
  let wA := ellP_A params
  let wcSub := ellP_cSubEps params
  let wm := ellP_m params
  let wAx := ratMatVecWord wA wx
  let validElem : Word → Word := fun e => boolWord (e.isEmpty || !(isValidListWord isValidRatWord e).isEmpty)
  let cands := ofFnUnaryWithWord
    (fun p =>
      let idx := sndWord p
      let arg := fst p
      let ax := listGetWord idx (fst3 arg)
      let cs := listGetWord idx (snd3 arg)
      let row := listGetWord idx (thd3 arg)
      if (ratLeWord cs ax).isEmpty then row else [])
    wm (pair3 wAx wcSub wA)
  listFirstNonEmptyWord validElem (fun x => x) cands

theorem polyTime_ellFindViolatedRow (kit : PolyTimeKit) {fp fx : Word → Word}
    (hp : TMPolyTime fp) (hx : TMPolyTime fx) :
    TMPolyTime (fun x => ellFindViolatedRowWord (fp x) (fx x)) := by
  have hwA := polyTime_thd4 kit (polyTime_fst4 kit hp) -- wait: ellP_A is fst4 (fst4 p)
  have hwA' : TMPolyTime (fun x => ellP_A (fp x)) := polyTime_fst4 kit (polyTime_fst4 kit hp)
  have hwc := polyTime_snd4 kit (polyTime_fst4 kit hp)
  have hwm := polyTime_fth4 kit (polyTime_thd4 kit hp)
  have hwAx := polyTime_ratMatVec kit hwA' hx
  have hvalid : TMPolyTime (fun e => boolWord (e.isEmpty || !(isValidListWord isValidRatWord e).isEmpty)) := by
    refine tmpoly_congr (fun e => ?_)
      (polyTime_or kit (kit.comp kit.isEmpty kit.id) (polyTime_isValidList kit (polyTime_isValidRat kit kit.id) kit.id))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases e.isEmpty <;> cases (isValidListWord isValidRatWord e).isEmpty <;> rfl
  have hcand_cell : TMPolyTime (fun p =>
      let idx := sndWord p; let arg := fst p
      let ax := listGetWord idx (fst3 arg); let cs := listGetWord idx (snd3 arg); let row := listGetWord idx (thd3 arg)
      if (ratLeWord cs ax).isEmpty then row else []) := by
    have hidx := kit.snd
    have harg := kit.fst
    have hax := polyTime_listGet kit hidx (polyTime_fst3 kit harg)
    have hcs := polyTime_listGet kit hidx (polyTime_snd3 kit harg)
    have hrow := polyTime_listGet kit hidx (polyTime_thd3 kit harg)
    refine tmpoly_congr (fun p => ?_) (kit.ite (kit.comp kit.isEmpty (polyTime_ratLe kit hcs hax)) hrow (kit.const []))
    simp only [not_isEmpty_ite_bool]
  have hcands := polyTime_ofFnUnaryWith2 kit hcand_cell hwm (polyTime_pair3 kit hwAx hwc hwA')
  exact kit.comp (polyTime_listFirstNonEmpty kit hvalid kit.id) hcands

def ellNextCenterWord (params wx wQa wInvDp1S : Word) : Word :=
  let wd := ellP_d params
  let wPr := ellP_pround params
  ofFnUnaryWithWord
    (fun p =>
      let idx := sndWord p
      let arg := fst p
      let xj := listGetWord idx (fst4 arg)
      let qaj := listGetWord idx (snd4 arg)
      let pr := thd4 arg
      let invd := fth4 arg
      roundRatWord pr (ratAddWord xj (ratMulWord qaj invd)))
    wd (pair4 wx wQa wPr wInvDp1S)

theorem polyTime_ellNextCenter (kit : PolyTimeKit) {fp fx fQa fInv : Word → Word}
    (hp : TMPolyTime fp) (hx : TMPolyTime fx) (hQa : TMPolyTime fQa) (hInv : TMPolyTime fInv) :
    TMPolyTime (fun x => ellNextCenterWord (fp x) (fx x) (fQa x) (fInv x)) := by
  have hwd := polyTime_fth4 kit hp
  have hwPr := polyTime_fst4 kit (polyTime_snd4 kit hp)
  have hcell : TMPolyTime (fun p =>
      let idx := sndWord p; let arg := fst p
      roundRatWord (thd4 arg) (ratAddWord (listGetWord idx (fst4 arg))
        (ratMulWord (listGetWord idx (snd4 arg)) (fth4 arg)))) := by
    have hidx := kit.snd
    have harg := kit.fst
    exact polyTime_roundRatWord kit (polyTime_thd4 kit harg)
      (polyTime_ratAdd kit (polyTime_listGet kit hidx (polyTime_fst4 kit harg))
        (polyTime_ratMul kit (polyTime_listGet kit hidx (polyTime_snd4 kit harg)) (polyTime_fth4 kit harg)))
  exact polyTime_ofFnUnaryWith2 kit hcell hwd (polyTime_pair4 kit hx hQa hwPr hInv)

def ellMatCellWord (q : Word) : Word :=
  let j := sndWord q
  let arg := fst q
  let i := sndWord arg
  let cfg := fst arg
  let wQ := fst4 cfg
  let wQa := snd4 cfg
  let wTwoOverQ := thd4 cfg
  let par := fth4 cfg
  let wPr := fst4 par
  let wAlpha := snd4 par
  let wOnePlus := thd4 par
  let wDeltaI := fth4 par
  let qij := listGetWord j (listGetWord i wQ)
  let qai := listGetWord i wQa
  let qaj := listGetWord j wQa
  let qij_ideal := ratMulWord wAlpha (ratSubWord qij (ratMulWord wTwoOverQ (ratMulWord qai qaj)))
  let diagTerm := if i == j then wDeltaI else encodeRat 0
  let qij_pre := ratAddWord (ratMulWord wOnePlus qij_ideal) diagTerm
  roundRatWord wPr qij_pre

theorem polyTime_ellMatCell (kit : PolyTimeKit) : TMPolyTime ellMatCellWord := by
  have hj := kit.snd
  have harg := kit.fst
  have hi := kit.comp kit.snd harg
  have hcfg := kit.comp kit.fst harg
  have hwQ := polyTime_fst4 kit hcfg
  have hwQa := polyTime_snd4 kit hcfg
  have hwTwoQ := polyTime_thd4 kit hcfg
  have hpar := polyTime_fth4 kit hcfg
  have hwPr := polyTime_fst4 kit hpar
  have hwAlpha := polyTime_snd4 kit hpar
  have hwOne := polyTime_thd4 kit hpar
  have hwDelta := polyTime_fth4 kit hpar
  have hqij := polyTime_listGet kit hj (polyTime_listGet kit hi hwQ)
  have hqai := polyTime_listGet kit hi hwQa
  have hqaj := polyTime_listGet kit hj hwQa
  have hideal := polyTime_ratMul kit hwAlpha
    (polyTime_ratSub kit hqij (polyTime_ratMul kit hwTwoQ (polyTime_ratMul kit hqai hqaj)))
  have hdiag := kit.ite (kit.wordEq hi hj) hwDelta (kit.const (encodeRat 0))
  have hpre := polyTime_ratAdd kit (polyTime_ratMul kit hwOne hideal) hdiag
  refine tmpoly_congr (fun q => ?_) (polyTime_roundRatWord kit hwPr hpre)
  unfold ellMatCellWord
  dsimp only
  simp only [not_isEmpty_ite_bool]

def ellNextMatWord (params wQ wQa wq : Word) : Word :=
  let wd := ellP_d params
  let wTwoOverQ := ratDivWord (ellP_twoDp1 params) wq
  let par := pair4 (ellP_pround params) (ellP_alpha params) (ellP_onePlus8Ds params) (ellP_deltaI params)
  let cfg := pair4 wQ wQa wTwoOverQ par
  ofFnUnaryWithWord
    (fun p => ofFnUnaryWithWord ellMatCellWord (sndWord (fst p)) (pair (fst (fst p)) (sndWord p)))
    wd (pair cfg wd)

theorem polyTime_ellNextMat (kit : PolyTimeKit) {fp fQ fQa fq : Word → Word}
    (hp : TMPolyTime fp) (hQ : TMPolyTime fQ) (hQa : TMPolyTime fQa) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => ellNextMatWord (fp x) (fQ x) (fQa x) (fq x)) := by
  have hwd := polyTime_fth4 kit hp
  have hTwoQ := polyTime_ratDiv kit (polyTime_thd4 kit (polyTime_snd4 kit hp)) hq
  have hpar := polyTime_pair4 kit
    (polyTime_fst4 kit (polyTime_snd4 kit hp))
    (polyTime_snd4 kit (polyTime_snd4 kit hp))
    (polyTime_fst4 kit (polyTime_thd4 kit hp))
    (polyTime_snd4 kit (polyTime_thd4 kit hp))
  have hcfg := polyTime_pair4 kit hQ hQa hTwoQ hpar
  have hrow : TMPolyTime (fun p =>
      ofFnUnaryWithWord ellMatCellWord (sndWord (fst p)) (pair (fst (fst p)) (sndWord p))) :=
    polyTime_ofFnUnaryWith2 kit (polyTime_ellMatCell kit)
      (kit.comp kit.snd kit.fst) (kit.pair_fun (kit.comp kit.fst kit.fst) kit.snd)
  exact polyTime_ofFnUnaryWith2 kit hrow hwd (kit.pair_fun hcfg hwd)

def ellStepInner (params st : Word) : Word :=
  let status := fst3 st
  if !(status.isEmpty) then st
  else
    let wx := snd3 st
    let wQ := thd3 st
    let a := ellFindViolatedRowWord params wx
    if a.isEmpty then pair3 [true] wx wQ
    else
      let wCap := ellP_cap params
      if (ellAbsLeCapVecWord wCap wx).isEmpty || (ellAbsLeCapMatWord wCap wQ).isEmpty then
        pair3 [false] [] []
      else
        let wQa := ratMatVecWord wQ a
        let wq := ratDotWord a wQa
        if (ratLtWord (encodeRat 0) wq).isEmpty then
          pair3 [false] [] []
        else
          let qNum := intAbsNatWord (fst wq)
          let qDen := sndWord wq
          let scaled := fst (natDivModWord (natMulWord qNum (ellP_pow2Ks params)) qDen)
          let kNum := natSqrtWord scaled
          let ws := ratMakeWord (intOfNatWord (natAddWord kNum (encodeNat 1))) (ellP_Ks params)
          let wInv := ratDivWord (ellP_oneDp1 params) ws
          let wxNext := ellNextCenterWord params wx wQa wInv
          let wQNext := ellNextMatWord params wQ wQa wq
          if !(ellAbsLeCapVecWord wCap wxNext).isEmpty && !(ellAbsLeCapMatWord wCap wQNext).isEmpty then
            pair3 [] wxNext wQNext
          else
            pair3 [false] [] []

theorem polyTime_ellStepInner (kit : PolyTimeKit) {fp fstFn : Word → Word}
    (hp : TMPolyTime fp) (hst : TMPolyTime fstFn) :
    TMPolyTime (fun x => ellStepInner (fp x) (fstFn x)) := by
  have hstatus := polyTime_fst3 kit hst
  have hwx := polyTime_snd3 kit hst
  have hwQ := polyTime_thd3 kit hst
  have ha := polyTime_ellFindViolatedRow kit hp hwx
  have hwCap : TMPolyTime (fun x => ellP_cap (fp x)) := polyTime_thd4 kit (polyTime_thd4 kit hp)
  have hcapCheck := polyTime_or kit
    (kit.comp kit.isEmpty (polyTime_ellAbsLeCapVec kit hwCap hwx))
    (kit.comp kit.isEmpty (polyTime_ellAbsLeCapMat kit hwCap hwQ))
  have hwQa := polyTime_ratMatVec kit hwQ ha
  have hwq := polyTime_ratDot kit ha hwQa
  have hqPos := kit.comp kit.isEmpty (polyTime_ratLt kit (kit.const (encodeRat 0)) hwq)
  have hqNum := polyTime_intAbsNat kit (kit.comp kit.fst hwq)
  have hqDen := kit.comp kit.snd hwq
  have hpow2Ks : TMPolyTime (fun x => ellP_pow2Ks (fp x)) := polyTime_thd4 kit (polyTime_fst4 kit hp)
  have hKs : TMPolyTime (fun x => ellP_Ks (fp x)) := polyTime_fth4 kit (polyTime_fst4 kit hp)
  have hscaled := kit.comp kit.fst (polyTime_natDivMod kit (polyTime_natMul kit hqNum hpow2Ks) hqDen)
  have hkNum := polyTime_natSqrtWord kit hscaled
  have hws := polyTime_ratMake kit (polyTime_intOfNat kit (polyTime_natAdd kit hkNum (kit.const (encodeNat 1)))) hKs
  have honeDp1 : TMPolyTime (fun x => ellP_oneDp1 (fp x)) := polyTime_fth4 kit (polyTime_snd4 kit hp)
  have hwInv := polyTime_ratDiv kit honeDp1 hws
  have hwxN := polyTime_ellNextCenter kit hp hwx hwQa hwInv
  have hwQN := polyTime_ellNextMat kit hp hwQ hwQa hwq
  have hcapNext := polyTime_and kit (polyTime_ellAbsLeCapVec kit hwCap hwxN)
    (polyTime_ellAbsLeCapMat kit hwCap hwQN)
  have hbrNext : TMPolyTime (fun x =>
      let wx := snd3 (fstFn x); let wQ := thd3 (fstFn x)
      let a := ellFindViolatedRowWord (fp x) wx
      let wQa := ratMatVecWord wQ a; let wq := ratDotWord a wQa
      let qNum := intAbsNatWord (fst wq); let qDen := sndWord wq
      let scaled := fst (natDivModWord (natMulWord qNum (ellP_pow2Ks (fp x))) qDen)
      let ws := ratMakeWord (intOfNatWord (natAddWord (natSqrtWord scaled) (encodeNat 1))) (ellP_Ks (fp x))
      let wInv := ratDivWord (ellP_oneDp1 (fp x)) ws
      let wxNext := ellNextCenterWord (fp x) wx wQa wInv
      let wQNext := ellNextMatWord (fp x) wQ wQa wq
      if !(ellAbsLeCapVecWord (ellP_cap (fp x)) wxNext).isEmpty &&
         !(ellAbsLeCapMatWord (ellP_cap (fp x)) wQNext).isEmpty then
        pair3 [] wxNext wQNext
      else
        pair3 [false] [] []) := by
    refine tmpoly_congr (fun x => ?_)
      (kit.ite hcapNext (polyTime_pair3 kit (kit.const []) hwxN hwQN) (kit.const (pair3 [false] [] [])))
    simp only [not_isEmpty_ite_bool]
  have hbrQ : TMPolyTime (fun x =>
      let wx := snd3 (fstFn x); let wQ := thd3 (fstFn x)
      let a := ellFindViolatedRowWord (fp x) wx
      let wQa := ratMatVecWord wQ a; let wq := ratDotWord a wQa
      if (ratLtWord (encodeRat 0) wq).isEmpty then
        pair3 [false] [] []
      else
        let qNum := intAbsNatWord (fst wq); let qDen := sndWord wq
        let scaled := fst (natDivModWord (natMulWord qNum (ellP_pow2Ks (fp x))) qDen)
        let ws := ratMakeWord (intOfNatWord (natAddWord (natSqrtWord scaled) (encodeNat 1))) (ellP_Ks (fp x))
        let wInv := ratDivWord (ellP_oneDp1 (fp x)) ws
        let wxNext := ellNextCenterWord (fp x) wx wQa wInv
        let wQNext := ellNextMatWord (fp x) wQ wQa wq
        if !(ellAbsLeCapVecWord (ellP_cap (fp x)) wxNext).isEmpty &&
           !(ellAbsLeCapMatWord (ellP_cap (fp x)) wQNext).isEmpty then
          pair3 [] wxNext wQNext
        else
          pair3 [false] [] []) := by
    refine tmpoly_congr (fun x => ?_)
      (kit.ite hqPos (kit.const (pair3 [false] [] [])) hbrNext)
    simp only [not_isEmpty_ite_bool]
  have hbrCap : TMPolyTime (fun x =>
      let wx := snd3 (fstFn x); let wQ := thd3 (fstFn x)
      if (ellAbsLeCapVecWord (ellP_cap (fp x)) wx).isEmpty ||
         (ellAbsLeCapMatWord (ellP_cap (fp x)) wQ).isEmpty then
        pair3 [false] [] []
      else
        let a := ellFindViolatedRowWord (fp x) wx
        let wQa := ratMatVecWord wQ a; let wq := ratDotWord a wQa
        if (ratLtWord (encodeRat 0) wq).isEmpty then
          pair3 [false] [] []
        else
          let qNum := intAbsNatWord (fst wq); let qDen := sndWord wq
          let scaled := fst (natDivModWord (natMulWord qNum (ellP_pow2Ks (fp x))) qDen)
          let ws := ratMakeWord (intOfNatWord (natAddWord (natSqrtWord scaled) (encodeNat 1))) (ellP_Ks (fp x))
          let wInv := ratDivWord (ellP_oneDp1 (fp x)) ws
          let wxNext := ellNextCenterWord (fp x) wx wQa wInv
          let wQNext := ellNextMatWord (fp x) wQ wQa wq
          if !(ellAbsLeCapVecWord (ellP_cap (fp x)) wxNext).isEmpty &&
             !(ellAbsLeCapMatWord (ellP_cap (fp x)) wQNext).isEmpty then
            pair3 [] wxNext wQNext
          else
            pair3 [false] [] []) := by
    refine tmpoly_congr (fun x => ?_)
      (kit.ite hcapCheck (kit.const (pair3 [false] [] [])) hbrQ)
    simp only [not_isEmpty_ite_bool]
  have hbrA : TMPolyTime (fun x =>
      let wx := snd3 (fstFn x); let wQ := thd3 (fstFn x)
      let a := ellFindViolatedRowWord (fp x) wx
      if a.isEmpty then pair3 [true] wx wQ
      else
        if (ellAbsLeCapVecWord (ellP_cap (fp x)) wx).isEmpty ||
           (ellAbsLeCapMatWord (ellP_cap (fp x)) wQ).isEmpty then
          pair3 [false] [] []
        else
          let wQa := ratMatVecWord wQ a; let wq := ratDotWord a wQa
          if (ratLtWord (encodeRat 0) wq).isEmpty then
            pair3 [false] [] []
          else
            let qNum := intAbsNatWord (fst wq); let qDen := sndWord wq
            let scaled := fst (natDivModWord (natMulWord qNum (ellP_pow2Ks (fp x))) qDen)
            let ws := ratMakeWord (intOfNatWord (natAddWord (natSqrtWord scaled) (encodeNat 1))) (ellP_Ks (fp x))
            let wInv := ratDivWord (ellP_oneDp1 (fp x)) ws
            let wxNext := ellNextCenterWord (fp x) wx wQa wInv
            let wQNext := ellNextMatWord (fp x) wQ wQa wq
            if !(ellAbsLeCapVecWord (ellP_cap (fp x)) wxNext).isEmpty &&
               !(ellAbsLeCapMatWord (ellP_cap (fp x)) wQNext).isEmpty then
              pair3 [] wxNext wQNext
            else
              pair3 [false] [] []) := by
    refine tmpoly_congr (fun x => ?_)
      (kit.ite (kit.comp kit.isEmpty ha) (polyTime_pair3 kit (kit.const [true]) hwx hwQ) hbrCap)
    simp only [not_isEmpty_ite_bool]
  refine tmpoly_congr (fun x => ?_) (kit.ite hstatus hst hbrA)
  unfold ellStepInner
  simp only [not_isEmpty_ite_bool]

def ellStepOuter (s : Word) : Word :=
  pair (fst s) (ellStepInner (fst s) (sndWord s))

def isLPGe2Word (w : Word) : Word :=
  boolWord (!(isValidLPWord w).isEmpty && !(lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty &&
    (unaryLtWord [true] (fst4 w) == [true]) && !(snd4 w).isEmpty)

def ellLoopCntWord (w : Word) : Word :=
  if !(isLPGe2Word w).isEmpty then ellTmaxWord (snd4 w) (fst4 w) (unary w.length) else []

def ellLoopInitWord (w : Word) : Word :=
  if !(isLPGe2Word w).isEmpty then pair (ellParamsWord w) (ellInitStateWord w)
  else pair [] (pair3 [false] [] [])

def ellLoopFinalWord (w : Word) : Word :=
  let fin := (ellStepOuter^[ellTmax (snd4 w).length (fst4 w).length w.length]) (ellLoopInitWord w)
  boolWord (fst3 (sndWord fin) == [true])

def ratLPFeasibleWord (w : Word) : Word :=
  if (isValidLPWord w).isEmpty then []
  else if (lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty then []
  else if (snd4 w).isEmpty then [true]
  else if (fst4 w).isEmpty then [true]
  else if fst4 w == [true] then lpDimOneFeasibleWord (thd4 w) (fth4 w)
  else
    let fin := (ellStepOuter^[(ellLoopCntWord w).length]) (ellLoopInitWord w)
    boolWord (fst3 (sndWord fin) == [true])

theorem polyTime_ellStepOuter (kit : PolyTimeKit) : TMPolyTime ellStepOuter :=
  kit.pair_fun kit.fst (polyTime_ellStepInner kit kit.fst kit.snd)

theorem polyTime_isLPGe2 (kit : PolyTimeKit) : TMPolyTime isLPGe2Word := by
  have h1 := polyTime_isValidLP kit kit.id
  have h2 := polyTime_lpNoPosZeroRow kit (polyTime_thd4 kit kit.id) (polyTime_fth4 kit kit.id)
  have h3 := kit.wordEq (polyTime_unaryLt kit (kit.const [true]) (polyTime_fst4 kit kit.id))
    (kit.const [true])
  have h4 := kit.comp kit.isEmpty (polyTime_snd4 kit kit.id)
  have h12 := polyTime_and kit h1 h2
  have h123 := polyTime_and kit h12 h3
  refine tmpoly_congr (fun w => ?_) (polyTime_and kit h123 (polyTime_not kit h4))
  unfold isLPGe2Word
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases (isValidLPWord w).isEmpty <;>
    cases (lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty <;>
    cases (unaryLtWord [true] (fst4 w) == [true]) <;>
    cases (snd4 w).isEmpty <;> rfl

theorem polyTime_ellLoopCnt (kit : PolyTimeKit) : TMPolyTime ellLoopCntWord := by
  refine tmpoly_congr (fun w => ?_)
    (kit.ite (polyTime_isLPGe2 kit)
      (polyTime_ellTmax kit (polyTime_snd4 kit kit.id) (polyTime_fst4 kit kit.id) kit.unaryLen)
      (kit.const []))
  unfold ellLoopCntWord; rfl

theorem polyTime_ellLoopInit (kit : PolyTimeKit) : TMPolyTime ellLoopInitWord := by
  refine tmpoly_congr (fun w => ?_)
    (kit.ite (polyTime_isLPGe2 kit)
      (kit.pair_fun (polyTime_ellParams kit) (polyTime_ellInitState kit))
      (kit.const (pair [] (pair3 [false] [] []))))
  unfold ellLoopInitWord; rfl

private theorem length_encodeList_id_le_of_all_le {xs : List Word} {M : ℕ}
    (h : ∀ w ∈ xs, w.length ≤ M) :
    (encodeList id xs).length ≤ xs.length * (2 * M + 2) + 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy : y.length ≤ M := h y (by simp)
    have hys : (encodeList id ys).length ≤ ys.length * (2 * M + 2) + 1 :=
      ih (fun w hw => h w (by simp [hw]))
    simp only [encodeList_cons, id_eq, length_pair, List.length_cons]
    have : (ys.length + 1) * (2 * M + 2) + 1 = 2 * M + 2 + (ys.length * (2 * M + 2) + 1) := by ring
    omega

private theorem length_encodeFinVec_le {d M : ℕ} (x : Fin d → ℚ)
    (h : ∀ j, (encodeRat (x j)).length ≤ M) :
    (encodeFinVec encodeRat x).length ≤ d * (2 * M + 2) + 1 := by
  rw [encodeFinVec_eq_encodeList_id]
  have h1 := length_encodeList_id_le_of_all_le (xs := List.ofFn fun j : Fin d => encodeRat (x j)) (M := M)
    (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨j, rfl⟩ := hw; exact h j)
  simpa [List.length_ofFn] using h1

private theorem length_encodeFinMatrix_le {m d M : ℕ} (Q : Fin m → Fin d → ℚ)
    (h : ∀ i j, (encodeRat (Q i j)).length ≤ M) :
    (encodeFinMatrix encodeRat Q).length ≤ m * (2 * (d * (2 * M + 2) + 1) + 2) + 1 := by
  rw [encodeFinMatrix_eq_encodeList_id]
  have hrow : ∀ w ∈ List.ofFn (fun i : Fin m => encodeList id (List.ofFn fun j : Fin d => encodeRat (Q i j))),
      w.length ≤ d * (2 * M + 2) + 1 := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    rw [← encodeFinVec_eq_encodeList_id]
    exact length_encodeFinVec_le (Q i) (h i)
  have h1 := length_encodeList_id_le_of_all_le hrow
  simpa [List.length_ofFn] using h1

private theorem lp_listGetWord_encodeFinVec {n : ℕ} (v : Fin n → ℚ) (j : Fin n) :
    listGetWord (unary j.val) (encodeFinVec encodeRat v) = encodeRat (v j) := by
  rw [encodeFinVec_eq_encodeList_id, listGetWord_encodeList _ _ (by simp [j.isLt])]
  simp

private theorem lp_listGetWord_encodeFinMatrix {m n : ℕ} (M : Fin m → Fin n → ℚ) (i : Fin m) :
    listGetWord (unary i.val) (encodeFinMatrix encodeRat M) = encodeFinVec encodeRat (M i) := by
  rw [encodeFinMatrix_eq_encodeList_id, listGetWord_encodeList _ _ (by simp [i.isLt])]
  simp [encodeFinVec_eq_encodeList_id]

private theorem ofFnUnaryWithWord_encodeFinVec {α : Type} (enc : α → Word) (f : Word → Word)
    (n : ℕ) (x : Word) (g : Fin n → α)
    (hf : ∀ i : Fin n, f (pair x (unary i.val)) = enc (g i)) :
    ofFnUnaryWithWord f (unary n) x = encodeFinVec enc g := by
  rw [ofFnUnaryWithWord_eq, encodeFinVec_eq_encodeList_id]
  congr 1; apply List.ext_getElem <;> simp [hf]

private theorem lp_listFirstNonEmptyWord_ofFn {n : ℕ} (validElem : Word → Word)
    (f : Fin n → Word) (hf : ∀ i, (!(validElem (f i)).isEmpty) = true) :
    listFirstNonEmptyWord validElem (fun x => x) (encodeList id (List.ofFn f)) =
      ((List.ofFn f).find? (fun e => !e.isEmpty)).getD [] :=
  listFirstNonEmptyWord_encodeList validElem (fun x => x) _ (List.ofFn f) rfl
    (fun e he => by rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he; exact hf i)

theorem isLPGe2Word_iff (w : Word) :
    (!(isLPGe2Word w).isEmpty) = true ↔
      ∃ (m d : ℕ) (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ),
        w = encodeLP A c ∧ 2 ≤ d ∧ 1 ≤ m ∧
        (∀ i : Fin m, (∀ j : Fin d, A i j = 0) → c i ≤ 0) := by
  unfold isLPGe2Word
  rw [not_isEmpty_boolWord, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hv, hno⟩, hd⟩, hm⟩
    obtain ⟨m, d, A, c, rfl⟩ := (isValidLPWord_iff w).mp hv
    have hd' : 1 < d := by
      have h1 : unaryLtWord [true] (unary d) = boolWord (decide (1 < d)) := by
        simpa [show ([true] : Word) = unary 1 from rfl] using unaryLtWord_unary 1 d
      rw [encodeLP, fst4_pair4, h1] at hd
      by_cases hlt : 1 < d
      · exact hlt
      · simp [hlt] at hd
    have hm' : 1 ≤ m := by
      simp only [encodeLP, snd4_pair4] at hm
      cases m with
      | zero => simp [unary] at hm
      | succ _ => omega
    have hno' := (lpNoPosZeroRowWord_encode A c).mp (by simpa [encodeLP, thd4_pair4, fth4_pair4] using hno)
    exact ⟨m, d, A, c, rfl, hd', hm', hno'⟩
  · rintro ⟨m, d, A, c, rfl, hd, hm, hno⟩
    refine ⟨⟨⟨(isValidLPWord_iff _).mpr ⟨m, d, A, c, rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [encodeLP, thd4_pair4, fth4_pair4] using (lpNoPosZeroRowWord_encode A c).mpr hno
    · have h1 : unaryLtWord [true] (unary d) = boolWord (decide (1 < d)) := by
        simpa [show ([true] : Word) = unary 1 from rfl] using unaryLtWord_unary 1 d
      rw [encodeLP, fst4_pair4, h1, decide_eq_true (by omega : 1 < d)]; rfl
    · simp only [encodeLP, snd4_pair4]
      cases m with
      | zero => omega
      | succ _ => simp [unary]

private lemma pow2_pos_rat (k : ℕ) : (0 : ℚ) < ((2 ^ k : ℕ) : ℚ) := by
  exact_mod_cast Nat.pow_pos (by decide : 0 < 2)

lemma ellParamsWord_projections {m d : ℕ} (hd : 2 ≤ d) (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) :
    let w := encodeLP A c
    let L := w.length
    let p := ellParamsWord w
    let A_q : Fin m → Fin d → ℚ := fun i j => (A i j : ℚ)
    let eps : ℚ := ((2 ^ ellPeps m L : ℕ) : ℚ)⁻¹
    let cSubEps : Fin m → ℚ := fun i => (c i : ℚ) - eps
    let epsR : ℚ := ((2 ^ ellPround m d L : ℕ) : ℚ)⁻¹
    let deltaI : ℚ := (2 * (d : ℚ) + 1) * epsR +
      (1 + ((2 ^ ellPs d : ℕ) : ℚ)) * (d : ℚ) * epsR ^ 2
    ellP_A p = encodeFinMatrix encodeRat A_q ∧
    ellP_cSubEps p = encodeFinVec encodeRat cSubEps ∧
    ellP_pow2Ks p = encodeNat (2 ^ (2 * ellKsExp m d L)) ∧
    ellP_Ks p = encodeNat (2 ^ ellKsExp m d L) ∧
    ellP_pround p = unary (ellPround m d L) ∧
    ellP_alpha p = encodeRat ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)) ∧
    ellP_twoDp1 p = encodeRat (2 / ((d : ℚ) + 1)) ∧
    ellP_oneDp1 p = encodeRat (1 / ((d : ℚ) + 1)) ∧
    ellP_onePlus8Ds p = encodeRat (1 + 8 / ((2 ^ ellPs d : ℕ) : ℚ)) ∧
    ellP_deltaI p = encodeRat deltaI ∧
    ellP_cap p = encodeRat ((2 ^ ellMcap m d L : ℕ) : ℚ) ∧
    ellP_m p = unary m ∧
    ellP_d p = unary d := by
  intro w L p A_q eps cSubEps epsR deltaI
  have hwd : fst4 w = unary d := by simp [w, encodeLP]
  have hwm : snd4 w = unary m := by simp [w, encodeLP]
  have hwA : thd4 w = encodeFinMatrix encodeRat A_q := by simp [w, encodeLP, A_q]
  have hwc : fth4 w = encodeFinVec encodeRat (fun i => (c i : ℚ)) := by simp [w, encodeLP]
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  have hd2m1_ne : (d : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    nlinarith
  have hdp1_ne : (d : ℚ) + 1 ≠ 0 := by linarith
  have hpow2Pr_pos : 0 < 2 ^ ellPround m d L := Nat.pow_pos (by decide)
  have hpow2Ps_pos : 0 < 2 ^ ellPs d := Nat.pow_pos (by decide)
  have hpow2Peps_pos : 0 < 2 ^ ellPeps m L := Nat.pow_pos (by decide)
  have hdNat_eq : unaryToEncodeNatWord (unary d) = encodeNat d := unaryToEncodeNatWord_unary d
  have hdRat_eq : ratMakeWord (intOfNatWord (encodeNat d)) (encodeNat 1) = encodeRat (d : ℚ) := by
    rw [intOfNatWord_encodeNat, ratMakeWord_spec (d : ℤ) 1 (by decide)]
    simp
  have hd2Rat_eq : ratMulWord (encodeRat (d : ℚ)) (encodeRat (d : ℚ)) = encodeRat ((d : ℚ) ^ 2) := by
    rw [ratMulWord_encodeRat, sq]
  have hd2m1Rat_eq : ratSubWord (encodeRat ((d : ℚ) ^ 2)) (encodeRat 1) =
      encodeRat ((d : ℚ) ^ 2 - 1) := by
    rw [ratSubWord_encodeRat]
  have hdp1Rat_eq : ratAddWord (encodeRat (d : ℚ)) (encodeRat 1) = encodeRat ((d : ℚ) + 1) := by
    rw [ratAddWord_encodeRat]
  have hwAlpha_eq : ratDivWord (encodeRat ((d : ℚ) ^ 2)) (encodeRat ((d : ℚ) ^ 2 - 1)) =
      encodeRat ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)) := ratDivWord_encodeRat _ _
  have hwTwoDp1_eq : ratDivWord (encodeRat 2) (encodeRat ((d : ℚ) + 1)) =
      encodeRat (2 / ((d : ℚ) + 1)) := by
    rw [ratDivWord_encodeRat]
  have hwOneDp1_eq : ratDivWord (encodeRat 1) (encodeRat ((d : ℚ) + 1)) =
      encodeRat (1 / ((d : ℚ) + 1)) := by
    rw [ratDivWord_encodeRat]
  have hwPow2Ps_eq : pow2Word (ellPsWord (unary d)) = encodeNat (2 ^ ellPs d) := by
    rw [ellPsWord_unary, pow2Word_unary]
  have hwOnePlus8Ds_eq : ratAddWord (encodeRat 1) (ratMakeWord (encodeInt 8) (encodeNat (2 ^ ellPs d))) =
      encodeRat (1 + 8 / ((2 ^ ellPs d : ℕ) : ℚ)) := by
    rw [ratMakeWord_spec 8 (2 ^ ellPs d) hpow2Ps_pos, ratAddWord_encodeRat]
    rfl
  have hwPround_eq : ellProundWord (unary m) (unary d) (unary L) = unary (ellPround m d L) :=
    ellProundWord_unary m d L
  have hwEpsR_eq : ratMakeWord (encodeInt 1) (pow2Word (unary (ellPround m d L))) = encodeRat epsR := by
    rw [pow2Word_unary, ratMakeWord_spec 1 (2 ^ ellPround m d L) hpow2Pr_pos]
    dsimp only [epsR]; rw [Int.cast_one, one_div]
  have hwOnePlusPs_eq : ratAddWord (encodeRat 1)
      (ratMakeWord (intOfNatWord (encodeNat (2 ^ ellPs d))) (encodeNat 1)) =
      encodeRat (1 + ((2 ^ ellPs d : ℕ) : ℚ)) := by
    rw [intOfNatWord_encodeNat, ratMakeWord_spec _ 1 (by decide), ratAddWord_encodeRat,
      Int.cast_natCast, Nat.cast_one, div_one]
  have hwDeltaI_eq : ratAddWord (ratMulWord (ratAddWord (ratMulWord (encodeRat 2) (encodeRat (d : ℚ)))
        (encodeRat 1)) (encodeRat epsR))
      (ratMulWord (ratMulWord (encodeRat (1 + ((2 ^ ellPs d : ℕ) : ℚ))) (encodeRat (d : ℚ)))
        (ratMulWord (encodeRat epsR) (encodeRat epsR))) = encodeRat deltaI := by
    rw [ratMulWord_encodeRat, ratAddWord_encodeRat, ratMulWord_encodeRat,
      ratMulWord_encodeRat, ratMulWord_encodeRat, ratMulWord_encodeRat, ratAddWord_encodeRat]
    dsimp only [deltaI]
    rw [sq]
  have hwEps_eq : ratMakeWord (encodeInt 1) (pow2Word (ellPepsWord (unary m) (unary L))) =
      encodeRat eps := by
    rw [ellPepsWord_unary, pow2Word_unary, ratMakeWord_spec 1 (2 ^ ellPeps m L) hpow2Peps_pos]
    dsimp only [eps]; rw [Int.cast_one, one_div]
  have hwKs_eq : pow2Word (ellKsExpWord (unary m) (unary d) (unary L)) = encodeNat (2 ^ ellKsExp m d L) := by
    rw [ellKsExpWord_unary, pow2Word_unary]
  have hwPow2Ks_eq : pow2Word (ellKsExpWord (unary m) (unary d) (unary L) ++
      ellKsExpWord (unary m) (unary d) (unary L)) = encodeNat (2 ^ (2 * ellKsExp m d L)) := by
    rw [ellKsExpWord_unary, lp_unary_add, pow2Word_unary, show ellKsExp m d L + ellKsExp m d L = 2 * ellKsExp m d L by omega]
  have hwCap_eq : ratMakeWord (intOfNatWord (pow2Word (ellMcapWord (unary m) (unary d) (unary L)))) (encodeNat 1) =
      encodeRat ((2 ^ ellMcap m d L : ℕ) : ℚ) := by
    rw [ellMcapWord_unary, pow2Word_unary, intOfNatWord_encodeNat, ratMakeWord_spec _ 1 (by decide),
      Int.cast_natCast, Nat.cast_one, div_one]
  have hwcSubEps_eq : ofFnUnaryWithWord (fun q => ratSubWord (listGetWord (sndWord q) (fst (fst q))) (sndWord (fst q)))
      (unary m) (pair (encodeFinVec encodeRat (fun i => (c i : ℚ))) (encodeRat eps)) =
      encodeFinVec encodeRat cSubEps := by
    refine ofFnUnaryWithWord_encodeFinVec encodeRat _ m _ cSubEps fun i => ?_
    rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, lp_listGetWord_encodeFinVec, ratSubWord_encodeRat]
  have hp_eq : p = pair4 (pair4 (encodeFinMatrix encodeRat A_q) (encodeFinVec encodeRat cSubEps)
      (encodeNat (2 ^ (2 * ellKsExp m d L))) (encodeNat (2 ^ ellKsExp m d L)))
    (pair4 (unary (ellPround m d L)) (encodeRat ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)))
      (encodeRat (2 / ((d : ℚ) + 1))) (encodeRat (1 / ((d : ℚ) + 1))))
    (pair4 (encodeRat (1 + 8 / ((2 ^ ellPs d : ℕ) : ℚ))) (encodeRat deltaI)
      (encodeRat ((2 ^ ellMcap m d L : ℕ) : ℚ)) (unary m))
    (unary d) := by
    dsimp only [p]
    unfold ellParamsWord
    dsimp only
    rw [hwd, hwm, hwA, hwc, show unary w.length = unary L from rfl, hdNat_eq, hdRat_eq, hd2Rat_eq,
      hd2m1Rat_eq, hdp1Rat_eq, hwAlpha_eq, hwTwoDp1_eq, hwOneDp1_eq, hwPow2Ps_eq, hwOnePlus8Ds_eq,
      hwPround_eq, hwEpsR_eq, hwOnePlusPs_eq, hwDeltaI_eq, hwEps_eq, hwKs_eq, hwPow2Ks_eq, hwCap_eq,
      hwcSubEps_eq]
  rw [hp_eq]
  dsimp only [ellP_A, ellP_cSubEps, ellP_pow2Ks, ellP_Ks, ellP_pround, ellP_alpha, ellP_twoDp1,
    ellP_oneDp1, ellP_onePlus8Ds, ellP_deltaI, ellP_cap, ellP_m, ellP_d]
  simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, and_self]

lemma ellFindViolatedRowWord_encode {m d : ℕ} (hd : 2 ≤ d)
    (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) (x : Fin d → ℚ) :
    let w := encodeLP A c
    let L := w.length
    let A_q : Fin m → Fin d → ℚ := fun i j => (A i j : ℚ)
    let eps : ℚ := ((2 ^ ellPeps m L : ℕ) : ℚ)⁻¹
    (ellFindViolatedRowWord (ellParamsWord w) (encodeFinVec encodeRat x) = [] ∧
      ∀ i : Fin m, (c i : ℚ) - eps ≤ ∑ j, A_q i j * x j) ∨
    (∃ i0 : Fin m,
      ellFindViolatedRowWord (ellParamsWord w) (encodeFinVec encodeRat x) =
        encodeFinVec encodeRat (A_q i0) ∧
      ∑ j, A_q i0 j * x j < (c i0 : ℚ) - eps) := by
  intro w L A_q eps
  have hpar := ellParamsWord_projections hd A c
  dsimp only at hpar
  rcases hpar with ⟨hpA, hpc, _, _, _, _, _, _, _, _, _, hpm, _⟩
  let cSubEps : Fin m → ℚ := fun i => (c i : ℚ) - eps
  let axVec : Fin m → ℚ := fun i => ∑ j, A_q i j * x j
  have hAx : ratMatVecWord (ellP_A (ellParamsWord w)) (encodeFinVec encodeRat x) =
      encodeFinVec encodeRat axVec := by
    rw [hpA]
    exact ratMatVecWord_encode (Matrix.of A_q) x
  let candWord : Fin m → Word := fun i =>
    if (ratLeWord (encodeRat (cSubEps i)) (encodeRat (axVec i))).isEmpty then
      encodeFinVec encodeRat (A_q i)
    else []
  have hcands : ofFnUnaryWithWord
        (fun q =>
          let idx := sndWord q; let arg := fst q
          let ax := listGetWord idx (fst3 arg); let cs := listGetWord idx (snd3 arg)
          let row := listGetWord idx (thd3 arg)
          if (ratLeWord cs ax).isEmpty then row else [])
        (ellP_m (ellParamsWord w))
        (pair3 (ratMatVecWord (ellP_A (ellParamsWord w)) (encodeFinVec encodeRat x))
          (ellP_cSubEps (ellParamsWord w)) (ellP_A (ellParamsWord w))) =
      encodeList id (List.ofFn candWord) := by
    rw [hpm, hAx, hpc, hpA, ofFnUnaryWithWord_eq]
    refine congrArg (encodeList id) ?_
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, fst_pair, sndWord_pair,
        fst3_pair3, snd3_pair3, thd3_pair3, lp_listGetWord_encodeFinVec, lp_listGetWord_encodeFinMatrix]
      rfl
  have ha_eq : ellFindViolatedRowWord (ellParamsWord w) (encodeFinVec encodeRat x) =
      ((List.ofFn candWord).find? (fun e => !e.isEmpty)).getD [] := by
    unfold ellFindViolatedRowWord
    dsimp only
    rw [hcands]
    refine lp_listFirstNonEmptyWord_ofFn _ candWord fun i => ?_
    rw [not_isEmpty_boolWord, Bool.or_eq_true]
    dsimp only [candWord]
    split_ifs
    · right
      rw [encodeFinVec_eq_encodeList_id, isValidListWord_eq_true_iff]
      refine ⟨_, rfl, fun e he => ?_⟩
      rw [List.mem_ofFn] at he; obtain ⟨j, rfl⟩ := he
      exact (isValidRatWord_eq_true_iff _).mpr (by rw [decodeRat_encodeRat]; rfl)
    · left; rfl
  rw [ha_eq]
  cases hf : (List.ofFn candWord).find? (fun e => !e.isEmpty) with
  | none =>
    left
    refine ⟨rfl, fun i => ?_⟩
    have hnone := List.find?_eq_none.mp hf (candWord i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    dsimp only [candWord] at hnone
    by_cases hle : (ratLeWord (encodeRat (cSubEps i)) (encodeRat (axVec i))).isEmpty = true
    · rw [if_pos hle] at hnone
      have hne : (encodeFinVec encodeRat (A_q i)).isEmpty = false := by
        have hd_pos : 0 < d := by omega
        have hd_eq : d = (d - 1) + 1 := by omega
        rw [encodeFinVec_eq_encodeList_id]
        have hlist : (List.ofFn fun j : Fin d => encodeRat (A_q i j)) ≠ [] := by
          intro he
          have h0 := congrArg List.length he
          simp only [List.length_ofFn, List.length_nil] at h0
          omega
        cases hxs : (List.ofFn fun j : Fin d => encodeRat (A_q i j)) with
        | nil => exact absurd hxs hlist
        | cons y ys => rw [encodeList_cons]; exact List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
      simp [hne] at hnone
    · have hle' : (!(ratLeWord (encodeRat (cSubEps i)) (encodeRat (axVec i))).isEmpty) = true := by
        cases h' : (ratLeWord (encodeRat (cSubEps i)) (encodeRat (axVec i))).isEmpty
        · rfl
        · exact absurd h' hle
      rw [ratLeWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq] at hle'
      exact hle'
  | some e =>
    right
    have hmem := List.mem_of_find?_eq_some hf
    have hne : (!e.isEmpty) = true := List.find?_some (p := fun w : Word => !w.isEmpty) hf
    rw [List.mem_ofFn] at hmem
    obtain ⟨i0, rfl⟩ := hmem
    dsimp only [candWord] at hne ⊢
    by_cases hle : (ratLeWord (encodeRat (cSubEps i0)) (encodeRat (axVec i0))).isEmpty = true
    · rw [if_pos hle]
      refine ⟨i0, rfl, ?_⟩
      have hfalse : (!(ratLeWord (encodeRat (cSubEps i0)) (encodeRat (axVec i0))).isEmpty) = false := by
        simp [hle]
      rw [ratLeWord_encodeRat, not_isEmpty_boolWord] at hfalse
      rw [decide_eq_false_iff_not, not_le] at hfalse
      exact hfalse
    · rw [if_neg hle] at hne
      simp at hne

lemma ellStepOuter_eq (s : Word) :
    ellStepOuter s = pair (fst s) (ellStepInner (fst s) (sndWord s)) := rfl

private theorem ellStepOuter_invariant (w : Word) :
    ∀ t : ℕ, t ≤ (ellLoopCntWord w).length →
      if !(isLPGe2Word w).isEmpty then
        ∃ (m d : ℕ) (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ), w = encodeLP A c ∧ 2 ≤ d ∧ 1 ≤ m ∧
          let st := sndWord ((ellStepOuter^[t]) (ellLoopInitWord w))
          (fst ((ellStepOuter^[t]) (ellLoopInitWord w)) = ellParamsWord w) ∧
          (st = pair3 [false] [] [] ∨
           ∃ (b : Bool) (x : Fin d → ℚ) (Q : Matrix (Fin d) (Fin d) ℚ),
             st = pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q) ∧
             (∀ j, (encodeRat (x j)).length ≤ 3 * (ellMcap m d w.length + ellPround m d w.length + 2) + 7) ∧
             (∀ i j, (encodeRat (Q i j)).length ≤ 3 * (ellMcap m d w.length + ellPround m d w.length + 2) + 7))
      else
        (ellStepOuter^[t]) (ellLoopInitWord w) = pair [] (pair3 [false] [] []) := by
  intro t ht
  by_cases hge : (!(isLPGe2Word w).isEmpty) = true
  · rw [if_pos hge]
    obtain ⟨m, d, A, c, hw_eq, hd, hm, hno⟩ := (isLPGe2Word_iff w).mp hge
    subst hw_eq
    set L := (encodeLP A c).length
    refine ⟨m, d, A, c, rfl, hd, hm, ?_⟩
    have hpar := ellParamsWord_projections hd A c
    dsimp only at hpar
    rcases hpar with ⟨hpA, hpc, hppow, hpKs, hppr, hpalpha, hp2dp1, hp1dp1, hp1p8, hpdelta, hpcap, hpm, hpd⟩
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, ellLoopInitWord, if_pos hge, fst_pair, sndWord_pair]
      refine ⟨trivial, Or.inr ?_⟩
      let Rsq : ℚ := ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℚ)
      let Q0 : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j : Fin d => if i = j then Rsq else 0
      refine ⟨false, (fun _ : Fin d => (0 : ℚ)), Q0, ?_, ?_, ?_⟩
      · unfold ellInitStateWord
        dsimp only
        rw [show fst4 (encodeLP A c) = unary d from by simp [encodeLP],
          show unary (encodeLP A c).length = unary L from rfl,
          ellW0Word_unary,
          show ([true, true] : Word) = unary 2 from rfl]
        simp only [lp_unary_add]
        rw [pow2Word_unary, intOfNatWord_encodeNat, ratMakeWord_spec _ 1 (by decide)]
        have hpow_eq : (((2 ^ (2 + d + ellW0 d L + ellW0 d L) : ℕ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = Rsq := by
          simp [Rsq, show 2 + d + ellW0 d L + ellW0 d L = 2 + d + 2 * ellW0 d L by omega]
        rw [hpow_eq, ofFnUnaryWord_eq, encodeFinVec_eq_encodeList_id]
        have hx0_eq : encodeList id ((List.finRange d).map (fun _ : Fin d => encodeRat 0)) =
            encodeList id (List.ofFn fun _ : Fin d => encodeRat (0 : ℚ)) := by
          refine congrArg (encodeList id) ?_
          apply List.ext_getElem
          · simp
          · intro i _ _; simp
        have hQ0_eq : ofFnUnaryWithWord
              (fun p => ofFnUnaryWithWord (fun q => if sndWord (fst q) == sndWord q then fst (fst q) else encodeRat 0)
                (sndWord (fst p)) (pair (fst (fst p)) (sndWord p)))
              (unary d) (pair (encodeRat Rsq) (unary d)) =
            encodeFinMatrix encodeRat Q0 := by
          rw [ofFnUnaryWithWord_eq]
          conv_rhs => rw [encodeFinMatrix_eq_encodeList_id]
          refine congrArg (encodeList id) ?_
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.val_cast,
              fst_pair, sndWord_pair]
            rw [← encodeFinVec_eq_encodeList_id]
            have hi' : i < d := by rw [List.length_map, List.length_finRange] at hi1; exact hi1
            refine ofFnUnaryWithWord_encodeFinVec encodeRat _ d _ (Q0 ⟨i, hi'⟩) fun j => ?_
            simp only [fst_pair, sndWord_pair, Q0, Matrix.of_apply]
            have hbeq : (unary i == unary j.val) = decide ((⟨i, hi'⟩ : Fin d) = j) := by
              by_cases hij : (⟨i, hi'⟩ : Fin d) = j
              · have : i = j.val := congrArg Fin.val hij
                subst this; simp [Fin.ext_iff]
              · have hne : unary i ≠ unary j.val := fun he =>
                  hij (Fin.ext (by simpa [unary] using congrArg List.length he))
                simp [beq_eq_false_iff_ne.mpr hne, hij]
            rw [hbeq]
            by_cases hij : (⟨i, hi'⟩ : Fin d) = j
            · rw [decide_eq_true hij, if_pos rfl, if_pos hij]
            · rw [decide_eq_false hij, if_neg (by decide), if_neg hij]
        rw [hx0_eq, ← encodeFinVec_eq_encodeList_id, hQ0_eq]
        rfl
      · intro j
        exact (by decide : (encodeRat 0).length ≤ 7).trans (by omega)
      · intro i j
        dsimp only [Q0, Matrix.of_apply]
        by_cases hij : i = j
        · rw [if_pos hij]
          have hpow_le : 2 ^ (2 + d + 2 * ellW0 d L) ≤ 2 ^ (ellMcap m d L + ellPround m d L + 2) := by
            apply Nat.pow_le_pow_right (by decide)
            unfold ellMcap; omega
          have h1_le : 1 ≤ 2 ^ (ellMcap m d L + ellPround m d L + 2) := Nat.pow_pos (by decide)
          exact Decision.length_encodeRat_le_of_le (z := (2 ^ (2 + d + 2 * ellW0 d L) : ℕ)) (d := 1)
            (by decide) (by dsimp only [Rsq]; rw [Int.cast_natCast, Int.cast_one, div_one])
            (by simpa using hpow_le) (by simpa using h1_le)
        · rw [if_neg hij]
          exact (by decide : (encodeRat 0).length ≤ 7).trans (by omega)
    | succ t ih =>
      obtain ⟨hfst, hinv⟩ := ih (Nat.le_of_succ_le ht)
      rw [Function.iterate_succ_apply', ellStepOuter_eq, hfst, fst_pair, sndWord_pair]
      refine ⟨rfl, ?_⟩
      rcases hinv with hfail | ⟨b, x, Q, hst_eq, hx_len, hQ_len⟩
      · left; rw [hfail]; unfold ellStepInner; rw [fst3_pair3]; rfl
      · rw [hst_eq]
        unfold ellStepInner
        dsimp only
        rw [fst3_pair3, snd3_pair3, thd3_pair3]
        cases b
        · rw [boolWord_false, List.isEmpty_nil, Bool.not_true, if_neg (by decide)]
          let A_q : Fin m → Fin d → ℚ := fun i j => (A i j : ℚ)
          rcases ellFindViolatedRowWord_encode hd A c x with ⟨ha_nil, _⟩ | ⟨i0, ha_row, _⟩
          · rw [ha_nil, List.isEmpty_nil, if_pos rfl]
            exact Or.inr ⟨true, x, Q, rfl, hx_len, hQ_len⟩
          · rw [ha_row]
            have ha_ne : (encodeFinVec encodeRat (A_q i0)).isEmpty = false := by
              rw [encodeFinVec_eq_encodeList_id]
              have hlist : (List.ofFn fun j : Fin d => encodeRat (A_q i0 j)) ≠ [] := by
                intro he
                have h0 := congrArg List.length he
                simp only [List.length_ofFn, List.length_nil] at h0
                omega
              cases hxs : (List.ofFn fun j : Fin d => encodeRat (A_q i0 j)) with
              | nil => exact absurd hxs hlist
              | cons y ys => rw [encodeList_cons]; exact List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
            have ha_not_emp : ¬ (encodeFinVec encodeRat (A_q i0)).isEmpty = true := by simp [ha_ne]
            rw [if_neg ha_not_emp]
            by_cases hcap1 :
                ((ellAbsLeCapVecWord (ellP_cap (ellParamsWord (encodeLP A c))) (encodeFinVec encodeRat x)).isEmpty ||
                 (ellAbsLeCapMatWord (ellP_cap (ellParamsWord (encodeLP A c))) (encodeFinMatrix encodeRat Q)).isEmpty) = true
            · rw [if_pos hcap1]
              exact Or.inl rfl
            · rw [if_neg hcap1]
              have hwQa : ratMatVecWord (encodeFinMatrix encodeRat Q) (encodeFinVec encodeRat (A_q i0)) =
                  encodeFinVec encodeRat (fun i => ∑ j, Q i j * A_q i0 j) := by
                rw [ratMatVecWord_encode Q (A_q i0)]; rfl
              let Qa : Fin d → ℚ := fun i => ∑ j, Q i j * A_q i0 j
              let qval : ℚ := ∑ i, A_q i0 i * Qa i
              have hwq : ratDotWord (encodeFinVec encodeRat (A_q i0)) (encodeFinVec encodeRat Qa) =
                  encodeRat qval := by
                rw [ratDotWord_encodeFinVec]
              rw [hwQa, hwq]
              by_cases hqpos : (ratLtWord (encodeRat 0) (encodeRat qval)).isEmpty = true
              · rw [if_pos hqpos]
                exact Or.inl rfl
              · rw [if_neg hqpos]
                set qNum := intAbsNatWord (fst (encodeRat qval))
                set qDen := sndWord (encodeRat qval)
                set scaled := fst (natDivModWord (natMulWord qNum (ellP_pow2Ks (ellParamsWord (encodeLP A c)))) qDen)
                set kNum := natSqrtWord scaled
                set ws := ratMakeWord (intOfNatWord (natAddWord kNum (encodeNat 1)))
                  (ellP_Ks (ellParamsWord (encodeLP A c)))
                set wInv := ratDivWord (ellP_oneDp1 (ellParamsWord (encodeLP A c))) ws
                have hws_ex : ∃ invVal : ℚ, wInv = encodeRat invVal := by
                  have hqNum_ex : ∃ n1 : ℕ, qNum = encodeNat n1 :=
                    ⟨qval.num.natAbs, by simp [qNum, encodeRat, intAbsNatWord_encodeInt]⟩
                  have hqDen_ex : ∃ n2 : ℕ, qDen = encodeNat n2 :=
                    ⟨qval.den, by simp [qDen, encodeRat]⟩
                  obtain ⟨n1, hn1⟩ := hqNum_ex
                  obtain ⟨n2, hn2⟩ := hqDen_ex
                  have hscaled_ex : ∃ n3 : ℕ, scaled = encodeNat n3 :=
                    ⟨n1 * 2 ^ (2 * ellKsExp m d L) / n2, by
                      dsimp only [scaled]
                      rw [hn1, hn2, hppow, natMulWord_encodeNat, natDivModWord_encodeNat, fst_pair]⟩
                  obtain ⟨n3, hn3⟩ := hscaled_ex
                  have hk_ex : ∃ n4 : ℕ, kNum = encodeNat n4 :=
                    ⟨Nat.sqrt n3, by dsimp only [kNum]; rw [hn3, natSqrtWord_encodeNat]⟩
                  obtain ⟨n4, hn4⟩ := hk_ex
                  have hws' : ws = encodeRat (((n4 + 1 : ℕ) : ℚ) / ((2 ^ ellKsExp m d L : ℕ) : ℚ)) := by
                    dsimp only [ws]
                    rw [hn4, hpKs, natAddWord_encodeNat, intOfNatWord_encodeNat,
                      ratMakeWord_spec ((n4 + 1 : ℕ) : ℤ) (2 ^ ellKsExp m d L) (Nat.pow_pos (by decide)),
                      Int.cast_natCast]
                  refine ⟨(1 / ((d : ℚ) + 1)) / (((n4 + 1 : ℕ) : ℚ) / ((2 ^ ellKsExp m d L : ℕ) : ℚ)), ?_⟩
                  dsimp only [wInv]
                  rw [hp1dp1, hws', ratDivWord_encodeRat]
                obtain ⟨invVal, hinv_eq⟩ := hws_ex
                let xNext : Fin d → ℚ := fun j => roundRat (ellPround m d L) (x j + Qa j * invVal)
                have hxN_eq : ellNextCenterWord (ellParamsWord (encodeLP A c)) (encodeFinVec encodeRat x)
                      (encodeFinVec encodeRat Qa) wInv = encodeFinVec encodeRat xNext := by
                  unfold ellNextCenterWord
                  rw [hpd, hppr, hinv_eq]
                  refine ofFnUnaryWithWord_encodeFinVec encodeRat _ d _ xNext fun j => ?_
                  dsimp only
                  rw [fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
                    lp_listGetWord_encodeFinVec, lp_listGetWord_encodeFinVec,
                    ratMulWord_encodeRat, ratAddWord_encodeRat, roundRatWord_encodeRat]
                let alpha := (d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)
                let twoDp1 := 2 / ((d : ℚ) + 1)
                let onePlus := 1 + 8 / ((2 ^ ellPs d : ℕ) : ℚ)
                let epsR := ((2 ^ ellPround m d L : ℕ) : ℚ)⁻¹
                let deltaI := (2 * (d : ℚ) + 1) * epsR + (1 + ((2 ^ ellPs d : ℕ) : ℚ)) * (d : ℚ) * epsR ^ 2
                let QNext : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j =>
                  roundRat (ellPround m d L)
                    (onePlus * (alpha * (Q i j - (twoDp1 / qval) * (Qa i * Qa j))) +
                      if i = j then deltaI else 0)
                have hQN_eq : ellNextMatWord (ellParamsWord (encodeLP A c)) (encodeFinMatrix encodeRat Q)
                      (encodeFinVec encodeRat Qa) (encodeRat qval) = encodeFinMatrix encodeRat QNext := by
                  unfold ellNextMatWord
                  rw [hpd, hp2dp1, hppr, hpalpha, hp1p8, hpdelta, ratDivWord_encodeRat]
                  rw [ofFnUnaryWithWord_eq]
                  conv_rhs => rw [encodeFinMatrix_eq_encodeList_id]
                  refine congrArg (encodeList id) ?_
                  apply List.ext_getElem
                  · rw [List.length_map, List.length_finRange, List.length_ofFn]
                  · intro i hi1 hi2
                    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.val_cast,
                      fst_pair, sndWord_pair]
                    rw [← encodeFinVec_eq_encodeList_id]
                    have hi' : i < d := by rw [List.length_map, List.length_finRange] at hi1; exact hi1
                    refine ofFnUnaryWithWord_encodeFinVec encodeRat _ d _ (QNext ⟨i, hi'⟩) fun j => ?_
                    unfold ellMatCellWord
                    dsimp only
                    rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4,
                      fth4_pair4, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
                      lp_listGetWord_encodeFinMatrix Q ⟨i, hi'⟩,
                      lp_listGetWord_encodeFinVec (Q ⟨i, hi'⟩) j,
                      lp_listGetWord_encodeFinVec Qa ⟨i, hi'⟩,
                      lp_listGetWord_encodeFinVec Qa j]
                    have hbeq : (unary i == unary j.val) = decide ((⟨i, hi'⟩ : Fin d) = j) := by
                      by_cases hij : (⟨i, hi'⟩ : Fin d) = j
                      · have : i = j.val := congrArg Fin.val hij
                        subst this; simp [Fin.ext_iff]
                      · have hne : unary i ≠ unary j.val := fun he =>
                          hij (Fin.ext (by simpa [unary] using congrArg List.length he))
                        simp [beq_eq_false_iff_ne.mpr hne, hij]
                    rw [hbeq]
                    simp only [ratMulWord_encodeRat, ratSubWord_encodeRat]
                    by_cases hij : (⟨i, hi'⟩ : Fin d) = j
                    · rw [decide_eq_true hij, if_pos rfl, ratAddWord_encodeRat, roundRatWord_encodeRat]
                      refine congrArg encodeRat ?_
                      dsimp only [QNext, Matrix.of_apply]
                      rw [if_pos hij]
                    · rw [decide_eq_false hij, if_neg (by decide), ratAddWord_encodeRat, roundRatWord_encodeRat]
                      refine congrArg encodeRat ?_
                      dsimp only [QNext, Matrix.of_apply]
                      rw [if_neg hij]
                rw [hxN_eq, hQN_eq]
                by_cases hcap2 :
                    (!(ellAbsLeCapVecWord (ellP_cap (ellParamsWord (encodeLP A c))) (encodeFinVec encodeRat xNext)).isEmpty &&
                     !(ellAbsLeCapMatWord (ellP_cap (ellParamsWord (encodeLP A c))) (encodeFinMatrix encodeRat QNext)).isEmpty) = true
                · rw [if_pos hcap2]
                  right
                  rw [hpcap] at hcap2
                  simp only [Bool.and_eq_true] at hcap2
                  have hcapx := (ellAbsLeCapVecWord_encode ((2 ^ ellMcap m d L : ℕ) : ℚ) xNext).mp hcap2.1
                  have hcapQ := (ellAbsLeCapMatWord_encode ((2 ^ ellMcap m d L : ℕ) : ℚ) QNext).mp hcap2.2
                  have h2eq : ((2 ^ ellMcap m d L : ℕ) : ℚ) = (2 : ℚ) ^ ellMcap m d L := by push_cast; rfl
                  refine ⟨false, xNext, QNext, rfl, fun j => ?_, fun i j => ?_⟩
                  · exact length_encodeRat_roundRat_of_abs_le (p := ellPround m d L) (M := ellMcap m d L)
                      (h2eq ▸ hcapx j)
                  · dsimp only [QNext, Matrix.of_apply]
                    exact length_encodeRat_roundRat_of_abs_le (p := ellPround m d L) (M := ellMcap m d L)
                      (h2eq ▸ hcapQ i j)
                · rw [if_neg hcap2]
                  exact Or.inl rfl
        · rw [boolWord_true, List.isEmpty_cons, Bool.not_false, if_pos rfl]
          exact Or.inr ⟨true, x, Q, rfl, hx_len, hQ_len⟩
  · rw [if_neg hge]
    induction t with
    | zero => simp [ellLoopInitWord, hge]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      unfold ellStepOuter ellStepInner
      rw [fst_pair, sndWord_pair, fst3_pair3]
      rfl

theorem polyTime_ratLPFeasibleWord (kit : PolyTimeKit) : TMPolyTime ratLPFeasibleWord := by
  have hval := polyTime_isValidLP kit kit.id
  have hno := polyTime_lpNoPosZeroRow kit (polyTime_thd4 kit kit.id) (polyTime_fth4 kit kit.id)
  have hsndEmpty := kit.comp kit.isEmpty (polyTime_snd4 kit kit.id)
  have hfstEmpty := kit.comp kit.isEmpty (polyTime_fst4 kit kit.id)
  have hfstOne := kit.wordEq (polyTime_fst4 kit kit.id) (kit.const [true])
  have hdim1 := polyTime_lpDimOneFeasible kit (polyTime_thd4 kit kit.id) (polyTime_fth4 kit kit.id)
  have hcnt : TMPolyTime (fun w => unary (ellLoopCntWord w).length) := by
    refine tmpoly_congr (fun w => ?_) (polyTime_ellLoopCnt kit)
    unfold ellLoopCntWord
    by_cases hge : (!(isLPGe2Word w).isEmpty) = true
    · rw [if_pos hge]
      obtain ⟨m, d, A, c, rfl, _, _, _⟩ := (isLPGe2Word_iff w).mp hge
      simp only [encodeLP, fst4_pair4, snd4_pair4, ellTmaxWord_unary, length_unary]
    · rw [if_neg hge]; rfl
  obtain ⟨cp, kp, hbp⟩ := tmpoly_length_bound (polyTime_ellParams kit)
  obtain ⟨cm, km, hbm⟩ := tmpoly_length_bound (polyTime_ellMcap kit
    (polyTime_snd4 kit kit.id) (polyTime_fst4 kit kit.id) kit.unaryLen)
  obtain ⟨cr, kr, hbr⟩ := tmpoly_length_bound (polyTime_ellPround kit
    (polyTime_snd4 kit kit.id) (polyTime_fst4 kit kit.id) kit.unaryLen)
  let Mbound : ℕ → ℕ := fun L => 3 * (_root_.Complexity.powerBound cm km L + _root_.Complexity.powerBound cr kr L + 2) + 7
  let B : ℕ → ℕ := fun L =>
    2 * _root_.Complexity.powerBound cp kp L + 2 +
      (2 * 1 + 2 + (2 * (L * (2 * Mbound L + 2) + 1) + 2 + (L * (2 * (L * (2 * Mbound L + 2) + 1) + 2) + 1))) + 30
  have hM_poly : TMPolyBound Mbound :=
    polyBound_add (polyBound_constMul 3 (polyBound_add (polyBound_add (polyBound_power cm km) (polyBound_power cr kr)) (polyBound_const 2))) (polyBound_const 7)
  have hV_poly : TMPolyBound (fun L => L * (2 * Mbound L + 2) + 1) :=
    polyBound_add (polyBound_mul _root_.Complexity.PolynomialBound.identity
      (polyBound_add (polyBound_constMul 2 hM_poly) (polyBound_const 2))) (polyBound_const 1)
  have hQ_poly : TMPolyBound (fun L => L * (2 * (L * (2 * Mbound L + 2) + 1) + 2) + 1) :=
    polyBound_add (polyBound_mul _root_.Complexity.PolynomialBound.identity
      (polyBound_add (polyBound_constMul 2 hV_poly) (polyBound_const 2))) (polyBound_const 1)
  have hB : TMPolyBound B := by
    refine polyBound_add (polyBound_add (polyBound_add (polyBound_constMul 2 (polyBound_power cp kp)) (polyBound_const 2))
      (polyBound_add (polyBound_const 4) (polyBound_add (polyBound_add (polyBound_constMul 2 hV_poly) (polyBound_const 2)) hQ_poly)))
      (polyBound_const 30)
  have hloop : TMPolyTime (fun w => (ellStepOuter^[(ellLoopCntWord w).length]) (ellLoopInitWord w)) := by
    refine kit.boundedLoop (polyTime_ellLoopInit kit) (polyTime_ellStepOuter kit) hcnt hB ?_
    intro w i hi
    have hinv := ellStepOuter_invariant w i hi
    by_cases hge : (!(isLPGe2Word w).isEmpty) = true
    · rw [if_pos hge] at hinv
      obtain ⟨m, d, A, c, hw_eq, hd, hm, hfst, hst⟩ := hinv
      have hlen_pair : ((ellStepOuter^[i]) (ellLoopInitWord w)).length =
          2 * (fst ((ellStepOuter^[i]) (ellLoopInitWord w))).length + 2 +
            (sndWord ((ellStepOuter^[i]) (ellLoopInitWord w))).length := by
        have h1 := ((ellStepOuter^[i]) (ellLoopInitWord w)).length
        have hsp : ∃ a b, (ellStepOuter^[i]) (ellLoopInitWord w) = pair a b := by
          cases i with
          | zero => simp [ellLoopInitWord, hge]
          | succ i => rw [Function.iterate_succ_apply']; exact ⟨_, _, rfl⟩
        obtain ⟨a, b, hab⟩ := hsp
        rw [hab, fst_pair, sndWord_pair, length_pair]
      rw [hlen_pair, hfst]
      have hpar_le : (ellParamsWord w).length ≤ _root_.Complexity.powerBound cp kp w.length := hbp w
      have hw_bnd := encodeLP_bounds A c
      rw [← hw_eq] at hw_bnd
      have hd_le : d ≤ w.length := hw_bnd.1
      have hm_le : m ≤ w.length := hw_bnd.2.1
      have hmcap_le : ellMcap m d w.length ≤ _root_.Complexity.powerBound cm km w.length := by
        have h1 := hbm w
        have h2 : ellMcapWord (snd4 w) (fst4 w) (unary w.length) = unary (ellMcap m d w.length) := by
          rw [hw_eq]
          simp only [encodeLP, fst4_pair4, snd4_pair4, ellMcapWord_unary]
        rw [h2, length_unary] at h1
        exact h1
      have hpround_le : ellPround m d w.length ≤ _root_.Complexity.powerBound cr kr w.length := by
        have h1 := hbr w
        have h2 : ellProundWord (snd4 w) (fst4 w) (unary w.length) = unary (ellPround m d w.length) := by
          rw [hw_eq]
          simp only [encodeLP, fst4_pair4, snd4_pair4, ellProundWord_unary]
        rw [h2, length_unary] at h1
        exact h1
      rcases hst with hfail | ⟨b, x, Q, hst_eq, hx_len, hQ_len⟩
      · rw [hfail]
        have hfl : (pair3 [false] [] []).length ≤ 30 := by decide
        have h0 : 0 ≤ 2 * (w.length * (2 * Mbound w.length + 2) + 1) + 2 +
            (w.length * (2 * (w.length * (2 * Mbound w.length + 2) + 1) + 2) + 1) := Nat.zero_le _
        dsimp only [B]; omega
      · rw [hst_eq]
        have hx_M : ∀ j, (encodeRat (x j)).length ≤ Mbound w.length := fun j =>
          (hx_len j).trans (by dsimp only [Mbound]; omega)
        have hQ_M : ∀ i j, (encodeRat (Q i j)).length ≤ Mbound w.length := fun i j =>
          (hQ_len i j).trans (by dsimp only [Mbound]; omega)
        have hlen_x : (encodeFinVec encodeRat x).length ≤ w.length * (2 * Mbound w.length + 2) + 1 :=
          (length_encodeFinVec_le x hx_M).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd_le) 1)
        have hlen_Q : (encodeFinMatrix encodeRat Q).length ≤
            w.length * (2 * (w.length * (2 * Mbound w.length + 2) + 1) + 2) + 1 := by
          have h1 := length_encodeFinMatrix_le Q hQ_M
          have h2 : d * (2 * Mbound w.length + 2) + 1 ≤ w.length * (2 * Mbound w.length + 2) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hd_le) 1
          have h3 : 2 * (d * (2 * Mbound w.length + 2) + 1) + 2 ≤
              2 * (w.length * (2 * Mbound w.length + 2) + 1) + 2 := by omega
          exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul hd_le h3) 1)
        have hlen_b : (boolWord b).length ≤ 1 := length_boolWord_le b
        have hlen_p3 : (pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q)).length =
            2 * (boolWord b).length + 2 +
              (2 * (encodeFinVec encodeRat x).length + 2 + (encodeFinMatrix encodeRat Q).length) := by
          simp [pair3, length_pair]
        rw [hlen_p3]
        dsimp only [B]
        omega
    · rw [if_neg hge] at hinv
      rw [hinv]
      have hfl : (pair [] (pair3 [false] [] [])).length ≤ 30 := by decide
      dsimp only [B]; omega
  have hfin : TMPolyTime (fun w => boolWord (fst3 (sndWord ((ellStepOuter^[(ellLoopCntWord w).length]) (ellLoopInitWord w))) == [true])) := by
    have heq := kit.wordEq (polyTime_fst3 kit (kit.comp kit.snd hloop)) (kit.const [true])
    refine tmpoly_congr (fun w => ?_) heq
    cases fst3 (sndWord ((ellStepOuter^[(ellLoopCntWord w).length]) (ellLoopInitWord w))) == [true] <;> rfl
  have h_br4 := kit.ite hfstOne hdim1 hfin
  have h_br3 := kit.ite hfstEmpty (kit.const [true]) h_br4
  have h_br2 := kit.ite hsndEmpty (kit.const [true]) h_br3
  have h_br1 := kit.ite (kit.comp kit.isEmpty hno) (kit.const []) h_br2
  have h_br0 := kit.ite (kit.comp kit.isEmpty hval) (kit.const []) h_br1
  refine tmpoly_congr (fun w => ?_) h_br0
  unfold ratLPFeasibleWord
  simp only [not_isEmpty_ite_bool]

lemma ellInitStateWord_encode {m d : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) :
    let L := (encodeLP A c).length
    let Rsq : ℚ := ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℚ)
    ellInitStateWord (encodeLP A c) =
      pair3 [] (encodeFinVec encodeRat (fun _ : Fin d => (0 : ℚ)))
        (encodeFinMatrix encodeRat (Matrix.of fun i j : Fin d => if i = j then Rsq else 0)) := by
  intro L Rsq
  let Q0 : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j : Fin d => if i = j then Rsq else 0
  unfold ellInitStateWord
  dsimp only
  rw [show fst4 (encodeLP A c) = unary d from by simp [encodeLP],
    show unary (encodeLP A c).length = unary L from rfl,
    ellW0Word_unary, show ([true, true] : Word) = unary 2 from rfl]
  simp only [lp_unary_add]
  rw [pow2Word_unary, intOfNatWord_encodeNat, ratMakeWord_spec _ 1 (by decide)]
  have hpow_eq : (((2 ^ (2 + d + ellW0 d L + ellW0 d L) : ℕ) : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = Rsq := by
    simp [Rsq, show 2 + d + ellW0 d L + ellW0 d L = 2 + d + 2 * ellW0 d L by omega]
  rw [hpow_eq, ofFnUnaryWord_eq, encodeFinVec_eq_encodeList_id]
  have hx0_eq : encodeList id ((List.finRange d).map (fun _ : Fin d => encodeRat 0)) =
      encodeList id (List.ofFn fun _ : Fin d => encodeRat (0 : ℚ)) := by
    refine congrArg (encodeList id) ?_
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  have hQ0_eq : ofFnUnaryWithWord
        (fun p => ofFnUnaryWithWord (fun q => if sndWord (fst q) == sndWord q then fst (fst q) else encodeRat 0)
          (sndWord (fst p)) (pair (fst (fst p)) (sndWord p)))
        (unary d) (pair (encodeRat Rsq) (unary d)) =
      encodeFinMatrix encodeRat Q0 := by
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_encodeList_id]
    refine congrArg (encodeList id) ?_
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.val_cast,
        fst_pair, sndWord_pair]
      rw [← encodeFinVec_eq_encodeList_id]
      have hi' : i < d := by rw [List.length_map, List.length_finRange] at hi1; exact hi1
      refine ofFnUnaryWithWord_encodeFinVec encodeRat _ d _ (Q0 ⟨i, hi'⟩) fun j => ?_
      simp only [fst_pair, sndWord_pair, Q0, Matrix.of_apply]
      have hbeq : (unary i == unary j.val) = decide ((⟨i, hi'⟩ : Fin d) = j) := by
        by_cases hij : (⟨i, hi'⟩ : Fin d) = j
        · have : i = j.val := congrArg Fin.val hij
          subst this; simp [Fin.ext_iff]
        · have hne : unary i ≠ unary j.val := fun he =>
            hij (Fin.ext (by simpa [unary] using congrArg List.length he))
          simp [beq_eq_false_iff_ne.mpr hne, hij]
      rw [hbeq]
      by_cases hij : (⟨i, hi'⟩ : Fin d) = j
      · rw [decide_eq_true hij, if_pos rfl, if_pos hij]
      · rw [decide_eq_false hij, if_neg (by decide), if_neg hij]
  rw [hx0_eq, ← encodeFinVec_eq_encodeList_id, hQ0_eq]

lemma ellNextCenterWord_encode {m d : ℕ} (hd : 2 ≤ d) (A : Fin m → Fin d → ℤ)
    (c : Fin m → ℤ) (x Qa : Fin d → ℚ) (invVal : ℚ) :
    ellNextCenterWord (ellParamsWord (encodeLP A c)) (encodeFinVec encodeRat x)
      (encodeFinVec encodeRat Qa) (encodeRat invVal) =
      encodeFinVec encodeRat (fun j => roundRat (ellPround m d (encodeLP A c).length) (x j + Qa j * invVal)) := by
  have hpar := ellParamsWord_projections hd A c
  dsimp only at hpar
  rcases hpar with ⟨_, _, _, _, hppr, _, _, _, _, _, _, _, hpd⟩
  unfold ellNextCenterWord
  rw [hpd, hppr]
  refine ofFnUnaryWithWord_encodeFinVec encodeRat _ d _ _ fun j => ?_
  dsimp only
  rw [fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
    lp_listGetWord_encodeFinVec, lp_listGetWord_encodeFinVec,
    ratMulWord_encodeRat, ratAddWord_encodeRat, roundRatWord_encodeRat]

lemma ellNextMatWord_encode {m d : ℕ} (hd : 2 ≤ d) (A : Fin m → Fin d → ℤ)
    (c : Fin m → ℤ) (Q : Matrix (Fin d) (Fin d) ℚ) (Qa : Fin d → ℚ) (qval : ℚ) :
    let L := (encodeLP A c).length
    let alpha : ℚ := (d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)
    let twoDp1 : ℚ := 2 / ((d : ℚ) + 1)
    let onePlus : ℚ := 1 + 8 / ((2 ^ ellPs d : ℕ) : ℚ)
    let epsR : ℚ := ((2 ^ ellPround m d L : ℕ) : ℚ)⁻¹
    let deltaI : ℚ := (2 * (d : ℚ) + 1) * epsR + (1 + ((2 ^ ellPs d : ℕ) : ℚ)) * (d : ℚ) * epsR ^ 2
    ellNextMatWord (ellParamsWord (encodeLP A c)) (encodeFinMatrix encodeRat Q)
      (encodeFinVec encodeRat Qa) (encodeRat qval) =
      encodeFinMatrix encodeRat (Matrix.of fun i j => roundRat (ellPround m d L)
        (onePlus * (alpha * (Q i j - (twoDp1 / qval) * (Qa i * Qa j))) +
          if i = j then deltaI else 0)) := by
  intro L alpha twoDp1 onePlus epsR deltaI
  have hpar := ellParamsWord_projections hd A c
  dsimp only at hpar
  rcases hpar with ⟨_, _, _, _, hppr, hpalpha, hp2dp1, _, hp1p8, hpdelta, _, _, hpd⟩
  let QNext : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j =>
    roundRat (ellPround m d L)
      (onePlus * (alpha * (Q i j - (twoDp1 / qval) * (Qa i * Qa j))) +
        if i = j then deltaI else 0)
  unfold ellNextMatWord
  rw [hpd, hp2dp1, hppr, hpalpha, hp1p8, hpdelta, ratDivWord_encodeRat, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_encodeList_id]
  refine congrArg (encodeList id) ?_
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, List.length_ofFn]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.val_cast,
      fst_pair, sndWord_pair]
    rw [← encodeFinVec_eq_encodeList_id]
    have hi' : i < d := by rw [List.length_map, List.length_finRange] at hi1; exact hi1
    refine ofFnUnaryWithWord_encodeFinVec encodeRat _ d _ (QNext ⟨i, hi'⟩) fun j => ?_
    unfold ellMatCellWord
    dsimp only
    rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4,
      fth4_pair4, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
      lp_listGetWord_encodeFinMatrix Q ⟨i, hi'⟩,
      lp_listGetWord_encodeFinVec (Q ⟨i, hi'⟩) j,
      lp_listGetWord_encodeFinVec Qa ⟨i, hi'⟩,
      lp_listGetWord_encodeFinVec Qa j]
    have hbeq : (unary i == unary j.val) = decide ((⟨i, hi'⟩ : Fin d) = j) := by
      by_cases hij : (⟨i, hi'⟩ : Fin d) = j
      · have : i = j.val := congrArg Fin.val hij
        subst this; simp [Fin.ext_iff]
      · have hne : unary i ≠ unary j.val := fun he =>
          hij (Fin.ext (by simpa [unary] using congrArg List.length he))
        simp [beq_eq_false_iff_ne.mpr hne, hij]
    rw [hbeq]
    simp only [ratMulWord_encodeRat, ratSubWord_encodeRat]
    by_cases hij : (⟨i, hi'⟩ : Fin d) = j
    · rw [decide_eq_true hij, if_pos rfl, ratAddWord_encodeRat, roundRatWord_encodeRat]
      refine congrArg encodeRat ?_
      dsimp only [QNext, Matrix.of_apply]
      rw [if_pos hij]
    · rw [decide_eq_false hij, if_neg (by decide), ratAddWord_encodeRat, roundRatWord_encodeRat]
      refine congrArg encodeRat ?_
      dsimp only [QNext, Matrix.of_apply]
      rw [if_neg hij]

lemma ellSoundInv {m d : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ)
    (hno : ∀ i : Fin m, (∀ j : Fin d, A i j = 0) → c i ≤ 0) :
    let w := encodeLP A c
    let L := w.length
    ∀ t : ℕ,
      fst ((ellStepOuter^[t]) (ellLoopInitWord w)) = ellParamsWord w ∧
      (sndWord ((ellStepOuter^[t]) (ellLoopInitWord w)) = pair3 [false] [] [] ∨
       ∃ (b : Bool) (x : Fin d → ℚ) (Q : Matrix (Fin d) (Fin d) ℚ),
         sndWord ((ellStepOuter^[t]) (ellLoopInitWord w)) =
           pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q) ∧
         (b = true → ∀ i : Fin m, (c i : ℚ) - ((2 ^ ellPeps m L : ℕ) : ℚ)⁻¹ ≤ ∑ j, (A i j : ℚ) * x j)) := by
  intro w L t
  have hge : (!(isLPGe2Word w).isEmpty) = true := (isLPGe2Word_iff w).mpr ⟨m, d, A, c, rfl, hd, hm, hno⟩
  have hpar := ellParamsWord_projections hd A c
  dsimp only at hpar
  rcases hpar with ⟨_, _, hppow, hpKs, _, _, _, hp1dp1, _, _, _, _, _⟩
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, ellLoopInitWord, if_pos hge, fst_pair, sndWord_pair]
    refine ⟨trivial, Or.inr ⟨false, (fun _ => 0), _, ellInitStateWord_encode A c, fun h => by contradiction⟩⟩
  | succ t ih =>
    obtain ⟨hfst, hinv⟩ := ih
    rw [Function.iterate_succ_apply', ellStepOuter_eq, hfst, fst_pair, sndWord_pair]
    refine ⟨rfl, ?_⟩
    rcases hinv with hfail | ⟨b, x, Q, hst_eq, hsat_b⟩
    · left; rw [hfail]; unfold ellStepInner; rw [fst3_pair3]; rfl
    · rw [hst_eq]
      unfold ellStepInner
      dsimp only
      rw [fst3_pair3, snd3_pair3, thd3_pair3]
      cases b
      · rw [boolWord_false, List.isEmpty_nil, Bool.not_true, if_neg (by decide)]
        let A_q : Fin m → Fin d → ℚ := fun i j => (A i j : ℚ)
        rcases ellFindViolatedRowWord_encode hd A c x with ⟨ha_nil, hsat_x⟩ | ⟨i0, ha_row, _⟩
        · rw [ha_nil, List.isEmpty_nil, if_pos rfl]
          exact Or.inr ⟨true, x, Q, rfl, fun _ => hsat_x⟩
        · rw [ha_row]
          have ha_ne : (encodeFinVec encodeRat (A_q i0)).isEmpty = false := by
            rw [encodeFinVec_eq_encodeList_id]
            have hlist : (List.ofFn fun j : Fin d => encodeRat (A_q i0 j)) ≠ [] := by
              intro he
              have h0 := congrArg List.length he
              simp only [List.length_ofFn, List.length_nil] at h0
              omega
            cases hxs : (List.ofFn fun j : Fin d => encodeRat (A_q i0 j)) with
            | nil => exact absurd hxs hlist
            | cons y ys => rw [encodeList_cons]; exact List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
          have ha_not_emp : ¬ (encodeFinVec encodeRat (A_q i0)).isEmpty = true := by simp [ha_ne]
          rw [if_neg ha_not_emp]
          by_cases hcap1 :
              ((ellAbsLeCapVecWord (ellP_cap (ellParamsWord w)) (encodeFinVec encodeRat x)).isEmpty ||
               (ellAbsLeCapMatWord (ellP_cap (ellParamsWord w)) (encodeFinMatrix encodeRat Q)).isEmpty) = true
          · rw [if_pos hcap1]; exact Or.inl rfl
          · rw [if_neg hcap1]
            let Qa : Fin d → ℚ := fun i => ∑ j, Q i j * A_q i0 j
            let qval : ℚ := ∑ i, A_q i0 i * Qa i
            have hwQa : ratMatVecWord (encodeFinMatrix encodeRat Q) (encodeFinVec encodeRat (A_q i0)) =
                encodeFinVec encodeRat Qa := by
              rw [ratMatVecWord_encode Q (A_q i0)]; rfl
            have hwq : ratDotWord (encodeFinVec encodeRat (A_q i0)) (encodeFinVec encodeRat Qa) =
                encodeRat qval := by
              rw [ratDotWord_encodeFinVec]
            rw [hwQa, hwq]
            by_cases hqpos : (ratLtWord (encodeRat 0) (encodeRat qval)).isEmpty = true
            · rw [if_pos hqpos]; exact Or.inl rfl
            · rw [if_neg hqpos]
              let n1 := qval.num.natAbs
              let n2 := qval.den
              let n3 := n1 * 2 ^ (2 * ellKsExp m d L) / n2
              let n4 := Nat.sqrt n3
              let s_q : ℚ := ((n4 + 1 : ℕ) : ℚ) / ((2 ^ ellKsExp m d L : ℕ) : ℚ)
              let invVal : ℚ := (1 / ((d : ℚ) + 1)) / s_q
              have hinv_eq : ratDivWord (ellP_oneDp1 (ellParamsWord w))
                    (ratMakeWord (intOfNatWord (natAddWord (natSqrtWord (fst (natDivModWord
                      (natMulWord (intAbsNatWord (fst (encodeRat qval))) (ellP_pow2Ks (ellParamsWord w)))
                      (sndWord (encodeRat qval))))) (encodeNat 1))) (ellP_Ks (ellParamsWord w))) =
                  encodeRat invVal := by
                have hn1 : intAbsNatWord (fst (encodeRat qval)) = encodeNat n1 := by
                  simp [n1, encodeRat, intAbsNatWord_encodeInt]
                have hn2 : sndWord (encodeRat qval) = encodeNat n2 := by simp [n2, encodeRat]
                rw [hn1, hn2, hppow, natMulWord_encodeNat, natDivModWord_encodeNat, fst_pair,
                  natSqrtWord_encodeNat, natAddWord_encodeNat, intOfNatWord_encodeNat, hpKs,
                  ratMakeWord_spec ((n4 + 1 : ℕ) : ℤ) (2 ^ ellKsExp m d L) (Nat.pow_pos (by decide)),
                  Int.cast_natCast, hp1dp1, ratDivWord_encodeRat]
              rw [hinv_eq, ellNextCenterWord_encode hd A c x Qa invVal, ellNextMatWord_encode hd A c Q Qa qval]
              split_ifs with hcap2
              · exact Or.inr ⟨false, _, _, rfl, fun h => Bool.noConfusion h⟩
              · exact Or.inl rfl
      · rw [boolWord_true, List.isEmpty_cons, Bool.not_false, if_pos rfl]
        exact Or.inr ⟨true, x, Q, rfl, hsat_b⟩

lemma ell_cap_bounds {m d L t : ℕ} (hd : 2 ≤ d) (ht : t ≤ ellTmax m d L)
    (xstar : Fin d → ℚ) (hxstar : ∀ j, |xstar j| ≤ ((2 ^ ellW0 d L : ℕ) : ℚ))
    {x : Fin d → ℚ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ_pd : (Q.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hball : ∀ z : Fin d → ℝ,
      (∑ j, (z j - (xstar j : ℝ)) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
      ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - fun j => (x j : ℝ))) ^ 2 ≤ v ⬝ᵥ ((Q.map (Rat.cast : ℚ → ℝ)) *ᵥ v))
    (hub : ∀ u : Fin d → ℝ, u ⬝ᵥ ((Q.map (Rat.cast : ℚ → ℝ)) *ᵥ u) ≤
      ((4 ^ t : ℕ) : ℝ) * ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) * (u ⬝ᵥ u)) :
    (∀ j, |x j| ≤ ((2 ^ ellMcap m d L : ℕ) : ℚ)) ∧
    (∀ i j, |Q i j| ≤ ((2 ^ ellMcap m d L : ℕ) : ℚ)) := by
  let W0 := ellW0 d L
  let Rsq_r : ℝ := ((2 ^ (2 + d + 2 * W0) : ℕ) : ℝ)
  let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
  let xR : Fin d → ℝ := fun j => (x j : ℝ)
  let xstarR : Fin d → ℝ := fun j => (xstar j : ℝ)
  have hdiag : ∀ i : Fin d, QR i i ≤ ((4 ^ t : ℕ) : ℝ) * Rsq_r := fun i => by
    let e : Fin d → ℝ := Pi.single i 1
    have h1 := hub e
    have hL : e ⬝ᵥ (QR *ᵥ e) = QR i i := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hR : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
    rw [hL, hR, mul_one] at h1
    exact h1
  have h4pow : ((4 ^ t : ℕ) : ℝ) * Rsq_r = ((2 ^ (2 * t + 2 + d + 2 * W0) : ℕ) : ℝ) := by
    have hn : 4 ^ t * 2 ^ (2 + d + 2 * W0) = 2 ^ (2 * t + 2 + d + 2 * W0) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_add]
      congr 1; omega
    dsimp only [Rsq_r]; exact_mod_cast hn
  have hmcap_q : ∀ k : ℕ, k ≤ ellMcap m d L →
      ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ ellMcap m d L : ℕ) : ℝ) := fun k hk => by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hk
  have hQ_ub : ∀ i j, |Q i j| ≤ ((2 ^ ellMcap m d L : ℕ) : ℚ) := fun i j => by
    have h_abs_R : |QR i j| ≤ ((4 ^ t : ℕ) : ℝ) * Rsq_r := by
      let u1 : Fin d → ℝ := Pi.single i 1 + Pi.single j 1
      let u2 : Fin d → ℝ := Pi.single i 1 - Pi.single j 1
      have h1 := hQ_pd.posSemidef.dotProduct_mulVec_nonneg u1
      have h2 := hQ_pd.posSemidef.dotProduct_mulVec_nonneg u2
      have hsym : QR j i = QR i j := by
        simpa [QR, Matrix.conjTranspose_apply, star_trivial] using hQ_pd.isHermitian.apply i j
      have he1 : u1 ⬝ᵥ (QR *ᵥ u1) = QR i i + 2 * QR i j + QR j j := by
        simp only [u1, dotProduct_add, add_dotProduct, Matrix.mulVec_add]
        simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite_eq, hsym]
        ring
      have he2 : u2 ⬝ᵥ (QR *ᵥ u2) = QR i i - 2 * QR i j + QR j j := by
        simp only [u2, dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub]
        simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite_eq, hsym]
        ring
      change 0 ≤ u1 ⬝ᵥ (QR *ᵥ u1) at h1
      change 0 ≤ u2 ⬝ᵥ (QR *ᵥ u2) at h2
      rw [he1] at h1; rw [he2] at h2
      have hsum : 2 * |QR i j| ≤ QR i i + QR j j := by
        have habs : |QR i j| ≤ (QR i i + QR j j) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hd1 := hdiag i; have hd2 := hdiag j
      linarith
    have hpow_le : ((4 ^ t : ℕ) : ℝ) * Rsq_r ≤ ((2 ^ ellMcap m d L : ℕ) : ℝ) := by
      rw [h4pow]
      apply hmcap_q
      unfold ellMcap; omega
    have hq_le : |(Q i j : ℝ)| ≤ ((2 ^ ellMcap m d L : ℕ) : ℝ) := by
      change |QR i j| ≤ _; exact h_abs_R.trans hpow_le
    exact_mod_cast hq_le
  have hx_ub : ∀ j, |x j| ≤ ((2 ^ ellMcap m d L : ℕ) : ℚ) := fun j => by
    have hxstar_ball : ∑ k, (xstarR k - xstarR k) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2 := by
      simp
    have hb := hball xstarR hxstar_ball (Pi.single j 1)
    have hL : (Pi.single j 1 ⬝ᵥ (xstarR - xR)) ^ 2 = (xstarR j - xR j) ^ 2 := by
      simp [dotProduct, Pi.single_apply]
    have hR : (Pi.single j 1 ⬝ᵥ (QR *ᵥ Pi.single j 1)) = QR j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hL, hR] at hb
    have hsq_le : (xstarR j - xR j) ^ 2 ≤ ((2 ^ (t + 1 + d + W0) : ℕ) : ℝ) ^ 2 := by
      refine hb.trans ((hdiag j).trans ?_)
      rw [h4pow, ← Nat.cast_pow, ← pow_mul]
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have habs_diff : |xstarR j - xR j| ≤ ((2 ^ (t + 1 + d + W0) : ℕ) : ℝ) := by
      nlinarith [abs_nonneg (xstarR j - xR j), sq_abs (xstarR j - xR j),
        show (0 : ℝ) ≤ ((2 ^ (t + 1 + d + W0) : ℕ) : ℝ) by positivity]
    have hxs : |xstarR j| ≤ ((2 ^ W0 : ℕ) : ℝ) := by
      dsimp only [xstarR, W0]; exact_mod_cast hxstar j
    have hx_r : |xR j| ≤ ((2 ^ W0 : ℕ) : ℝ) + ((2 ^ (t + 1 + d + W0) : ℕ) : ℝ) := by
      have := abs_sub_abs_le_abs_sub (xR j) (xstarR j)
      rw [abs_sub_comm] at this
      linarith
    have hm1 : ((2 ^ W0 : ℕ) : ℝ) ≤ ((2 ^ (ellMcap m d L - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by unfold ellMcap; omega)
    have hm2 : ((2 ^ (t + 1 + d + W0) : ℕ) : ℝ) ≤ ((2 ^ (ellMcap m d L - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by unfold ellMcap; omega)
    have hm_split : ((2 ^ (ellMcap m d L - 1) : ℕ) : ℝ) + ((2 ^ (ellMcap m d L - 1) : ℕ) : ℝ) =
        ((2 ^ ellMcap m d L : ℕ) : ℝ) := by
      have h1 : 1 ≤ ellMcap m d L := by unfold ellMcap; omega
      have hn : 2 ^ (ellMcap m d L - 1) + 2 ^ (ellMcap m d L - 1) = 2 ^ ellMcap m d L := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel h1]
      exact_mod_cast hn
    have hq_le : |(x j : ℝ)| ≤ ((2 ^ ellMcap m d L : ℕ) : ℝ) := by
      change |xR j| ≤ _; linarith
    exact_mod_cast hq_le
  exact ⟨hx_ub, hQ_ub⟩

end RatLPSolver

end SLC.Unconditional.VerifiersA
