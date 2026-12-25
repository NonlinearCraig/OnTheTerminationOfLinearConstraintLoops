import SLC.Unconditional.VerifiersNPAndExpTop
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Exponential

/-!
# Complexity Membership Verifiers A (Final Module: LP Completeness & EXPTIME Exports)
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

private lemma ell_complete_ball_sat {m d L : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ)
    (_hL : L = (encodeLP A c).length)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ L)
    (xstar : Fin d → ℚ) (hxstar_sat : ∀ i : Fin m, (c i : ℚ) ≤ ∑ j, (A i j : ℚ) * xstar j) :
    let xstarR : Fin d → ℝ := fun j => (xstar j : ℝ)
    let r_min : ℝ := ((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹
    ∀ z : Fin d → ℝ,
      (∑ j, (z j - xstarR j) ^ 2 ≤ r_min ^ 2) →
      ∀ i : Fin m, (c i : ℝ) - ((2 ^ ellPeps m L : ℕ) : ℝ)⁻¹ ≤ ∑ j, (A i j : ℝ) * z j := by
  intro xstarR r_min z hz i
  have hr_pos : 0 < r_min := by positivity
  have hdiff_j : ∀ j : Fin d, |z j - xstarR j| ≤ r_min := fun j => by
    have hsq1 : (z j - xstarR j) ^ 2 ≤ r_min ^ 2 :=
      (Finset.single_le_sum (fun k _ => sq_nonneg (z k - xstarR k)) (Finset.mem_univ j)).trans hz
    nlinarith [abs_nonneg (z j - xstarR j), sq_abs (z j - xstarR j), hr_pos]
  have hsum_diff : |∑ j, (A i j : ℝ) * (z j - xstarR j)| ≤ (d : ℝ) * ((2 ^ L : ℕ) : ℝ) * r_min := by
    calc |∑ j, (A i j : ℝ) * (z j - xstarR j)|
        ≤ ∑ j, |(A i j : ℝ) * (z j - xstarR j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ((2 ^ L : ℕ) : ℝ) * r_min := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hAij : |(A i j : ℝ)| ≤ ((2 ^ L : ℕ) : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact_mod_cast hA i j
          exact mul_le_mul hAij (hdiff_j j) (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * ((2 ^ L : ℕ) : ℝ) * r_min := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hsmall : (d : ℝ) * ((2 ^ L : ℕ) : ℝ) * r_min ≤ ((2 ^ ellPeps m L : ℕ) : ℝ)⁻¹ := by
    have hd2 : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    have hmul : (d : ℝ) * ((2 ^ L : ℕ) : ℝ) ≤ ((2 ^ (d + L) : ℕ) : ℝ) := by
      rw [pow_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hd2 (by positivity)
    have hrexp : ((2 ^ ellRminExp m d L : ℕ) : ℝ) =
        ((2 ^ (d + L) : ℕ) : ℝ) * ((2 ^ (ellPeps m L + 2) : ℕ) : ℝ) := by
      have : ellRminExp m d L = (d + L) + (ellPeps m L + 2) := by
        dsimp [ellRminExp, ellPeps]; omega
      rw [this, pow_add]; push_cast; rfl
    have hpeps2 : ((2 ^ ellPeps m L : ℕ) : ℝ) ≤ ((2 ^ (ellPeps m L + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    calc (d : ℝ) * ((2 ^ L : ℕ) : ℝ) * r_min
        ≤ ((2 ^ (d + L) : ℕ) : ℝ) * r_min := mul_le_mul_of_nonneg_right hmul hr_pos.le
      _ = (((2 ^ (ellPeps m L + 2) : ℕ) : ℝ))⁻¹ := by
          dsimp [r_min]; rw [hrexp]
          have h1 : ((2 ^ (d + L) : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((2 ^ (ellPeps m L + 2) : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
      _ ≤ ((2 ^ ellPeps m L : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) hpeps2
  have hc_star : (c i : ℝ) ≤ ∑ j, (A i j : ℝ) * xstarR j := by
    dsimp only [xstarR]; exact_mod_cast hxstar_sat i
  have hsplit : ∑ j, (A i j : ℝ) * z j =
      (∑ j, (A i j : ℝ) * xstarR j) + ∑ j, (A i j : ℝ) * (z j - xstarR j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hneg := (abs_le.mp hsum_diff).1
  linarith

private lemma ell_complete_inv_zero {m d L : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) (hL : L = (encodeLP A c).length)
    (hno : ∀ i : Fin m, (∀ j : Fin d, A i j = 0) → c i ≤ 0)
    (xstar : Fin d → ℚ) (hxstar_bd : ∀ j, |xstar j| ≤ ((2 ^ ellW0 d L : ℕ) : ℚ)) :
    let w := encodeLP A c
    let W0 := ellW0 d L
    let Rsq_r : ℝ := ((2 ^ (2 + d + 2 * W0) : ℕ) : ℝ)
    let xstarR : Fin d → ℝ := fun j => (xstar j : ℝ)
    let r_min : ℝ := ((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹
    ∃ (b : Bool) (x : Fin d → ℚ) (Q : Matrix (Fin d) (Fin d) ℚ),
      sndWord (ellLoopInitWord w) = pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q) ∧
      (b = true ∨
        (let xR : Fin d → ℝ := fun j => (x j : ℝ)
         let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
         QR.PosDef ∧
         (∀ z : Fin d → ℝ, (∑ j, (z j - xstarR j) ^ 2 ≤ r_min ^ 2) →
           ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - xR)) ^ 2 ≤ v ⬝ᵥ (QR *ᵥ v)) ∧
         QR.det ≤ Real.exp (- (3 * ((0 : ℕ) : ℝ)) / (4 * ((d : ℝ) + 1))) * Rsq_r ^ d ∧
         (∀ u : Fin d → ℝ, u ⬝ᵥ (QR *ᵥ u) ≤ ((4 ^ 0 : ℕ) : ℝ) * Rsq_r * (u ⬝ᵥ u)))) := by
  intro w W0 Rsq_r xstarR r_min
  let Rsq_q : ℚ := ((2 ^ (2 + d + 2 * W0) : ℕ) : ℚ)
  have hge : (!(isLPGe2Word w).isEmpty) = true :=
    (isLPGe2Word_iff w).mpr ⟨m, d, A, c, rfl, hd, hm, hno⟩
  have hr_pos : 0 < r_min := by positivity
  simp only [ellLoopInitWord, if_pos hge, sndWord_pair]
  let Q0 : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j : Fin d => if i = j then Rsq_q else 0
  refine ⟨false, (fun _ => 0), Q0, ?_, Or.inr ?_⟩
  · subst hL; exact ellInitStateWord_encode A c
  let QR0 : Matrix (Fin d) (Fin d) ℝ := Q0.map (Rat.cast : ℚ → ℝ)
  have hQR0_eq : QR0 = Rsq_r • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [QR0, Matrix.map_apply, Q0, Matrix.of_apply, ↓reduceIte,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, Rsq_r, Rsq_q, Rat.cast_natCast]
    · simp only [QR0, Matrix.map_apply, Q0, Matrix.of_apply, hij, ↓reduceIte, Rat.cast_zero,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero]
  have hQR0_pd : QR0.PosDef := by
    rw [hQR0_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, star_trivial, eq_comm]
    · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hu2 : 0 < u ⬝ᵥ u := by
        have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
        refine lt_of_le_of_ne hnn fun h0 => hu (funext fun j => ?_)
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h0.symm j (Finset.mem_univ j)
        exact mul_self_eq_zero.mp this
      exact mul_pos (by dsimp [Rsq_r]; positivity) hu2
  have hball0 : ∀ z : Fin d → ℝ, (∑ j, (z j - xstarR j) ^ 2 ≤ r_min ^ 2) →
      ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - 0)) ^ 2 ≤ v ⬝ᵥ (QR0 *ᵥ v) := by
    intro z hz v
    have hz_norm : ∑ j, (z j) ^ 2 ≤ Rsq_r := by
      have hz_j : ∀ j : Fin d, (z j) ^ 2 ≤ ((2 ^ (2 * W0 + 2) : ℕ) : ℝ) := fun j => by
        have h1 : (z j - xstarR j) ^ 2 ≤ r_min ^ 2 :=
          (Finset.single_le_sum (fun k _ => sq_nonneg (z k - xstarR k)) (Finset.mem_univ j)).trans hz
        have hr1 : r_min ≤ 1 := by
          dsimp [r_min]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pow_pos (by decide : 0 < 2))
        have hdiff1 : |z j - xstarR j| ≤ 1 := by
          nlinarith [abs_nonneg (z j - xstarR j), sq_abs (z j - xstarR j), hr_pos]
        have hxs : |xstarR j| ≤ ((2 ^ W0 : ℕ) : ℝ) := by
          dsimp only [xstarR]; exact_mod_cast hxstar_bd j
        have hz_abs : |z j| ≤ ((2 ^ (W0 + 1) : ℕ) : ℝ) := by
          have h2w : ((2 ^ W0 : ℕ) : ℝ) + 1 ≤ ((2 ^ (W0 + 1) : ℕ) : ℝ) := by
            have : 2 ^ W0 + 1 ≤ 2 ^ (W0 + 1) := by
              have := Nat.pow_pos (by decide : 0 < 2) (n := W0)
              rw [pow_succ']; omega
            exact_mod_cast this
          have := abs_sub_abs_le_abs_sub (z j) (xstarR j)
          linarith
        have hsq : (z j) ^ 2 ≤ (((2 ^ (W0 + 1) : ℕ) : ℝ)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hz_abs 2
        have hpow2 : (((2 ^ (W0 + 1) : ℕ) : ℝ)) ^ 2 = ((2 ^ (2 * W0 + 2) : ℕ) : ℝ) := by
          have hn : (2 ^ (W0 + 1)) ^ 2 = 2 ^ (2 * W0 + 2) := by
            rw [← pow_mul]; congr 1; omega
          exact_mod_cast hn
        linarith
      calc ∑ j, (z j) ^ 2
          ≤ ∑ _j : Fin d, ((2 ^ (2 * W0 + 2) : ℕ) : ℝ) := Finset.sum_le_sum fun j _ => hz_j j
        _ = (d : ℝ) * ((2 ^ (2 * W0 + 2) : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ((2 ^ d : ℕ) : ℝ) * ((2 ^ (2 * W0 + 2) : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
        _ = Rsq_r := by
            have : 2 ^ d * 2 ^ (2 * W0 + 2) = 2 ^ (2 + d + 2 * W0) := by
              rw [← pow_add]; congr 1; omega
            dsimp [Rsq_r]; exact_mod_cast this
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v z
    have hvz : (v ⬝ᵥ (z - 0)) ^ 2 = (∑ j, v j * z j) ^ 2 := by simp only [sub_zero, dotProduct]
    have hQR_v : v ⬝ᵥ (QR0 *ᵥ v) = Rsq_r * (∑ j, v j ^ 2) := by
      rw [hQR0_eq]
      simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, sq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hvz, hQR_v]
    calc (∑ j, v j * z j) ^ 2
        ≤ (∑ j, v j ^ 2) * (∑ j, z j ^ 2) := hcs
      _ ≤ (∑ j, v j ^ 2) * Rsq_r := mul_le_mul_of_nonneg_left hz_norm (Finset.sum_nonneg fun j _ => sq_nonneg _)
      _ = Rsq_r * (∑ j, v j ^ 2) := mul_comm _ _
  refine ⟨hQR0_pd, hball0, ?_, ?_⟩
  · rw [show Q0.map (Rat.cast : ℚ → ℝ) = QR0 from rfl, hQR0_eq, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one]
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, one_mul, le_refl]
  · intro u; rw [show Q0.map (Rat.cast : ℚ → ℝ) = QR0 from rfl, hQR0_eq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      pow_zero, Nat.cast_one, one_mul, le_refl]

private lemma ell_prec_bound {d rexp pround : ℕ}
    (hpr_def : pround = 2 * rexp + 3 * d + 22) :
    let r_min : ℝ := ((2 ^ rexp : ℕ) : ℝ)⁻¹
    4 * (d : ℝ) * ((2 ^ pround : ℕ) : ℝ)⁻¹ +
      (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 ≤
      ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * r_min ^ 2 := by
  intro r_min
  have hd_2 : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
  have h1_2 : (1 : ℝ) + ((2 ^ (d + 10) : ℕ) : ℝ) ≤ ((2 ^ (d + 11) : ℕ) : ℝ) := by
    have : 1 + 2 ^ (d + 10) ≤ 2 ^ (d + 11) := by
      have hpos : 1 ≤ 2 ^ (d + 10) := Nat.one_le_two_pow
      have heq : 2 ^ (d + 11) = 2 ^ (d + 10) + 2 ^ (d + 10) := by
        rw [show d + 11 = (d + 10) + 1 from rfl, pow_succ', two_mul]
      omega
    exact_mod_cast this
  have hd_2r : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  have he1 : 4 * (d : ℝ) * ((2 ^ pround : ℕ) : ℝ)⁻¹ ≤
      ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ := by
    have hnum : 4 * (d : ℝ) ≤ ((2 ^ (d + 2) : ℕ) : ℝ) := by
      rw [show 2 ^ (d + 2) = 4 * 2 ^ d from by ring, Nat.cast_mul]
      push_cast
      exact mul_le_mul_of_nonneg_left hd_2r (by norm_num)
    have hsplit : ((2 ^ pround : ℕ) : ℝ) =
        ((2 ^ (d + 2) : ℕ) : ℝ) * ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ) := by
      have : pround = (d + 2) + (2 * rexp + 2 * d + 20) := by omega
      rw [this, pow_add]; push_cast; rfl
    rw [hsplit, mul_inv, ← mul_assoc]
    calc 4 * (d : ℝ) * ((2 ^ (d + 2) : ℕ) : ℝ)⁻¹ * ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹
        ≤ ((2 ^ (d + 2) : ℕ) : ℝ) * ((2 ^ (d + 2) : ℕ) : ℝ)⁻¹ *
            ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity)
      _ = ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ := by
          rw [mul_inv_cancel₀ (by positivity), one_mul]
  have he2 : (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 ≤
      ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ := by
    have hnum : (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) ≤ ((2 ^ (2 * d + 11) : ℕ) : ℝ) := by
      have : 2 ^ (d + 11) * 2 ^ d = 2 ^ (2 * d + 11) := by rw [← pow_add]; congr 1; omega
      calc (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ)
          ≤ ((2 ^ (d + 11) : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) :=
            mul_le_mul h1_2 hd_2 (by positivity) (by positivity)
        _ = ((2 ^ (2 * d + 11) : ℕ) : ℝ) := by exact_mod_cast this
    have h2pr : (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 = ((2 ^ (2 * pround) : ℕ) : ℝ)⁻¹ := by
      rw [inv_pow, ← Nat.cast_pow, ← pow_mul, mul_comm]
    have hpow_ge : (2 * d + 11) + (2 * rexp + 2 * d + 20) ≤ 2 * pround := by omega
    have hinv_le : ((2 ^ (2 * pround) : ℕ) : ℝ)⁻¹ ≤
        ((2 ^ (2 * d + 11) : ℕ) : ℝ)⁻¹ * ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, ← Nat.cast_mul, ← pow_add]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide) hpow_ge)
    calc (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2
        ≤ ((2 ^ (2 * d + 11) : ℕ) : ℝ) *
            (((2 ^ (2 * d + 11) : ℕ) : ℝ)⁻¹ * ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹) := by
          rw [h2pr]; exact mul_le_mul hnum hinv_le (by positivity) (by positivity)
      _ = ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsum_2 : ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ +
      ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ ≤
      ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * r_min ^ 2 := by
    have h20 : ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ +
        ((2 ^ (2 * rexp + 2 * d + 20) : ℕ) : ℝ)⁻¹ =
        ((2 ^ (2 * rexp + 2 * d + 19) : ℕ) : ℝ)⁻¹ := by
      have h1 : 2 ^ (2 * rexp + 2 * d + 20) = 2 * 2 ^ (2 * rexp + 2 * d + 19) := by
        rw [pow_succ']
      rw [h1]; push_cast; ring
    have hrhs : ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * r_min ^ 2 =
        ((2 ^ (2 * rexp + d + 10) : ℕ) : ℝ)⁻¹ := by
      dsimp [r_min]
      have h1 : 2 ^ (d + 10) * (2 ^ rexp) ^ 2 = 2 ^ (2 * rexp + d + 10) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [inv_pow, ← mul_inv, ← Nat.cast_pow, ← Nat.cast_mul, h1]
    rw [h20, hrhs]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega))
  linarith

private lemma ell_Q_round_id (d pround : ℕ) (hd : 2 ≤ d) (isDiag : Bool)
    (Qij qval Qa_i Qa_j : ℚ) (QRij qR Qai Qaj : ℝ)
    (hQij : (Qij : ℝ) = QRij) (hqval : (qval : ℝ) = qR) (hq_pos : 0 < qval)
    (hQai : (Qa_i : ℝ) = Qai) (hQaj : (Qa_j : ℝ) = Qaj) :
    let alpha_q : ℚ := (d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)
    let twoDp1_q : ℚ := 2 / ((d : ℚ) + 1)
    let onePlus_q : ℚ := 1 + 8 / ((2 ^ (d + 10) : ℕ) : ℚ)
    let epsR_q : ℚ := ((2 ^ pround : ℕ) : ℚ)⁻¹
    let deltaI_q : ℚ := (2 * (d : ℚ) + 1) * epsR_q +
      (1 + ((2 ^ (d + 10) : ℕ) : ℚ)) * (d : ℚ) * epsR_q ^ 2
    let raw_q : ℚ := onePlus_q * (alpha_q * (Qij - (twoDp1_q / qval) * (Qa_i * Qa_j))) +
      if isDiag then deltaI_q else 0
    (raw_q : ℝ) = (1 + 8 * ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹) *
        (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (QRij - (2 / (((d : ℝ) + 1) * qR)) * (Qai * Qaj))) +
      if isDiag then (2 * (d : ℝ) + 1) * ((2 ^ pround : ℕ) : ℝ)⁻¹ +
        (1 + (((2 ^ (d + 10) : ℕ) : ℝ)⁻¹)⁻¹) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 else 0 := by
  intro alpha_q twoDp1_q onePlus_q epsR_q deltaI_q raw_q
  have hd2_nz : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hdp1_nz : (d : ℝ) + 1 ≠ 0 := by positivity
  have hq_nz : qR ≠ 0 := by rw [← hqval]; exact_mod_cast hq_pos.ne'
  have h2d_nz : ((2 ^ (d + 10) : ℕ) : ℝ) ≠ 0 := by positivity
  have h2p_nz : ((2 ^ pround : ℕ) : ℝ) ≠ 0 := by positivity
  have h1p8 : (onePlus_q : ℝ) = 1 + 8 * ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ := by
    dsimp [onePlus_q]; push_cast; ring
  have hdI : (deltaI_q : ℝ) = (2 * (d : ℝ) + 1) * ((2 ^ pround : ℕ) : ℝ)⁻¹ +
      (1 + (((2 ^ (d + 10) : ℕ) : ℝ)⁻¹)⁻¹) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 := by
    dsimp [deltaI_q, epsR_q]; rw [inv_inv]; push_cast; ring
  have halpha_r : (alpha_q : ℝ) = (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) := by
    dsimp [alpha_q]; push_cast; rfl
  have htwo_r : (twoDp1_q : ℝ) = 2 / ((d : ℝ) + 1) := by
    dsimp [twoDp1_q]; push_cast; rfl
  dsimp only [raw_q]
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, h1p8]
  cases isDiag
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, halpha_r, htwo_r, Rat.cast_sub,
      Rat.cast_div, Rat.cast_mul, hQij, hqval, hQai, hQaj]
    field_simp [hd2_nz, hdp1_nz, hq_nz, h2d_nz]
  · simp only [↓reduceIte, hdI, halpha_r, htwo_r, Rat.cast_sub, Rat.cast_div,
      Rat.cast_mul, hQij, hqval, hQai, hQaj]
    field_simp [hd2_nz, hdp1_nz, hq_nz, h2d_nz, h2p_nz]

private lemma ell_complete_inv_step {m d L t : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) (hL : L = (encodeLP A c).length)
    (hno : ∀ i : Fin m, (∀ j : Fin d, A i j = 0) → c i ≤ 0)
    (ht : t + 1 ≤ ellTmax m d L)
    (xstar : Fin d → ℚ) (hxstar_bd : ∀ j, |xstar j| ≤ ((2 ^ ellW0 d L : ℕ) : ℚ))
    (hball_sat : ∀ z : Fin d → ℝ,
      (∑ j, (z j - (xstar j : ℝ)) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
      ∀ i : Fin m, (c i : ℝ) - ((2 ^ ellPeps m L : ℕ) : ℝ)⁻¹ ≤ ∑ j, (A i j : ℝ) * z j)
    (ih : ∃ (b : Bool) (x : Fin d → ℚ) (Q : Matrix (Fin d) (Fin d) ℚ),
      sndWord ((ellStepOuter^[t]) (ellLoopInitWord (encodeLP A c))) =
        pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q) ∧
      (b = true ∨
        (let xR : Fin d → ℝ := fun j => (x j : ℝ)
         let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
         QR.PosDef ∧
         (∀ z : Fin d → ℝ, (∑ j, (z j - (xstar j : ℝ)) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
           ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - xR)) ^ 2 ≤ v ⬝ᵥ (QR *ᵥ v)) ∧
         QR.det ≤ Real.exp (- (3 * (t : ℝ)) / (4 * ((d : ℝ) + 1))) *
           ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) ^ d ∧
         (∀ u : Fin d → ℝ, u ⬝ᵥ (QR *ᵥ u) ≤
           ((4 ^ t : ℕ) : ℝ) * ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) * (u ⬝ᵥ u))))) :
    ∃ (b : Bool) (x : Fin d → ℚ) (Q : Matrix (Fin d) (Fin d) ℚ),
      sndWord ((ellStepOuter^[t + 1]) (ellLoopInitWord (encodeLP A c))) =
        pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q) ∧
      (b = true ∨
        (let xR : Fin d → ℝ := fun j => (x j : ℝ)
         let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
         QR.PosDef ∧
         (∀ z : Fin d → ℝ, (∑ j, (z j - (xstar j : ℝ)) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
           ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - xR)) ^ 2 ≤ v ⬝ᵥ (QR *ᵥ v)) ∧
         QR.det ≤ Real.exp (- (3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((d : ℝ) + 1))) *
           ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) ^ d ∧
         (∀ u : Fin d → ℝ, u ⬝ᵥ (QR *ᵥ u) ≤
           ((4 ^ (t + 1) : ℕ) : ℝ) * ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) * (u ⬝ᵥ u)))) := by
  subst hL
  let w := encodeLP A c
  let L := w.length
  let W0 := ellW0 d L
  let peps := ellPeps m L
  let rexp := ellRminExp m d L
  let ps := ellPs d
  let ksexp := ellKsExp m d L
  let pround := ellPround m d L
  let xstarR : Fin d → ℝ := fun j => (xstar j : ℝ)
  let r_min : ℝ := ((2 ^ rexp : ℕ) : ℝ)⁻¹
  let Rsq_r : ℝ := ((2 ^ (2 + d + 2 * W0) : ℕ) : ℝ)
  have hr_pos : 0 < r_min := by positivity
  have hpar := ellParamsWord_projections hd A c
  dsimp only at hpar
  rcases hpar with ⟨_, _, hppow, hpKs, _, _, _, hp1dp1, _, _, hpcap, _, _⟩
  obtain ⟨b, x, Q, hst_eq, hbody⟩ := ih
  have hfst_t : fst ((ellStepOuter^[t]) (ellLoopInitWord w)) = ellParamsWord w :=
    (ellSoundInv hd hm A c hno t).1
  rw [Function.iterate_succ_apply', ellStepOuter_eq, hfst_t, sndWord_pair, hst_eq]
  unfold ellStepInner
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3]
  by_cases hb : b = true
  · subst hb
    rw [boolWord_true, List.isEmpty_cons, Bool.not_false, if_pos rfl]
    exact ⟨true, x, Q, rfl, Or.inl rfl⟩
  · have hb_f : b = false := Bool.eq_false_iff.mpr hb
    subst hb_f
    rcases hbody with hbad | ⟨hQ_pd, hball, hdet, hub⟩
    · exact absurd hbad hb
    rw [boolWord_false, List.isEmpty_nil, Bool.not_true, if_neg (by decide)]
    let A_q : Fin m → Fin d → ℚ := fun i j => (A i j : ℚ)
    rcases ellFindViolatedRowWord_encode hd A c x with ⟨ha_nil, _⟩ | ⟨i0, ha_row, hviol⟩
    · rw [ha_nil, List.isEmpty_nil, if_pos rfl]
      exact ⟨true, x, Q, rfl, Or.inl rfl⟩
    · rw [ha_row]
      have ha_ne_w : (encodeFinVec encodeRat (A_q i0)).isEmpty = false := by
        rw [encodeFinVec_eq_encodeList_id]
        have hlist : (List.ofFn fun j : Fin d => encodeRat (A_q i0 j)) ≠ [] := by
          intro he; have h0 := congrArg List.length he
          simp only [List.length_ofFn, List.length_nil] at h0; omega
        cases hxs : (List.ofFn fun j : Fin d => encodeRat (A_q i0 j)) with
        | nil => exact absurd hxs hlist
        | cons y ys => rw [encodeList_cons]; exact List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
      have ha_not_emp : ¬ (encodeFinVec encodeRat (A_q i0)).isEmpty = true := by simp [ha_ne_w]
      rw [if_neg ha_not_emp]
      have hcap_t := ell_cap_bounds hd (Nat.le_of_succ_le ht) xstar hxstar_bd hQ_pd hball hub
      have hcap1_false : ((ellAbsLeCapVecWord (ellP_cap (ellParamsWord w)) (encodeFinVec encodeRat x)).isEmpty ||
          (ellAbsLeCapMatWord (ellP_cap (ellParamsWord w)) (encodeFinMatrix encodeRat Q)).isEmpty) = false := by
        have h1 := (ellAbsLeCapVecWord_encode ((2 ^ ellMcap m d L : ℕ) : ℚ) x).mpr hcap_t.1
        have h2 := (ellAbsLeCapMatWord_encode ((2 ^ ellMcap m d L : ℕ) : ℚ) Q).mpr hcap_t.2
        rw [← hpcap] at h1 h2
        have h1f : (ellAbsLeCapVecWord (ellP_cap (ellParamsWord w)) (encodeFinVec encodeRat x)).isEmpty = false := by
          cases h1' : (ellAbsLeCapVecWord (ellP_cap (ellParamsWord w)) (encodeFinVec encodeRat x)).isEmpty
          · rfl
          · rw [h1'] at h1; exact Bool.noConfusion h1
        have h2f : (ellAbsLeCapMatWord (ellP_cap (ellParamsWord w)) (encodeFinMatrix encodeRat Q)).isEmpty = false := by
          cases h2' : (ellAbsLeCapMatWord (ellP_cap (ellParamsWord w)) (encodeFinMatrix encodeRat Q)).isEmpty
          · rfl
          · rw [h2'] at h2; exact Bool.noConfusion h2
        rw [h1f, h2f, Bool.or_self]
      rw [if_neg (by simp only [hcap1_false, Bool.false_eq_true, not_false_eq_true])]
      let Qa : Fin d → ℚ := fun i => ∑ j, Q i j * A_q i0 j
      let qval : ℚ := ∑ i, A_q i0 i * Qa i
      have hwQa : ratMatVecWord (encodeFinMatrix encodeRat Q) (encodeFinVec encodeRat (A_q i0)) =
          encodeFinVec encodeRat Qa := by
        rw [ratMatVecWord_encode Q (A_q i0)]; rfl
      have hwq : ratDotWord (encodeFinVec encodeRat (A_q i0)) (encodeFinVec encodeRat Qa) =
          encodeRat qval := by
        rw [ratDotWord_encodeFinVec]
      rw [hwQa, hwq]
      let aR : Fin d → ℝ := fun j => (A i0 j : ℝ)
      let xR : Fin d → ℝ := fun j => (x j : ℝ)
      let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
      have haR_ne : aR ≠ 0 := by
        intro ha0
        have hzero : ∀ j : Fin d, A i0 j = 0 := fun j => by
          have := congrFun ha0 j
          change (A i0 j : ℝ) = 0 at this
          exact_mod_cast this
        have hci0 := hno i0 hzero
        have hsum0 : ∑ j, A_q i0 j * x j = 0 := Finset.sum_eq_zero fun j _ => by
          simp [A_q, hzero j]
        rw [hsum0] at hviol
        have hci_q : (c i0 : ℚ) ≤ 0 := by exact_mod_cast hci0
        have heps_pos : (0 : ℚ) < ((2 ^ ellPeps m L : ℕ) : ℚ)⁻¹ := by positivity
        linarith
      have hqval_R : (qval : ℝ) = aR ⬝ᵥ (QR *ᵥ aR) := by
        simp only [qval, Qa, A_q, dotProduct, Matrix.mulVec, QR, Matrix.map_apply, aR]
        push_cast; rfl
      have hq_pos_R : 0 < (qval : ℝ) := by
        rw [hqval_R]
        exact hQ_pd.dotProduct_mulVec_pos haR_ne
      have hq_pos : 0 < qval := by exact_mod_cast hq_pos_R
      have hqpos_false : (ratLtWord (encodeRat 0) (encodeRat qval)).isEmpty = false := by
        have h1 : (!(ratLtWord (encodeRat 0) (encodeRat qval)).isEmpty) = true := by
          rw [ratLtWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq]; exact hq_pos
        cases h' : (ratLtWord (encodeRat 0) (encodeRat qval)).isEmpty
        · rfl
        · rw [h'] at h1; exact Bool.noConfusion h1
      rw [if_neg (by simp only [hqpos_false, Bool.false_eq_true, not_false_eq_true])]
      let n1 := qval.num.natAbs
      let n2 := qval.den
      let n3 := n1 * 2 ^ (2 * ksexp) / n2
      let n4 := Nat.sqrt n3
      let s_q : ℚ := ((n4 + 1 : ℕ) : ℚ) / ((2 ^ ksexp : ℕ) : ℚ)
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
          ratMakeWord_spec ((n4 + 1 : ℕ) : ℤ) (2 ^ ksexp) (Nat.pow_pos (by decide)),
          Int.cast_natCast, hp1dp1, ratDivWord_encodeRat]
      let xNext : Fin d → ℚ := fun j => roundRat pround (x j + Qa j * invVal)
      let alpha_q : ℚ := (d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1)
      let twoDp1_q : ℚ := 2 / ((d : ℚ) + 1)
      let onePlus_q : ℚ := 1 + 8 / ((2 ^ ps : ℕ) : ℚ)
      let epsR_q : ℚ := ((2 ^ pround : ℕ) : ℚ)⁻¹
      let deltaI_q : ℚ := (2 * (d : ℚ) + 1) * epsR_q +
        (1 + ((2 ^ ps : ℕ) : ℚ)) * (d : ℚ) * epsR_q ^ 2
      let QNext : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j =>
        roundRat pround
          (onePlus_q * (alpha_q * (Q i j - (twoDp1_q / qval) * (Qa i * Qa j))) +
            if i = j then deltaI_q else 0)
      rw [hinv_eq, ellNextCenterWord_encode hd A c x Qa invVal,
        ellNextMatWord_encode hd A c Q Qa qval]
      have ha_ge1 : 1 ≤ aR ⬝ᵥ aR := by
        have hex : ∃ j0 : Fin d, A i0 j0 ≠ 0 := by
          by_contra hnone
          apply haR_ne
          ext j; simp [aR]; exact not_ne_iff.mp (fun h => hnone ⟨j, h⟩)
        obtain ⟨j0, hj0⟩ := hex
        have h1 : (1 : ℝ) ≤ (aR j0) ^ 2 := by
          have : (1 : ℤ) ≤ (A i0 j0) ^ 2 := by nlinarith [sq_pos_of_ne_zero hj0]
          dsimp only [aR]; exact_mod_cast this
        have h2 : (aR j0) ^ 2 ≤ aR ⬝ᵥ aR := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (fun k _ => mul_self_nonneg (aR k)) (Finset.mem_univ j0)
        linarith
      have hr_le_sq : r_min ≤ Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := by
        have hb := ball_in_ellipsoid_lower xR xstarR r_min hr_pos hball aR
        rw [← Real.sqrt_sq hr_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hq_nd_q : ((n1 : ℕ) : ℚ) / ((n2 : ℕ) : ℚ) = qval := by
        have hnum_nn : 0 ≤ qval.num := Rat.num_nonneg.mpr hq_pos.le
        have hn1_eq : (n1 : ℤ) = qval.num := Int.natAbs_of_nonneg hnum_nn
        dsimp [n2]; rw [← Int.cast_natCast, hn1_eq]; exact qval.num_div_den
      have hq_nd : (n1 : ℝ) / (n2 : ℝ) = (qval : ℝ) := by
        have h := congrArg (Rat.cast : ℚ → ℝ) hq_nd_q
        rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h
      have hs_lo : Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) ≤ (s_q : ℝ) := by
        rw [← hqval_R]
        have hlt : n1 * 2 ^ (2 * ksexp) < (n3 + 1) * n2 := by
          have hd_p : 0 < n2 := qval.pos
          have hdm := Nat.div_add_mod (n1 * 2 ^ (2 * ksexp)) n2
          have hrm := Nat.mod_lt (n1 * 2 ^ (2 * ksexp)) hd_p
          dsimp [n3]; rw [Nat.add_mul, one_mul, Nat.mul_comm (n1 * 2 ^ (2 * ksexp) / n2) n2]; omega
        have hsq_lt : n1 * 2 ^ (2 * ksexp) < (n4 + 1) ^ 2 * n2 := by
          have hns : n3 + 1 ≤ (n4 + 1) ^ 2 := by
            have := Nat.lt_succ_sqrt n3
            rw [sq]; exact this
          exact hlt.trans_le (Nat.mul_le_mul_right _ hns)
        have hsq_R : (qval : ℝ) < (s_q : ℝ) ^ 2 := by
          have hq_r : ((n1 : ℝ) * ((2 ^ ksexp : ℕ) : ℝ) ^ 2) < (((n4 + 1 : ℕ) : ℝ)) ^ 2 * (n2 : ℝ) := by
            have : n1 * (2 ^ ksexp) ^ 2 = n1 * 2 ^ (2 * ksexp) := by rw [← pow_mul]; ring_nf
            rw [← this] at hsq_lt
            exact_mod_cast hsq_lt
          have hn2_p : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast qval.pos
          have hk_p : (0 : ℝ) < ((2 ^ ksexp : ℕ) : ℝ) := by positivity
          rw [← hq_nd, div_lt_iff₀ hn2_p]
          dsimp [s_q]
          rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_pow, div_mul_eq_mul_div,
            lt_div_iff₀ (sq_pos_of_pos hk_p)]
          linarith
        exact (Real.sqrt_lt' (by dsimp [s_q]; positivity)).mpr hsq_R |>.le
      have hs_hi : (s_q : ℝ) ≤ (1 + ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹) * Real.sqrt (aR ⬝ᵥ (QR *ᵥ aR)) := by
        rw [← hqval_R]
        have hle : n4 ^ 2 * n2 ≤ n1 * 2 ^ (2 * ksexp) := by
          have h1 : n4 ^ 2 ≤ n3 := by rw [sq]; exact Nat.sqrt_le n3
          have h2 : n3 * n2 ≤ n1 * 2 ^ (2 * ksexp) := Nat.div_mul_le_self _ _
          exact (Nat.mul_le_mul_right n2 h1).trans h2
        have hn4_le : ((n4 : ℕ) : ℝ) / ((2 ^ ksexp : ℕ) : ℝ) ≤ Real.sqrt (qval : ℝ) := by
          have hn4_sq : (((n4 : ℕ) : ℝ) / ((2 ^ ksexp : ℕ) : ℝ)) ^ 2 ≤ (qval : ℝ) := by
            have h1 : ((n4 : ℕ) : ℝ) ^ 2 * (n2 : ℝ) ≤ (n1 : ℝ) * ((2 ^ ksexp : ℕ) : ℝ) ^ 2 := by
              have : 2 ^ (2 * ksexp) = (2 ^ ksexp) ^ 2 := by rw [← pow_mul, mul_comm]
              rw [this] at hle
              exact_mod_cast hle
            have hn2_p : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast qval.pos
            have hk_p : (0 : ℝ) < ((2 ^ ksexp : ℕ) : ℝ) := by positivity
            rw [← hq_nd, div_pow, div_le_div_iff₀ (sq_pos_of_pos hk_p) hn2_p]
            exact h1
          exact Real.le_sqrt_of_sq_le hn4_sq
        have hs_split : (s_q : ℝ) = ((n4 : ℕ) : ℝ) / ((2 ^ ksexp : ℕ) : ℝ) + ((2 ^ ksexp : ℕ) : ℝ)⁻¹ := by
          dsimp [s_q]; push_cast; ring
        have hk_inv : ((2 ^ ksexp : ℕ) : ℝ)⁻¹ = ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * r_min := by
          have : ksexp = rexp + (d + 10) := by
            dsimp only [ksexp, rexp, ellKsExp, ellRminExp, ellPs]
          dsimp [r_min]; rw [this, pow_add]; push_cast; ring
        have hk_sq : ((2 ^ ksexp : ℕ) : ℝ)⁻¹ ≤ ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * Real.sqrt (qval : ℝ) := by
          rw [hk_inv]
          exact mul_le_mul_of_nonneg_left (by rwa [hqval_R]) (by positivity)
        linarith
      have hround_abs : ∀ (p : ℕ) (q : ℚ), |(roundRat p q : ℝ) - (q : ℝ)| ≤ ((2 ^ p : ℕ) : ℝ)⁻¹ := by
        intro p q
        have hs := roundRat_spec p q
        have hq_abs : |roundRat p q - q| ≤ ((2 ^ p : ℕ) : ℚ)⁻¹ := by
          rw [abs_sub_comm, abs_of_nonneg hs.1]
          exact hs.2.le
        have hr := Rat.cast_le (K := ℝ).mpr hq_abs
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hr
      have hx_round : ∀ j, |(xNext j : ℝ) - (xR j + (QR *ᵥ aR) j / (((d : ℝ) + 1) * (s_q : ℝ)))| ≤
          ((2 ^ pround : ℕ) : ℝ)⁻¹ := fun j => by
        have hdiff_r := hround_abs pround (x j + Qa j * invVal)
        have hid : ((x j + Qa j * invVal : ℚ) : ℝ) =
            xR j + (QR *ᵥ aR) j / (((d : ℝ) + 1) * (s_q : ℝ)) := by
          have hQa_r : (Qa j : ℝ) = (QR *ᵥ aR) j := by
            simp [Qa, A_q, Matrix.mulVec, dotProduct, QR, Matrix.map_apply, aR]
          have hinv_r : (invVal : ℝ) = 1 / (((d : ℝ) + 1) * (s_q : ℝ)) := by
            have hdp1_nz : (d : ℝ) + 1 ≠ 0 := by positivity
            have hsq_nz : (s_q : ℝ) ≠ 0 := by dsimp [s_q]; positivity
            dsimp [invVal]; push_cast; field_simp [hdp1_nz, hsq_nz]
          push_cast; rw [hQa_r, hinv_r]; ring
        rwa [hid] at hdiff_r
      have hQ_sym : (QNext.map (Rat.cast : ℚ → ℝ)).IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply, QNext, Matrix.of_apply]
        have hQji : Q j i = Q i j := by
          have := hQ_pd.isHermitian.apply i j
          simp only [Matrix.conjTranspose_apply, star_trivial, QR, Matrix.map_apply] at this
          exact_mod_cast this
        simp only [hQji, mul_comm (Qa j) (Qa i), eq_comm (a := j) (b := i)]
      have hQ_round : ∀ i j,
          let q := aR ⬝ᵥ (QR *ᵥ aR)
          let Q_ideal := ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) •
            (QR - ((2 : ℝ) / (((d : ℝ) + 1) * q)) • Matrix.vecMulVec (QR *ᵥ aR) (QR *ᵥ aR))
          let δ_s : ℝ := ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹
          let δ_I : ℝ := (2 * (d : ℝ) + 1) * ((2 ^ pround : ℕ) : ℝ)⁻¹ +
            (1 + δ_s⁻¹) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2
          |((QNext.map (Rat.cast : ℚ → ℝ)) i j) - ((1 + 8 * δ_s) * Q_ideal i j + (if i = j then δ_I else 0))| ≤
            ((2 ^ pround : ℕ) : ℝ)⁻¹ := fun i j => by
        let raw_q := onePlus_q * (alpha_q * (Q i j - (twoDp1_q / qval) * (Qa i * Qa j))) +
          if i = j then deltaI_q else 0
        have hdiff_r : |(QNext i j : ℝ) - (raw_q : ℝ)| ≤ ((2 ^ pround : ℕ) : ℝ)⁻¹ := by
          dsimp only [QNext, Matrix.of_apply]
          exact hround_abs pround raw_q
        have hid : (raw_q : ℝ) = (1 + 8 * ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹) *
            (((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) * (QR i j - (2 / (((d : ℝ) + 1) * (aR ⬝ᵥ (QR *ᵥ aR)))) *
              ((QR *ᵥ aR) i * (QR *ᵥ aR) j))) +
            if i = j then (2 * (d : ℝ) + 1) * ((2 ^ pround : ℕ) : ℝ)⁻¹ +
              (1 + (((2 ^ (d + 10) : ℕ) : ℝ)⁻¹)⁻¹) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 else 0 := by
          have hQa_r : ∀ k, (Qa k : ℝ) = (QR *ᵥ aR) k := fun k => by
            simp [Qa, A_q, Matrix.mulVec, dotProduct, QR, Matrix.map_apply, aR]
          have hps : ps = d + 10 := rfl
          have hraw := ell_Q_round_id d pround hd (decide (i = j)) (Q i j) qval (Qa i) (Qa j)
            (QR i j) (aR ⬝ᵥ (QR *ᵥ aR)) ((QR *ᵥ aR) i) ((QR *ᵥ aR) j)
            rfl hqval_R hq_pos (hQa_r i) (hQa_r j)
          dsimp only [raw_q, onePlus_q, deltaI_q, epsR_q]
          rw [hps]
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, alpha_q, twoDp1_q] at hraw ⊢
            simpa only [hij, decide_true, ↓reduceIte] using hraw
          · simp only [hij, ↓reduceIte, alpha_q, twoDp1_q] at hraw ⊢
            simpa only [hij, decide_false, Bool.false_eq_true, ↓reduceIte] using hraw
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
          smul_eq_mul]
        rw [← hid]
        exact hdiff_r
      have hprec : 4 * (d : ℝ) * ((2 ^ pround : ℕ) : ℝ)⁻¹ +
          (1 + ((2 ^ (d + 10) : ℕ) : ℝ)) * (d : ℝ) * (((2 ^ pround : ℕ) : ℝ)⁻¹) ^ 2 ≤
          ((2 ^ (d + 10) : ℕ) : ℝ)⁻¹ * r_min ^ 2 :=
        ell_prec_bound (by dsimp only [pround, rexp, ellPround, ellRminExp])
      have hcut_a : ∀ z : Fin d → ℝ,
          (∑ j, (z j - xstarR j) ^ 2 ≤ r_min ^ 2) → 0 ≤ aR ⬝ᵥ (z - xR) := by
        intro z hz
        have h1 := hball_sat z hz i0
        have h2 : (aR ⬝ᵥ xR : ℝ) < (c i0 : ℝ) - ((2 ^ peps : ℕ) : ℝ)⁻¹ := by
          have hq := Rat.cast_lt (K := ℝ).mpr
            (show ∑ j, (A i0 j : ℚ) * x j < (c i0 : ℚ) - ((2 ^ ellPeps m L : ℕ) : ℚ)⁻¹ from hviol)
          rw [Rat.cast_sum, Rat.cast_sub, Rat.cast_intCast, Rat.cast_inv, Rat.cast_natCast] at hq
          simpa only [Rat.cast_mul, Rat.cast_intCast, dotProduct, aR, xR] using hq
        have h3 : aR ⬝ᵥ (z - xR) = (∑ j, (A i0 j : ℝ) * z j) - aR ⬝ᵥ xR := by
          simp [dotProduct, aR, xR, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hstep := real_ellipsoid_approx_step hd hQ_pd aR xR xstarR
        (fun j => (xNext j : ℝ)) (QNext.map (Rat.cast : ℚ → ℝ)) haR_ne r_min (s_q : ℝ)
        ((2 ^ pround : ℕ) : ℝ)⁻¹ hr_pos (by positivity) hball hs_lo hs_hi hx_round
        hQ_sym hQ_round hprec
      rcases hstep with ⟨hQN_pd, hQN_ball, hQN_det, hQN_ub⟩
      have hQN_ball_r : ∀ z : Fin d → ℝ, (∑ j, (z j - xstarR j) ^ 2 ≤ r_min ^ 2) →
          ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - fun j => (xNext j : ℝ))) ^ 2 ≤
            v ⬝ᵥ ((QNext.map (Rat.cast : ℚ → ℝ)) *ᵥ v) := fun z hz v =>
        hQN_ball z (hball z hz) (hcut_a z hz) v
      have h_exp_add : - 3 / (4 * ((d : ℝ) + 1)) + - (3 * (t : ℝ)) / (4 * ((d : ℝ) + 1)) =
          - (3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((d : ℝ) + 1)) := by
        rw [Nat.cast_add, Nat.cast_one]
        have hdp : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hdp]; ring
      have hQN_det_r : (QNext.map (Rat.cast : ℚ → ℝ)).det ≤
          Real.exp (- (3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((d : ℝ) + 1))) * Rsq_r ^ d := by
        calc (QNext.map (Rat.cast : ℚ → ℝ)).det
            ≤ Real.exp (- 3 / (4 * ((d : ℝ) + 1))) * QR.det := hQN_det
          _ ≤ Real.exp (- 3 / (4 * ((d : ℝ) + 1))) *
                (Real.exp (- (3 * (t : ℝ)) / (4 * ((d : ℝ) + 1))) * Rsq_r ^ d) :=
              mul_le_mul_of_nonneg_left hdet (Real.exp_pos (- 3 / (4 * ((d : ℝ) + 1)))).le
          _ = Real.exp (- (3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((d : ℝ) + 1))) * Rsq_r ^ d := by
              rw [← mul_assoc, ← Real.exp_add, h_exp_add]
      have hQN_ub_r : ∀ u : Fin d → ℝ, u ⬝ᵥ ((QNext.map (Rat.cast : ℚ → ℝ)) *ᵥ u) ≤
          ((4 ^ (t + 1) : ℕ) : ℝ) * Rsq_r * (u ⬝ᵥ u) := fun u => by
        have h1 := hQN_ub u
        have h2 := hub u
        have h4s : ((4 ^ (t + 1) : ℕ) : ℝ) = 4 * ((4 ^ t : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; rfl
        rw [h4s]; linarith
      have hQN_ball_cap : ∀ z : Fin d → ℝ,
          (∑ j, (z j - (xstar j : ℝ)) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
          ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - fun j => (xNext j : ℝ))) ^ 2 ≤
            v ⬝ᵥ ((QNext.map (Rat.cast : ℚ → ℝ)) *ᵥ v) := hQN_ball_r
      have hQN_ub_cap : ∀ u : Fin d → ℝ, u ⬝ᵥ ((QNext.map (Rat.cast : ℚ → ℝ)) *ᵥ u) ≤
          ((4 ^ (t + 1) : ℕ) : ℝ) * ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) * (u ⬝ᵥ u) := hQN_ub_r
      have hcap2_data := @ell_cap_bounds m d L (t + 1) hd ht xstar hxstar_bd
        xNext QNext hQN_pd hQN_ball_cap hQN_ub_cap
      have hcap2_true :
          (!(ellAbsLeCapVecWord (ellP_cap (ellParamsWord w)) (encodeFinVec encodeRat xNext)).isEmpty &&
           !(ellAbsLeCapMatWord (ellP_cap (ellParamsWord w)) (encodeFinMatrix encodeRat QNext)).isEmpty) = true := by
        have h1 := (ellAbsLeCapVecWord_encode ((2 ^ ellMcap m d L : ℕ) : ℚ) xNext).mpr hcap2_data.1
        have h2 := (ellAbsLeCapMatWord_encode ((2 ^ ellMcap m d L : ℕ) : ℚ) QNext).mpr hcap2_data.2
        rw [← hpcap] at h1 h2
        simp only [Bool.and_eq_true]
        exact ⟨h1, h2⟩
      rw [if_pos hcap2_true]
      exact ⟨false, xNext, QNext, rfl, Or.inr ⟨hQN_pd, hQN_ball_r, hQN_det_r, hQN_ub_r⟩⟩

private lemma ell_complete_final {m d L : ℕ}
    (xstarR : Fin d → ℝ)
    {x : Fin d → ℚ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ_pd : (Q.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hball : ∀ z : Fin d → ℝ,
      (∑ j, (z j - xstarR j) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
      ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - fun j => (x j : ℝ))) ^ 2 ≤ v ⬝ᵥ ((Q.map (Rat.cast : ℚ → ℝ)) *ᵥ v))
    (hdet : (Q.map (Rat.cast : ℚ → ℝ)).det ≤
      Real.exp (- (3 * ((ellTmax m d L : ℕ) : ℝ)) / (4 * ((d : ℝ) + 1))) *
        ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) ^ d) :
    False := by
  let W0 := ellW0 d L
  let rexp := ellRminExp m d L
  let Tmax := ellTmax m d L
  let r_min : ℝ := ((2 ^ rexp : ℕ) : ℝ)⁻¹
  let Rsq_r : ℝ := ((2 ^ (2 + d + 2 * W0) : ℕ) : ℝ)
  have hr_pos : 0 < r_min := by positivity
  let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
  let B_mat : Matrix (Fin d) (Fin d) ℝ := (r_min ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hB_pd : B_mat.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, B_mat, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, star_trivial, eq_comm]
    · simp only [star_trivial, B_mat, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hu2 : 0 < u ⬝ᵥ u := by
        have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
        refine lt_of_le_of_ne hnn fun h0 => hu (funext fun j => ?_)
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h0.symm j (Finset.mem_univ j)
        exact mul_self_eq_zero.mp this
      exact mul_pos (sq_pos_of_pos hr_pos) hu2
  have hdet_lb : B_mat.det ≤ QR.det :=
    posDef_det_le_of_le hB_pd hQ_pd fun u => by
      have h1 := ball_in_ellipsoid_lower (fun j => (x j : ℝ)) xstarR r_min hr_pos hball u
      simpa [B_mat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using h1
  have hB_det : B_mat.det = r_min ^ (2 * d) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul, mul_comm]
  rw [hB_det] at hdet_lb
  let K : ℕ := d * (2 * W0 + d + 2 + 2 * rexp) + 1
  have hTmax_eq : Tmax = 2 * (d + 1) * K := rfl
  have hexp_ge : (K : ℝ) ≤ 3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1)) := by
    rw [hTmax_eq]; push_cast
    have hdp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hpow_lt_exp : ((2 ^ K : ℕ) : ℝ) < Real.exp (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1))) := by
    have h1 : ((2 ^ K : ℕ) : ℝ) < (Real.exp 1) ^ K := by
      push_cast
      exact pow_lt_pow_left₀ h2_lt_e (by positivity) (by omega)
    rw [← Real.exp_nat_mul, mul_one] at h1
    exact h1.trans_le (Real.exp_le_exp.mpr hexp_ge)
  have hr_pos_pow : 0 < r_min ^ (2 * d) := pow_pos hr_pos _
  have hratio : Rsq_r ^ d / r_min ^ (2 * d) = ((2 ^ (K - 1) : ℕ) : ℝ) := by
    dsimp [Rsq_r, r_min, K]
    rw [inv_pow, div_inv_eq_mul, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_mul,
      ← pow_mul, ← pow_add]
    congr 2; ring
  have hcontra : Rsq_r ^ d < Real.exp (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1))) * r_min ^ (2 * d) := by
    have hpow_lt : ((2 ^ (K - 1) : ℕ) : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega)
    calc Rsq_r ^ d
        = ((2 ^ (K - 1) : ℕ) : ℝ) * r_min ^ (2 * d) := by
          rw [← hratio, div_mul_cancel₀ _ hr_pos_pow.ne']
      _ < Real.exp (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1))) * r_min ^ (2 * d) :=
          mul_lt_mul_of_pos_right (hpow_lt.trans hpow_lt_exp) hr_pos_pow
  have hdet_mul : Real.exp (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1))) * QR.det ≤ Rsq_r ^ d := by
    have h1 := mul_le_mul_of_nonneg_left hdet (Real.exp_pos (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1)))).le
    rwa [← mul_assoc, ← Real.exp_add, show 3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1)) +
        -(3 * (Tmax : ℝ)) / (4 * ((d : ℝ) + 1)) = 0 by ring, Real.exp_zero, one_mul] at h1
  have hdet_mul2 : Real.exp (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1))) * r_min ^ (2 * d) ≤
      Real.exp (3 * (Tmax : ℝ) / (4 * ((d : ℝ) + 1))) * QR.det :=
    mul_le_mul_of_nonneg_left hdet_lb (Real.exp_pos _).le
  linarith

theorem ratLPFeasibleWord_iff {m d : ℕ} (A : Fin m → Fin d → ℤ) (c : Fin m → ℤ) :
    (!(ratLPFeasibleWord (encodeLP A c)).isEmpty) = true ↔
      ∃ x : Fin d → ℚ, ∀ i : Fin m, (c i : ℚ) ≤ ∑ j : Fin d, (A i j : ℚ) * x j := by
  let w := encodeLP A c
  change (!(ratLPFeasibleWord w).isEmpty) = true ↔ _
  have hw_val : (isValidLPWord w).isEmpty = false := by
    have h := (isValidLPWord_iff w).mpr ⟨m, d, A, c, rfl⟩
    cases h0 : (isValidLPWord w).isEmpty <;> simp_all
  unfold ratLPFeasibleWord
  dsimp only
  rw [if_neg (by simp only [hw_val, Bool.false_eq_true, not_false_eq_true])]
  by_cases hno : ∀ i : Fin m, (∀ j : Fin d, A i j = 0) → c i ≤ 0
  · have hno_true : (!(lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty) = true := by
      simpa [w, encodeLP, thd4_pair4, fth4_pair4] using (lpNoPosZeroRowWord_encode A c).mpr hno
    have hno_emp : (lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty = false := by
      cases h0 : (lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty <;> simp_all
    rw [if_neg (by simp only [hno_emp, Bool.false_eq_true, not_false_eq_true])]
    by_cases hm0 : m = 0
    · subst hm0
      have hsnd : (snd4 w).isEmpty = true := by dsimp [w]; rw [encodeLP, snd4_pair4]; rfl
      rw [if_pos hsnd]
      simp only [List.isEmpty_cons, Bool.not_false, true_iff]
      exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hsnd : (snd4 w).isEmpty = false := by
        dsimp [w]; rw [encodeLP, snd4_pair4]
        cases m with | zero => omega | succ _ => rfl
      rw [if_neg (by simp only [hsnd, Bool.false_eq_true, not_false_eq_true])]
      by_cases hd0 : d = 0
      · subst hd0
        have hfst : (fst4 w).isEmpty = true := by dsimp [w]; rw [encodeLP, fst4_pair4]; rfl
        rw [if_pos hfst]
        simp only [List.isEmpty_cons, Bool.not_false, true_iff]
        refine ⟨Fin.elim0, fun i => ?_⟩
        simp only [Fin.sum_univ_zero]
        exact_mod_cast hno i (fun j => Fin.elim0 j)
      · have hfst_ne : (fst4 w).isEmpty = false := by
          dsimp [w]; rw [encodeLP, fst4_pair4]
          cases d with | zero => omega | succ _ => rfl
        rw [if_neg (by simp only [hfst_ne, Bool.false_eq_true, not_false_eq_true])]
        by_cases hd1 : d = 1
        · subst hd1
          have hfst1 : (fst4 w == [true]) = true := by
            dsimp [w]; rw [encodeLP, fst4_pair4]; rfl
          rw [if_pos hfst1]
          have hthd : thd4 w = encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)) := by
            dsimp [w]; rw [encodeLP, thd4_pair4]
          have hfth : fth4 w = encodeFinVec encodeRat (fun i => (c i : ℚ)) := by
            dsimp [w]; rw [encodeLP, fth4_pair4]
          have hno_1 : (!(lpNoPosZeroRowWord (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)))
              (encodeFinVec encodeRat (fun i => (c i : ℚ)))).isEmpty) = true := by
            rw [← hthd, ← hfth]; exact hno_true
          rw [hthd, hfth, ← lpDimOneFeasibleWord_encode A c, hno_1, Bool.true_and]
        · have hd : 2 ≤ d := by omega
          have hfst1 : (fst4 w == [true]) = false := by
            dsimp [w]; rw [encodeLP, fst4_pair4, beq_eq_false_iff_ne]
            intro he
            have := congrArg List.length he
            rw [length_unary] at this
            simp at this; omega
          rw [if_neg (by simp only [hfst1, Bool.false_eq_true, not_false_eq_true])]
          have hge : (!(isLPGe2Word w).isEmpty) = true :=
            (isLPGe2Word_iff w).mpr ⟨m, d, A, c, rfl, hd, hm, hno⟩
          let L := w.length
          let Tmax := ellTmax m d L
          have hcnt_len : (ellLoopCntWord w).length = Tmax := by
            unfold ellLoopCntWord
            rw [if_pos hge,
              show snd4 w = unary m from by dsimp [w]; rw [encodeLP, snd4_pair4],
              show fst4 w = unary d from by dsimp [w]; rw [encodeLP, fst4_pair4]]
            change (ellTmaxWord (unary m) (unary d) (unary L)).length = Tmax
            rw [ellTmaxWord_unary, length_unary]
          rw [hcnt_len, not_isEmpty_boolWord, beq_iff_eq]
          have hbound := encodeLP_bounds A c
          change d ≤ L ∧ m ≤ L ∧ (∀ i j, (A i j).natAbs ≤ 2 ^ L) ∧ (∀ i, (c i).natAbs ≤ 2 ^ L) at hbound
          constructor
          · intro hfin
            obtain ⟨_, hst⟩ := ellSoundInv hd hm A c hno Tmax
            rcases hst with hfail | ⟨b, x, Q, hst_eq, hsat_b⟩
            · rw [hfail, fst3_pair3] at hfin; exact absurd hfin (by decide)
            · rw [hst_eq, fst3_pair3] at hfin
              have hb : b = true := by
                cases b
                · exact absurd hfin (by decide)
                · rfl
              exact lp_farkas_gap A c hbound.2.2.1 hbound.2.2.2
                ⟨fun j => (x j : ℝ), fun i => by
                  have hi : (c i : ℚ) - ((2 ^ ellPeps m L : ℕ) : ℚ)⁻¹ ≤ ∑ j, (A i j : ℚ) * x j :=
                    hsat_b hb i
                  have hir := Rat.cast_le (K := ℝ).mpr hi
                  rw [Rat.cast_sub, Rat.cast_intCast, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] at hir
                  dsimp only [ellPeps] at hir
                  simpa only [Rat.cast_mul, Rat.cast_intCast] using hir⟩
          · intro hsat
            obtain ⟨xstar, hxstar_sat, hxstar_bd⟩ :=
              lp_short_witness A c hbound.2.2.1 hbound.2.2.2 hsat
            have hxstar_bd' : ∀ j, |xstar j| ≤ ((2 ^ ellW0 d L : ℕ) : ℚ) := fun j => by
              change |xstar j| ≤ ((2 ^ Branching.Short.bits (d + 1) L : ℕ) : ℚ)
              exact hxstar_bd j
            have hball_sat := ell_complete_ball_sat A c rfl hbound.2.2.1 xstar hxstar_sat
            have hInv : ∀ t ≤ Tmax,
                ∃ (b : Bool) (x : Fin d → ℚ) (Q : Matrix (Fin d) (Fin d) ℚ),
                  sndWord ((ellStepOuter^[t]) (ellLoopInitWord w)) =
                    pair3 (boolWord b) (encodeFinVec encodeRat x) (encodeFinMatrix encodeRat Q) ∧
                  (b = true ∨
                    (let xR : Fin d → ℝ := fun j => (x j : ℝ)
                     let QR : Matrix (Fin d) (Fin d) ℝ := Q.map (Rat.cast : ℚ → ℝ)
                     QR.PosDef ∧
                     (∀ z : Fin d → ℝ, (∑ j, (z j - (xstar j : ℝ)) ^ 2 ≤ (((2 ^ ellRminExp m d L : ℕ) : ℝ)⁻¹) ^ 2) →
                       ∀ v : Fin d → ℝ, (v ⬝ᵥ (z - xR)) ^ 2 ≤ v ⬝ᵥ (QR *ᵥ v)) ∧
                     QR.det ≤ Real.exp (- (3 * (t : ℝ)) / (4 * ((d : ℝ) + 1))) *
                       ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) ^ d ∧
                     (∀ u : Fin d → ℝ, u ⬝ᵥ (QR *ᵥ u) ≤
                       ((4 ^ t : ℕ) : ℝ) * ((2 ^ (2 + d + 2 * ellW0 d L) : ℕ) : ℝ) * (u ⬝ᵥ u)))) := by
              intro t ht
              induction t with
              | zero => exact ell_complete_inv_zero hd hm A c rfl hno xstar hxstar_bd'
              | succ t ih =>
                exact ell_complete_inv_step hd hm A c rfl hno ht xstar hxstar_bd' hball_sat
                  (ih (Nat.le_of_succ_le ht))
            obtain ⟨b, x, Q, hst_eq, hbody⟩ := hInv Tmax le_rfl
            rw [hst_eq, fst3_pair3]
            rcases hbody with rfl | ⟨hQ_pd, hball, hdet, _⟩
            · rfl
            · exact absurd (ell_complete_final (fun j => (xstar j : ℝ)) hQ_pd hball hdet) False.elim
  · have hno_false : (lpNoPosZeroRowWord (thd4 w) (fth4 w)).isEmpty = true := by
      have h1 := (lpNoPosZeroRowWord_encode A c).not.mpr hno
      rw [show thd4 w = encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)) by dsimp [w]; rw [encodeLP, thd4_pair4],
        show fth4 w = encodeFinVec encodeRat (fun i => (c i : ℚ)) by dsimp [w]; rw [encodeLP, fth4_pair4]]
      cases h0 : (lpNoPosZeroRowWord (encodeFinMatrix encodeRat (fun i j => (A i j : ℚ)))
          (encodeFinVec encodeRat (fun i => (c i : ℚ)))).isEmpty <;> simp_all
    rw [if_pos hno_false]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff]
    rintro ⟨x, hx⟩
    apply hno
    intro i hzero
    have hi := hx i
    have hsum0 : (∑ j, (A i j : ℚ) * x j) = 0 := Finset.sum_eq_zero fun j _ => by simp [hzero j]
    rw [hsum0] at hi
    exact_mod_cast hi


end SLC.Unconditional.VerifiersA



