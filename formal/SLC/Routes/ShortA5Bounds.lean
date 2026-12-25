import SLC.Paper.DecisionComplexity
import SLC.Paper.UniformHeight
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Appendix A.5: Algebraic Root Separation, Dyadic Interval Witnesses, and Number-Field Basic Solution Bit Bounds

This module formalizes the quantitative algebraic bit-length lemmas of Appendix A.5:

1. **Appendix A.2 / A.5 polynomial degree bound (`a2DegreeBound`, `a2DegreePoly`, `a2Degree_polyBounded`)**:
   Bounding the degree parameter `D_*` polynomially in the serialized length of `P : Rows d r`.
2. **Cauchy positive-root sandwich (`int_poly_complex_root_le`, `int_poly_pos_root_sandwich`)**:
   Explicit `2 ^ (-(B + 1))` and `2 ^ (B + 1)` bounds for positive roots of nonzero integer
   polynomials with coefficients bounded by `2 ^ B`.
3. **Algebraic root separation (`rootSepExpPoly`, `int_poly_root_separation`)**:
   Explicit `2 ^ (-rootSepExpPoly.eval (D + B))` separation between distinct real roots of
   nonzero integer polynomials via Taylor multiplicity expansion and Liouville norm bounds.
4. **Short dyadic witnesses (`dyadicWitnessPoly`, `exists_short_dyadics_in_interval`)**:
   Constructing `s` strictly increasing rationals in `(α, β)` of bit-length polynomial in
   `B + E + s`.
5. **Basic solutions over `ℚ(ρ)` (`linearSolDegreePoly`, `linearSolBitsPoly`, `number_field_linear_sol_bits`)**:
   Cramer representation of `M_ρ⁻¹ *ᵥ b_ρ` as ratios of integer polynomials in `ρ` with
   polynomial degree and bit-length bounds.
-/

namespace SLC.Routes.ShortA5Bounds

open Finset Matrix Polynomial
open SLC.Complexity SLC.Complexity.Decision SLC.Uniform

noncomputable section

/-! ## 1. Appendix A.2 / A.5 Polynomial Degree Bound -/

/-- Degree parameter `D_*` from Appendix A.2 / A.5 for `P : Rows d r`. -/
def a2DegreeBound (d r : ℕ) : ℕ :=
  let k_max := 1 + 2 * d + r
  let l_max := 1 + r
  let h_max := k_max * l_max
  (k_max * (1 + 4 * h_max) + h_max) * (1 + l_max + h_max)

/-- Explicit `Polynomial ℕ` bounding `a2DegreeBound d r` in `w.length`. -/
def a2DegreePoly : Polynomial ℕ :=
  let kPoly : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  let lPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 1
  let hPoly : Polynomial ℕ := kPoly * lPoly
  (kPoly * (Polynomial.C 1 + Polynomial.C 4 * hPoly) + hPoly) *
    (Polynomial.C 1 + lPoly + hPoly)

theorem a2Degree_polyBounded {d r : ℕ} (P : Rows d r) :
    let w := Decision.encodePackedRows ⟨d, r, P⟩
    a2DegreeBound d r ≤ a2DegreePoly.eval w.length := by
  intro w
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hd : d ≤ w.length := hconv.1
  have hr : r ≤ w.length := hconv.2.1
  set L := w.length
  set k_max := 1 + 2 * d + r
  set l_max := 1 + r
  set h_max := k_max * l_max
  have hk : k_max ≤ 3 * L + 1 := by dsimp [k_max]; omega
  have hl : l_max ≤ L + 1 := by dsimp [l_max]; omega
  have hh : h_max ≤ (3 * L + 1) * (L + 1) := Nat.mul_le_mul hk hl
  dsimp only [a2DegreeBound, a2DegreePoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  change (k_max * (1 + 4 * h_max) + h_max) * (1 + l_max + h_max) ≤
    ((3 * L + 1) * (1 + 4 * ((3 * L + 1) * (L + 1))) + (3 * L + 1) * (L + 1)) *
      (1 + (L + 1) + (3 * L + 1) * (L + 1))
  gcongr

/-! ## 2. Cauchy Positive-Root Sandwich -/

private theorem aeval_ofReal_int (p : ℤ[X]) (α : ℝ) :
    Polynomial.aeval (α : ℂ) p = ((Polynomial.aeval α p : ℝ) : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_self p.natDegree),
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (Nat.lt_succ_self p.natDegree),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_intCast, eq_intCast, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow]

private theorem int_poly_complex_root_le_aux {f : Polynomial ℤ} (hf : f ≠ 0) {B : ℕ}
    (hcoeff : ∀ i, (f.coeff i).natAbs ≤ 2 ^ B) {z : ℂ} (hz : Polynomial.aeval z f = 0) :
    ‖z‖ ≤ (2 : ℝ) ^ (B + 1) := by
  by_contra hlt
  push Not at hlt
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  have hpowB1 : (2 : ℝ) ^ (B + 1) = (2 : ℝ) ^ B + (2 : ℝ) ^ B := by
    rw [pow_succ, mul_two]
  have hz_gt : 1 + (2 : ℝ) ^ B < ‖z‖ := by linarith
  have hz_sub_pos : 0 < ‖z‖ - 1 := by linarith
  have hB_lt : (2 : ℝ) ^ B < ‖z‖ - 1 := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  set d := f.natDegree
  have hlead_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hfeq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0'
    rw [hfeq, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hz
    have hlead0 : f.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, show f.natDegree = 0 from hd0']
      exact hz
    exact hlead_ne hlead0
  have heval_sum : Polynomial.aeval z f =
      (f.leadingCoeff : ℂ) * z ^ d + ∑ i ∈ range d, (f.coeff i : ℂ) * z ^ i := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_of_le (le_refl d)),
      Finset.sum_range_succ, add_comm]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [eq_intCast]
  rw [heval_sum] at hz
  have hlead_eq : (f.leadingCoeff : ℂ) * z ^ d = -∑ i ∈ range d, (f.coeff i : ℂ) * z ^ i :=
    eq_neg_of_add_eq_zero_left hz
  have hlead_abs1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlead_ne
    exact_mod_cast h1
  have hnorm_lead : ‖z‖ ^ d ≤ ‖(f.leadingCoeff : ℂ) * z ^ d‖ := by
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg z) d) hlead_abs1
  have hnorm_sum : ‖-∑ i ∈ range d, (f.coeff i : ℂ) * z ^ i‖ ≤
      (2 : ℝ) ^ B * ∑ i ∈ range d, ‖z‖ ^ i := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    have hci : |(f.coeff i : ℝ)| ≤ (2 : ℝ) ^ B := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hcoeff i
    exact mul_le_mul_of_nonneg_right hci (pow_nonneg (norm_nonneg z) i)
  have hchain : ‖z‖ ^ d ≤ (2 : ℝ) ^ B * ∑ i ∈ range d, ‖z‖ ^ i := by
    calc
      ‖z‖ ^ d ≤ ‖(f.leadingCoeff : ℂ) * z ^ d‖ := hnorm_lead
      _ = ‖-∑ i ∈ range d, (f.coeff i : ℂ) * z ^ i‖ := by rw [hlead_eq]
      _ ≤ (2 : ℝ) ^ B * ∑ i ∈ range d, ‖z‖ ^ i := hnorm_sum
  have hgeom : (‖z‖ - 1) * ∑ i ∈ range d, ‖z‖ ^ i = ‖z‖ ^ d - 1 := by
    rw [mul_comm]
    exact geom_sum_mul ‖z‖ d
  have hmul : (‖z‖ - 1) * ‖z‖ ^ d ≤ (2 : ℝ) ^ B * (‖z‖ ^ d - 1) := by
    calc
      (‖z‖ - 1) * ‖z‖ ^ d ≤ (‖z‖ - 1) * ((2 : ℝ) ^ B * ∑ i ∈ range d, ‖z‖ ^ i) :=
        mul_le_mul_of_nonneg_left hchain hz_sub_pos.le
      _ = (2 : ℝ) ^ B * ((‖z‖ - 1) * ∑ i ∈ range d, ‖z‖ ^ i) := by ring
      _ = (2 : ℝ) ^ B * (‖z‖ ^ d - 1) := by rw [hgeom]
  have hzpow_pos : 0 < ‖z‖ ^ d := pow_pos hz_pos d
  have hlt1 : (2 : ℝ) ^ B * (‖z‖ ^ d - 1) < (2 : ℝ) ^ B * ‖z‖ ^ d := by
    gcongr
    linarith
  have hlt2 : (2 : ℝ) ^ B * ‖z‖ ^ d < (‖z‖ - 1) * ‖z‖ ^ d :=
    mul_lt_mul_of_pos_right hB_lt hzpow_pos
  linarith

/-- Complex Cauchy upper bound: any complex root `z` of a nonzero integer polynomial `f`
with coefficient magnitudes `≤ 2 ^ B` satisfies `‖z‖ ≤ 2 ^ (B + 1)`. -/
theorem int_poly_complex_root_le {f : Polynomial ℤ} (hf : f ≠ 0) {B : ℕ}
    (hcoeff : ∀ i, (f.coeff i).natAbs ≤ 2 ^ B) {z : ℂ} (hz : Polynomial.aeval z f = 0) :
    ‖z‖ ≤ (2 : ℝ) ^ (B + 1) :=
  int_poly_complex_root_le_aux hf hcoeff hz

/-- Cauchy positive-root sandwich: any positive real root `α` of a nonzero integer polynomial `f`
with `f.natDegree ≤ D` and coefficients bounded by `2 ^ B` satisfies
`(2 ^ (B + 1))⁻¹ ≤ α ≤ 2 ^ (B + 1)`. -/
theorem int_poly_pos_root_sandwich {f : Polynomial ℤ} (hf : f ≠ 0) {D B : ℕ}
    (_hdeg : f.natDegree ≤ D) (hcoeff : ∀ i, (f.coeff i).natAbs ≤ 2 ^ B)
    {α : ℝ} (hpos : 0 < α) (hroot : Polynomial.aeval α f = 0) :
    ((2 : ℝ) ^ (B + 1))⁻¹ ≤ α ∧ α ≤ (2 : ℝ) ^ (B + 1) := by
  have hupper : α ≤ (2 : ℝ) ^ (B + 1) := by
    have hrootC : Polynomial.aeval (α : ℂ) f = 0 := by
      rw [aeval_ofReal_int, hroot, Complex.ofReal_zero]
    have hnorm := int_poly_complex_root_le_aux hf hcoeff hrootC
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] using hnorm
  refine ⟨?_, hupper⟩
  by_contra hlt
  push Not at hlt
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    linarith
  have hinv_le_half : ((2 : ℝ) ^ (B + 1))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact hpow_ge2
  have hα_lt_half : α < 1 / 2 := hlt.trans_le hinv_le_half
  have h1_sub_α_gt : 1 / 2 < 1 - α := by linarith
  have h2B_α_lt : (2 : ℝ) ^ B * α < 1 / 2 := by
    calc
      (2 : ℝ) ^ B * α < (2 : ℝ) ^ B * ((2 : ℝ) ^ (B + 1))⁻¹ := by gcongr
      _ = 1 / 2 := by
        rw [pow_succ']
        have h2B0 : (2 : ℝ) ^ B ≠ 0 := by positivity
        field_simp [h2B0]
  set v := f.natTrailingDegree
  have hcv_ne : f.coeff v ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  have hcv_ge1 : (1 : ℝ) ≤ |(f.coeff v : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |f.coeff v| := Int.one_le_abs hcv_ne
    exact_mod_cast h1
  have hv_le : v ≤ f.natDegree := Polynomial.natTrailingDegree_le_natDegree (p := f)
  have heval : Polynomial.aeval α f =
      ∑ k ∈ Ico v (f.natDegree + 1), (f.coeff k : ℝ) * α ^ k := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (Nat.lt_succ_of_le (le_refl f.natDegree))]
    have hsplit : range (f.natDegree + 1) = range v ∪ Ico v (f.natDegree + 1) := by
      ext k; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (range v) (Ico v (f.natDegree + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ k ∈ range v, algebraMap ℤ ℝ (f.coeff k) * α ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (mem_range.mp hk), map_zero, zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_intCast]
  rw [heval, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.lt_succ_of_le hv_le),
    Finset.sum_insert (by simp)] at hroot
  have hcv_eq : (f.coeff v : ℝ) * α ^ v =
      -∑ k ∈ Ico (v + 1) (f.natDegree + 1), (f.coeff k : ℝ) * α ^ k :=
    eq_neg_of_add_eq_zero_left hroot
  have hbound : |(f.coeff v : ℝ)| * α ^ v ≤
      (2 : ℝ) ^ B * α ^ (v + 1) * ∑ j ∈ range (f.natDegree - v), α ^ j := by
    calc
      |(f.coeff v : ℝ)| * α ^ v = |(f.coeff v : ℝ) * α ^ v| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hpos.le v)]
      _ = |∑ k ∈ Ico (v + 1) (f.natDegree + 1), (f.coeff k : ℝ) * α ^ k| := by
        rw [hcv_eq, abs_neg]
      _ ≤ ∑ k ∈ Ico (v + 1) (f.natDegree + 1), |(f.coeff k : ℝ) * α ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico (v + 1) (f.natDegree + 1), (2 : ℝ) ^ B * α ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hpos.le k)]
        have hci : |(f.coeff k : ℝ)| ≤ (2 : ℝ) ^ B := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast hcoeff k
        exact mul_le_mul_of_nonneg_right hci (pow_nonneg hpos.le k)
      _ = (2 : ℝ) ^ B * α ^ (v + 1) * ∑ j ∈ range (f.natDegree - v), α ^ j := by
        rw [Finset.mul_sum]
        have hbij : ∑ j ∈ range (f.natDegree - v), ((2 : ℝ) ^ B * α ^ (v + 1)) * α ^ j =
            ∑ k ∈ Ico (v + 1) (f.natDegree + 1), (2 : ℝ) ^ B * α ^ k := by
          refine Finset.sum_bij (fun j _ => v + 1 + j) ?_ ?_ ?_ ?_
          · intro j hj
            have hj_lt : j < f.natDegree - v := mem_range.mp hj
            rw [mem_Ico]
            refine ⟨Nat.le_add_right (v + 1) j, ?_⟩
            have h1 : v + 1 + j = v + (j + 1) := by ring
            have h2 : v + (j + 1) ≤ v + (f.natDegree - v) := Nat.add_le_add_left hj_lt v
            have h3 : v + (f.natDegree - v) = f.natDegree := Nat.add_sub_of_le hv_le
            refine Nat.lt_succ_of_le ?_
            rw [h1]
            exact h2.trans_eq h3
          · intro a _ b _ h; exact Nat.add_left_cancel h
          · intro k hk
            have hk1 : v + 1 ≤ k := (mem_Ico.mp hk).1
            have hk2 : k < f.natDegree + 1 := (mem_Ico.mp hk).2
            refine ⟨k - (v + 1), mem_range.mpr ?_, ?_⟩
            · rw [Nat.lt_sub_iff_add_lt]
              have hk_le_deg : k ≤ f.natDegree := Nat.lt_succ_iff.mp hk2
              exact Nat.lt_of_lt_of_le (by omega : k - (v + 1) + v < k) hk_le_deg
            · exact Nat.add_sub_of_le hk1
          · intro j _; rw [mul_assoc, ← pow_add]
        exact hbij.symm
  have hgeom : (1 - α) * ∑ j ∈ range (f.natDegree - v), α ^ j ≤ 1 := by
    have hmul : (∑ j ∈ range (f.natDegree - v), α ^ j) * (1 - α) = 1 - α ^ (f.natDegree - v) :=
      geom_sum_mul_neg α (f.natDegree - v)
    have h1m : (1 - α) * ∑ j ∈ range (f.natDegree - v), α ^ j = 1 - α ^ (f.natDegree - v) := by
      rw [mul_comm, hmul]
    rw [h1m]
    linarith [pow_nonneg hpos.le (f.natDegree - v)]
  have hsum_le : ∑ j ∈ range (f.natDegree - v), α ^ j ≤ (1 - α)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith), mul_comm]
    exact hgeom
  have hv_pos : 0 < α ^ v := pow_pos hpos v
  have h1_le : α ^ v ≤ (2 : ℝ) ^ B * α ^ (v + 1) * (1 - α)⁻¹ := by
    calc
      α ^ v ≤ |(f.coeff v : ℝ)| * α ^ v := le_mul_of_one_le_left hv_pos.le hcv_ge1
      _ ≤ (2 : ℝ) ^ B * α ^ (v + 1) * ∑ j ∈ range (f.natDegree - v), α ^ j := hbound
      _ ≤ (2 : ℝ) ^ B * α ^ (v + 1) * (1 - α)⁻¹ := by gcongr
  have h1_le' : α ^ v ≤ ((2 : ℝ) ^ B * α * (1 - α)⁻¹) * α ^ v := by
    calc
      α ^ v ≤ (2 : ℝ) ^ B * α ^ (v + 1) * (1 - α)⁻¹ := h1_le
      _ = ((2 : ℝ) ^ B * α * (1 - α)⁻¹) * α ^ v := by rw [pow_succ]; ring
  have hfrac_ge1 : 1 ≤ (2 : ℝ) ^ B * α * (1 - α)⁻¹ :=
    le_of_mul_le_mul_right (by simpa using h1_le') hv_pos
  have hfrac_lt1 : (2 : ℝ) ^ B * α * (1 - α)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  linarith

/-! ## 3. Algebraic Root Separation Bound -/

private theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    omega

private theorem two_mul_add_one_le_two_pow (n : ℕ) : 2 * n + 1 ≤ 2 ^ (n + 1) := by
  have h := nat_add_one_le_two_pow n
  rw [pow_succ']
  omega

private theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private theorem height_derivative {p : ℤ[X]} {M H : ℕ}
    (hdeg : p.natDegree ≤ M) (hp : Height p H) :
    (Polynomial.derivative p).natDegree ≤ M ∧ Height (Polynomial.derivative p) (M * H) := by
  refine ⟨(Polynomial.natDegree_derivative_le p).trans (Nat.sub_le_of_le_add (by omega)), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : M < k + 1
  · have hgt : p.natDegree < k + 1 := lt_of_le_of_lt hdeg hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, abs_zero]
    positivity
  · push Not at hk
    rw [abs_mul]
    have h1 : |(k + 1 : ℤ)| ≤ (M : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hk
    have h2 : |p.coeff (k + 1)| ≤ (H : ℤ) := hp (k + 1)
    rw [Nat.cast_mul, mul_comm ((M : ℤ)) ((H : ℤ))]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

private theorem height_iterate_derivative {p : ℤ[X]} {M H : ℕ}
    (hdeg : p.natDegree ≤ M) (hp : Height p H) (j : ℕ) :
    (Polynomial.derivative^[j] p).natDegree ≤ M ∧
      Height (Polynomial.derivative^[j] p) (M ^ j * H) := by
  induction j with
  | zero => simpa using ⟨hdeg, hp⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hd, hh⟩ := height_derivative ih.1 ih.2
    refine ⟨hd, ?_⟩
    rw [pow_succ', mul_assoc]
    exact hh

private theorem iterate_derivative_comp_add_C (P : ℝ[X]) (α : ℝ) (j : ℕ) :
    Polynomial.derivative^[j] (P.comp (Polynomial.X + Polynomial.C α)) =
      (Polynomial.derivative^[j] P).comp (Polynomial.X + Polynomial.C α) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
      add_zero, one_mul, Function.iterate_succ_apply']

private theorem coeff_iterate_derivative_real (T : ℝ[X]) (j i : ℕ) :
    (Polynomial.derivative^[j] T).coeff i =
      (((i + j).descFactorial j : ℕ) : ℝ) * T.coeff (i + j) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (i + 1)]
    have hdesc : (i + (j + 1)).descFactorial (j + 1) =
        (i + 1 + j).descFactorial j * (i + 1) := by
      rw [Nat.descFactorial_succ]
      have h1 : i + (j + 1) - j = i + 1 := by omega
      have h2 : i + (j + 1) = i + 1 + j := by omega
      rw [h1, h2, mul_comm]
    rw [hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hidx : i + 1 + j = i + (j + 1) := by omega
    rw [hidx]
    ring

private theorem eval_zero_iterate_derivative_real (T : ℝ[X]) (j : ℕ) :
    (Polynomial.derivative^[j] T).eval 0 = (j.factorial : ℝ) * T.coeff j := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_iterate_derivative_real T j 0, zero_add,
    Nat.descFactorial_self]

private theorem iterate_derivative_map_int_real (g : ℤ[X]) (j : ℕ) :
    Polynomial.derivative^[j] (g.map (algebraMap ℤ ℝ)) =
      (Polynomial.derivative^[j] g).map (algebraMap ℤ ℝ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_map, Function.iterate_succ_apply']

private theorem aeval_algHom_int {A B : Type*} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (x : A) (p : ℤ[X]) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ A) (Nat.lt_succ_self p.natDegree),
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ B) (Nat.lt_succ_self p.natDegree),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eq_intCast, eq_intCast, map_intCast]

private theorem multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private theorem multiset_norm_prod_le (s : Multiset ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ μ ∈ s, ‖μ‖ ≤ M) : (s.map norm).prod ≤ M ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha : ‖a‖ ≤ M := h a (Multiset.mem_cons_self a s)
    have hs : (s.map norm).prod ≤ M ^ s.card :=
      ih fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ)
    exact mul_le_mul ha hs (Multiset.prod_nonneg fun x hx => by
      obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg μ) hM

private theorem isIntegral_leadingCoeff_mul_root {f : ℤ[X]} (hf : f ≠ 0)
    {K : Type*} [Field K] [CharZero K] [Algebra ℤ K] {r : K} (hr : Polynomial.aeval r f = 0) :
    IsIntegral ℤ ((f.leadingCoeff : K) * r) := by
  set d := f.natDegree
  set c := f.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hfeq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0'
    rw [hfeq, Polynomial.aeval_C, eq_intCast] at hr
    have hc0 : c = 0 := by
      dsimp [c]
      rw [Polynomial.leadingCoeff, show f.natDegree = 0 from hd0']
      exact Int.cast_injective (hr.trans Int.cast_zero.symm)
    exact hc_ne hc0
  let Q : ℤ[X] := ∑ i ∈ range d, Polynomial.C (f.coeff i * c ^ (d - 1 - i)) * Polynomial.X ^ i
  have hQ_natDeg : Q.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi_lt : i < d := mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hQ_lt : Q.natDegree < d := lt_of_le_of_lt hQ_natDeg (Nat.sub_lt hd_pos zero_lt_one)
  have hQ_deg : Q.degree < d := Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hQ_lt)
  refine ⟨Polynomial.X ^ d + Q, Polynomial.monic_X_pow_add hQ_deg, ?_⟩
  have hev_f : Polynomial.aeval r f =
      (c : K) * r ^ d + ∑ i ∈ range d, (f.coeff i : K) * r ^ i := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ K) (Nat.lt_succ_of_le (le_refl d)),
      Finset.sum_range_succ, add_comm]
    congr 1
    · dsimp [c]; rw [Polynomial.leadingCoeff, eq_intCast]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_intCast]
  have hev_M : Polynomial.aeval ((c : K) * r) (Polynomial.X ^ d + Q) =
      (c : K) ^ (d - 1) * Polynomial.aeval r f := by
    rw [map_add, Polynomial.aeval_X_pow, map_sum]
    have hQ_ev : ∑ i ∈ range d, Polynomial.aeval ((c : K) * r)
        (Polynomial.C (f.coeff i * c ^ (d - 1 - i)) * Polynomial.X ^ i) =
        (c : K) ^ (d - 1) * ∑ i ∈ range d, (f.coeff i : K) * r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < d := mem_range.mp hi
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_intCast, Int.cast_mul,
        Int.cast_pow, mul_pow]
      have hpow : (c : K) ^ (d - 1 - i) * (c : K) ^ i = (c : K) ^ (d - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        (f.coeff i : K) * (c : K) ^ (d - 1 - i) * ((c : K) ^ i * r ^ i)
          = (f.coeff i : K) * ((c : K) ^ (d - 1 - i) * (c : K) ^ i) * r ^ i := by ring
        _ = (f.coeff i : K) * (c : K) ^ (d - 1) * r ^ i := by rw [hpow]
        _ = (c : K) ^ (d - 1) * ((f.coeff i : K) * r ^ i) := by ring
    rw [hQ_ev, hev_f]
    have hpow_d : (c : K) ^ d = (c : K) ^ (d - 1) * (c : K) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [mul_pow, hpow_d]
    ring
  change Polynomial.aeval ((c : K) * r) (Polynomial.X ^ d + Q) = 0
  rw [hev_M, hr, mul_zero]

private theorem eval_poly_complex_bound {G : ℤ[X]} {D_G E_G : ℕ}
    (hdeg : G.natDegree ≤ D_G) (hH : Height G (2 ^ E_G))
    {z : ℂ} {B : ℕ} (hz : ‖z‖ ≤ (2 : ℝ) ^ (B + 1)) :
    ‖Polynomial.aeval z G‖ ≤
      (D_G + 1 : ℝ) * (2 : ℝ) ^ E_G * ((2 : ℝ) ^ (B + 1)) ^ D_G := by
  have hev : Polynomial.aeval z G = ∑ i ∈ range (D_G + 1), (G.coeff i : ℂ) * z ^ i := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_intCast]
  rw [hev]
  refine (norm_sum_le _ _).trans ?_
  have h2B1 : (1 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := one_le_pow₀ (by norm_num)
  calc
    ∑ i ∈ range (D_G + 1), ‖(G.coeff i : ℂ) * z ^ i‖
      ≤ ∑ _i ∈ range (D_G + 1), (2 : ℝ) ^ E_G * ((2 : ℝ) ^ (B + 1)) ^ D_G := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ D_G := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [norm_mul, Complex.norm_intCast, norm_pow]
        have hci : |(G.coeff i : ℝ)| ≤ (2 : ℝ) ^ E_G := by exact_mod_cast hH i
        have hzi : ‖z‖ ^ i ≤ ((2 : ℝ) ^ (B + 1)) ^ D_G :=
          (pow_le_pow_left₀ (norm_nonneg z) hz i).trans (pow_le_pow_right₀ h2B1 hi_le)
        exact mul_le_mul hci hzi (pow_nonneg (norm_nonneg z) i) (by positivity)
    _ = (D_G + 1 : ℝ) * (2 : ℝ) ^ E_G * ((2 : ℝ) ^ (B + 1)) ^ D_G := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private theorem liouville_eval_lower_bound {f₁ G : ℤ[X]} (hf₁ : f₁ ≠ 0) {D B D_G E_G : ℕ}
    (hdeg₁ : f₁.natDegree ≤ D) (hcoeff₁ : ∀ i, (f₁.coeff i).natAbs ≤ 2 ^ B)
    {α : ℝ} (hα : Polynomial.aeval α f₁ = 0)
    (hdegG : G.natDegree ≤ D_G) (hHG : Height G (2 ^ E_G))
    (hG_ne : Polynomial.aeval α G ≠ 0) :
    1 ≤ (2 : ℝ) ^ (B * D_G + D * (B * D_G + D_G + E_G + D_G * (B + 1))) *
      |Polynomial.aeval α G| := by
  let f₁Q : ℚ[X] := f₁.map (algebraMap ℤ ℚ)
  have hf₁Q_ne : f₁Q ≠ 0 := by
    intro h0
    apply hf₁
    ext i
    have hi := congrArg (fun p : ℚ[X] => p.coeff i) h0
    simpa [f₁Q] using hi
  have hαQ : Polynomial.aeval α f₁Q = 0 := by
    dsimp only [f₁Q]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ := by
      ext z; simp
    rw [hcomp, ← Polynomial.aeval_def]
    exact hα
  have hα_intQ : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp ⟨f₁Q, hf₁Q_ne, hαQ⟩
  let c : ℤ := f₁.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf₁
  have hc_abs : c.natAbs ≤ 2 ^ B := hcoeff₁ f₁.natDegree
  let w : ℝ := ((c ^ D_G : ℤ) : ℝ) * Polynomial.aeval α G
  have hw_ne : w ≠ 0 := by
    apply mul_ne_zero
    · exact Int.cast_ne_zero.mpr (pow_ne_zero D_G hc_ne)
    · exact hG_ne
  have hcr_int : IsIntegral ℤ ((c : ℝ) * α) := isIntegral_leadingCoeff_mul_root hf₁ hα
  have hw_sum : w = ∑ i ∈ range (D_G + 1),
      ((G.coeff i * c ^ (D_G - i) : ℤ) : ℝ) * ((c : ℝ) * α) ^ i := by
    have hG_ev : Polynomial.aeval α G = ∑ i ∈ range (D_G + 1), (G.coeff i : ℝ) * α ^ i := by
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (Nat.lt_succ_of_le hdegG)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_intCast]
    dsimp only [w]
    rw [hG_ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ D_G := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, mul_pow]
    have hpow : (c : ℝ) ^ (D_G - i) * (c : ℝ) ^ i = (c : ℝ) ^ D_G := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    calc
      (c : ℝ) ^ D_G * ((G.coeff i : ℝ) * α ^ i)
        = (G.coeff i : ℝ) * (c : ℝ) ^ D_G * α ^ i := by ring
      _ = (G.coeff i : ℝ) * ((c : ℝ) ^ (D_G - i) * (c : ℝ) ^ i) * α ^ i := by rw [hpow]
      _ = (G.coeff i : ℝ) * (c : ℝ) ^ (D_G - i) * ((c : ℝ) ^ i * α ^ i) := by ring
  have hw_int : IsIntegral ℤ w := by
    rw [hw_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    exact IsIntegral.mul isIntegral_algebraMap (hcr_int.pow i)
  have hw_intQ : IsIntegral ℚ w := hw_int.tower_top
  let m : ℤ[X] := minpoly ℤ w
  let mQ : ℚ[X] := minpoly ℚ w
  have hm_monic : m.Monic := minpoly.monic hw_int
  have hmQ_eq : mQ = m.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hw_int
  have hm_coeff0_ne : m.coeff 0 ≠ 0 := by
    intro h0
    have hmQ0 : mQ.coeff 0 = 0 := by
      rw [hmQ_eq, Polynomial.coeff_map, h0, map_zero]
    have hdvdX : Polynomial.X ∣ mQ := Polynomial.X_dvd_iff.mpr hmQ0
    rcases hdvdX with ⟨Q, hQ⟩
    have hirr : Irreducible mQ := minpoly.irreducible hw_intQ
    have hunit : IsUnit Q := by
      rcases hirr.isUnit_or_isUnit hQ with hX | hU
      · exfalso
        exact Polynomial.not_isUnit_X hX
      · exact hU
    have h0' : Polynomial.aeval w mQ = 0 := minpoly.aeval ℚ w
    rw [hQ, map_mul, Polynomial.aeval_X, mul_eq_zero] at h0'
    rcases h0' with hw0 | hQ0
    · exact hw_ne hw0
    · exact (hunit.map (Polynomial.aeval w : ℚ[X] →ₐ[ℚ] ℝ)).ne_zero hQ0
  let Kα := IntermediateField.adjoin ℚ ({α} : Set ℝ)
  let Kw := IntermediateField.adjoin ℚ ({w} : Set ℝ)
  have hα_mem : α ∈ Kα := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)
  have hw_mem : w ∈ Kα := by
    have hG_mem : Polynomial.aeval α G ∈ Kα := by
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (Nat.lt_succ_of_le hdegG)]
      refine Kα.sum_mem fun i _ => Kα.mul_mem ?_ (Kα.pow_mem hα_mem i)
      rw [eq_intCast]
      exact Kα.intCast_mem _
    exact Kα.mul_mem (Kα.intCast_mem _) hG_mem
  have hKw_le : Kw ≤ Kα := IntermediateField.adjoin_simple_le_iff.mpr hw_mem
  have hm_deg : m.natDegree ≤ D := by
    have hdeg_m : m.natDegree = mQ.natDegree := by
      rw [hmQ_eq, hm_monic.natDegree_map]
    have hfin_w : mQ.natDegree = Module.finrank ℚ Kw := by
      dsimp only [mQ, Kw]
      exact (IntermediateField.adjoin.finrank hw_intQ).symm
    have hfin_α : (minpoly ℚ α).natDegree = Module.finrank ℚ Kα := by
      dsimp only [Kα]
      exact (IntermediateField.adjoin.finrank hα_intQ).symm
    haveI : FiniteDimensional ℚ Kα := IntermediateField.adjoin.finiteDimensional hα_intQ
    have hfin_le : Module.finrank ℚ Kw ≤ Module.finrank ℚ Kα :=
      (IntermediateField.inclusion hKw_le).toLinearMap.finrank_le_finrank_of_injective
        (IntermediateField.inclusion hKw_le).injective
    have hdvd : minpoly ℚ α ∣ f₁Q := minpoly.dvd ℚ α hαQ
    have hmin_le : (minpoly ℚ α).natDegree ≤ f₁Q.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hf₁Q_ne
    rw [hdeg_m, hfin_w]
    exact hfin_le.trans (hfin_α ▸ hmin_le.trans (Polynomial.natDegree_map_le.trans hdeg₁))
  let mC : ℂ[X] := m.map (algebraMap ℤ ℂ)
  have hmC_monic : mC.Monic := hm_monic.map _
  have hmC_ne : mC ≠ 0 := hmC_monic.ne_zero
  have hmC_splits : mC.Splits := IsAlgClosed.splits _
  have hmC_coeff0 : mC.coeff 0 = (-1) ^ mC.natDegree * mC.roots.prod :=
    hmC_splits.coeff_zero_eq_prod_roots_of_monic hmC_monic
  have hw_mem_roots : (w : ℂ) ∈ mC.roots := by
    rw [Polynomial.mem_roots hmC_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
      aeval_ofReal_int]
    have h0 : Polynomial.aeval w m = 0 := minpoly.aeval ℤ w
    rw [h0, Complex.ofReal_zero]
  have hmC_abs0 : (1 : ℝ) ≤ ‖(w : ℂ)‖ * ((mC.roots.erase (w : ℂ)).map norm).prod := by
    have h1 : (1 : ℝ) ≤ |(m.coeff 0 : ℝ)| := by
      have h1z : (1 : ℤ) ≤ |m.coeff 0| := Int.one_le_abs hm_coeff0_ne
      exact_mod_cast h1z
    have hnorm0 : ‖mC.coeff 0‖ = |(m.coeff 0 : ℝ)| := by
      rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
    have hprod_norm : ‖mC.coeff 0‖ = (mC.roots.map norm).prod := by
      rw [hmC_coeff0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        multiset_norm_prod]
    have hmult : (mC.roots.map norm).prod =
        ‖(w : ℂ)‖ * ((mC.roots.erase (w : ℂ)).map norm).prod := by
      have hcons := Multiset.cons_erase hw_mem_roots
      conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
    rw [← hmult, ← hprod_norm, hnorm0]
    exact h1
  have hroot_bound : ∀ μ ∈ mC.roots,
      ‖μ‖ ≤ (2 : ℝ) ^ (B * D_G + D_G + E_G + D_G * (B + 1)) := by
    intro μ hμ
    have hμ_root : Polynomial.aeval μ mQ = 0 := by
      have hμ_mC : Polynomial.aeval μ m = 0 := by
        have hr := (Polynomial.mem_roots hmC_ne).mp hμ
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr
        exact hr
      rw [hmQ_eq, Polynomial.aeval_map_algebraMap]
      exact hμ_mC
    let τ : Kw →ₐ[ℚ] ℂ :=
      (IntermediateField.adjoin.powerBasis hw_intQ).lift μ (by
        rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
        exact hμ_root)
    have hτ_gen : τ (IntermediateField.AdjoinSimple.gen ℚ w) = μ := by
      dsimp only [τ]
      conv_lhs => arg 2; rw [← IntermediateField.adjoin.powerBasis_gen hw_intQ]
      exact PowerBasis.lift_gen _ _ _
    let incl : Kw →ₐ[ℚ] Kα := IntermediateField.inclusion hKw_le
    letI : Algebra Kw Kα := incl.toRingHom.toAlgebra
    letI : IsScalarTower ℚ Kw Kα := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra Kw ℂ := τ.toRingHom.toAlgebra
    haveI : FiniteDimensional ℚ Kα := IntermediateField.adjoin.finiteDimensional hα_intQ
    haveI : FiniteDimensional Kw Kα := FiniteDimensional.right ℚ Kw Kα
    haveI : Algebra.IsAlgebraic Kw Kα := Algebra.IsAlgebraic.of_finite Kw Kα
    let σ_Kw : Kα →ₐ[Kw] ℂ := IsAlgClosed.lift
    let σ : Kα →ₐ[ℚ] ℂ := σ_Kw.restrictScalars ℚ
    have hσ_incl : σ (incl (IntermediateField.AdjoinSimple.gen ℚ w)) = μ := by
      change σ_Kw (algebraMap Kw Kα (IntermediateField.AdjoinSimple.gen ℚ w)) = μ
      rw [AlgHom.commutes]
      exact hτ_gen
    have hKα_aeval : ∀ (p : ℤ[X]),
        ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) p : Kα) : ℝ) =
          Polynomial.aeval α p := by
      intro p
      have h1 := aeval_algHom_int Kα.val (IntermediateField.AdjoinSimple.gen ℚ α) p
      simpa [IntermediateField.AdjoinSimple.coe_gen] using h1
    have hgen_eq : incl (IntermediateField.AdjoinSimple.gen ℚ w) =
        ((c ^ D_G : ℤ) : Kα) * Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) G := by
      apply Kα.val.injective
      change (incl (IntermediateField.AdjoinSimple.gen ℚ w) : ℝ) =
        (((c ^ D_G : ℤ) : Kα) * Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) G : ℝ)
      have h1 : (incl (IntermediateField.AdjoinSimple.gen ℚ w) : ℝ) = w := rfl
      have h2 : (((c ^ D_G : ℤ) : Kα) *
          Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) G : ℝ) = w := by
        dsimp only [w]
        change Kα.val (((c ^ D_G : ℤ) : Kα) *
          Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) G) = _
        rw [map_mul, map_intCast]
        congr 1
        exact hKα_aeval G
      rw [h1, h2]
    have hσ_α : Polynomial.aeval (σ (IntermediateField.AdjoinSimple.gen ℚ α)) f₁ = 0 := by
      have h0 : Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) f₁ = 0 := by
        apply Kα.val.injective
        change ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ α) f₁ : Kα) : ℝ) = 0
        rw [hKα_aeval f₁, hα]
      rw [← aeval_algHom_int σ (IntermediateField.AdjoinSimple.gen ℚ α) f₁, h0, map_zero]
    have hσ_α_le : ‖σ (IntermediateField.AdjoinSimple.gen ℚ α)‖ ≤ (2 : ℝ) ^ (B + 1) :=
      int_poly_complex_root_le hf₁ hcoeff₁ hσ_α
    have hσ_G_le := eval_poly_complex_bound hdegG hHG hσ_α_le
    have hμ_eq : μ = ((c ^ D_G : ℤ) : ℂ) *
        Polynomial.aeval (σ (IntermediateField.AdjoinSimple.gen ℚ α)) G := by
      rw [← hσ_incl, hgen_eq, map_mul, map_intCast,
        aeval_algHom_int σ (IntermediateField.AdjoinSimple.gen ℚ α) G]
    rw [hμ_eq, norm_mul, Complex.norm_intCast, Int.cast_pow, abs_pow]
    have hc_real : |(c : ℝ)| ≤ (2 : ℝ) ^ B := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hc_abs
    have hc_pow : |(c : ℝ)| ^ D_G ≤ (2 : ℝ) ^ (B * D_G) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hc_real D_G
    have hDG1 : (D_G + 1 : ℝ) ≤ (2 : ℝ) ^ D_G := by
      exact_mod_cast nat_add_one_le_two_pow D_G
    calc
      |(c : ℝ)| ^ D_G * ‖Polynomial.aeval (σ (IntermediateField.AdjoinSimple.gen ℚ α)) G‖
        ≤ (2 : ℝ) ^ (B * D_G) * ((D_G + 1 : ℝ) * (2 : ℝ) ^ E_G * ((2 : ℝ) ^ (B + 1)) ^ D_G) :=
          mul_le_mul hc_pow hσ_G_le (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (B * D_G) * ((2 : ℝ) ^ D_G * (2 : ℝ) ^ E_G * (2 : ℝ) ^ ((B + 1) * D_G)) := by
          gcongr
          rw [← pow_mul]
      _ = (2 : ℝ) ^ (B * D_G + D_G + E_G + D_G * (B + 1)) := by
          rw [← pow_add, ← pow_add, ← pow_add, mul_comm (B + 1) D_G]
          congr 1
          ring
  have herase_card : (mC.roots.erase (w : ℂ)).card ≤ D := by
    have h1 : (mC.roots.erase (w : ℂ)).card ≤ mC.roots.card := Multiset.card_erase_le
    have h2 : mC.roots.card ≤ mC.natDegree := Polynomial.card_roots' mC
    have h3 : mC.natDegree ≤ m.natDegree := Polynomial.natDegree_map_le
    exact h1.trans (h2.trans (h3.trans hm_deg))
  have hprod_le : ((mC.roots.erase (w : ℂ)).map norm).prod ≤
      ((2 : ℝ) ^ (B * D_G + D_G + E_G + D_G * (B + 1))) ^ D := by
    have hle1 := multiset_norm_prod_le (mC.roots.erase (w : ℂ)) (by positivity) fun μ hμ =>
      hroot_bound μ (Multiset.mem_of_mem_erase hμ)
    exact hle1.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) herase_card)
  have hw_norm : ‖(w : ℂ)‖ ≤ (2 : ℝ) ^ (B * D_G) * |Polynomial.aeval α G| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [w]
    rw [abs_mul, Int.cast_pow, abs_pow]
    have hc_real : |(c : ℝ)| ≤ (2 : ℝ) ^ B := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hc_abs
    calc
      |(c : ℝ)| ^ D_G * |Polynomial.aeval α G|
        ≤ ((2 : ℝ) ^ B) ^ D_G * |Polynomial.aeval α G| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc_real D_G) (abs_nonneg _)
      _ = (2 : ℝ) ^ (B * D_G) * |Polynomial.aeval α G| := by rw [← pow_mul]
  calc
    1 ≤ ‖(w : ℂ)‖ * ((mC.roots.erase (w : ℂ)).map norm).prod := hmC_abs0
    _ ≤ ((2 : ℝ) ^ (B * D_G) * |Polynomial.aeval α G|) *
          ((2 : ℝ) ^ (B * D_G + D_G + E_G + D_G * (B + 1))) ^ D :=
        mul_le_mul hw_norm hprod_le (Multiset.prod_nonneg fun x hx => by
          obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hx
          exact norm_nonneg μ) (by positivity)
    _ = (2 : ℝ) ^ (B * D_G + D * (B * D_G + D_G + E_G + D_G * (B + 1))) *
          |Polynomial.aeval α G| := by
        rw [← pow_mul, mul_comm (B * D_G + D_G + E_G + D_G * (B + 1)) D,
          mul_assoc, mul_comm |Polynomial.aeval α G| _, ← mul_assoc, ← pow_add]

/-- Explicit `Polynomial ℕ` exponent for algebraic root separation in `D + B`. -/
def rootSepExpPoly : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 15 * Polynomial.X ^ 2 +
    Polynomial.C 10 * Polynomial.X + Polynomial.C 2

/-- Algebraic root separation bound: any two distinct real roots `α ≠ β` of nonzero
integer polynomials `f₁, f₂` of degree `≤ D` and coefficient magnitudes `≤ 2 ^ B` satisfy
`(2 ^ (rootSepExpPoly.eval (D + B)))⁻¹ ≤ |α - β|`. -/
theorem int_poly_root_separation {f₁ f₂ : Polynomial ℤ}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) {D B : ℕ}
    (hdeg₁ : f₁.natDegree ≤ D) (hdeg₂ : f₂.natDegree ≤ D)
    (hcoeff₁ : ∀ i, (f₁.coeff i).natAbs ≤ 2 ^ B)
    (hcoeff₂ : ∀ i, (f₂.coeff i).natAbs ≤ 2 ^ B)
    {α β : ℝ} (hne : α ≠ β)
    (hα : Polynomial.aeval α f₁ = 0) (hβ : Polynomial.aeval β f₂ = 0) :
    ((2 : ℝ) ^ (rootSepExpPoly.eval (D + B)))⁻¹ ≤ |α - β| := by
  by_cases hfar : 1 ≤ |α - β|
  · have hinv : ((2 : ℝ) ^ (rootSepExpPoly.eval (D + B)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact hinv.trans hfar
  push Not at hfar
  set L := D + B
  have hDL : D ≤ L := Nat.le_add_right D B
  have hBL : B ≤ L := Nat.le_add_left B D
  let g : ℤ[X] := f₁ * f₂
  have hg_ne : g ≠ 0 := mul_ne_zero hf₁ hf₂
  have hg_deg : g.natDegree ≤ 2 * D := by
    simpa [g, two_mul] using Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg₁ hdeg₂)
  have hf₁_H : Height f₁ (2 ^ B) := fun i => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hcoeff₁ i
  have hf₂_H : Height f₂ (2 ^ B) := fun i => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hcoeff₂ i
  have hg_H0 : Height g ((D + 1) * 2 ^ B * 2 ^ B) := hf₁_H.mul hf₂_H hdeg₁
  have hg_H : Height g (2 ^ (3 * L)) := by
    refine hg_H0.mono ?_
    have hD1 : D + 1 ≤ 2 ^ D := nat_add_one_le_two_pow D
    have h2D : 2 ^ D ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hDL
    have h2B : 2 ^ B ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hBL
    calc
      (D + 1) * 2 ^ B * 2 ^ B ≤ 2 ^ L * 2 ^ L * 2 ^ L :=
        Nat.mul_le_mul (Nat.mul_le_mul (hD1.trans h2D) h2B) h2B
      _ = 2 ^ (3 * L) := by rw [← pow_add, ← pow_add]; ring_nf
  have hg_α : Polynomial.aeval α g = 0 := by simp [g, hα]
  have hg_β : Polynomial.aeval β g = 0 := by simp [g, hβ]
  let gR : ℝ[X] := g.map (algebraMap ℤ ℝ)
  have hgR_ne : gR ≠ 0 := by
    intro h0
    apply hg_ne
    ext i
    have hi := congrArg (fun p : ℝ[X] => p.coeff i) h0
    simpa [gR] using hi
  have hgR_deg : gR.natDegree ≤ 2 * D := Polynomial.natDegree_map_le.trans hg_deg
  have hgR_α : gR.IsRoot α := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hg_α
  have hgR_β : gR.eval β = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact hg_β
  let k := gR.rootMultiplicity α
  have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hgR_ne).mpr hgR_α
  have hk_le : k ≤ 2 * D := by
    have hdvd : (Polynomial.X - Polynomial.C α) ^ k ∣ gR := Polynomial.pow_rootMultiplicity_dvd gR α
    have hk_deg := Polynomial.natDegree_le_of_dvd hdvd hgR_ne
    rw [(Polynomial.monic_X_sub_C α).natDegree_pow k, Polynomial.natDegree_X_sub_C, mul_one] at hk_deg
    exact hk_deg.trans hgR_deg
  let T : ℝ[X] := gR.comp (Polynomial.X + Polynomial.C α)
  have hT_deg : T.natDegree ≤ 2 * D :=
    (Polynomial.natDegree_comp_le.trans (by simp)).trans hgR_deg
  obtain ⟨Q_fac, hQ_fac, hQ_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd gR hgR_ne α
  have hT_eq : T = Polynomial.X ^ k * Q_fac.comp (Polynomial.X + Polynomial.C α) := by
    dsimp only [T]
    rw [hQ_fac, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, add_sub_cancel_right]
  have hT_coeff_lt : ∀ j < k, T.coeff j = 0 := by
    intro j hj
    rw [hT_eq, Polynomial.coeff_X_pow_mul']
    simp [hj]
  have hT_coeff_k : T.coeff k ≠ 0 := by
    have hQ_α : Q_fac.eval α ≠ 0 := fun h0 => hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    rw [hT_eq, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    exact hQ_α
  have hT_eval_diff : T.eval (β - α) = 0 := by
    dsimp only [T]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      sub_add_cancel, hgR_β]
  have hT_sum : T.eval (β - α) =
      ∑ j ∈ Ico k (2 * D + 1), T.coeff j * (β - α) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hT_deg)]
    have hsplit : range (2 * D + 1) = range k ∪ Ico k (2 * D + 1) := by
      ext j; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (range k) (Ico k (2 * D + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [mem_range] at hj1; rw [mem_Ico] at hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ range k, T.coeff j * (β - α) ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hT_coeff_lt j (mem_range.mp hj), zero_mul]
    rw [hzero, zero_add]
  rw [hT_eval_diff, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.lt_succ_of_le hk_le),
    Finset.sum_insert (by simp)] at hT_sum
  have hdiff_ne : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
  have hT_split : (β - α) ^ k * (T.coeff k +
      ∑ j ∈ Ico (k + 1) (2 * D + 1), T.coeff j * (β - α) ^ (j - k)) = 0 := by
    calc
      (β - α) ^ k * (T.coeff k + ∑ j ∈ Ico (k + 1) (2 * D + 1), T.coeff j * (β - α) ^ (j - k))
        = T.coeff k * (β - α) ^ k +
            ∑ j ∈ Ico (k + 1) (2 * D + 1), T.coeff j * ((β - α) ^ k * (β - α) ^ (j - k)) := by
          rw [mul_add, Finset.mul_sum, mul_comm ((β - α) ^ k) (T.coeff k)]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = T.coeff k * (β - α) ^ k + ∑ j ∈ Ico (k + 1) (2 * D + 1), T.coeff j * (β - α) ^ j := by
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : k ≤ j := Nat.le_of_lt (mem_Ico.mp hj).1
          rw [← pow_add, Nat.add_sub_cancel' hjk]
      _ = 0 := hT_sum.symm
  have hT_inner : T.coeff k =
      -∑ j ∈ Ico (k + 1) (2 * D + 1), T.coeff j * (β - α) ^ (j - k) := by
    have h0 := (mul_eq_zero.mp hT_split).resolve_left (pow_ne_zero k hdiff_ne)
    exact eq_neg_of_add_eq_zero_left h0
  have hderiv_eval : ∀ j, (j.factorial : ℝ) * T.coeff j =
      Polynomial.aeval α (Polynomial.derivative^[j] g) := by
    intro j
    rw [← eval_zero_iterate_derivative_real T j]
    dsimp only [T]
    rw [iterate_derivative_comp_add_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, iterate_derivative_map_int_real,
      Polynomial.eval_map_algebraMap]
  have hGk_ne : Polynomial.aeval α (Polynomial.derivative^[k] g) ≠ 0 := by
    rw [← hderiv_eval k]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hT_coeff_k
  have hGk_upper : |Polynomial.aeval α (Polynomial.derivative^[k] g)| ≤
      |α - β| * ∑ j ∈ Ico (k + 1) (2 * D + 1),
        |Polynomial.aeval α (Polynomial.derivative^[j] g)| := by
    rw [← hderiv_eval k, hT_inner, mul_neg, abs_neg, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_gt : k + 1 ≤ j := (mem_Ico.mp hj).1
    have hj_le : k ≤ j := by omega
    have hpow_abs : |β - α| ^ (j - k) ≤ |α - β| := by
      rw [abs_sub_comm β α, show j - k = 1 + (j - k - 1) by omega, pow_add, pow_one]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) hfar.le)
    have hfac_le : (k.factorial : ℝ) ≤ (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hj_le
    have hterm_le : (k.factorial : ℝ) * |T.coeff j| ≤
        |Polynomial.aeval α (Polynomial.derivative^[j] g)| := by
      have hpos_fac : |((j.factorial : ℕ) : ℝ)| = (j.factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [← hderiv_eval j, abs_mul, hpos_fac]
      exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)
    calc
      |(k.factorial : ℝ) * (T.coeff j * (β - α) ^ (j - k))|
        = ((k.factorial : ℝ) * |T.coeff j|) * |β - α| ^ (j - k) := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k.factorial), mul_assoc]
      _ ≤ |Polynomial.aeval α (Polynomial.derivative^[j] g)| * |α - β| :=
          mul_le_mul hterm_le hpow_abs (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
      _ = |α - β| * |Polynomial.aeval α (Polynomial.derivative^[j] g)| := mul_comm _ _
  let E_H : ℕ := 2 * L * (L + 1) + 3 * L
  have hderiv_bounds : ∀ j ≤ 2 * D,
      (Polynomial.derivative^[j] g).natDegree ≤ 2 * D ∧
      Height (Polynomial.derivative^[j] g) (2 ^ E_H) := by
    intro j hj
    obtain ⟨hd, hh⟩ := height_iterate_derivative hg_deg hg_H j
    refine ⟨hd, hh.mono ?_⟩
    have h2D_le : 2 * D ≤ 2 ^ (L + 1) := by
      have h1 : 2 * D ≤ 2 * D + 1 := Nat.le_succ _
      have h2 := two_mul_add_one_le_two_pow D
      have h3 : 2 ^ (D + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow_j : (2 * D) ^ j ≤ (2 ^ (L + 1)) ^ (2 * L) :=
      (Nat.pow_le_pow_left h2D_le j).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) (by omega))
    calc
      (2 * D) ^ j * 2 ^ (3 * L) ≤ (2 ^ (L + 1)) ^ (2 * L) * 2 ^ (3 * L) :=
        Nat.mul_le_mul_right _ hpow_j
      _ = 2 ^ E_H := by
          rw [← pow_mul, ← pow_add]
          congr 1
          dsimp only [E_H]
          ring
  let E_val : ℕ := 4 * L ^ 2 + 8 * L + 1
  have hval_bound : ∀ j ≤ 2 * D,
      |Polynomial.aeval α (Polynomial.derivative^[j] g)| ≤ (2 : ℝ) ^ E_val := by
    intro j hj
    obtain ⟨hd, hh⟩ := hderiv_bounds j hj
    have hαC : Polynomial.aeval (α : ℂ) f₁ = 0 := by
      rw [aeval_ofReal_int, hα, Complex.ofReal_zero]
    have hα_le : ‖(α : ℂ)‖ ≤ (2 : ℝ) ^ (B + 1) := int_poly_complex_root_le hf₁ hcoeff₁ hαC
    have hC := eval_poly_complex_bound hd hh hα_le
    have hnorm_eq : |Polynomial.aeval α (Polynomial.derivative^[j] g)| =
        ‖Polynomial.aeval (α : ℂ) (Polynomial.derivative^[j] g)‖ := by
      rw [aeval_ofReal_int, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    refine hC.trans ?_
    have h2D1 : ((2 * D : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      have h1 : 2 * D + 1 ≤ 2 ^ (D + 1) := two_mul_add_one_le_two_pow D
      have h2 : 2 ^ (D + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h1.trans h2
    have hB1_pow : ((2 : ℝ) ^ (B + 1)) ^ (2 * D) ≤ (2 : ℝ) ^ (2 * L * (L + 1)) := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ (by norm_num) ?_
      nlinarith
    calc
      ((2 * D : ℕ) + 1 : ℝ) * (2 : ℝ) ^ E_H * ((2 : ℝ) ^ (B + 1)) ^ (2 * D)
        ≤ (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ E_H * (2 : ℝ) ^ (2 * L * (L + 1)) := by gcongr
      _ = (2 : ℝ) ^ E_val := by
          rw [← pow_add, ← pow_add]
          congr 1
          dsimp only [E_val, E_H]
          ring
  have hGk_lower := liouville_eval_lower_bound hf₁ hdeg₁ hcoeff₁ hα
    (hderiv_bounds k hk_le).1 (hderiv_bounds k hk_le).2 hGk_ne
  have hsum_val_le : ∑ j ∈ Ico (k + 1) (2 * D + 1),
      |Polynomial.aeval α (Polynomial.derivative^[j] g)| ≤ (2 : ℝ) ^ (L + 1 + E_val) := by
    calc
      ∑ j ∈ Ico (k + 1) (2 * D + 1), |Polynomial.aeval α (Polynomial.derivative^[j] g)|
        ≤ ∑ _j ∈ Ico (k + 1) (2 * D + 1), (2 : ℝ) ^ E_val :=
          Finset.sum_le_sum fun j hj => hval_bound j (Nat.lt_succ_iff.mp (mem_Ico.mp hj).2)
      _ = ((2 * D + 1 - (k + 1) : ℕ) : ℝ) * (2 : ℝ) ^ E_val := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ E_val := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 2 * D + 1 - (k + 1) ≤ 2 * D + 1 := Nat.sub_le _ _
          have h2 : 2 * D + 1 ≤ 2 ^ (D + 1) := two_mul_add_one_le_two_pow D
          have h3 : 2 ^ (D + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast h1.trans (h2.trans h3)
      _ = (2 : ℝ) ^ (L + 1 + E_val) := by rw [← pow_add]
  have hcomb : 1 ≤ (2 : ℝ) ^ (B * (2 * D) + D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1)) +
      (L + 1 + E_val)) * |α - β| := by
    calc
      1 ≤ (2 : ℝ) ^ (B * (2 * D) + D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1))) *
          |Polynomial.aeval α (Polynomial.derivative^[k] g)| := hGk_lower
      _ ≤ (2 : ℝ) ^ (B * (2 * D) + D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1))) *
          (|α - β| * (2 : ℝ) ^ (L + 1 + E_val)) := by
            gcongr
            exact hGk_upper.trans (mul_le_mul_of_nonneg_left hsum_val_le (abs_nonneg _))
      _ = (2 : ℝ) ^ (B * (2 * D) + D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1)) +
            (L + 1 + E_val)) * |α - β| := by
            rw [mul_left_comm ((2 : ℝ) ^ _) |α - β|, ← pow_add]
            exact mul_comm _ _
  have hexp_le : B * (2 * D) + D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1)) +
      (L + 1 + E_val) ≤ rootSepExpPoly.eval (D + B) := by
    have hBD0 : B * D ≤ L * L := Nat.mul_le_mul hBL hDL
    have hBD : B * (2 * D) ≤ 2 * L ^ 2 := by
      calc B * (2 * D) = 2 * (B * D) := by ring
        _ ≤ 2 * (L * L) := Nat.mul_le_mul_left 2 hBD0
        _ = 2 * L ^ 2 := by ring
    have hDB1 : 2 * D * (B + 1) ≤ 2 * L ^ 2 + 2 * L := by
      calc 2 * D * (B + 1) = 2 * (B * D) + 2 * D := by ring
        _ ≤ 2 * (L * L) + 2 * L := Nat.add_le_add (Nat.mul_le_mul_left 2 hBD0) (Nat.mul_le_mul_left 2 hDL)
        _ = 2 * L ^ 2 + 2 * L := by ring
    have hEH_eq : E_H = 2 * L ^ 2 + 5 * L := by dsimp only [E_H]; ring
    have hinner : B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1) ≤ 6 * L ^ 2 + 9 * L := by
      rw [hEH_eq]
      omega
    have houter : D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1)) ≤
        L * (6 * L ^ 2 + 9 * L) := Nat.mul_le_mul hDL hinner
    have heval : rootSepExpPoly.eval (D + B) = 6 * L ^ 3 + 15 * L ^ 2 + 10 * L + 2 := by
      change rootSepExpPoly.eval L = _
      simp only [rootSepExpPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
    have hrhs : 2 * L ^ 2 + L * (6 * L ^ 2 + 9 * L) + (L + 1 + E_val) =
        6 * L ^ 3 + 15 * L ^ 2 + 9 * L + 2 := by
      dsimp only [E_val]
      ring
    have hrhs_le : 6 * L ^ 3 + 15 * L ^ 2 + 9 * L + 2 ≤ 6 * L ^ 3 + 15 * L ^ 2 + 10 * L + 2 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right L (by decide)) _) 2
    rw [heval]
    exact (Nat.add_le_add_right (Nat.add_le_add hBD houter) _).trans (hrhs.le.trans hrhs_le)
  have hpow_le : (2 : ℝ) ^ (B * (2 * D) + D * (B * (2 * D) + 2 * D + E_H + 2 * D * (B + 1)) +
      (L + 1 + E_val)) ≤ (2 : ℝ) ^ (rootSepExpPoly.eval (D + B)) :=
    pow_le_pow_right₀ (by norm_num) hexp_le
  have h1_le : 1 ≤ (2 : ℝ) ^ (rootSepExpPoly.eval (D + B)) * |α - β| :=
    hcomb.trans (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _))
  exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1_le

/-! ## 4. Short Dyadic Witnesses in Separated Open Intervals -/

/-- Explicit `Polynomial ℕ` bounding the binary encoding length of dyadic witnesses in `(α, β)`. -/
def dyadicWitnessPoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X + Polynomial.C 16

private theorem nat_add_two_le_two_pow_succ (s : ℕ) : s + 2 ≤ 2 ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ']
    omega

/-- Existence of `s` strictly increasing short rationals inside any separated open interval
`(α, β)` with `0 ≤ α < β`, `(2 : ℝ) ^ (-(E : ℤ)) ≤ β - α`, and `α < 2 ^ B`. -/
theorem exists_short_dyadics_in_interval (s E B : ℕ) {α β : ℝ}
    (hα_nonneg : 0 ≤ α) (_hαβ : α < β)
    (hsep : (2 : ℝ) ^ (-(E : ℤ)) ≤ β - α) (hα_lt : α < (2 : ℝ) ^ B) :
    ∃ q : Fin s → ℚ, StrictMono q ∧
      (∀ i : Fin s, α < (q i : ℝ) ∧ (q i : ℝ) < β) ∧
      (∀ i : Fin s, (Decision.encodeRat (q i)).length ≤ dyadicWitnessPoly.eval (B + E + s)) := by
  let M : ℕ := E + s + 2
  let n₀ : ℕ := Nat.floor (α * (2 : ℝ) ^ M)
  let q : Fin s → ℚ := fun i => ((n₀ + i.val + 1 : ℕ) : ℚ) / ((2 ^ M : ℕ) : ℚ)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [q]
    have hden_pos : (0 : ℚ) < ((2 ^ M : ℕ) : ℚ) := by positivity
    rw [div_lt_div_iff_of_pos_right hden_pos]
    exact_mod_cast (by omega : n₀ + i.val + 1 < n₀ + j.val + 1)
  · intro i
    have hM_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hαM_nonneg : 0 ≤ α * (2 : ℝ) ^ M := mul_nonneg hα_nonneg hM_pos.le
    have hfloor_le : (n₀ : ℝ) ≤ α * (2 : ℝ) ^ M := Nat.floor_le hαM_nonneg
    have hlt_floor : α * (2 : ℝ) ^ M < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq_cast : (q i : ℝ) = ((n₀ + i.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      simp [q]
    rw [hq_cast]
    constructor
    · rw [lt_div_iff₀ hM_pos]
      have hi1 : (n₀ : ℝ) + 1 ≤ ((n₀ + i.val + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact hlt_floor.trans_le hi1
    · rw [div_lt_iff₀ hM_pos]
      have hs_lt : (s + 1 : ℝ) < (2 : ℝ) ^ (s + 2) := by
        have h1 : s + 2 ≤ 2 ^ (s + 1) := nat_add_two_le_two_pow_succ s
        have h2 : (2 : ℝ) ^ (s + 1) < (2 : ℝ) ^ (s + 2) := by
          exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega : s + 1 < s + 2)
        have h1r : (s + 2 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by exact_mod_cast h1
        linarith
      have hgap : (2 : ℝ) ^ (s + 2) ≤ (β - α) * (2 : ℝ) ^ M := by
        have hM_eq : (2 : ℝ) ^ M = (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ E := by
          dsimp only [M]
          rw [show E + s + 2 = (s + 2) + E by omega, pow_add]
        have hz_eq : (2 : ℝ) ^ (-(E : ℤ)) * (2 : ℝ) ^ E = 1 := by
          rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
        calc
          (2 : ℝ) ^ (s + 2) = (2 : ℝ) ^ (s + 2) * ((2 : ℝ) ^ (-(E : ℤ)) * (2 : ℝ) ^ E) := by
            rw [hz_eq, mul_one]
          _ = (2 : ℝ) ^ (-(E : ℤ)) * (2 : ℝ) ^ M := by rw [hM_eq]; ring
          _ ≤ (β - α) * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_right hsep hM_pos.le
      have hi_le_s : ((n₀ + i.val + 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) + (s + 1 : ℝ) := by
        push_cast
        have his : (i.val : ℝ) < (s : ℝ) := by exact_mod_cast i.isLt
        linarith
      calc
        ((n₀ + i.val + 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) + (s + 1 : ℝ) := hi_le_s
        _ < α * (2 : ℝ) ^ M + (2 : ℝ) ^ (s + 2) := by linarith
        _ ≤ α * (2 : ℝ) ^ M + (β - α) * (2 : ℝ) ^ M := by linarith
        _ = β * (2 : ℝ) ^ M := by ring
  · intro i
    have hM_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hαM_lt : α * (2 : ℝ) ^ M < (2 : ℝ) ^ (B + M) := by
      have hpowM : (2 : ℝ) ^ (B + M) = (2 : ℝ) ^ B * (2 : ℝ) ^ M := pow_add 2 B M
      rw [hpowM]
      exact mul_lt_mul_of_pos_right hα_lt hM_pos
    have hn₀_lt : n₀ < 2 ^ (B + M) := by
      have hfl : (n₀ : ℝ) ≤ α * (2 : ℝ) ^ M :=
        Nat.floor_le (mul_nonneg hα_nonneg hM_pos.le)
      exact_mod_cast hfl.trans_lt hαM_lt
    have hi_lt : i.val + 1 ≤ s := i.isLt
    have hs_lt : s < 2 ^ (B + M) := by
      have h1 : s < 2 ^ s := Nat.lt_two_pow_self
      have h2 : 2 ^ s ≤ 2 ^ (B + M) := Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega)
      exact h1.trans_le h2
    let W : ℕ := B + E + s + 3
    have hz_le : ((n₀ + i.val + 1 : ℕ) : ℤ).natAbs ≤ 2 ^ W := by
      rw [Int.natAbs_natCast]
      have hW : 2 ^ (B + M) + 2 ^ (B + M) = 2 ^ W := by
        dsimp only [W, M]
        rw [← two_mul, ← pow_succ']
        congr 1
        omega
      omega
    have hd_le : ((2 ^ M : ℕ) : ℤ).natAbs ≤ 2 ^ W := by
      rw [Int.natAbs_natCast]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [W, M]; omega)
    have hlen := Decision.length_encodeRat_le_of_le (q := q i)
      (z := ((n₀ + i.val + 1 : ℕ) : ℤ)) (d := ((2 ^ M : ℕ) : ℤ))
      (W := W) (by positivity) (by simp [q]) hz_le hd_le
    refine hlen.trans_eq ?_
    dsimp only [dyadicWitnessPoly, W]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-! ## 5. Short Power-Basis Coordinates of Basic Solutions over `ℚ(ρ)` -/

/-- Explicit `Polynomial ℕ` bounding the degree of numerator and denominator polynomials
in `number_field_linear_sol_bits`. -/
def linearSolDegreePoly : Polynomial ℕ :=
  Polynomial.X ^ 2

/-- Explicit `Polynomial ℕ` bounding the coefficient bit-length exponent of numerator and
denominator polynomials in `number_field_linear_sol_bits`. -/
def linearSolBitsPoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.X

theorem number_field_linear_sol_bits {r_eq D B D_M B_M : ℕ}
    {f : Polynomial ℤ} (_hf : f ≠ 0) (_hf_deg : f.natDegree ≤ D)
    (_hf_coeff : ∀ i, (f.coeff i).natAbs ≤ 2 ^ B)
    {ρ : ℝ} (_hρ : Polynomial.aeval ρ f = 0)
    {M_poly : Matrix (Fin r_eq) (Fin r_eq) (Polynomial ℤ)}
    (hM_deg : ∀ i j, (M_poly i j).natDegree ≤ D_M)
    (hM_coeff : ∀ i j c, ((M_poly i j).coeff c).natAbs ≤ 2 ^ B_M)
    {b_poly : Fin r_eq → Polynomial ℤ}
    (hb_deg : ∀ i, (b_poly i).natDegree ≤ D_M)
    (hb_coeff : ∀ i c, ((b_poly i).coeff c).natAbs ≤ 2 ^ B_M)
    (hdet : (M_poly.map (fun p => Polynomial.aeval ρ p)).det ≠ 0) :
    let M_ρ : Matrix (Fin r_eq) (Fin r_eq) ℝ := M_poly.map (fun p => Polynomial.aeval ρ p)
    let b_ρ : Fin r_eq → ℝ := fun i => Polynomial.aeval ρ (b_poly i)
    let x : Fin r_eq → ℝ := M_ρ⁻¹ *ᵥ b_ρ
    let L : ℕ := r_eq + D + B + D_M + B_M
    ∃ (num_poly : Fin r_eq → Polynomial ℤ) (den_poly : Polynomial ℤ),
      Polynomial.aeval ρ den_poly ≠ 0 ∧
      M_ρ *ᵥ x = b_ρ ∧
      (∀ j : Fin r_eq,
        x j = Polynomial.aeval ρ (num_poly j) / Polynomial.aeval ρ den_poly) ∧
      den_poly.natDegree ≤ linearSolDegreePoly.eval L ∧
      (∀ c, (den_poly.coeff c).natAbs ≤ 2 ^ (linearSolBitsPoly.eval L)) ∧
      (∀ j, (num_poly j).natDegree ≤ linearSolDegreePoly.eval L) ∧
      (∀ j c, ((num_poly j).coeff c).natAbs ≤ 2 ^ (linearSolBitsPoly.eval L)) := by
  intro M_ρ b_ρ x L
  let den_poly : Polynomial ℤ := M_poly.det
  let num_poly : Fin r_eq → Polynomial ℤ := M_poly.adjugate *ᵥ b_poly
  let φ : ℤ[X] →+* ℝ := (Polynomial.aeval ρ : ℤ[X] →ₐ[ℤ] ℝ).toRingHom
  have hM_eq : M_ρ = M_poly.map φ := rfl
  have hden_ev : Polynomial.aeval ρ den_poly = M_ρ.det := by
    change φ M_poly.det = (φ.mapMatrix M_poly).det
    exact RingHom.map_det φ M_poly
  have hden_ne : Polynomial.aeval ρ den_poly ≠ 0 := by
    rw [hden_ev]
    exact hdet
  have hsol : M_ρ *ᵥ x = b_ρ := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hnum_ev : ∀ j : Fin r_eq,
      Polynomial.aeval ρ (num_poly j) = (M_ρ.adjugate *ᵥ b_ρ) j := by
    intro j
    have hadj : M_ρ.adjugate = M_poly.adjugate.map φ := by
      rw [hM_eq]
      exact (RingHom.map_adjugate φ M_poly).symm
    rw [hadj]
    change φ ((M_poly.adjugate *ᵥ b_poly) j) = ((M_poly.adjugate.map φ) *ᵥ b_ρ) j
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rfl
  have hx_frac : ∀ j : Fin r_eq,
      x j = Polynomial.aeval ρ (num_poly j) / Polynomial.aeval ρ den_poly := by
    intro j
    have hcramer : M_ρ.adjugate *ᵥ b_ρ = M_ρ.det • x := by
      rw [← hsol, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hj := congrFun hcramer j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    rw [hnum_ev j, hj, hden_ev]
    exact (mul_div_cancel_left₀ (x j) hdet).symm
  have hM_D : Degrees M_poly D_M := hM_deg
  have hM_H : Heights M_poly (2 ^ B_M) := fun i j c => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hM_coeff i j c
  have hb_H : ∀ i, Height (b_poly i) (2 ^ B_M) := fun i c => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb_coeff i c
  have hrL : r_eq ≤ L := by dsimp [L]; omega
  have hDML : D_M ≤ L := by dsimp [L]; omega
  have hBML : B_M ≤ L := by dsimp [L]; omega
  have hden_deg : den_poly.natDegree ≤ linearSolDegreePoly.eval L := by
    have hd := hM_D.det
    have hmul : r_eq * D_M ≤ L ^ 2 := by nlinarith
    refine hd.trans (hmul.trans_eq ?_)
    simp [linearSolDegreePoly]
  have hnum_deg : ∀ j, (num_poly j).natDegree ≤ linearSolDegreePoly.eval L := by
    intro j
    cases r_eq with
    | zero => exact Fin.elim0 j
    | succ r =>
      have hadj_D := hM_D.adj
      dsimp only [num_poly, Matrix.mulVec, dotProduct]
      refine (Polynomial.natDegree_sum_le_of_forall_le (n := (r + 1 - 1) * D_M + D_M) Finset.univ
        (fun k => M_poly.adjugate j k * b_poly k) fun k _ => ?_).trans ?_
      · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hadj_D j k) (hb_deg k))
      · have hmul : (r + 1 - 1) * D_M + D_M ≤ L ^ 2 := by
          simp only [Nat.add_sub_cancel]
          nlinarith
        refine hmul.trans_eq ?_
        simp [linearSolDegreePoly]
  have hdet_pow : r_eq * detHeight r_eq D_M (2 ^ B_M) ≤ 2 ^ (linearSolBitsPoly.eval L) := by
    have hr_le : r_eq ≤ 2 ^ r_eq := Nat.lt_two_pow_self.le
    have hfac_le : r_eq.factorial ≤ 2 ^ (r_eq * r_eq) := by
      have h1 := factorial_le_pow_self r_eq
      have h2 : r_eq ^ r_eq ≤ (2 ^ r_eq) ^ r_eq := Nat.pow_le_pow_left hr_le r_eq
      exact h1.trans (h2.trans_eq (pow_mul 2 r_eq r_eq).symm)
    have hbase_le : (D_M + 1) * 2 ^ B_M ≤ 2 ^ (D_M + B_M) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (nat_add_one_le_two_pow D_M)
    have hpow_le : ((D_M + 1) * 2 ^ B_M) ^ r_eq ≤ 2 ^ (r_eq * (D_M + B_M)) := by
      rw [mul_comm r_eq (D_M + B_M), pow_mul]
      exact Nat.pow_le_pow_left hbase_le r_eq
    have hexp : r_eq + r_eq * r_eq + r_eq * (D_M + B_M) ≤ linearSolBitsPoly.eval L := by
      dsimp only [linearSolBitsPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    calc
      r_eq * detHeight r_eq D_M (2 ^ B_M)
        = r_eq * (r_eq.factorial * ((D_M + 1) * 2 ^ B_M) ^ r_eq) := rfl
      _ ≤ 2 ^ r_eq * (2 ^ (r_eq * r_eq) * 2 ^ (r_eq * (D_M + B_M))) :=
          Nat.mul_le_mul hr_le (Nat.mul_le_mul hfac_le hpow_le)
      _ = 2 ^ (r_eq + r_eq * r_eq + r_eq * (D_M + B_M)) := by
          rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ 2 ^ (linearSolBitsPoly.eval L) := Nat.pow_le_pow_right (by decide) hexp
  have hden_coeff : ∀ c, (den_poly.coeff c).natAbs ≤ 2 ^ (linearSolBitsPoly.eval L) := by
    intro c
    have hd := hM_H.det hM_D c
    have hdet_le : detHeight r_eq D_M (2 ^ B_M) ≤ 2 ^ (linearSolBitsPoly.eval L) := by
      cases r_eq with
      | zero =>
        simp only [detHeight, Nat.factorial_zero, pow_zero, mul_one]
        exact Nat.one_le_pow _ 2 (by decide)
      | succ r =>
        exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans hdet_pow
    have hnat : (den_poly.coeff c).natAbs ≤ detHeight r_eq D_M (2 ^ B_M) := by
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact hd
    exact hnat.trans hdet_le
  have hnum_coeff : ∀ j c, ((num_poly j).coeff c).natAbs ≤ 2 ^ (linearSolBitsPoly.eval L) := by
    intro j c
    have hadj_H := hM_H.adj hM_D
    have hsum : Height (num_poly j)
        ((Finset.univ : Finset (Fin r_eq)).card *
          ((D_M + 1) * 2 ^ B_M * detHeight (r_eq - 1) D_M (2 ^ B_M))) := by
      dsimp only [num_poly, Matrix.mulVec, dotProduct]
      refine sum_height fun k _ => ?_
      rw [mul_comm]
      exact (hb_H k).mul (hadj_H j k) (hb_deg k)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hbound_le : r_eq * ((D_M + 1) * 2 ^ B_M * detHeight (r_eq - 1) D_M (2 ^ B_M)) ≤
        r_eq * detHeight r_eq D_M (2 ^ B_M) := by
      cases r_eq with
      | zero => simp
      | succ r =>
        refine Nat.mul_le_mul_left (r + 1) ?_
        have hfac_le : r.factorial ≤ (r + 1).factorial :=
          Nat.factorial_le (Nat.le_succ r)
        dsimp only [detHeight]
        simp only [Nat.add_sub_cancel]
        calc
          (D_M + 1) * 2 ^ B_M * (r.factorial * ((D_M + 1) * 2 ^ B_M) ^ r)
            = r.factorial * ((D_M + 1) * 2 ^ B_M) ^ (r + 1) := by
                rw [pow_succ']; ring
          _ ≤ (r + 1).factorial * ((D_M + 1) * 2 ^ B_M) ^ (r + 1) :=
              Nat.mul_le_mul_right _ hfac_le
    have hnat : ((num_poly j).coeff c).natAbs ≤
        r_eq * ((D_M + 1) * 2 ^ B_M * detHeight (r_eq - 1) D_M (2 ^ B_M)) := by
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact hsum c
    exact hnat.trans (hbound_le.trans hdet_pow)
  exact ⟨num_poly, den_poly, hden_ne, hsol, hx_frac, hden_deg, hden_coeff, hnum_deg, hnum_coeff⟩

end

end SLC.Routes.ShortA5Bounds
