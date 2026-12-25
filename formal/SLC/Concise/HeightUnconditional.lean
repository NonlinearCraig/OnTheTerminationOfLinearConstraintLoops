import SLC.Concise.HeightBound

/-!
# Unconditional arithmetic bounds for Lemma 74

This module discharges the arithmetic separation data in `HeightBound.lean`
from explicit integer matrix bounds `D = q⁻¹ • M`:

1. Stripping powers of `X` from a nonzero integer polynomial yields `RootData`
   over `ℝ` and the reciprocal lower bound `complex_reciprocal` over `ℂ`.
2. Applying `charpoly.comp` to the Kronecker product matrix `K` gives an
   unconditional `RootData (offCircleBits n b) (‖z‖^2 - 1)` for every
   characteristic root `z` with `‖z‖ ≠ 1`.
3. Applying `charpoly.comp` to `M^s` gives an unconditional lower bound on
   `‖z^s - 1‖` whenever `z^s ≠ 1`, discharging the `s = 1` case of `UnitData`
   and yielding a fully unconditional `lemma74_unconditional` for every period `s`.
-/

namespace SLC.PeriodHeight

open Matrix Polynomial Finset

section IntPolySeparation

/-- Strip the lowest nonzero term from a nonzero integer polynomial evaluated
at a nonzero element of a field `K`. -/
private theorem poly_strip_root {K : Type*} [Field K] [Algebra ℤ K]
    {P : ℤ[X]} (hP : P ≠ 0) {m : ℕ} (hdeg : P.natDegree ≤ m)
    {x : K} (hx : x ≠ 0) (hroot : Polynomial.aeval x P = 0) :
    let v := P.support.min' (Polynomial.support_nonempty.mpr hP)
    P.coeff v ≠ 0 ∧ v ≤ m ∧ (∀ k < v, P.coeff k = 0) ∧
      ((P.coeff v : K) +
        ∑ j : Fin m, (P.coeff (v + 1 + j.val) : K) * x ^ (j.val + 1)) = 0 := by
  intro v
  have hv_mem : v ∈ P.support := Finset.min'_mem _ (Polynomial.support_nonempty.mpr hP)
  have hc : P.coeff v ≠ 0 := Polynomial.mem_support_iff.mp hv_mem
  have hv_le : v ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp v hv_mem
  have hv_m : v ≤ m := hv_le.trans hdeg
  have hlt : ∀ k < v, P.coeff k = 0 := by
    intro k hk
    by_contra hne
    have hmem : k ∈ P.support := Polynomial.mem_support_iff.mpr hne
    exact Nat.not_le_of_gt hk (Finset.min'_le _ k hmem)
  refine ⟨hc, hv_m, hlt, ?_⟩
  have hev : Polynomial.aeval x P =
      ∑ k ∈ range (m + 1), (P.coeff k : K) * x ^ k := by
    rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (algebraMap ℤ K) (Nat.lt_succ_of_le hdeg)]
    refine sum_congr rfl fun k _ => ?_
    rw [eq_intCast]
  rw [hev] at hroot
  have hsplit :
      ∑ k ∈ range (m + 1), (P.coeff k : K) * x ^ k =
        ((P.coeff v : K) +
          ∑ j : Fin m, (P.coeff (v + 1 + j.val) : K) * x ^ (j.val + 1)) * x ^ v := by
    rw [show m + 1 = (v + 1) + (m - v) by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hzero : ∑ k ∈ range v, (P.coeff k : K) * x ^ k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [hlt k (mem_range.mp hk), Int.cast_zero, zero_mul]
    rw [hzero, zero_add]
    have htail :
        (∑ j : Fin m, (P.coeff (v + 1 + j.val) : K) * x ^ (j.val + 1)) * x ^ v =
          ∑ j ∈ range (m - v), (P.coeff (v + 1 + j) : K) * x ^ (v + 1 + j) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (P.coeff (v + 1 + j) : K) * x ^ (j + 1)),
          Finset.sum_mul]
      conv_lhs => rw [show m = (m - v) + v by omega, Finset.sum_range_add]
      have hvanish :
          ∑ j ∈ range v, (P.coeff (v + 1 + (m - v + j)) : K) * x ^ (m - v + j + 1) * x ^ v =
            0 := by
        refine sum_eq_zero fun j _ => ?_
        have hgt : P.natDegree < v + 1 + (m - v + j) := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Int.cast_zero, zero_mul, zero_mul]
      rw [hvanish, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← pow_add, show j + 1 + v = v + 1 + j by omega]
    rw [add_mul, htail]
  rw [hsplit, mul_eq_zero] at hroot
  exact hroot.resolve_right (pow_ne_zero v hx)

private theorem tail_abs_sum_le {P : ℤ[X]} {v m : ℕ} (hdeg : P.natDegree ≤ m) (hvm : v ≤ m) :
    ∑ j : Fin m, |(P.coeff (v + 1 + j.val) : ℝ)| ≤
      ∑ k ∈ range (m + 1), |(P.coeff k : ℝ)| := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |(P.coeff (v + 1 + j) : ℝ)|)]
  conv_lhs => rw [show m = (m - v) + v by omega, Finset.sum_range_add]
  have hvanish : ∑ j ∈ range v, |(P.coeff (v + 1 + (m - v + j)) : ℝ)| = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have hgt : P.natDegree < v + 1 + (m - v + j) := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Int.cast_zero, abs_zero]
  rw [hvanish, add_zero, show m + 1 = (v + 1) + (m - v) by omega, Finset.sum_range_add]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)

/-- Any nonzero root `x : ℝ` of a nonzero integer polynomial `P` with bounded
degree and coefficients satisfies `RootData h x`. -/
theorem rootData_of_int_poly {P : ℤ[X]} (hP : P ≠ 0) {m h : ℕ} {B : ℝ}
    (hdeg : P.natDegree ≤ m) (hcoeff : ∀ k, |(P.coeff k : ℝ)| ≤ B)
    (hB : (m : ℝ) * B ≤ 2^h) {x : ℝ} (hx : x ≠ 0) (hroot : Polynomial.aeval x P = 0) :
    RootData h x := by
  obtain ⟨hc, _, _, heq⟩ := poly_strip_root hP hdeg hx hroot
  let v := P.support.min' (Polynomial.support_nonempty.mpr hP)
  refine ⟨m, P.coeff v, fun j => P.coeff (v + 1 + j.val), hc, ?_, heq⟩
  calc
    ∑ j : Fin m, |(P.coeff (v + 1 + j.val) : ℝ)|
      ≤ ∑ _j : Fin m, B := sum_le_sum fun j _ => hcoeff _
    _ = (m : ℝ) * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2^h := hB

/-- Version of `rootData_of_int_poly` using the `L1` sum of coefficients directly. -/
theorem rootData_of_int_poly_sum {P : ℤ[X]} (hP : P ≠ 0) {m h : ℕ}
    (hdeg : P.natDegree ≤ m)
    (hsum : (∑ k ∈ range (m + 1), |(P.coeff k : ℝ)|) ≤ 2^h)
    {x : ℝ} (hx : x ≠ 0) (hroot : Polynomial.aeval x P = 0) :
    RootData h x := by
  obtain ⟨hc, hvm, _, heq⟩ := poly_strip_root hP hdeg hx hroot
  let v := P.support.min' (Polynomial.support_nonempty.mpr hP)
  exact ⟨m, P.coeff v, fun j => P.coeff (v + 1 + j.val), hc,
    (tail_abs_sum_le hdeg hvm).trans hsum, heq⟩

/-- Complex analogue of `HeightGap.reciprocal` for stripped polynomial data. -/
theorem complex_reciprocal_data {m h : ℕ} {c : ℤ} {a : Fin m → ℤ} {w : ℂ}
    (hc : c ≠ 0) (ha : (∑ j, |(a j : ℝ)|) ≤ 2^h)
    (heq : (c : ℂ) + ∑ j, (a j : ℂ) * w ^ (j.val + 1) = 0) :
    1 ≤ (2 : ℝ)^h * ‖w‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · have val : (1 : ℝ) ≤ ‖(c : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |c| := by have hc' := abs_pos.mpr hc; omega
      exact_mod_cast this
    have eq' : (c : ℂ) = -∑ j, (a j : ℂ) * w ^ (j.val + 1) := eq_neg_of_add_eq_zero_left heq
    rw [eq', norm_neg] at val
    apply val.trans
    calc
      ‖∑ j, (a j : ℂ) * w ^ (j.val + 1)‖
        ≤ ∑ j, ‖(a j : ℂ) * w ^ (j.val + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j, |(a j : ℝ)| * ‖w‖ := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_intCast, norm_pow, pow_succ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)) (abs_nonneg _)
      _ = (∑ j, |(a j : ℝ)|) * ‖w‖ := (sum_mul _ _ _).symm
      _ ≤ (2 : ℝ)^h * ‖w‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_of_not_ge hw)

/-- Complex reciprocal root bound from `L1` coefficient sum of an integer polynomial. -/
theorem complex_reciprocal {P : ℤ[X]} (hP : P ≠ 0) {h : ℕ}
    (hsum : (∑ k ∈ range (P.natDegree + 1), |(P.coeff k : ℝ)|) ≤ 2^h)
    {w : ℂ} (hw : w ≠ 0) (hroot : Polynomial.aeval w P = 0) :
    1 ≤ (2 : ℝ)^h * ‖w‖ := by
  obtain ⟨hc, hvm, _, heq⟩ := poly_strip_root hP le_rfl hw hroot
  exact complex_reciprocal_data hc ((tail_abs_sum_le le_rfl hvm).trans hsum) heq

/-- Complex reciprocal root bound from degree and sup-norm coefficient bounds. -/
theorem complex_lower_of_int_poly {P : ℤ[X]} (hP : P ≠ 0) {m h : ℕ} {B : ℝ}
    (hdeg : P.natDegree ≤ m) (hcoeff : ∀ k, |(P.coeff k : ℝ)| ≤ B)
    (hB : (m : ℝ) * B ≤ 2^h) {w : ℂ} (hw : w ≠ 0) (hroot : Polynomial.aeval w P = 0) :
    1 ≤ (2 : ℝ)^h * ‖w‖ := by
  obtain ⟨hc, _, _, heq⟩ := poly_strip_root hP hdeg hw hroot
  refine complex_reciprocal_data hc ?_ heq
  calc
    ∑ j : Fin m, |(P.coeff (P.support.min' (Polynomial.support_nonempty.mpr hP) + 1 + j.val) : ℝ)|
      ≤ ∑ _j : Fin m, B := sum_le_sum fun _ _ => hcoeff _
    _ = (m : ℝ) * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2^h := hB

end IntPolySeparation

section PolyBounds

/-- Sum of absolute integer coefficients of a polynomial. -/
private def polyL1 (p : ℤ[X]) : ℕ :=
  p.support.sum fun k => (p.coeff k).natAbs

private theorem polyL1_zero : polyL1 0 = 0 := by
  simp [polyL1]

private theorem polyL1_one : polyL1 1 = 1 := by
  rw [polyL1, ← Polynomial.C_1, Polynomial.support_C (one_ne_zero : (1 : ℤ) ≠ 0)]
  simp

private theorem polyL1_X : polyL1 X = 1 := by
  simp [polyL1, Polynomial.support_X]

private theorem polyL1_eq_sum_range {p : ℤ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) :
    (∑ k ∈ range (m + 1), |(p.coeff k : ℝ)|) = (polyL1 p : ℝ) := by
  have hsub : p.support ⊆ range (m + 1) := by
    intro k hk
    rw [mem_range]
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg)
  have hnat : ∑ k ∈ range (m + 1), (p.coeff k).natAbs = polyL1 p := by
    unfold polyL1
    symm
    refine Finset.sum_subset hsub fun k _ hk => ?_
    rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]
  rw [← hnat, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem polyL1_add (p q : ℤ[X]) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  unfold polyL1
  let U := p.support ∪ q.support
  have hp : p.support.sum (fun k => (p.coeff k).natAbs) =
      U.sum (fun k => (p.coeff k).natAbs) := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hk => ?_
    rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]
  have hq : q.support.sum (fun k => (q.coeff k).natAbs) =
      U.sum (fun k => (q.coeff k).natAbs) := by
    refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
    rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]
  have hpq : (p + q).support.sum (fun k => ((p + q).coeff k).natAbs) ≤
      U.sum (fun k => ((p + q).coeff k).natAbs) :=
    Finset.sum_le_sum_of_subset Polynomial.support_add
  rw [hp, hq]
  refine hpq.trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]
  exact Int.natAbs_add_le _ _

private theorem polyL1_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    polyL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polyL1_add _ _).trans (Nat.add_le_add_left ih _)

private theorem polyL1_zsmul (c : ℤ) (p : ℤ[X]) : polyL1 (c • p) ≤ c.natAbs * polyL1 p := by
  unfold polyL1
  calc
    (c • p).support.sum (fun k => ((c • p).coeff k).natAbs)
      ≤ p.support.sum (fun k => ((c • p).coeff k).natAbs) :=
        Finset.sum_le_sum_of_subset (Polynomial.support_smul c p)
    _ = p.support.sum (fun k => c.natAbs * (p.coeff k).natAbs) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    _ = c.natAbs * p.support.sum (fun k => (p.coeff k).natAbs) :=
        (Finset.mul_sum _ _ _).symm

private theorem polyL1_C_mul (c : ℤ) (p : ℤ[X]) : polyL1 (C c * p) ≤ c.natAbs * polyL1 p := by
  rw [← Polynomial.smul_eq_C_mul]
  exact polyL1_zsmul c p

private theorem polyL1_neg (p : ℤ[X]) : polyL1 (-p) = polyL1 p := by
  unfold polyL1
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_neg, Int.natAbs_neg]

private theorem polyL1_C (c : ℤ) : polyL1 (C c) ≤ c.natAbs := by
  simpa [polyL1_one] using polyL1_C_mul c 1

private theorem polyL1_X_pow_mul (k : ℕ) (q : ℤ[X]) : polyL1 (X ^ k * q) ≤ polyL1 q := by
  unfold polyL1
  have hsub : (X ^ k * q).support ⊆ q.support.image (· + k) := by
    intro i hi
    rw [Polynomial.mem_support_iff] at hi
    by_cases hik : k ≤ i
    · rw [Finset.mem_image]
      refine ⟨i - k, ?_, Nat.sub_add_cancel hik⟩
      rw [Polynomial.mem_support_iff]
      intro h0
      apply hi
      rw [← Nat.sub_add_cancel hik, Polynomial.coeff_X_pow_mul, h0]
    · exfalso
      apply hi
      simp [Polynomial.coeff_X_pow_mul', hik]
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Polynomial.coeff_X_pow_mul]

private theorem polyL1_mul (p q : ℤ[X]) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  have hp : p * q = ∑ i ∈ p.support, C (p.coeff i) * X ^ i * q := by
    conv_lhs => arg 1; rw [Polynomial.as_sum_support_C_mul_X_pow p]
    rw [Finset.sum_mul]
  rw [hp]
  calc
    polyL1 (∑ i ∈ p.support, C (p.coeff i) * X ^ i * q)
      ≤ ∑ i ∈ p.support, polyL1 (C (p.coeff i) * (X ^ i * q)) := by
        refine (polyL1_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [mul_assoc]
    _ ≤ ∑ i ∈ p.support, (p.coeff i).natAbs * polyL1 q := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (polyL1_C_mul _ _).trans (Nat.mul_le_mul_left _ (polyL1_X_pow_mul i q))
    _ = polyL1 p * polyL1 q := (Finset.sum_mul _ _ _).symm

private theorem polyL1_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    polyL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (polyL1_mul _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem polyL1_pow (p : ℤ[X]) (k : ℕ) : polyL1 (p ^ k) ≤ (polyL1 p) ^ k := by
  induction k with
  | zero => simp [polyL1_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1_mul _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem polyL1_comp (P R : ℤ[X]) (hR : 1 ≤ polyL1 R) :
    polyL1 (P.comp R) ≤ polyL1 P * (polyL1 R) ^ P.natDegree := by
  have hcomp : P.comp R = ∑ k ∈ P.support, C (P.coeff k) * R ^ k := by
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum]
    rfl
  rw [hcomp]
  calc
    polyL1 (∑ k ∈ P.support, C (P.coeff k) * R ^ k)
      ≤ ∑ k ∈ P.support, polyL1 (C (P.coeff k) * R ^ k) := polyL1_sum _ _
    _ ≤ ∑ k ∈ P.support, (P.coeff k).natAbs * (polyL1 R) ^ P.natDegree := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkdeg : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
        exact (polyL1_C_mul _ _).trans (Nat.mul_le_mul_left _
          ((polyL1_pow R k).trans (Nat.pow_le_pow_right hR hkdeg)))
    _ = polyL1 P * (polyL1 R) ^ P.natDegree := (Finset.sum_mul _ _ _).symm

private theorem factorial_le_pow (N : ℕ) : Nat.factorial N ≤ N ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (N + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ N) N))

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

private theorem polyL1_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {B : ℕ} (hA : ∀ i j, (A i j).natAbs ≤ B) :
    polyL1 A.charpoly ≤ Nat.factorial (Fintype.card ι) * (1 + B) ^ (Fintype.card ι) := by
  rw [Matrix.charpoly, Matrix.det_apply]
  calc
    polyL1 (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, charmatrix A (σ i) i)
      ≤ ∑ σ : Equiv.Perm ι, polyL1 (Equiv.Perm.sign σ • ∏ i : ι, charmatrix A (σ i) i) :=
        polyL1_sum _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (1 + B) ^ (Fintype.card ι) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hz : Equiv.Perm.sign σ • ∏ i : ι, charmatrix A (σ i) i =
            ((Equiv.Perm.sign σ : ℤ)) • ∏ i : ι, charmatrix A (σ i) i := rfl
        rw [hz]
        refine (polyL1_zsmul _ _).trans ?_
        rw [hsign, one_mul]
        refine (polyL1_prod _ _).trans ?_
        calc
          ∏ i : ι, polyL1 (charmatrix A (σ i) i)
            ≤ ∏ _i : ι, (1 + B) := by
              refine Finset.prod_le_prod' fun i _ => ?_
              by_cases hi : σ i = i
              · rw [hi, charmatrix_apply_eq, sub_eq_add_neg]
                exact (polyL1_add _ _).trans (Nat.add_le_add
                  (by rw [polyL1_X]) (by rw [polyL1_neg]; exact (polyL1_C _).trans (hA _ _)))
              · rw [charmatrix_apply_ne _ _ _ hi, polyL1_neg]
                exact (polyL1_C _).trans ((hA _ _).trans (Nat.le_add_left B 1))
          _ = (1 + B) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    _ = Nat.factorial (Fintype.card ι) * (1 + B) ^ (Fintype.card ι) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

private theorem charpoly_comp_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {r : ℤ} (hr : r ≠ 0) :
    A.charpoly.comp (C r * (1 + X)) ≠ 0 := by
  let R : ℤ[X] := C r * (1 + X)
  have hR : R = C r * X + C r := by simp only [R]; ring
  have hR_le : R.natDegree ≤ 1 := by
    rw [hR]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    exact Nat.max_le.mpr ⟨(Polynomial.natDegree_mul_le).trans (by simp), by simp⟩
  have hR_c1 : R.coeff 1 = r := by
    rw [hR, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  have hdegR : R.natDegree = 1 :=
    le_antisymm hR_le (Polynomial.le_natDegree_of_ne_zero (by rw [hR_c1]; exact hr))
  have hleadR : R.leadingCoeff = r := by
    rw [Polynomial.leadingCoeff, hdegR, hR_c1]
  have hlead : (A.charpoly.comp R).leadingCoeff = r ^ A.charpoly.natDegree := by
    by_cases hc : A.charpoly.natDegree = 0
    · have hmon := A.charpoly_monic
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hc] at hmon
      conv_lhs =>
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc, hmon, map_one, Polynomial.one_comp,
            Polynomial.leadingCoeff_one]
      rw [hc, pow_zero]
    · rw [Polynomial.leadingCoeff_comp (by omega), A.charpoly_monic.leadingCoeff, one_mul, hleadR]
  intro h0
  rw [h0, Polynomial.leadingCoeff_zero] at hlead
  exact pow_ne_zero _ hr hlead.symm

private theorem charpoly_comp_natDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (r : ℤ) :
    (A.charpoly.comp (C r * (1 + X))).natDegree ≤ Fintype.card ι := by
  have hR : (C r * (1 + X)).natDegree ≤ 1 := by
    calc
      (C r * (1 + X)).natDegree ≤ (C r).natDegree + (1 + X).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) ((Polynomial.natDegree_add_le 1 X).trans (by simp))
      _ = 1 := Nat.zero_add 1
  calc
    (A.charpoly.comp (C r * (1 + X))).natDegree
      ≤ A.charpoly.natDegree * (C r * (1 + X)).natDegree := Polynomial.natDegree_comp_le
    _ ≤ A.charpoly.natDegree * 1 := Nat.mul_le_mul_left _ hR
    _ = Fintype.card ι := by rw [mul_one, Matrix.charpoly_natDegree_eq_dim]

private theorem polyL1_C_mul_one_add_X {r : ℤ} {B : ℕ} (hr : r.natAbs ≤ B) :
    polyL1 (C r * (1 + X)) ≤ 2 * B := by
  rw [show C r * (1 + X) = C r + C r * X by ring]
  refine (polyL1_add _ _).trans ?_
  calc
    polyL1 (C r) + polyL1 (C r * X)
      ≤ r.natAbs + r.natAbs * polyL1 X := Nat.add_le_add (polyL1_C r) (polyL1_C_mul r X)
    _ = 2 * r.natAbs := by rw [polyL1_X, mul_one, two_mul]
    _ ≤ 2 * B := Nat.mul_le_mul_left 2 hr

private theorem polyL1_C_mul_one_add_X_ge_one {r : ℤ} (hr : r ≠ 0) :
    1 ≤ polyL1 (C r * (1 + X)) := by
  by_contra hlt
  have h0 : polyL1 (C r * (1 + X)) = 0 := by omega
  have hcoeff : ((C r * (1 + X)).coeff 0).natAbs ≤ polyL1 (C r * (1 + X)) := by
    by_cases hmem : (0 : ℕ) ∈ (C r * (1 + X)).support
    · exact Finset.single_le_sum (f := fun k => ((C r * (1 + X)).coeff k).natAbs)
        (fun _ _ => Nat.zero_le _) hmem
    · rw [Polynomial.notMem_support_iff.mp hmem, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [h0] at hcoeff
  have hzero : (C r * (1 + X)).coeff 0 = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hcoeff)
  simp at hzero
  exact hr hzero

end PolyBounds

section SpectralPolynomials

private theorem map_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (f : ℤ →+* ℂ) :
    A.charpoly.map f = (A.map f).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
      Matrix.charmatrix_map]
  rfl

private theorem aeval_charpoly_eq_zero_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {w : ι → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (heig : (A.map (Int.castRingHom ℂ)) *ᵥ w = μ • w) :
    Polynomial.aeval μ A.charpoly = 0 := by
  have hker : (Matrix.scalar ι μ - A.map (Int.castRingHom ℂ)) *ᵥ w = 0 := by
    have hm : Matrix.scalar ι μ = μ • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [sub_mulVec, hm, smul_mulVec, one_mulVec, heig, sub_self]
  have hdet : (Matrix.scalar ι μ - A.map (Int.castRingHom ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hker⟩
  rw [← Matrix.eval_charpoly, ← map_charpoly] at hdet
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using hdet

private theorem charpoly_root_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {q : ℕ}
    (hq : 0 < q) {z : ℂ}
    (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ (M.map (Int.castRingHom ℂ)) *ᵥ v = ((q : ℂ) * z) • v := by
  let D : Matrix (Fin n) (Fin n) ℂ := (q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)
  have he := (Polynomial.mem_roots D.charpoly_monic.ne_zero).mp hz
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at he
  obtain ⟨v, hv, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hD : D *ᵥ v = z • v := by
    have hm : Matrix.scalar (Fin n) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [sub_mulVec, hm, smul_mulVec, one_mulVec, sub_eq_zero] at eq
    exact eq.symm
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨v, hv, ?_⟩
  calc
    (M.map (Int.castRingHom ℂ)) *ᵥ v
      = ((q : ℂ) • D) *ᵥ v := by
        rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
    _ = (q : ℂ) • (D *ᵥ v) := Matrix.smul_mulVec _ _ _
    _ = ((q : ℂ) * z) • v := by rw [hD, smul_smul]

end SpectralPolynomials

section OffCircle

/-- Bit budget for the Kronecker off-circle polynomial of an `n × n` integer matrix
with entry and denominator bounds `2^b`. -/
def offCircleBits (n b : ℕ) : ℕ :=
  2 * n * (n * n) + 2 * (2 * b + 1) * (n * n)

private theorem offCircleBits_bound (n b : ℕ) :
    Nat.factorial (n * n) * (2 ^ (2 * b + 1)) ^ (n * n) * (2 ^ (2 * b + 1)) ^ (n * n) ≤
      2 ^ (offCircleBits n b) := by
  have hnn : n * n ≤ 2 ^ (2 * n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (nat_le_two_pow n) (nat_le_two_pow n)
  have hfac : Nat.factorial (n * n) ≤ 2 ^ (2 * n * (n * n)) := by
    calc
      Nat.factorial (n * n) ≤ (n * n) ^ (n * n) := factorial_le_pow _
      _ ≤ (2 ^ (2 * n)) ^ (n * n) := Nat.pow_le_pow_left hnn _
      _ = 2 ^ (2 * n * (n * n)) := (pow_mul 2 (2 * n) (n * n)).symm
  rw [← pow_mul]
  calc
    Nat.factorial (n * n) * 2 ^ ((2 * b + 1) * (n * n)) * 2 ^ ((2 * b + 1) * (n * n))
      ≤ 2 ^ (2 * n * (n * n)) * 2 ^ ((2 * b + 1) * (n * n)) * 2 ^ ((2 * b + 1) * (n * n)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)
    _ = 2 ^ (offCircleBits n b) := by
        unfold offCircleBits
        rw [← pow_add, ← pow_add]
        congr 1
        ring

/-- Unconditional `RootData` for `‖z‖^2 - 1` when `z` is an off-circle characteristic
root of a rational matrix `D = q⁻¹ • M`. -/
theorem rational_off_circle_rootData {n b q : ℕ} (hq : 0 < q) (hqb : q ≤ 2^b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ))
    {z : ℂ} (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots)
    (hne : ‖z‖ ≠ 1) :
    RootData (offCircleBits n b) (‖z‖^2 - 1) := by
  obtain ⟨v, hv, hMv⟩ := charpoly_root_mulVec hq hz
  let vbar : Fin n → ℂ := fun i => star (v i)
  have hvbar : vbar ≠ 0 := by
    intro h0
    apply hv
    funext i
    have hi : star (v i) = 0 := congrFun h0 i
    simpa using congrArg star hi
  have hMvbar : (M.map (Int.castRingHom ℂ)) *ᵥ vbar = ((q : ℂ) * star z) • vbar := by
    funext i
    change (∑ j : Fin n, (M i j : ℂ) * star (v j)) = (q : ℂ) * star z * star (v i)
    have hrow : (∑ j : Fin n, (M i j : ℂ) * v j) = (q : ℂ) * z * v i := congrFun hMv i
    have hconj := congrArg star hrow
    simp only [star_sum, star_mul', star_intCast, star_natCast] at hconj
    rw [hconj]
  let K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
    Matrix.of fun (i₁, i₂) (j₁, j₂) => M i₁ j₁ * M i₂ j₂
  let w : Fin n × Fin n → ℂ := fun (i₁, i₂) => v i₁ * vbar i₂
  have hw : w ≠ 0 := by
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
    obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hvbar
    exact Function.ne_iff.mpr ⟨(i₁, i₂), mul_ne_zero hi₁ hi₂⟩
  have hKw : (K.map (Int.castRingHom ℂ)) *ᵥ w =
      ((q : ℂ)^2 * ((‖z‖^2 : ℝ) : ℂ)) • w := by
    funext ⟨i₁, i₂⟩
    change (∑ j : Fin n × Fin n, ((M i₁ j.1 * M i₂ j.2 : ℤ) : ℂ) * (v j.1 * vbar j.2)) =
      ((q : ℂ)^2 * ((‖z‖^2 : ℝ) : ℂ)) * (v i₁ * vbar i₂)
    have h1 : (∑ j₁ : Fin n, (M i₁ j₁ : ℂ) * v j₁) = (q : ℂ) * z * v i₁ := congrFun hMv i₁
    have h2 : (∑ j₂ : Fin n, (M i₂ j₂ : ℂ) * vbar j₂) = (q : ℂ) * star z * vbar i₂ :=
      congrFun hMvbar i₂
    calc
      ∑ j : Fin n × Fin n, ((M i₁ j.1 * M i₂ j.2 : ℤ) : ℂ) * (v j.1 * vbar j.2)
        = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            ((M i₁ j₁ : ℂ) * v j₁) * ((M i₂ j₂ : ℂ) * vbar j₂) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun j₁ _ => sum_congr rfl fun j₂ _ => ?_
          rw [Int.cast_mul]
          ring
      _ = (∑ j₁ : Fin n, (M i₁ j₁ : ℂ) * v j₁) *
            (∑ j₂ : Fin n, (M i₂ j₂ : ℂ) * vbar j₂) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = ((q : ℂ) * z * v i₁) * ((q : ℂ) * star z * vbar i₂) := by rw [h1, h2]
      _ = ((q : ℂ)^2 * (z * star z)) * (v i₁ * vbar i₂) := by ring
      _ = ((q : ℂ)^2 * ((‖z‖^2 : ℝ) : ℂ)) * (v i₁ * vbar i₂) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hKaevalC : Polynomial.aeval ((q : ℂ)^2 * ((‖z‖^2 : ℝ) : ℂ)) K.charpoly = 0 :=
    aeval_charpoly_eq_zero_of_mulVec K hw hKw
  let P : ℤ[X] := K.charpoly.comp (C ((q : ℤ)^2) * (1 + X))
  have hq2_ne : (q : ℤ)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne')
  have hP_ne : P ≠ 0 := charpoly_comp_ne_zero K hq2_ne
  have hP_deg : P.natDegree ≤ n * n := by
    have hd := charpoly_comp_natDegree K ((q : ℤ)^2)
    rwa [Fintype.card_prod, Fintype.card_fin] at hd
  have hP_rootC : Polynomial.aeval ((‖z‖^2 - 1 : ℝ) : ℂ) P = 0 := by
    have hcomp : Polynomial.aeval ((‖z‖^2 - 1 : ℝ) : ℂ) P =
        Polynomial.aeval ((q : ℂ)^2 * ((‖z‖^2 : ℝ) : ℂ)) K.charpoly := by
      simp only [P, Polynomial.aeval_comp]
      rw [map_mul, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
          eq_intCast, Int.cast_pow, Int.cast_natCast, Complex.ofReal_sub, Complex.ofReal_one,
          add_sub_cancel]
    rw [hcomp, hKaevalC]
  have hP_rootR : Polynomial.aeval (‖z‖^2 - 1) P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← hP_rootC]
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, eq_intCast, eq_intCast, Complex.ofReal_intCast]
  have hx_ne : ‖z‖^2 - 1 ≠ 0 := by
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    intro h0
    have hsq : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h
    · exact hne (sub_eq_zero.mp h)
    · linarith
  have hK_bound : ∀ i j, (K i j).natAbs ≤ 2^(2 * b) := by
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hi₁ : (M i₁ j₁).natAbs ≤ 2^b := by
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact_mod_cast hM i₁ j₁
    have hi₂ : (M i₂ j₂).natAbs ≤ 2^b := by
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact_mod_cast hM i₂ j₂
    change (M i₁ j₁ * M i₂ j₂).natAbs ≤ 2^(2 * b)
    rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_le_mul hi₁ hi₂
  have hK_charL1 : polyL1 K.charpoly ≤ Nat.factorial (n * n) * (2^(2 * b + 1))^(n * n) := by
    have h1 := polyL1_charpoly K hK_bound
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    refine h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hpos : 1 ≤ 2^(2 * b) := Nat.one_le_pow _ 2 (by decide)
    rw [pow_succ]
    omega
  have hR_bound : polyL1 (C ((q : ℤ)^2) * (1 + X)) ≤ 2^(2 * b + 1) := by
    have hq2 : ((q : ℤ)^2).natAbs ≤ 2^(2 * b) := by
      rw [Int.natAbs_pow, Int.natAbs_natCast, two_mul, pow_add, sq]
      exact Nat.mul_le_mul hqb hqb
    refine (polyL1_C_mul_one_add_X hq2).trans ?_
    rw [pow_succ', mul_comm]
  have hP_L1 : polyL1 P ≤ 2^(offCircleBits n b) := by
    calc
      polyL1 P
        ≤ polyL1 K.charpoly * (polyL1 (C ((q : ℤ)^2) * (1 + X))) ^ K.charpoly.natDegree :=
          polyL1_comp K.charpoly _ (polyL1_C_mul_one_add_X_ge_one hq2_ne)
      _ ≤ Nat.factorial (n * n) * (2^(2 * b + 1))^(n * n) * (2^(2 * b + 1))^(n * n) := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_prod, Fintype.card_fin]
          exact Nat.mul_le_mul hK_charL1 (Nat.pow_le_pow_left hR_bound _)
      _ ≤ 2^(offCircleBits n b) := offCircleBits_bound n b
  have hP_sum : (∑ k ∈ range (n * n + 1), |(P.coeff k : ℝ)|) ≤ 2^(offCircleBits n b) := by
    rw [polyL1_eq_sum_range hP_deg]
    exact_mod_cast hP_L1
  exact rootData_of_int_poly_sum hP_ne hP_deg hP_sum hx_ne hP_rootR

end OffCircle

section PeriodRoot

/-- Bit budget for the polynomial annihilating `z^s - 1` of an `n × n` rational matrix
`D = q⁻¹ • M` with `0 < q ≤ 2^b` and `|M i j| ≤ 2^b`. -/
def periodRootBits (n b s : ℕ) : ℕ :=
  n * n + ((n + b) * s + 1) * n + (b * s + 1) * n

/-- Bit budget for `s = 1` unit-circle separation `1 ≤ 2^(unitOneBits n b) * ‖z - 1‖`. -/
def unitOneBits (n b : ℕ) : ℕ :=
  periodRootBits n b 1

private theorem matrix_pow_entry_bound {n s B : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, (M i j).natAbs ≤ B) :
    ∀ i j, ((M ^ s) i j).natAbs ≤ (n * B) ^ s := by
  induction s with
  | zero =>
    intro i j
    rw [pow_zero, pow_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ s ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, pow_succ']
    calc
      (∑ k : Fin n, (M ^ s) i k * M k j).natAbs
        ≤ ∑ k : Fin n, ((M ^ s) i k * M k j).natAbs := by
          have h := Finset.abs_sum_le_sum_abs (fun k : Fin n => (M ^ s) i k * M k j) univ
          simp only [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ ≤ ∑ _k : Fin n, (n * B) ^ s * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (ih i k) (hM k j)
      _ = n * ((n * B) ^ s * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = n * B * (n * B) ^ s := by ring

private theorem periodRootBits_bound (n b s : ℕ) :
    Nat.factorial n * (2 ^ ((n + b) * s + 1)) ^ n * (2 ^ (b * s + 1)) ^ n ≤
      2 ^ (periodRootBits n b s) := by
  have hfac : Nat.factorial n ≤ 2 ^ (n * n) := by
    calc
      Nat.factorial n ≤ n ^ n := factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (nat_le_two_pow n) n
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  rw [← pow_mul, ← pow_mul]
  calc
    Nat.factorial n * 2 ^ (((n + b) * s + 1) * n) * 2 ^ ((b * s + 1) * n)
      ≤ 2 ^ (n * n) * 2 ^ (((n + b) * s + 1) * n) * 2 ^ ((b * s + 1) * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)
    _ = 2 ^ (periodRootBits n b s) := by
        unfold periodRootBits
        rw [← pow_add, ← pow_add]

private theorem map_matrix_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (s : ℕ)
    (f : ℤ →+* ℂ) :
    (M ^ s).map f = (M.map f) ^ s := by
  change f.mapMatrix (M ^ s) = (f.mapMatrix M) ^ s
  exact map_pow f.mapMatrix M s

private theorem mulVec_pow_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {v : Fin n → ℂ} {μ : ℂ} (hAv : A *ᵥ v = μ • v) (s : ℕ) :
    (A ^ s) *ᵥ v = μ ^ s • v := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ]

/-- Unconditional lower bound on `‖z^s - 1‖` whenever `z` is a characteristic root
of `D = q⁻¹ • M` and `z^s ≠ 1`. -/
theorem rational_period_root_lower {n b q s : ℕ} (hq : 0 < q) (hqb : q ≤ 2^b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ))
    {z : ℂ} (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots)
    (hne : z ^ s ≠ 1) :
    1 ≤ (2 : ℝ)^(periodRootBits n b s) * ‖z ^ s - 1‖ := by
  obtain ⟨v, hv, hMv⟩ := charpoly_root_mulVec hq hz
  have hMpow : ((M ^ s).map (Int.castRingHom ℂ)) *ᵥ v = ((q : ℂ) ^ s * z ^ s) • v := by
    rw [map_matrix_pow, mulVec_pow_eig _ hMv s, mul_pow]
  have haeval : Polynomial.aeval ((q : ℂ) ^ s * z ^ s) (M ^ s).charpoly = 0 :=
    aeval_charpoly_eq_zero_of_mulVec (M ^ s) hv hMpow
  let P : ℤ[X] := (M ^ s).charpoly.comp (C ((q : ℤ) ^ s) * (1 + X))
  have hqs_ne : (q : ℤ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hq.ne')
  have hP_ne : P ≠ 0 := charpoly_comp_ne_zero (M ^ s) hqs_ne
  have hP_root : Polynomial.aeval (z ^ s - 1) P = 0 := by
    have hcomp : Polynomial.aeval (z ^ s - 1) P =
        Polynomial.aeval ((q : ℂ) ^ s * z ^ s) (M ^ s).charpoly := by
      simp only [P, Polynomial.aeval_comp]
      rw [map_mul, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
          eq_intCast, Int.cast_pow, Int.cast_natCast, add_sub_cancel]
    rw [hcomp, haeval]
  have hM_abs : ∀ i j, (M i j).natAbs ≤ 2 ^ b := by
    intro i j
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact_mod_cast hM i j
  have hMs_abs : ∀ i j, ((M ^ s) i j).natAbs ≤ 2 ^ ((n + b) * s) := by
    intro i j
    refine (matrix_pow_entry_bound M hM_abs i j).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ s
    rw [pow_add]
    exact Nat.mul_le_mul (nat_le_two_pow n) le_rfl
  have hMs_charL1 : polyL1 (M ^ s).charpoly ≤ Nat.factorial n * (2 ^ ((n + b) * s + 1)) ^ n := by
    have h1 := polyL1_charpoly (M ^ s) hMs_abs
    simp only [Fintype.card_fin] at h1
    refine h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hpos : 1 ≤ 2 ^ ((n + b) * s) := Nat.one_le_pow _ 2 (by decide)
    rw [pow_succ]
    omega
  have hR_bound : polyL1 (C ((q : ℤ) ^ s) * (1 + X)) ≤ 2 ^ (b * s + 1) := by
    have hqs : ((q : ℤ) ^ s).natAbs ≤ 2 ^ (b * s) := by
      rw [Int.natAbs_pow, Int.natAbs_natCast, pow_mul]
      exact Nat.pow_le_pow_left hqb s
    refine (polyL1_C_mul_one_add_X hqs).trans ?_
    rw [pow_succ', mul_comm]
  have hP_L1 : polyL1 P ≤ 2 ^ (periodRootBits n b s) := by
    calc
      polyL1 P
        ≤ polyL1 (M ^ s).charpoly *
            (polyL1 (C ((q : ℤ) ^ s) * (1 + X))) ^ (M ^ s).charpoly.natDegree :=
          polyL1_comp (M ^ s).charpoly _ (polyL1_C_mul_one_add_X_ge_one hqs_ne)
      _ ≤ Nat.factorial n * (2 ^ ((n + b) * s + 1)) ^ n * (2 ^ (b * s + 1)) ^ n := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact Nat.mul_le_mul hMs_charL1 (Nat.pow_le_pow_left hR_bound _)
      _ ≤ 2 ^ (periodRootBits n b s) := periodRootBits_bound n b s
  have hP_sum : (∑ k ∈ range (P.natDegree + 1), |(P.coeff k : ℝ)|) ≤
      2 ^ (periodRootBits n b s) := by
    rw [polyL1_eq_sum_range le_rfl]
    exact_mod_cast hP_L1
  exact complex_reciprocal hP_ne hP_sum (sub_ne_zero.mpr hne) hP_root

/-- Unconditional `s = 1` separation `1 ≤ 2^(unitOneBits n b) * ‖z - 1‖`
for any characteristic root `z ≠ 1` of `D = q⁻¹ • M`. -/
theorem rational_unit_one_bound {n b q : ℕ} (hq : 0 < q) (hqb : q ≤ 2^b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ))
    {z : ℂ} (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots)
    (hne : z ≠ 1) :
    1 ≤ (2 : ℝ)^(unitOneBits n b) * ‖z - 1‖ := by
  simpa [unitOneBits, pow_one] using
    rational_period_root_lower (s := 1) hq hqb M hM hz (by simpa using hne)

end PeriodRoot

section UnconditionalBounds

private theorem rational_matrix_entry_bound {n b q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ)) :
    ∀ i j, ‖((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)) i j‖ ≤ (2 : ℝ)^b := by
  intro i j
  change ‖(q : ℂ)⁻¹ * (M i j : ℂ)‖ ≤ (2 : ℝ)^b
  rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_intCast]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hij : |(M i j : ℝ)| ≤ (2 : ℝ)^b := by exact_mod_cast hM i j
  calc
    (q : ℝ)⁻¹ * |(M i j : ℝ)| ≤ 1 * (2 : ℝ)^b :=
      mul_le_mul hqinv hij (abs_nonneg _) zero_le_one
    _ = (2 : ℝ)^b := one_mul _

/-- Combined scalar gap exponent for unconditional Lemma 74. -/
def unconditionalGapBits (n b s : ℕ) : ℕ :=
  max (offCircleBits n b + n + b + 1) (periodRootBits n b s + s)

/-- Explicit exponent in the fully unconditional norm bound for Lemma 74. -/
def unconditionalWidth (n b s u : ℕ) : ℕ :=
  u + (unconditionalGapBits n b s + (n + 1) + b + 2) * n + 2

/-- Unconditional `Gap` for every characteristic root `z` of `D = q⁻¹ • M`
with `z^s ≠ 1`. -/
theorem rational_gap_unconditional {n b q s : ℕ} (hq : 0 < q) (hqb : q ≤ 2^b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ))
    {z : ℂ} (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots)
    (hne : z ^ s ≠ 1) :
    Gap s ((2 : ℝ)^(unconditionalGapBits n b s)) z := by
  let D : Matrix (Fin n) (Fin n) ℂ := (q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)
  have hd : ∀ i j, ‖D i j‖ ≤ (2 : ℝ)^b := rational_matrix_entry_bound hq M hM
  have hzn : ‖z‖ ≤ (2 : ℝ)^(n + b) := by
    rw [pow_add]
    exact (eigen_bound (by positivity) hd hz).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast nat_le_two_pow n) (by positivity))
  constructor
  · intro hneq
    have hrad := radial hzn (rational_off_circle_rootData hq hqb M hM hz hneq)
    refine hrad.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine pow_le_pow_right₀ (by norm_num) ?_
    unfold unconditionalGapBits
    omega
  · intro _
    have hlow := rational_period_root_lower hq hqb M hM hz hne
    have hs : (s : ℝ) ≤ (2 : ℝ)^s := by exact_mod_cast nat_le_two_pow s
    have hmul := mul_le_mul hs hlow (by positivity) (by positivity)
    rw [mul_one, ← mul_assoc, ← pow_add] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine pow_le_pow_right₀ (by norm_num) ?_
    unfold unconditionalGapBits
    omega

/-- Fully unconditional Lemma 74 for any rational matrix `D = q⁻¹ • M`
with no `s`-th root of unity as an eigenvalue. -/
theorem lemma74_unconditional {n b q s u : ℕ} (hs : 0 < s) (hq : 0 < q) (hqb : q ≤ 2^b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ))
    {x e : ℕ → Fin n → ℂ}
    (he : ∀ t i, ‖e t i‖ ≤ (2 : ℝ)^u)
    (no_root : ∀ z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots, z ^ s ≠ 1)
    (per : ∀ t, x (t + s) = x t)
    (rec : ∀ t, x (t + 1) = ((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)) *ᵥ x t + e t)
    (t : ℕ) :
    2 + ‖x t‖ ≤ (2 : ℝ)^(unconditionalWidth n b s u) := by
  let D : Matrix (Fin n) (Fin n) ℂ := (q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)
  have hd : ∀ i j, ‖D i j‖ ≤ (2 : ℝ)^b := rational_matrix_entry_bound hq M hM
  have hm := matrix_dyadic (n := n) (d := n) (b := b) (u := u)
    (w := unconditionalGapBits n b s) hs (nat_le_two_pow n) hd he
    (fun z hz => rational_gap_unconditional hq hqb M hM hz (no_root z hz)) per rec t
  unfold unconditionalWidth
  rw [pow_add]
  have ho : (1 : ℝ) ≤ 2 ^ (u + (unconditionalGapBits n b s + (n + 1) + b + 2) * n) :=
    one_le_pow₀ (by norm_num)
  linarith

/-- Explicit exponent for `lemma74_of_unitData`, keeping only the `2 ≤ s`
Baker-Wustholz separation as a hypothesis while discharging `RootData` and `s = 1`. -/
def unitDataWidth (n d b k l u : ℕ) : ℕ :=
  width n d b (max (offCircleBits n b) (unitOneBits n b)) k l u

/-- Lemma 74 discharging `RootData` and the `s = 1` case of `UnitData` unconditionally,
retaining only the `2 ≤ s` unit-circle separation estimate. -/
theorem lemma74_of_unitData {n d b q s k l u : ℕ} (hs : 0 < s) (hl : s ≤ 2^l) (hn : n ≤ 2^d)
    (hq : 0 < q) (hqb : q ≤ 2^b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2^b : ℤ))
    {x e : ℕ → Fin n → ℂ} (he : ∀ t i, ‖e t i‖ ≤ (2 : ℝ)^u)
    (hs1 : ∀ z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots,
      ‖z‖ = 1 → s = 1 → z ≠ 1)
    (bw : ∀ z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots,
      ‖z‖ = 1 → 2 ≤ s → 1 ≤ (s : ℝ)^k * ‖z ^ s - 1‖)
    (per : ∀ t, x (t + s) = x t)
    (rec : ∀ t, x (t + 1) = ((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)) *ᵥ x t + e t)
    (t : ℕ) :
    2 + ‖x t‖ ≤ (2 : ℝ)^(unitDataWidth n d b k l u) := by
  let D : Matrix (Fin n) (Fin n) ℂ := (q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)
  let h := max (offCircleBits n b) (unitOneBits n b)
  have hd : ∀ i j, ‖D i j‖ ≤ (2 : ℝ)^b := rational_matrix_entry_bound hq M hM
  have off : ∀ z ∈ D.charpoly.roots, ‖z‖ ≠ 1 → RootData h (‖z‖^2 - 1) := by
    intro z hz hne
    obtain ⟨m, c, a, hc, ha, heq⟩ := rational_off_circle_rootData hq hqb M hM hz hne
    refine ⟨m, c, a, hc, ha.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)), heq⟩
  have on_circle : ∀ z ∈ D.charpoly.roots, ‖z‖ = 1 → UnitData s h k z := by
    intro z hz hzeq
    refine ⟨fun h1 => ?_, bw z hz hzeq⟩
    have hlow := rational_unit_one_bound hq hqb M hM hz (hs1 z hz hzeq h1)
    exact hlow.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)) (norm_nonneg _))
  exact lemma74_of_data hs hl hn hd he off on_circle per rec t

end UnconditionalBounds

end SLC.PeriodHeight
