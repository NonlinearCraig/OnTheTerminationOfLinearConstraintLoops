import SLC.Paper.MarkovTestRows
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Floor

/-!
# Bounding nonnegative coefficients by a finite integer box

Choose a representation of the target with the smallest integer upper
bound on its total mass. Along the segment of coefficient vectors from
zero to that representation, round down each entry. The rounded images
lie in a fixed integer box. Equal images at different levels of a single
coefficient would allow a whole unit of mass to be removed.
-/

namespace SLC.Markov.Box
open Finset
noncomputable section

variable {I : Type} [Fintype I] {r R : ℕ}
  (v : I → Fin r → ℚ) (b : Fin r → ℚ)

private theorem minimal (rep : ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = b) :
    ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = b ∧
      ∀ d : I → ℚ, (∀ i, d i ≤ w i) → (∑ i, d i • v i = 0) → ∑ i, d i < 1 := by
  classical
  have ex : ∃ a : ℕ, ∃ w : I → ℚ,
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = b ∧ ∑ i, w i ≤ a := by
    obtain ⟨w, nn, eq⟩ := rep
    exact ⟨_, w, nn, eq, Nat.le_ceil _⟩
  obtain ⟨w, nn, eq, le⟩ := Nat.find_spec ex
  refine ⟨w, nn, eq, fun d sub zero => ?_⟩
  by_contra! big
  have low : 1 ≤ ∑ i, w i := big.trans (sum_le_sum fun i _ => sub i)
  have hp : 0 < Nat.find ex := by
    exact_mod_cast (zero_lt_one.trans_le (low.trans le))
  refine Nat.find_min ex (Nat.pred_lt hp.ne') ⟨w - d,
    fun i => sub_nonneg.mpr (sub i), ?_, ?_⟩
  · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, eq, zero, sub_zero]
  · simp only [Pi.sub_apply, sum_sub_distrib, Nat.pred_eq_sub_one, Nat.cast_sub hp, Nat.cast_one]
    linarith only [le, big]

private def rounded (w : I → ℚ) (t : ℚ) (i : I) : ℚ := ⌊t * w i⌋

private theorem approximation (w : I → ℚ) (eq : ∑ i, w i • v i = b)
    (small : ∀ i j, |v i j| ≤ R) (unit : ∀ j, |b j| ≤ 1)
    {t : ℚ} (lo : 0 ≤ t) (hi : t ≤ 1) (l : Fin r) :
    |∑ i, rounded w t i * v i l| ≤ ((Fintype.card I * R + 1 : ℕ) : ℚ) := by
  have h := congrFun eq l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have err :
      |∑ i, (t * w i - rounded w t i) * v i l| ≤ (Fintype.card I : ℚ) * R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : I, (R : ℚ) := by
        apply sum_le_sum
        intro i _
        have lp : 0 ≤ t * w i - rounded w t i := sub_nonneg.mpr (Int.floor_le _)
        have up : t * w i - rounded w t i ≤ 1 := by
          unfold rounded
          linarith only [Int.lt_floor_add_one (t * w i)]
        rw [abs_mul, abs_of_nonneg lp]
        exact (mul_le_of_le_one_left (abs_nonneg _) up).trans (small i l)
      _ = _ := by simp
  have near : |t * b l| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg lo]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (unit l)
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, h] at err
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, abs_le]
  obtain ⟨l₁, u₁⟩ := abs_le.mp near
  obtain ⟨l₂, u₂⟩ := abs_le.mp err
  constructor <;> linarith only [l₁, u₁, l₂, u₂]

private theorem collision {B : ℕ} (f : Fin ((2 * B + 1) ^ r + 1) → Fin r → ℤ)
    (bound : ∀ j l, |f j l| ≤ B) : ∃ j k, j < k ∧ f j = f k := by
  let code (j) (l) : Fin (2 * B + 1) :=
    ⟨(f j l + B).toNat, by have h := (abs_le.mp (bound j l)).2; omega⟩
  have lt : Fintype.card (Fin r → Fin (2 * B + 1)) <
      Fintype.card (Fin ((2 * B + 1) ^ r + 1)) := by
    simp
  obtain ⟨j, k, ne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt code lt
  have eq : f j = f k := by
    funext l
    have h₁ := (abs_le.mp (bound j l)).1
    have h₂ := (abs_le.mp (bound k l)).1
    have e : (f j l + B).toNat = (f k l + B).toNat :=
      congrArg Fin.val (congrFun h l)
    omega
  exact (lt_or_gt_of_ne ne).elim (fun p => ⟨j, k, p, eq⟩) (fun p => ⟨k, j, p, eq.symm⟩)

/-- An explicit alternative to a determinant bound. It applies to any
integer columns of absolute value at most R and any target in the unit box. -/
theorem bounded_of_minimal (integral : ∀ i j, ∃ a : ℤ, (a : ℚ) = v i j)
    (small : ∀ i j, |v i j| ≤ R) (unit : ∀ j, |b j| ≤ 1)
    (w : I → ℚ) (nn : ∀ i, 0 ≤ w i) (eq : ∑ i, w i • v i = b)
    (minimality : ∀ d : I → ℚ, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ w i) →
      (∑ i, d i • v i = 0) → ∑ i, d i < 1) :
    (∑ i, w i) ≤ ((Fintype.card I * (2 * (Fintype.card I * R + 1) + 1)^r : ℕ) : ℚ) := by
  let B := Fintype.card I * R + 1
  let D := (2 * B + 1) ^ r
  suffices bound : ∀ i, w i ≤ (D : ℚ) by
    simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul] using
      (sum_le_sum (s := univ) (fun i _ => bound i))
  intro i
  by_contra! big
  have wi : 0 < w i := (Nat.cast_nonneg _).trans_lt big
  let t (j : Fin (D+1)) := (j.val : ℚ) / w i
  have lo (j) : 0 ≤ t j := div_nonneg (Nat.cast_nonneg _) wi.le
  have hi (j : Fin (D+1)) : t j ≤ 1 := by
    apply (div_le_one wi).mpr
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans big.le
  choose a ha using integral
  let f (j) (l : Fin r) := ∑ u, ⌊t j * w u⌋ * a u l
  have cast (j l) : (f j l : ℚ) = ∑ u, rounded w (t j) u * v u l := by
    simp only [f, Int.cast_sum, Int.cast_mul, ha, rounded]
  have lim (j l) : |f j l| ≤ (B : ℤ) := by
    have h : |(f j l : ℚ)| ≤ (B : ℚ) := by
      rw [cast]
      exact approximation v b w eq small unit (lo j) (hi j) l
    exact_mod_cast h
  obtain ⟨j, k, jk, same⟩ := collision f lim
  let d (u) := rounded w (t k) u - rounded w (t j) u
  have mono : t j ≤ t k := div_le_div_of_nonneg_right (Nat.cast_le.mpr jk.le) wi.le
  have dp (u) : 0 ≤ d u := by
    apply sub_nonneg.mpr
    exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right mono (nn u)))
  have sub (u) : d u ≤ w u := by
    have lp : 0 ≤ rounded w (t j) u :=
      by unfold rounded; exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg (lo j) (nn u)))
    exact (sub_le_self _ lp).trans ((Int.floor_le _).trans (mul_le_of_le_one_left (nn u) (hi k)))
  have zero : ∑ u, d u • v u = 0 := by
    funext l
    simp only [d, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
      ← cast, same, sub_self, Pi.zero_apply]
  have di : 1 ≤ d i := by
    have step : (j.val : ℚ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from jk)
    simp only [d, rounded, t, div_mul_cancel₀ _ wi.ne', Int.floor_natCast, Int.cast_natCast]
    linarith only [step]
  exact (minimality d dp sub zero).not_ge (di.trans (single_le_sum (fun u _ => dp u) (mem_univ i)))

/-- An explicit alternative to a determinant bound. It applies to any
integer columns of absolute value at most R and any target in the unit box. -/
theorem bounded (integral : ∀ i j, ∃ a : ℤ, (a : ℚ) = v i j)
    (small : ∀ i j, |v i j| ≤ R) (unit : ∀ j, |b j| ≤ 1)
    (rep : ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = b) :
    ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = b ∧
      (∑ i, w i) ≤ ((Fintype.card I * (2 * (Fintype.card I * R + 1) + 1)^r : ℕ) : ℚ) := by
  obtain ⟨w, nn, eq, minimality⟩ := minimal v b rep
  refine ⟨w, nn, eq, ?_⟩
  exact bounded_of_minimal v b integral small unit w nn eq (fun d _ => minimality d)

end
end SLC.Markov.Box
