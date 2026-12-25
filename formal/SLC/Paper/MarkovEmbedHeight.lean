import SLC.Paper.MarkovEmbedConstruct
import Mathlib.Data.Rat.Lemmas

/-!
# Heights of the reduced coefficients of the Markov matrix

The entries use a common denominator before normalization. A maximum among
the absolute values has the same denominator. After normalization one can
therefore bound the exact reduced numerators and denominators independently.
-/

namespace SLC.MarkovEmbed

open Matrix Finset

/-- An integer numerator of magnitude at most B over the denominator D. -/
def Scaled (D B : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = D * x ∧ |z| ≤ (B : ℤ)

/-- A bound on both parts of the rational in lowest terms. -/
def Height (H : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ H ∧ x.den ≤ H

variable {D B H : ℕ} {x y : ℚ} {I : Type} [Fintype I]

theorem Scaled.zero (D B : ℕ) : Scaled D B 0 := ⟨0,by simp,by simp⟩

theorem Scaled.one (h : D ≤ B) : Scaled D B 1 :=
  ⟨D,by simp,by simpa⟩

theorem Scaled.neg (hx : Scaled D B x) : Scaled D B (-x) := by
  obtain ⟨z,hz,h⟩ := hx
  exact ⟨-z,by simp [hz],by simpa using h⟩

theorem Scaled.abs (hx : Scaled D B x) : Scaled D B |x| := by
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact hx.neg

theorem Scaled.mul (hx : Scaled D B x) (hy : Scaled D B y) :
    Scaled (D * D) (B * B) (x * y) := by
  obtain ⟨z,hz,h⟩ := hx
  obtain ⟨w,hw,g⟩ := hy
  refine ⟨z*w,?_,?_⟩
  · rw [Int.cast_mul,hz,hw,Nat.cast_mul]
    ring
  · rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul h g (abs_nonneg _) (by simp)

theorem Scaled.sum {f : I → ℚ} (h : ∀ i, Scaled D B (f i)) :
    Scaled D (Fintype.card I * B) (∑ i, f i) := by
  unfold Scaled at h
  choose z hz hb using h
  refine ⟨∑ i, z i,?_,?_⟩
  · rw [Int.cast_sum,mul_sum]
    exact sum_congr rfl fun i _ => hz i
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle := sum_le_card_nsmul (univ : Finset I) (fun i => |z i|) (B : ℤ) (fun i _ => hb i)
    simpa only [Finset.card_univ,nsmul_eq_mul,Nat.cast_mul] using hle

theorem Scaled.increase (hx : Scaled D B x) (h : B ≤ H) : Scaled D H x := by
  obtain ⟨z,hz,hb⟩ := hx
  exact ⟨z,hz,hb.trans (by exact_mod_cast h)⟩

theorem Scaled.radius [Nonempty I] {f : I → ℚ} (h : ∀ i, Scaled D B (f i)) :
    Scaled D B (MarkovEmbed.radius f) := by
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |f i|)
  rw [MarkovEmbed.radius,eq]
  exact (h i).abs

theorem Scaled.reduced (hd : 0 < D) (hx : Scaled D B x) :
    x.num.natAbs ≤ B ∧ x.den ≤ D := by
  obtain ⟨z,hz,h⟩ := hx
  have nz : (D : ℤ) ≠ 0 := by omega
  have e : (z : ℚ) / ((D : ℤ) : ℚ) = x := by
    rw [Int.cast_natCast,hz,mul_div_cancel_left₀]
    exact (Nat.cast_pos.mpr hd).ne'
  obtain ⟨t,ht,he⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den z nz
  rw [e] at ht he
  have tn : 1 ≤ t.natAbs := by
    by_contra! no
    have zt : t = 0 := by omega
    rw [zt,zero_mul] at he
    exact nz he
  constructor
  · have le : z.natAbs ≤ B := by obtain ⟨_,_⟩ := abs_le.mp h; omega
    rw [ht,Int.natAbs_mul] at le
    exact (Nat.le_mul_of_pos_left _ tn).trans le
  · have e' := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at e'
    exact (Nat.le_mul_of_pos_left _ tn).trans_eq e'.symm

/-- In the perturbation, D cancels: for r = n/D and x = z/D the
entry is (2(D+n)+z)/(2d(D+n)). -/
theorem perturb_height {d : ℕ} {r : ℚ} (hd : 0 < d) (hD : 0 < D) (hr : 0 ≤ r)
    (gr : Scaled D B r) (gx : Scaled D B x) :
    Height (3 * d * (D+B)) (1 / (d : ℚ) + factor d r * x) := by
  obtain ⟨s,hs,hb⟩ := gr
  obtain ⟨z,hz,hu⟩ := gx
  have sp : 0 ≤ s := by
    have h : 0 ≤ (s : ℚ) := hs.symm ▸ mul_nonneg (Nat.cast_nonneg D) hr
    exact_mod_cast h
  let n := s.toNat
  have en : (n : ℤ) = s := Int.toNat_of_nonneg sp
  have hn : n ≤ B := by rw [abs_of_nonneg sp] at hb; omega
  have eq : (n : ℚ) = (D : ℚ) * r := by rw [← Int.cast_natCast,en,hs]
  have hg : Scaled (2*d*(D+n)) (3*(D+B)) (1 / (d : ℚ) + factor d r * x) := by
    refine ⟨2*((D : ℤ)+n)+z,?_,?_⟩
    · have hp : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
      have rp : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one hr
      unfold factor
      push_cast
      rw [eq,hz]
      field_simp
    · obtain ⟨_,_⟩ := abs_le.mp hu
      apply abs_le.mpr
      omega
  obtain ⟨num,den⟩ := hg.reduced (Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega))
  refine ⟨num.trans ?_,den.trans ?_⟩
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)

variable [Nonempty I]

theorem matrix_height {A : Matrix I I ℚ} (hD : 0 < D) (hA : ∀ i j, Scaled D B (A i j))
    (i j : I ⊕ I) : Height (3 * dim I * (D+B)) (matrix A i j) := by
  apply perturb_height (dim_pos I) hD (radius_nonneg _)
    (Scaled.radius (f := fun ij : I × I => A ij.1 ij.2) (fun _ => hA _ _))
  cases i with
  | inl k | inr k =>
    cases j with
    | inl l | inr l => first | exact hA k l | exact (hA k l).neg

theorem start_height {w : I → ℚ} (hD : 0 < D) (hw : ∀ i, Scaled D B (w i)) (i : I ⊕ I) :
    Height (3 * dim I * (D+B)) (start w i) := by
  apply perturb_height (dim_pos I) hD (radius_nonneg _) (Scaled.radius hw)
  cases i with
  | inl k => exact hw k
  | inr k => exact (hw k).neg

end SLC.MarkovEmbed
