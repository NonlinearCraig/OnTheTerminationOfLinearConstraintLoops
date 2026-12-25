import SLC.Paper.AffinePolyaUniform

/-!
# Pólya elevation for a finite family of univariate polynomials

The scalar conclusion is eventual nonnegativity of every coefficient
after multiplication by (1+X)^n. A vanishing constant term is handled
by peeling off powers of X. Taking the largest threshold among the
coordinates gives one multiplier for the whole vector.
-/

namespace SLC.Saturated
open Finset Polynomial
noncomputable section

namespace Elevation

theorem positive_mesh {p : ℝ[X]} (h : ∀ z : ℝ, 0 < z → 0 < p.eval z)
    (hc : p.coeff 0 ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ n+p.natDegree, 0 < ((1+X)^n * p).coeff k := by
  obtain ⟨δ,pos,good⟩ := uniform h hc
  obtain ⟨a,ha⟩ := exists_nat_one_div_lt pos
  refine ⟨a+1,fun n hn k hk => ?_⟩
  let d := n+p.natDegree
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr (by unfold d; omega)
  let r := (d : ℝ)⁻¹
  have rp : 0 < r := inv_pos.mpr dp
  have unit : (d : ℝ)*r = 1 := mul_inv_cancel₀ dp.ne'
  have small : r < δ := by
    have le : (a : ℝ) + 1 ≤ d := by exact_mod_cast (show a+1 ≤ d by unfold d; omega)
    rw [one_div] at ha
    exact lt_of_le_of_lt ((inv_le_inv₀ dp (by positivity)).mpr le) ha
  have mem : (k : ℝ)*r ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) rp.le,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) rp.le).trans_eq unit
  have val := good _ mem _ rp.le small
  have pro := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos n)) val
  rw [mesh p n k hk r unit] at pro
  exact pos_of_mul_pos_left (pos_of_mul_pos_left
    (pos_of_mul_pos_left pro (pow_nonneg rp.le _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem peel {p : ℝ[X]} (d : ℕ) (hd : p.natDegree ≤ d)
    (h : ∀ z : ℝ, 0 < z → 0 < p.eval z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, 0 ≤ ((1+X)^n * p).coeff k := by
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases c : p.coeff 0 = 0
    · obtain ⟨q,rfl⟩ := X_dvd_iff.mpr c
      have hq (z : ℝ) (hz : 0 < z) : 0 < q.eval z := by
        have pos := h z hz
        rw [eval_mul,eval_X] at pos
        exact pos_of_mul_pos_right pos hz.le
      have nz : q ≠ 0 := by
        intro eq
        have pos := hq 1 zero_lt_one
        rw [eq,eval_zero] at pos
        exact lt_irrefl _ pos
      rw [natDegree_X_mul nz] at hd
      obtain ⟨N,all⟩ := ih q.natDegree hd le_rfl hq
      refine ⟨N,fun n hn k => ?_⟩
      rw [mul_left_comm]
      cases k with
      | zero => rw [coeff_X_mul_zero]
      | succ k => rw [coeff_X_mul]; exact all n hn k
    · obtain ⟨N,all⟩ := positive_mesh h c
      refine ⟨N,fun n hn k => ?_⟩
      rcases le_or_gt k (n+p.natDegree) with le|lt
      · exact (all n hn k le).le
      · rw [outside p n k lt]

end Elevation

theorem polya {p : ℝ[X]} (h : ∀ z : ℝ, 0 < z → 0 < p.eval z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, 0 ≤ ((1+X)^n * p).coeff k :=
  Elevation.peel p.natDegree le_rfl h

theorem polya_family {I : Type} [Fintype I] (p : I → ℝ[X])
    (h : ∀ i z, 0 < z → 0 < (p i).eval z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i k, 0 ≤ ((1+X)^n * p i).coeff k := by
  choose N ok using fun i => polya (h i)
  exact ⟨univ.sup N,fun n hn i => ok i n ((le_sup (f := N) (mem_univ i)).trans hn)⟩

end
end SLC.Saturated
