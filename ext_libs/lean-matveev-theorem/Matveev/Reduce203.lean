module

public import Matveev.Apply192
public import Matveev.Thm21Irreducible
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# (20.3): the form is reducible

Blueprint M6c7f. From the output of Prop. 19.2 (`Hyp.prop192_apply`):
* 7f1: (19.7) implies the (19.8) form (`le_of_197`), and a rational relation `b = Σ qᵢZᵢ`
  together with the bound `∏Aᵢ ≤ ½(4e²)^{n−ν}∏a_j` gives `Reducible b a` (`reducible_of_bound`).
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- Clearing the denominators of `b = Σ qᵢZᵢ` gives `Reducible b a`. -/
theorem reducible_of_bound {ι : Type*} [Fintype ι] (b : ι → ℤ) (a : ι → ℝ) {ν : ℕ}
    (hν : ν < Fintype.card ι) (Z : Fin ν → ι → ℤ) (hZ : LinearIndependent ℤ Z)
    (q : Fin ν → ℚ) (hq : ∀ j, (b j : ℚ) = ∑ i, q i * Z i j)
    (h : ∏ i, ∑ j, a j * |(Z i j : ℝ)| ≤
      1 / 2 * (4 * exp 1 ^ 2) ^ (Fintype.card ι - ν) * ∏ j, a j) : Reducible b a := by
  classical
  obtain ⟨⟨m₀, hm₀⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) (Finset.univ : Finset (Fin ν))
      (S := ℚ) q
  choose m hm using fun i ↦ hint i (mem_univ i)
  refine ⟨ν, Z, hν, hZ, ⟨m₀, m, nonZeroDivisors.ne_zero hm₀, ?_⟩, ?_⟩
  · funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hm' : ∀ i, (m i : ℚ) = m₀ * q i := fun i ↦ by
      have := hm i; simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
        at this
      exact this
    have : ((m₀ * b j : ℤ) : ℚ) = ((∑ i, m i * Z i j : ℤ) : ℚ) := by
      push_cast
      rw [hq j, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hm']; ring
    exact_mod_cast this
  · refine le_of_eq_of_le ?_ h
    refine prod_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring

/-- `(M + ν)·C(M+ν−1, ν−1) = ν·C(M+ν, ν)` for `ν ≥ 1`. -/
lemma choose_pred_mul (M ν : ℕ) (hν : 1 ≤ ν) :
    (M + ν) * (M + ν - 1).choose (ν - 1) = ν * (M + ν).choose ν := by
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (M + k) k
  rw [show M + (k + 1) - 1 = M + k by omega, show k + 1 - 1 = k by omega,
    show M + (k + 1) = M + k + 1 by omega]
  rw [h]; ring

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `⌊M'/(n+1)⌋ + 1 ≤ 2L₀`. -/
lemma Mdiv_add_one_le (A : AuxSetup K ι) : A.Mp / (A.P.n + 1) + 1 ≤ 2 * A.P.L0 := by
  have hP := A.hP
  have hnge := hP.n_ge
  have hmu := hP.mu_ge
  set y := A.P.W0N * A.P.xi * A.P.om with hy
  have hmy : A.P.mu < 2 * y := by
    have h := hP.half_C0N_lt
    have hp : 0 < A.P.xi * A.P.om := mul_pos hP.xi_pos hP.om_pos
    unfold MData.mu; rw [hy]
    nlinarith
  have hL0 : y - 1 < (A.P.L0 : ℝ) := by
    unfold MData.L0; rw [← hy]; exact Nat.sub_one_lt_floor y
  have hn1 : (0 : ℝ) < (A.P.n : ℝ) + 1 := by positivity
  have hq : ((A.Mp / (A.P.n + 1) : ℕ) : ℝ) ≤ A.P.mu / 3 := by
    have h := Nat.cast_div_le (α := ℝ) (m := A.Mp) (n := A.P.n + 1)
    push_cast at h
    refine h.trans ?_
    have h3 : (3 : ℝ) ≤ (A.P.n : ℝ) + 1 := by linarith
    calc (A.Mp : ℝ) / ((A.P.n : ℝ) + 1) ≤ A.P.mu / ((A.P.n : ℝ) + 1) :=
          div_le_div_of_nonneg_right A.Mp_le_mu hn1.le
      _ ≤ A.P.mu / 3 := div_le_div_of_nonneg_left hP.mu_pos.le (by norm_num) h3
  have key : ((A.Mp / (A.P.n + 1) : ℕ) : ℝ) + 1 ≤ 2 * (A.P.L0 : ℝ) := by linarith
  exact_mod_cast key

lemma C192_nonneg (n ν : ℕ) : 0 ≤ C192 n ν := by
  unfold C192
  have : 0 < Real.Gamma ((ν : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 ≤ (2 * (n : ℝ) / Real.pi) ^ ((ν : ℝ) / 2) :=
    Real.rpow_nonneg (by have := Real.pi_pos; positivity) _
  positivity

/-- **(19.7) implies the (19.8) form** (for `1 ≤ ν ≤ n`). -/
lemma le_of_197 (A : AuxSetup K ι) {ν : ℕ} (hν : 1 ≤ ν) {P Q : ℝ} (hQ : 0 ≤ Q)
    (h : (((A.Xp / (A.P.n + 1)) + 1 : ℕ) : ℝ) *
        ((A.Mp / (A.P.n + 1) + ν - 1).choose (ν - 1) : ℕ) * P ≤ C192 A.P.n ν * Q) :
    (((A.Xp / (A.P.n + 1)) + 1 : ℕ) : ℝ) * ((A.Mp / (A.P.n + 1) + ν).choose ν : ℕ) * P ≤
      C192 A.P.n ν * (ν + 1) * A.P.L0 * Q := by
  set M := A.Mp / (A.P.n + 1) with hM
  set X : ℝ := (((A.Xp / (A.P.n + 1)) + 1 : ℕ) : ℝ) with hX
  have hc := choose_pred_mul M ν hν
  have hcR : ((M : ℝ) + ν) * ((M + ν - 1).choose (ν - 1) : ℕ) = ν * ((M + ν).choose ν : ℕ) := by
    exact_mod_cast hc
  have hML : (M : ℝ) + ν ≤ ν * (ν + 1) * A.P.L0 := by
    have h1 : M + 1 ≤ 2 * A.P.L0 := A.Mdiv_add_one_le
    have h2 : M + ν ≤ ν * (ν + 1) * A.P.L0 := by
      have h3 : ν * (M + 1) ≤ ν * (2 * A.P.L0) := Nat.mul_le_mul_left _ h1
      have h4 : ν * 2 ≤ ν * (ν + 1) := Nat.mul_le_mul_left _ (by omega)
      have h5 : ν * 2 * A.P.L0 ≤ ν * (ν + 1) * A.P.L0 := Nat.mul_le_mul_right _ h4
      nlinarith
    exact_mod_cast h2
  have hC := C192_nonneg A.P.n ν
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν
  have hX0 : 0 ≤ X := by positivity
  have hMν : (0 : ℝ) ≤ (M : ℝ) + ν := by positivity
  have h' := mul_le_mul_of_nonneg_left h hMν
  have e : ((M : ℝ) + ν) * (X * ((M + ν - 1).choose (ν - 1) : ℕ) * P) =
      ν * (X * ((M + ν).choose ν : ℕ) * P) := by
    linear_combination (X * P) * hcR
  rw [e] at h'
  have h'' : ((M : ℝ) + ν) * (C192 A.P.n ν * Q) ≤ (ν * (ν + 1) * A.P.L0) * (C192 A.P.n ν * Q) :=
    mul_le_mul_of_nonneg_right hML (by positivity)
  have : (ν : ℝ) * (X * ((M + ν).choose ν : ℕ) * P) ≤
      (ν : ℝ) * (C192 A.P.n ν * (ν + 1) * A.P.L0 * Q) := by
    refine h'.trans (h''.trans (le_of_eq ?_)); ring
  exact le_of_mul_le_mul_left this hνR

end AuxSetup

end Matveev
