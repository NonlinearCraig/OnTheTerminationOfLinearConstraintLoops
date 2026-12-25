module

public import Matveev.Hyp191
public import Matveev.Assembly20
public import Matveev.Induction17

/-!
# (19.4)–(19.6) for the data of §20

Blueprint M6c7e3. With `X' = 2t₀`, `M' = M_{S,n}`, `M'_ν = ⌊M'/(n+1)⌋` and the box `L'`:
* (19.4) `|Σ b_jθ_j| = |Λ|/N < 2π/(X' + 1)`, from the negation of (2.3) via `Valid.lam_bound`
  (`h194`);
* (19.5) `L'_j < M'₀ + 1`, from `L'_j ≤ 3e³u/n² ≤ 6n³u ≤ M'/(n+1)` (`Hyp.h195`);
* (19.6) `M'_n + n < n(n + 1)L₀`, from `M' ≤ C₀ξω < 2W₀ξω` (`h196`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `G ≥ 10⁴`. -/
lemma G_ge (A : AuxSetup K ι) : 10000 ≤ A.P.G := by
  have hP := A.hP
  have hW : 1 ≤ A.P.W0N := by
    rw [hP.W0N_eq_log]; have := log_nonneg (show (1 : ℝ) ≤ A.P.Wq by linarith [hP.Wq_ge])
    linarith
  have hmu := hP.mu_ge
  rw [MData.G_eq_mu_mul]
  nlinarith

/-- `X' + 1 ≤ 3·2^{n+1}DG`. -/
lemma Xp_add_one_le (A : AuxSetup K ι) :
    (A.Xp : ℝ) + 1 ≤ 3 * (2 ^ (A.P.n + 1) * A.P.D * A.P.G) := by
  have hP := A.hP
  have hD := hP.hD
  have hG := A.G_ge
  have hT : (0 : ℝ) < A.P.T A.P.S + 1 := by positivity
  have hX : (A.P.X A.P.S : ℝ) ≤ 2 * A.P.D * A.P.G + 1 := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 2 * A.P.D * A.P.G / ((A.P.T A.P.S : ℝ) + 1) by
      have := hP.G_pos; positivity)).le
    have h2 : 2 * A.P.D * A.P.G / ((A.P.T A.P.S : ℝ) + 1) ≤ 2 * A.P.D * A.P.G := by
      apply div_le_self (by have := hP.G_pos; positivity)
      have : (0 : ℝ) ≤ A.P.T A.P.S := Nat.cast_nonneg _
      linarith
    unfold MData.X; linarith
  have e : (A.Xp : ℝ) = 2 ^ (A.P.n + 1) * A.P.X A.P.S := by
    unfold Xp t0; push_cast; ring
  have h2 : (0 : ℝ) < 2 ^ (A.P.n + 1) := by positivity
  have hDG : 2 ≤ A.P.D * A.P.G := by nlinarith
  rw [e]
  have h3 : (2 : ℝ) ^ (A.P.n + 1) * A.P.X A.P.S ≤ 2 ^ (A.P.n + 1) * (2 * A.P.D * A.P.G + 1) :=
    mul_le_mul_of_nonneg_left hX h2.le
  have h4 : (2 : ℝ) ^ (A.P.n + 1) * 2 ≤ 2 ^ (A.P.n + 1) * (A.P.D * A.P.G) :=
    mul_le_mul_of_nonneg_left hDG h2.le
  have h5 : (1 : ℝ) ≤ 2 ^ (A.P.n + 1) := one_le_pow₀ (by norm_num)
  nlinarith

/-- `Σ b_jθ_j = Λ/N`. -/
lemma sum_theta_eq (A : AuxSetup K ι) :
    ∑ j, (A.b j : ℂ) * A.theta j = A.Lam / ((intLattice ι).relIndex A.lat : ℂ) := by
  unfold theta Lam
  rw [Finset.sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- **(19.4)** ([M] §20) from the negation of (2.3). -/
theorem h194 (A : AuxSetup K ι)
    (hΛ : log ‖A.Lam‖ ≤ -(Cn A.P.n A.P.κ * C0 A.P.n A.P.D * W0 A.P.B A.P.D * A.P.D ^ 2 * A.P.Ω)) :
    ‖∑ j, (A.b j : ℂ) * A.theta j‖ < 2 * Real.pi / (A.Xp + 1) := by
  have hP := A.hP
  have hD := hP.hD
  have hG := A.G_ge
  set z := 2 ^ (A.P.n + 1) * A.P.D * A.P.G with hz
  have h2 : (0 : ℝ) < 2 ^ (A.P.n + 1) := by positivity
  have hz0 : 0 < z := by positivity
  -- `|Λ| < e^{−z}`
  have hlam := hP.lam_bound hΛ
  have hκ0 : (0 : ℝ) < A.P.κ := by
    rcases hP.hκ with h | h <;> rw [h] <;> norm_num
  have hfac : 1 ≤ 1.14 * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) := by
    have : 0 ≤ (2 * (A.P.n : ℝ) + 1) / A.P.κ := by positivity
    linarith
  have hlz : log ‖A.Lam‖ < -z := by
    have : z ≤ 1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G) := by
      have e : 1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G) =
          (1.14 * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2)) * z := by rw [hz]; ring
      rw [e]; exact le_mul_of_one_le_left hz0.le hfac
    linarith
  have hLam : ‖A.Lam‖ < exp (-z) := by
    rcases eq_or_lt_of_le (norm_nonneg A.Lam) with h0 | h0
    · rw [← h0]; exact exp_pos _
    · rw [← exp_log h0]; exact exp_lt_exp.mpr hlz
  -- `|Σ b_jθ_j| ≤ |Λ|`
  have hN : (1 : ℝ) ≤ (intLattice ι).relIndex A.lat := by
    have := A.hN; exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hsum : ‖∑ j, (A.b j : ℂ) * A.theta j‖ ≤ ‖A.Lam‖ := by
    rw [sum_theta_eq, norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) hN
  -- `(X' + 1)e^{−z} ≤ 3z/(1 + z) < 3 < 2π`
  have hX := A.Xp_add_one_le
  rw [← hz] at hX
  have hX1 : (0 : ℝ) < A.Xp + 1 := by positivity
  rw [lt_div_iff₀ hX1]
  have hez : exp (-z) * (1 + z) ≤ 1 := by
    have h := add_one_le_exp z
    rw [exp_neg]
    rw [inv_mul_le_iff₀ (exp_pos z)]
    linarith
  have hpi := Real.pi_gt_three
  calc ‖∑ j, (A.b j : ℂ) * A.theta j‖ * ((A.Xp : ℝ) + 1) ≤ exp (-z) * (3 * z) := by
        apply mul_le_mul (hsum.trans hLam.le) hX hX1.le (exp_pos _).le
    _ < 3 := by nlinarith [exp_pos (-z)]
    _ < 2 * Real.pi := by linarith

/-- **(19.5)** ([M] (20.2)): `L'_j ≤ ⌊M'/(n+1)⌋`. -/
theorem Hyp.h195 (hA : A.Hyp a) (j : ι) :
    A.Lp a (some j) < A.Mp / (Fintype.card ι + 1) + 1 := by
  rw [← hA.hn]
  have hP := A.hP
  have hn := hP.n_ge
  have hu := A.uS_pos
  have h1 := hA.Lp_some_le j
  have h2 := A.Mp_div_ge
  have he := exp_three_lt
  have hn5 : (32 : ℝ) ≤ (A.P.n : ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 5; norm_num at this; linarith
  have h3 : 3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 ≤ 6 * (A.P.n : ℝ) ^ 3 * A.uS := by
    rw [div_le_iff₀ (by positivity)]
    have : 3 * exp 3 ≤ 6 * (A.P.n : ℝ) ^ 5 := by linarith
    have e : 6 * (A.P.n : ℝ) ^ 3 * A.uS * (A.P.n : ℝ) ^ 2 = 6 * (A.P.n : ℝ) ^ 5 * A.uS := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right this hu.le
  have hle : (A.Lp a (some j) : ℝ) * ((A.P.n : ℝ) + 1) ≤ A.Mp := by
    have := (h1.trans h3).trans h2
    rwa [le_div_iff₀ (by linarith)] at this
  have hnat : A.Lp a (some j) * (A.P.n + 1) ≤ A.Mp := by exact_mod_cast hle
  have := (Nat.le_div_iff_mul_le (by omega : 0 < A.P.n + 1)).mpr hnat
  omega

/-- `M' ≤ C₀ξω`. -/
lemma Mp_le_mu (A : AuxSetup K ι) : (A.Mp : ℝ) ≤ A.P.mu := by
  have hP := A.hP
  have h1 : A.Mp ≤ A.P.M0 := by
    unfold Mp; rw [Int.toNat_le]; exact MData.Mnu_le_M0 hP _ _
  have h2 : (A.P.M0 : ℝ) ≤ A.P.mu := Nat.floor_le hP.mu_pos.le
  exact (Nat.cast_le.mpr h1).trans h2

/-- **(19.6)** ([M] §20): `M'_n + n < n(n + 1)L₀`. -/
theorem h196 (A : AuxSetup K ι) (hn : A.P.n = Fintype.card ι) :
    A.Mp / (Fintype.card ι + 1) + Fintype.card ι <
      Fintype.card ι * (Fintype.card ι + 1) * A.P.L0 := by
  rw [← hn]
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
  have hnR : (2 : ℝ) ≤ A.P.n := hnge
  have key : ((A.Mp / (A.P.n + 1) : ℕ) : ℝ) + A.P.n <
      (A.P.n : ℝ) * ((A.P.n : ℝ) + 1) * A.P.L0 := by
    have hL0' : A.P.mu / 2 - 1 < (A.P.L0 : ℝ) := by linarith
    have hL0p : 0 < (A.P.L0 : ℝ) := by linarith
    have h3 : (A.P.n : ℝ) * 3 * A.P.L0 ≤ (A.P.n : ℝ) * ((A.P.n : ℝ) + 1) * A.P.L0 := by
      have : (A.P.n : ℝ) * 3 ≤ (A.P.n : ℝ) * ((A.P.n : ℝ) + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hL0p.le
    have h4 : A.P.mu / 3 + A.P.n < (A.P.n : ℝ) * 3 * A.P.L0 := by
      have : (A.P.n : ℝ) * 3 * (A.P.mu / 2 - 1) ≤ (A.P.n : ℝ) * 3 * A.P.L0 :=
        mul_le_mul_of_nonneg_left hL0'.le (by positivity)
      nlinarith
    linarith
  exact_mod_cast key

end AuxSetup

end Matveev
