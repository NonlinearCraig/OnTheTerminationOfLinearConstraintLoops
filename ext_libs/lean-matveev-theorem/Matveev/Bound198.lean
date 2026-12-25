module

public import Matveev.Reduce203

/-!
# (20.3), the algebraic part

Blueprint M6c7f2. From the (19.8) form `(X+1)C(M+ν,ν)∏Aᵢ ≤ C(ν)(ν+1)L₀∏_S a_jL'_j`
(`X = ⌊X'/(n+1)⌋`, `M = ⌊M'/(n+1)⌋`) we get
`∏Aᵢ ≤ Ω·C(ν)(ν+1)!·5e³(e³/(3n⁵))^ν/(2^{n+3}n²)` (`Hyp.bound_198`), using
`a_jL'_j ≤ 2e³u/n²`, `L₀ ≤ W₀ξω`, `X + 1 ≥ 2^{n+2}DG/((n+1)(T_S+1))`, `C(M+ν,ν) ≥ (6n³u)^ν/ν!`,
`T_S + 1 ≤ 5e³u/n²` and `ω ≤ DΩ`, `c₁ ≥ 2(n+1)`.
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `a_jL'_j ≤ 2^{−S}NL ≤ 2e³u/n²`. -/
lemma Hyp.aLp_le (hA : A.Hyp a) (j : ι) :
    a j * (A.Lp a (some j) : ℝ) ≤ 2 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by
  have hP := A.hP
  have ha := hA.ha j
  have hD := hP.hD
  have hl := hP.logeD
  have hn := hP.n_ge
  have hu := A.uS_pos
  have hNxi := A.Nxi_le
  unfold Lp
  simp only [Option.elim]
  rw [← hA.hNdef]
  have hLpos : 0 < A.P.L := div_pos hP.mu_pos hP.c1_pos
  have hfl := Nat.floor_le (a := (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (div_nonneg hLpos.le ha.le)))
  refine (mul_le_mul_of_nonneg_left hfl ha.le).trans ?_
  have e : a j * ((A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j))) =
      ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) * A.uS := by
    rw [L_eq_xi_uS]; field_simp
  rw [e]
  have hDl : 1 ≤ A.P.D * log (exp 1 * A.P.D) := one_le_mul_of_one_le_of_one_le hD hl
  have h2 : 2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D)) ≤
      2 * exp 3 / (A.P.n : ℝ) ^ 2 := by
    rw [mul_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) hDl
  calc ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) * A.uS ≤ 2 * exp 3 / (A.P.n : ℝ) ^ 2 * A.uS :=
        mul_le_mul_of_nonneg_right (hNxi.trans h2) hu.le
    _ = _ := by ring

/-- `∏_S a_jL'_j ≤ (2e³u/n²)^ν`. -/
lemma Hyp.prod_aLp_le (hA : A.Hyp a) (S : Finset ι) :
    ∏ j ∈ S, (a j * (A.Lp a (some j) : ℝ)) ≤ (2 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2) ^ S.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun j _ ↦ mul_nonneg (hA.ha j).le (Nat.cast_nonneg _))
    fun j _ ↦ hA.aLp_le j

/-- The key inequality `2n²(n+1)(T_S+1)W₀ξω ≤ 5e³ΩDG`. -/
lemma key_203 (A : AuxSetup K ι)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om) :
    2 * (A.P.n : ℝ) ^ 2 * ((A.P.n : ℝ) + 1) * ((A.P.T A.P.S : ℝ) + 1) *
        (A.P.W0N * A.P.xi * A.P.om) ≤ 5 * exp 3 * A.P.Ω * A.P.D * A.P.G := by
  have hP := A.hP
  have hn := hP.n_ge
  have hD := hP.hD
  have hT := A.T_S_add_one_le h201
  set W := A.P.W0N * A.P.xi * A.P.om with hW
  have hW0 : 0 < W := by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity
  have hG : A.P.G = A.P.C0N * W := by unfold MData.G; rw [hW]; ring
  have hom : A.P.om ≤ A.P.D * A.P.Ω := by
    have hg := hP.gam_le
    have hN := hP.N_ge
    have hΩ := hP.hΩ
    unfold MData.om
    have : A.P.gam / A.P.N ≤ 1 := (div_le_one (by linarith)).mpr hg
    have h0 : 0 ≤ A.P.D * A.P.Ω := by positivity
    calc A.P.gam / A.P.N * A.P.D * A.P.Ω = A.P.gam / A.P.N * (A.P.D * A.P.Ω) := by ring
      _ ≤ 1 * (A.P.D * A.P.Ω) := mul_le_mul_of_nonneg_right this h0
      _ = A.P.D * A.P.Ω := one_mul _
  have hc : 2 * ((A.P.n : ℝ) + 1) ≤ A.P.c1 := by
    have := hP.e0_pos; unfold MData.c1; nlinarith
  have hc0 := hP.c1_pos
  have hC := hP.C0N_pos
  have hn2 : (0 : ℝ) < (A.P.n : ℝ) ^ 2 := by positivity
  -- `2n²(T_S+1) ≤ 10e³u`
  have h1 : 2 * (A.P.n : ℝ) ^ 2 * ((A.P.T A.P.S : ℝ) + 1) ≤ 10 * exp 3 * A.uS := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 * (A.P.n : ℝ) ^ 2)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  -- `2(n+1)u ≤ C₀DΩ`
  have h2 : 2 * ((A.P.n : ℝ) + 1) * A.uS ≤ A.P.C0N * (A.P.D * A.P.Ω) := by
    unfold uS
    rw [show 2 * ((A.P.n : ℝ) + 1) * (A.P.C0N * A.P.om / A.P.c1) =
      (2 * ((A.P.n : ℝ) + 1) / A.P.c1) * (A.P.C0N * A.P.om) by ring]
    have h3 : 2 * ((A.P.n : ℝ) + 1) / A.P.c1 ≤ 1 := (div_le_one hc0).mpr hc
    calc (2 * ((A.P.n : ℝ) + 1) / A.P.c1) * (A.P.C0N * A.P.om) ≤ 1 * (A.P.C0N * A.P.om) :=
          mul_le_mul_of_nonneg_right h3 (by have := hP.om_pos; positivity)
      _ ≤ A.P.C0N * (A.P.D * A.P.Ω) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hom hC.le
  have hn1 : (0 : ℝ) < (A.P.n : ℝ) + 1 := by linarith
  calc 2 * (A.P.n : ℝ) ^ 2 * ((A.P.n : ℝ) + 1) * ((A.P.T A.P.S : ℝ) + 1) * W
      = (2 * (A.P.n : ℝ) ^ 2 * ((A.P.T A.P.S : ℝ) + 1)) * (((A.P.n : ℝ) + 1) * W) := by ring
    _ ≤ (10 * exp 3 * A.uS) * (((A.P.n : ℝ) + 1) * W) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 5 * exp 3 * W * (2 * ((A.P.n : ℝ) + 1) * A.uS) := by ring
    _ ≤ 5 * exp 3 * W * (A.P.C0N * (A.P.D * A.P.Ω)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 5 * exp 3 * A.P.Ω * A.P.D * A.P.G := by rw [hG]; ring

/-- **(20.3), algebraic part**: the (19.8) form gives
`∏Aᵢ ≤ Ω·C(ν)(ν+1)!·5e³(e³/(3n⁵))^ν/(2^{n+3}n²)`. -/
theorem Hyp.bound_198 (hA : A.Hyp a)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om) {ν : ℕ}
    (S : Finset ι) (hS : S.card = ν) {P : ℝ} (hP0 : 0 ≤ P)
    (h : (((A.Xp / (A.P.n + 1)) + 1 : ℕ) : ℝ) * ((A.Mp / (A.P.n + 1) + ν).choose ν : ℕ) * P ≤
      C192 A.P.n ν * (ν + 1) * A.P.L0 * ∏ j ∈ S, (a j * A.Lp a (some j))) :
    P ≤ A.P.Ω * (C192 A.P.n ν * (ν + 1).factorial *
      (5 * exp 3 * (exp 3 / (3 * (A.P.n : ℝ) ^ 5)) ^ ν / (2 ^ (A.P.n + 3) * (A.P.n : ℝ) ^ 2))) := by
  have hP := A.hP
  have hn := hP.n_ge
  have hD := hP.hD
  have hu := A.uS_pos
  have hGp := hP.G_pos
  have hΩ0 := hP.hΩ
  have hC := C192_nonneg A.P.n ν
  set n : ℝ := (A.P.n : ℝ) with hndef
  set T : ℝ := (A.P.T A.P.S : ℝ) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hn1 : 0 < n + 1 := by linarith
  set M := A.Mp / (A.P.n + 1) with hM
  set X1 : ℝ := (((A.Xp / (A.P.n + 1)) + 1 : ℕ) : ℝ) with hX1def
  set Cb : ℝ := (((M + ν).choose ν : ℕ) : ℝ) with hCbdef
  set Y : ℝ := 6 * n ^ 3 * A.uS with hY
  set E : ℝ := exp 3 / (3 * n ^ 5) with hE
  set W : ℝ := A.P.W0N * A.P.xi * A.P.om with hW
  have hW0 : 0 < W := by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity
  have hf : (0 : ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos _
  set X0 : ℝ := 2 ^ (A.P.n + 2) * A.P.D * A.P.G / ((n + 1) * T) with hX0
  -- lower bounds for `X + 1` and `C(M+ν, ν)`
  have hX1 : X0 ≤ X1 := by
    have h1 := natCast_div_le_add_one A.Xp (A.P.n + 1) (by omega)
    push_cast at h1
    rw [← hndef] at h1
    have h1' : (A.Xp : ℝ) ≤ (n + 1) * X1 := by
      rw [div_le_iff₀ hn1] at h1; rw [hX1def]; push_cast; linarith
    have h2 := A.Xp_mul_ge
    rw [← hT] at h2
    rw [hX0, div_le_iff₀ (by positivity)]
    calc 2 ^ (A.P.n + 2) * A.P.D * A.P.G ≤ (A.Xp : ℝ) * T := h2
      _ ≤ (n + 1) * X1 * T := mul_le_mul_of_nonneg_right h1' hT0.le
      _ = X1 * ((n + 1) * T) := by ring
  have hCb : Y ^ ν / ν.factorial ≤ Cb := by
    have h1 := Nat.pow_le_choose (α := ℝ) ν (M + ν)
    rw [Nat.add_right_comm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h1
    refine le_trans ?_ h1
    have hY1 : Y ≤ (M : ℝ) + 1 := by
      have := natCast_div_le_add_one A.Mp (A.P.n + 1) (by omega); push_cast at this
      exact A.Mp_div_ge.trans this
    gcongr
  set Lw : ℝ := X0 * (Y ^ ν / ν.factorial) with hLw
  have hLw0 : 0 < Lw := by positivity
  have hLwle : Lw ≤ X1 * Cb := mul_le_mul hX1 hCb (by positivity) (by positivity)
  -- upper bound for the right-hand side
  have hQ := hA.prod_aLp_le S
  rw [hS] at hQ
  have hEY : E * Y = 2 * exp 3 * A.uS / n ^ 2 := by
    rw [hE, hY]; have : n ≠ 0 := by linarith
    field_simp; ring
  have hR : C192 A.P.n ν * (ν + 1) * A.P.L0 * ∏ j ∈ S, (a j * A.Lp a (some j)) ≤
      C192 A.P.n ν * (ν + 1) * W * (E ^ ν * Y ^ ν) := by
    rw [← mul_pow, hEY]
    have hL0 : (A.P.L0 : ℝ) ≤ W := by
      have := Lp_none_le A a; unfold Lp at this; simpa using this
    apply mul_le_mul (mul_le_mul_of_nonneg_left hL0 (by positivity)) hQ
      (prod_nonneg fun j _ ↦ mul_nonneg (hA.ha j).le (Nat.cast_nonneg _)) (by positivity)
  -- the key comparison
  have hK := A.key_203 h201
  rw [← hndef, ← hT, ← hW] at hK
  set Z : ℝ := 5 * exp 3 * A.P.Ω * A.P.D * A.P.G / (2 * n ^ 2 * (n + 1) * T) with hZ
  have hWZ : W ≤ Z := by
    rw [hZ, le_div_iff₀ (by positivity)]; linarith
  have e1 : A.P.Ω * (C192 A.P.n ν * (ν + 1).factorial *
      (5 * exp 3 * E ^ ν / (2 ^ (A.P.n + 3) * n ^ 2))) * Lw =
      C192 A.P.n ν * (ν + 1) * Z * (E ^ ν * Y ^ ν) := by
    rw [hLw, hX0, hZ, Nat.factorial_succ, pow_succ, show A.P.n + 2 = (A.P.n + 1) + 1 by ring,
      pow_succ]
    push_cast
    field_simp
  have hfin : P * Lw ≤ A.P.Ω * (C192 A.P.n ν * (ν + 1).factorial *
      (5 * exp 3 * E ^ ν / (2 ^ (A.P.n + 3) * n ^ 2))) * Lw := by
    rw [e1]
    calc P * Lw ≤ X1 * Cb * P := by
          rw [mul_comm P]; exact mul_le_mul_of_nonneg_right hLwle hP0
      _ ≤ _ := h.trans hR
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWZ (by positivity)) (by positivity)
  exact le_of_mul_le_mul_right hfin hLw0

end AuxSetup

end Matveev
