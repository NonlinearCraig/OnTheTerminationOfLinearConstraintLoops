module

public import Matveev.Transfer20
public import Matveev.Num191
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# (19.1) for the data of §20

Blueprint M6c7e2. The parameters of Prop. 19.2 in §20: `X' = 2t₀ = 2^{n+1}X_S`,
`M' = M_{S,n}`, `X'_ν = ⌊X'/(n+1)⌋`, `M'_ν = ⌊M'/(n+1)⌋`, the box `L'` (`AuxSetup.Lp`). With
`u = C₀ω/c₁` (`C₀ = C₀(N)`):
* `L'_j ≤ 3e³u/n²` (`Hyp.Lp_some_le`), `L'₀ ≤ W₀ξω`, and `3e³u/n² ≤ W₀ξω`;
* `X'(T_S + 1) ≥ 2^{n+2}DG`, `M'_ν + 1 ≥ 6n³u`;
* `2^{−S}Nξ ≤ 2e³/(n²D ln(eD))`, `T_S ≤ 2^{−S}ξu`.
Then (19.1) follows from the numerical cores of `Num191.lean` (`Hyp.h191`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `u = C₀ω/c₁`. -/
noncomputable def uS (A : AuxSetup K ι) : ℝ := A.P.C0N * A.P.om / A.P.c1

lemma uS_pos (A : AuxSetup K ι) : 0 < A.uS := by
  unfold uS; have := A.hP.C0N_pos; have := A.hP.om_pos; have := A.hP.c1_pos; positivity

/-- `L = ξu`. -/
lemma L_eq_xi_uS (A : AuxSetup K ι) : A.P.L = A.P.xi * A.uS := by
  unfold uS MData.L MData.mu; ring

/-- `2^{−S}Nξ ≤ 2e³/(n²D ln(eD))`. -/
lemma Nxi_le (A : AuxSetup K ι) :
    (A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S ≤
      2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D)) := by
  have hP := A.hP
  have hS := MData.le_two_pow_S hP
  have hSa : 0 < A.P.Sarg := lt_of_lt_of_le one_pos hP.Sarg_ge
  have hN := hP.N_ge
  have hxi := hP.xi_pos
  have hD := hP.hD
  have hl := hP.logeD
  have hn := hP.n_ge
  calc (A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S ≤ (A.P.N : ℝ) * A.P.xi / A.P.Sarg :=
        div_le_div_of_nonneg_left (by positivity) hSa hS
    _ = 2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D)) := by
        unfold MData.Sarg
        rw [show exp (-3) = (exp 3)⁻¹ by rw [exp_neg]]
        have : exp 3 ≠ 0 := (exp_pos 3).ne'
        field_simp
        ring

/-- `L'_j ≤ 2^{−S}NL/a_j ≤ 3e³u/n²`. -/
lemma Hyp.Lp_some_le (hA : A.Hyp a) (j : ι) :
    (A.Lp a (some j) : ℝ) ≤ 3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by
  have hP := A.hP
  have ha := hA.ha j
  have h53 := hA.ha53 j
  have hD := hP.hD
  have hl := hP.logeD
  have hn := hP.n_ge
  have hxi := hP.xi_pos
  have hu := A.uS_pos
  have hNxi := A.Nxi_le
  unfold Lp
  simp only [Option.elim]
  rw [← hA.hNdef]
  have hLpos : 0 < A.P.L := div_pos hP.mu_pos hP.c1_pos
  have hfl := Nat.floor_le (a := (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (div_nonneg hLpos.le ha.le)))
  refine hfl.trans ?_
  have e : (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) =
      ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) * A.uS * (1 / a j) := by
    rw [L_eq_xi_uS]; field_simp
  rw [e]
  have h1 : ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) * A.uS * (1 / a j) ≤
      (2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D))) * A.uS *
        (1.5 * A.P.D * log (exp 1 * A.P.D)) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  have hD0 : A.P.D ≠ 0 := by linarith
  have hl0 : log (exp 1 * A.P.D) ≠ 0 := by linarith
  have hl0' : log (A.P.D * exp 1) ≠ 0 := by rw [mul_comm]; exact hl0
  have hn0 : (A.P.n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `L'₀ ≤ W₀ξω`. -/
lemma Lp_none_le (A : AuxSetup K ι) (a : ι → ℝ) :
    (A.Lp a none : ℝ) ≤ A.P.W0N * A.P.xi * A.P.om := by
  unfold Lp
  simp only [Option.elim]
  unfold MData.L0
  have := A.hP.W0N_pos; have := A.hP.xi_pos; have := A.hP.om_pos
  exact Nat.floor_le (by positivity)

/-- `3e³u/n² ≤ W₀ξω`. -/
lemma ell_le_Q (A : AuxSetup K ι) :
    3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 ≤ A.P.W0N * A.P.xi * A.P.om := by
  have hP := A.hP
  have he := exp_three_lt
  have hxi := xiP_ge_1e5 A.P.n A.P.κ hP.hn hP.hκ
  have hW := hP.half_C0N_lt
  have hC := hP.C0N_pos
  have hom := hP.om_pos
  have hn := hP.n_ge
  have hc1 : 2 * ((A.P.n : ℝ) + 1) ≤ A.P.c1 := by
    unfold MData.c1; have := hP.e0_pos; nlinarith
  unfold uS
  have hn2 : (4 : ℝ) ≤ (A.P.n : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hxi' : (100000 : ℝ) ≤ A.P.xi := hxi
  have hc1' : (6 : ℝ) ≤ A.P.c1 := by linarith
  have h1 : 3 * exp 3 * (A.P.C0N * A.P.om / A.P.c1) ≤ 3 * 20.1 * (A.P.C0N * A.P.om / 6) := by
    gcongr
  have h2 : 3 * 20.1 * (A.P.C0N * A.P.om / 6) ≤ A.P.W0N * A.P.xi * A.P.om * 4 := by
    have e1 : A.P.C0N * A.P.om ≤ 2 * A.P.W0N * A.P.om := by nlinarith
    have e2 : 20.1 * A.P.W0N * A.P.om ≤ A.P.W0N * A.P.xi * A.P.om * 4 := by
      have hWo : 0 < A.P.W0N * A.P.om := by have := hP.W0N_pos; positivity
      nlinarith
    nlinarith
  have h3 : A.P.W0N * A.P.xi * A.P.om * 4 ≤ A.P.W0N * A.P.xi * A.P.om * (A.P.n : ℝ) ^ 2 := by
    have : 0 < A.P.W0N * A.P.xi * A.P.om := by
      have := hP.W0N_pos; have := hP.xi_pos; positivity
    exact mul_le_mul_of_nonneg_left hn2 this.le
  linarith

/-- `X' = 2t₀ = 2^{n+1}X_S`. -/
noncomputable def Xp (A : AuxSetup K ι) : ℕ := 2 * A.t0

/-- `M' = M_{S,n}`. -/
noncomputable def Mp (A : AuxSetup K ι) : ℕ := (A.P.Mnu A.P.S A.P.n).toNat

lemma natCast_div_le_add_one (x b : ℕ) (hb : 0 < b) : (x : ℝ) / b ≤ ((x / b : ℕ) : ℝ) + 1 := by
  have h := Nat.div_add_mod x b
  have hm := Nat.mod_lt x hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : (x : ℝ) ≤ b * (x / b : ℕ) + b := by
    have : x ≤ b * (x / b) + b := by omega
    exact_mod_cast this
  linarith

/-- `X'(T_S + 1) ≥ 2^{n+2}DG`. -/
lemma Xp_mul_ge (A : AuxSetup K ι) :
    2 ^ (A.P.n + 2) * A.P.D * A.P.G ≤ (A.Xp : ℝ) * ((A.P.T A.P.S : ℝ) + 1) := by
  have h := MData.X_mul_ge (P := A.P) A.P.S
  have e : (A.Xp : ℝ) = 2 ^ (A.P.n + 1) * A.P.X A.P.S := by
    unfold Xp t0; push_cast; ring
  rw [e]
  have h2 : (0 : ℝ) < 2 ^ (A.P.n + 1) := by positivity
  calc 2 ^ (A.P.n + 2) * A.P.D * A.P.G = 2 ^ (A.P.n + 1) * (2 * A.P.D * A.P.G) := by ring
    _ ≤ 2 ^ (A.P.n + 1) * (A.P.X A.P.S * ((A.P.T A.P.S : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h h2.le
    _ = _ := by ring

/-- `6n³u ≤ M'/(n+1)`. -/
lemma Mp_div_ge (A : AuxSetup K ι) :
    6 * (A.P.n : ℝ) ^ 3 * A.uS ≤ (A.Mp : ℝ) / ((A.P.n : ℝ) + 1) := by
  have hP := A.hP
  have h := hP.Mnu_ge A.P.S
  have he0 := hP.e0_pos
  have hmu := hP.mu_pos
  have hn := hP.n_ge
  have hM0 : (0 : ℤ) ≤ A.P.Mnu A.P.S A.P.n := by
    have : (0 : ℝ) < A.P.e0 * A.P.mu / (1 + A.P.e0) + A.P.n := by positivity
    exact_mod_cast (this.trans_le h).le
  have hMp : (A.Mp : ℝ) = (A.P.Mnu A.P.S A.P.n : ℝ) := by
    unfold Mp; rw [show ((A.P.Mnu A.P.S A.P.n).toNat : ℝ) = ((A.P.Mnu A.P.S A.P.n).toNat : ℤ) by
      rfl, Int.toNat_of_nonneg hM0]
  rw [hMp, le_div_iff₀ (by linarith)]
  have hxe : A.P.e0 * A.P.xi = 3 * (A.P.n : ℝ) ^ 3 := by
    unfold MData.e0 MData.xi eps0
    have := hP.xi_pos; unfold MData.xi at this
    field_simp
  have e : 6 * (A.P.n : ℝ) ^ 3 * A.uS * ((A.P.n : ℝ) + 1) = A.P.e0 * A.P.mu / (1 + A.P.e0) := by
    unfold uS MData.c1 MData.mu
    have hc : (1 + A.P.e0) ≠ 0 := by linarith
    have hn1 : ((A.P.n : ℝ) + 1) ≠ 0 := by linarith
    field_simp
    rw [show A.P.C0N * A.P.om * 2 * A.P.e0 * A.P.xi = 2 * (A.P.e0 * A.P.xi) * (A.P.C0N * A.P.om)
      by ring, hxe]
    ring
  rw [e]; linarith

/-- `T_S ≤ 2^{−S}ξu`. -/
lemma T_S_le (A : AuxSetup K ι) : (A.P.T A.P.S : ℝ) ≤ A.P.xi * A.uS / 2 ^ A.P.S := by
  have h := A.hP.T_le A.P.S
  refine h.trans (le_of_eq ?_)
  unfold uS MData.mu
  have := A.hP.c1_pos
  field_simp

/-- `2^{−S}ξu ≤ 2e³u/n²`. -/
lemma xi_u_le (A : AuxSetup K ι) :
    A.P.xi * A.uS / 2 ^ A.P.S ≤ 2 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by
  have hP := A.hP
  have hN := hP.N_ge
  have hD := hP.hD
  have hl := hP.logeD
  have hn := hP.n_ge
  have hu := A.uS_pos
  have h := A.Nxi_le
  have hxi : A.P.xi / 2 ^ A.P.S ≤ 2 * exp 3 / (A.P.n : ℝ) ^ 2 := by
    have hNDl : 1 ≤ (A.P.N : ℝ) * (A.P.D * log (exp 1 * A.P.D)) := by
      have : 1 ≤ A.P.D * log (exp 1 * A.P.D) := one_le_mul_of_one_le_of_one_le hD hl
      nlinarith
    have h2 : 0 < (2 : ℝ) ^ A.P.S := by positivity
    have e1 : A.P.xi / 2 ^ A.P.S =
        ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) / A.P.N := by field_simp
    rw [e1, div_le_iff₀ (by linarith)]
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have e2 : 2 * exp 3 / (A.P.n : ℝ) ^ 2 * A.P.N * ((A.P.n : ℝ) ^ 2 * A.P.D *
        log (exp 1 * A.P.D)) = 2 * exp 3 * ((A.P.N : ℝ) * (A.P.D * log (exp 1 * A.P.D))) := by
      field_simp
    rw [e2]
    have := exp_pos 3
    nlinarith
  calc A.P.xi * A.uS / 2 ^ A.P.S = A.P.xi / 2 ^ A.P.S * A.uS := by ring
    _ ≤ 2 * exp 3 / (A.P.n : ℝ) ^ 2 * A.uS := mul_le_mul_of_nonneg_right hxi hu.le
    _ = _ := by ring

/-- (20.1) gives `1 ≤ 3e³u/n²`. -/
lemma one_le_of_201 (A : AuxSetup K ι)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om) :
    1 ≤ 3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by
  have hP := A.hP
  have hn := hP.n_ge
  have hc := hP.c1_pos
  unfold uS
  rw [le_div_iff₀ (by positivity)]
  have : exp (-3) * exp 3 = 1 := by rw [← exp_add]; norm_num
  have h3 : (A.P.n : ℝ) ^ 2 = 3 * exp 3 * (exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3) / A.P.c1 := by
    field_simp; rw [mul_comm (exp 3), this]
  rw [one_mul, h3]
  have h0 : (0 : ℝ) < 3 * exp 3 := by positivity
  rw [mul_div_assoc]
  gcongr

/-- Under (20.1), `T_S + 1 ≤ 5e³u/n²`. -/
lemma T_S_add_one_le (A : AuxSetup K ι)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om) :
    (A.P.T A.P.S : ℝ) + 1 ≤ 5 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by
  have h1 := A.T_S_le.trans A.xi_u_le
  have h2 := A.one_le_of_201 h201
  have e : 5 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 =
      2 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 + 3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by ring
  rw [e]; linarith

/-- `∏_{i∈S} L'_i ≤ W₀ξω·(3e³u/n²)^ν` for `|S| = ν + 1`. -/
lemma Hyp.prod_Lp_le (hA : A.Hyp a) {ν : ℕ} (S : Finset (Option ι)) (hS : S.card = ν + 1) :
    ∏ i ∈ S, (A.Lp a i : ℝ) ≤
      A.P.W0N * A.P.xi * A.P.om * (3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2) ^ ν := by
  classical
  set Q := A.P.W0N * A.P.xi * A.P.om with hQ
  set ℓ := 3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 with hℓ
  have hℓ0 : 0 ≤ ℓ := by have := A.uS_pos; have := exp_pos 3; positivity
  have hℓQ : ℓ ≤ Q := A.ell_le_Q
  set Bf : Option ι → ℝ := fun o ↦ o.elim Q fun _ ↦ ℓ with hBf
  have hle : ∏ i ∈ S, (A.Lp a i : ℝ) ≤ ∏ i ∈ S, Bf i := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
    cases i with
    | none => exact A.Lp_none_le a
    | some j => exact hA.Lp_some_le j
  refine hle.trans ?_
  by_cases h0 : none ∈ S
  · rw [← mul_prod_erase S Bf h0]
    have hcard : (S.erase none).card = ν := by rw [card_erase_of_mem h0, hS]; rfl
    have : ∏ i ∈ S.erase none, Bf i = ℓ ^ ν := by
      rw [← hcard]
      refine prod_eq_pow_card fun i hi ↦ ?_
      cases i with
      | none => exact absurd rfl (mem_erase.mp hi).1
      | some j => rfl
    rw [this]
    exact le_rfl
  · have : ∏ i ∈ S, Bf i = ℓ ^ (ν + 1) := by
      rw [← hS]
      refine prod_eq_pow_card fun i hi ↦ ?_
      cases i with
      | none => exact absurd hi h0
      | some j => rfl
    rw [this, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hℓQ (pow_nonneg hℓ0 _)

/-- `∏_i L'_i ≤ W₀ξω·(2^{−S}NL)ⁿ/Ω`. -/
lemma Hyp.prod_univ_Lp_le (hA : A.Hyp a) (hΩ : A.P.Ω = ∏ j, a j) :
    ∏ i, (A.Lp a i : ℝ) ≤ A.P.W0N * A.P.xi * A.P.om *
      ((A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * A.P.L)) ^ A.P.n / A.P.Ω := by
  have hP := A.hP
  rw [Fintype.prod_option]
  have hLpos : 0 < A.P.L := div_pos hP.mu_pos hP.c1_pos
  have hsome : ∀ j, (A.Lp a (some j) : ℝ) ≤
      (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * A.P.L) / a j := by
    intro j
    have ha := hA.ha j
    unfold Lp; simp only [Option.elim]
    rw [← hA.hNdef]
    refine (Nat.floor_le ?_).trans (le_of_eq ?_)
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (div_nonneg hLpos.le ha.le))
    · field_simp
  have hprod : ∏ j, (A.Lp a (some j) : ℝ) ≤
      ((A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * A.P.L)) ^ A.P.n / A.P.Ω := by
    refine (Finset.prod_le_prod₀ (fun j _ ↦ Nat.cast_nonneg _) fun j _ ↦ hsome j).trans
      (le_of_eq ?_)
    rw [prod_div_distrib, prod_const, card_univ, ← hA.hn, hΩ]
  have h0 := A.Lp_none_le a
  have hQ0 : 0 ≤ A.P.W0N * A.P.xi * A.P.om := by
    have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity
  calc (A.Lp a none : ℝ) * ∏ j, (A.Lp a (some j) : ℝ)
      ≤ A.P.W0N * A.P.xi * A.P.om *
          (((A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * A.P.L)) ^ A.P.n / A.P.Ω) :=
        mul_le_mul h0 hprod (prod_nonneg fun j _ ↦ Nat.cast_nonneg _) hQ0
    _ = _ := by ring

/-- **(19.1), `ν < n`**, as a real inequality. -/
lemma Hyp.case_lt (hA : A.Hyp a)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om)
    {ν : ℕ} (hν : ν < A.P.n) (S : Finset (Option ι)) (hS : S.card = ν + 1) :
    ((ν + 1).factorial : ℝ) * ∏ i ∈ S, (A.Lp a i : ℝ) <
      (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) * (6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ (ν + 1) /
        (ν + 1).factorial := by
  have hP := A.hP
  have hn := hP.n_ge
  have hu := A.uS_pos
  have hD := hP.hD
  set n : ℝ := (A.P.n : ℝ) with hndef
  set Q := A.P.W0N * A.P.xi * A.P.om with hQ
  have hQ0 : 0 < Q := by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity
  have hC15 : (15 : ℝ) ≤ A.P.C0N := by
    have := hP.C0_ge; have := hP.C0_le; have := hP.logD; linarith
  have key := num191_lt hP.hn hν hC15 hD
  rw [← hndef] at key
  have hT := A.T_S_add_one_le h201
  have hX := A.Xp_mul_ge
  have hT0 : (0 : ℝ) < (A.P.T A.P.S : ℝ) + 1 := by positivity
  have hG : A.P.G = A.P.C0N * Q := by unfold MData.G; rw [hQ]; ring
  -- `X' ≥ 2^{n+2}DC₀Qn²/(5e³u)`
  have he0 := exp_pos 3
  have hXlow : 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q * n ^ 2 / (5 * exp 3 * A.uS) ≤
      (A.Xp : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q * n ^ 2 ≤
        (A.Xp : ℝ) * ((A.P.T A.P.S : ℝ) + 1) * n ^ 2 := by
      calc 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q * n ^ 2 = (2 ^ (A.P.n + 2) * A.P.D * A.P.G) * n ^ 2 := by
            rw [hG]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hX (by positivity)
    have h2 : (A.Xp : ℝ) * ((A.P.T A.P.S : ℝ) + 1) * n ^ 2 ≤
        (A.Xp : ℝ) * (5 * exp 3 * A.uS / n ^ 2) * n ^ 2 := by
      gcongr
    have h3 : (A.Xp : ℝ) * (5 * exp 3 * A.uS / n ^ 2) * n ^ 2 = (A.Xp : ℝ) * (5 * exp 3 * A.uS) := by
      field_simp
    linarith
  have hprod := hA.prod_Lp_le S hS
  have hf0 : (0 : ℝ) < (ν + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn0 : (0 : ℝ) < n := by linarith
  -- the comparison
  set F := (5 * exp 3 * A.uS * (n + 1) * (ν + 1).factorial) with hF
  have hF0 : 0 < F := by positivity
  rw [← sub_pos]
  have hmain : ((ν + 1).factorial : ℝ) * (Q * (3 * exp 3 * A.uS / n ^ 2) ^ ν) * F <
      2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q * n ^ 2 / (5 * exp 3 * A.uS) *
        (6 * n ^ 3 * A.uS) ^ (ν + 1) / (n + 1) / (ν + 1).factorial * F := by
    have hpos : 0 < Q * A.uS ^ (ν + 1) / n ^ (2 * ν) := by positivity
    have e1 : ((ν + 1).factorial : ℝ) * (Q * (3 * exp 3 * A.uS / n ^ 2) ^ ν) * F =
        (((ν + 1).factorial : ℝ) ^ 2 * (3 * exp 3) ^ ν * (5 * exp 3 * (n + 1))) *
          (Q * A.uS ^ (ν + 1) / n ^ (2 * ν)) := by
      rw [hF, div_pow, mul_pow, mul_pow, ← pow_mul]; field_simp; ring
    have e2 : 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q * n ^ 2 / (5 * exp 3 * A.uS) *
        (6 * n ^ 3 * A.uS) ^ (ν + 1) / (n + 1) / (ν + 1).factorial * F =
        (2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * 6 ^ (ν + 1) * n ^ (5 * ν + 5)) *
          (Q * A.uS ^ (ν + 1) / n ^ (2 * ν)) := by
      rw [hF, mul_pow, mul_pow, ← pow_mul]
      field_simp
      ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right key hpos
  have hlhs : ((ν + 1).factorial : ℝ) * ∏ i ∈ S, (A.Lp a i : ℝ) ≤
      ((ν + 1).factorial : ℝ) * (Q * (3 * exp 3 * A.uS / n ^ 2) ^ ν) :=
    mul_le_mul_of_nonneg_left hprod hf0.le
  have hrhs : 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q * n ^ 2 / (5 * exp 3 * A.uS) *
        (6 * n ^ 3 * A.uS) ^ (ν + 1) / (n + 1) / (ν + 1).factorial ≤
      (A.Xp : ℝ) / (n + 1) * (6 * n ^ 3 * A.uS) ^ (ν + 1) / (ν + 1).factorial := by
    have : 0 < (6 * n ^ 3 * A.uS) ^ (ν + 1) := by positivity
    have e : (A.Xp : ℝ) / (n + 1) * (6 * n ^ 3 * A.uS) ^ (ν + 1) / (ν + 1).factorial =
        (A.Xp : ℝ) * (6 * n ^ 3 * A.uS) ^ (ν + 1) / (n + 1) / (ν + 1).factorial := by ring
    rw [e]
    gcongr
  have := lt_of_mul_lt_mul_right hmain hF0.le
  linarith

/-- The reduced form of (19.1) for `ν = n`:
`(n+1)!n!(n+1)(T_S + 1)(2^{−S}Nξ)ⁿ < 2^{n+2}DC₀Ω(6n³)ⁿ`. -/
lemma reduced_eq (A : AuxSetup K ι) :
    ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * ((A.P.n : ℝ) + 1) *
        ((A.P.T A.P.S : ℝ) + 1) * ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) ^ A.P.n <
      2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * A.P.Ω * (6 * (A.P.n : ℝ) ^ 3) ^ A.P.n := by
  have hP := A.hP
  set n : ℝ := (A.P.n : ℝ) with hndef
  have hn := hP.n_ge
  have hD := hP.hD
  have hl := hP.logeD
  have hN := hP.N_ge
  have hxi := hP.xi_pos
  have hC := hP.C0N_pos
  have hΩ := hP.hΩ
  set l := log (exp 1 * A.P.D) with hldef
  set w := (A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S with hw
  have hw0 : 0 < w := by positivity
  have hwle : w ≤ 2 * exp 3 / (n ^ 2 * A.P.D * l) := A.Nxi_le
  have hDl : 1 ≤ A.P.D * l := one_le_mul_of_one_le_of_one_le hD hl
  have hn0 : 0 < n := by linarith
  have he0 := exp_pos 3
  have hf1 : (0 : ℝ) < (A.P.n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hf2 : (0 : ℝ) < A.P.n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hsplit : (6 * n ^ 3) ^ A.P.n = 6 ^ A.P.n * n ^ (3 * A.P.n) := by rw [mul_pow, ← pow_mul]
  rcases Nat.eq_zero_or_pos (A.P.T A.P.S) with hT | hT
  · -- `T_S = 0`: (5.1) bounds `Ω` from below
    rw [hT, Nat.cast_zero, zero_add, mul_one]
    have h51 := hP.h51
    have hlogD := hP.logD
    have hL4 : log (exp (4 + n) * A.P.D) ≤ (n + 4) * l := by
      rw [hldef, log_mul (exp_pos _).ne' (by linarith), log_exp, log_mul (exp_pos _).ne'
        (by linarith), log_exp]
      nlinarith
    have hxi0 := xi0_pos A.P.n A.P.κ hP.hκ
    have hL40 : 0 ≤ log (exp (4 + n) * A.P.D) := by
      rw [log_mul (exp_pos _).ne' (by linarith), log_exp]; linarith
    have hΩlow : 1 < A.P.Ω * xi0 A.P.n A.P.κ * A.P.D * ((n + 4) * l) := by
      have h1 : A.P.D / A.P.N ≤ A.P.D := div_le_self (by linarith) hN
      have : A.P.Ω * xi0 A.P.n A.P.κ * (A.P.D / A.P.N) * log (exp (4 + n) * A.P.D) ≤
          A.P.Ω * xi0 A.P.n A.P.κ * A.P.D * ((n + 4) * l) := by
        calc A.P.Ω * xi0 A.P.n A.P.κ * (A.P.D / A.P.N) * log (exp (4 + n) * A.P.D)
            ≤ A.P.Ω * xi0 A.P.n A.P.κ * A.P.D * log (exp (4 + n) * A.P.D) := by gcongr
          _ ≤ _ := by gcongr
      linarith
    have key := num191_eq0 hP.hn hP.hκ (C := A.P.C0N) (by
      have := hP.C0_ge; have := hP.C0_le; rw [← hndef]; linarith)
    rw [← hndef] at key
    -- `wⁿ ≤ (2e³)ⁿ/(n^{2n}·Dl)`
    have hDln : A.P.D * l ≤ (A.P.D * l) ^ A.P.n := by
      calc A.P.D * l = (A.P.D * l) ^ 1 := (pow_one _).symm
        _ ≤ (A.P.D * l) ^ A.P.n := pow_le_pow_right₀ hDl (by have := hP.hn; omega)
    have hwn : w ^ A.P.n ≤ (2 * exp 3) ^ A.P.n / (n ^ (2 * A.P.n) * (A.P.D * l)) := by
      have h1 : w ^ A.P.n ≤ (2 * exp 3 / (n ^ 2 * A.P.D * l)) ^ A.P.n :=
        pow_le_pow_left₀ hw0.le hwle _
      refine h1.trans ?_
      rw [div_pow]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [mul_assoc, mul_pow, ← pow_mul]
      gcongr
    have hpos : 0 < n ^ (2 * A.P.n) * (A.P.D * l) := by positivity
    have hxD : 0 < xi0 A.P.n A.P.κ * ((n + 4) * l) := by positivity
    -- the left side, times `n^{2n}·Dl·ξ₀(n+4)l`
    set Lf := ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) * (2 * exp 3) ^ A.P.n
      with hLf
    have hLf0 : 0 < Lf := by positivity
    have k2 : Lf * (xi0 A.P.n A.P.κ * ((n + 4) * l)) <
        2 ^ (A.P.n + 2) * A.P.C0N * 6 ^ A.P.n * n ^ (5 * A.P.n) * l := by
      have := mul_lt_mul_of_pos_right key (by linarith : (0 : ℝ) < l)
      rw [hLf]; linarith
    have e5 : n ^ (5 * A.P.n) = n ^ (3 * A.P.n) * n ^ (2 * A.P.n) := by
      rw [← pow_add]; ring_nf
    have hR0 : 0 < 2 ^ (A.P.n + 2) * A.P.C0N * 6 ^ A.P.n * n ^ (5 * A.P.n) * l := by positivity
    calc ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) * w ^ A.P.n
        ≤ ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) *
            ((2 * exp 3) ^ A.P.n / (n ^ (2 * A.P.n) * (A.P.D * l))) := by gcongr
      _ = Lf * (xi0 A.P.n A.P.κ * ((n + 4) * l)) /
            (n ^ (2 * A.P.n) * (A.P.D * l) * (xi0 A.P.n A.P.κ * ((n + 4) * l))) := by
          rw [hLf]; field_simp
      _ < 2 ^ (A.P.n + 2) * A.P.C0N * 6 ^ A.P.n * n ^ (5 * A.P.n) * l *
            (A.P.Ω * xi0 A.P.n A.P.κ * A.P.D * ((n + 4) * l)) /
            (n ^ (2 * A.P.n) * (A.P.D * l) * (xi0 A.P.n A.P.κ * ((n + 4) * l))) := by
          have hden : 0 < n ^ (2 * A.P.n) * (A.P.D * l) * (xi0 A.P.n A.P.κ * ((n + 4) * l)) := by
            positivity
          rw [div_lt_div_iff_of_pos_right hden]
          calc Lf * (xi0 A.P.n A.P.κ * ((n + 4) * l))
              < 2 ^ (A.P.n + 2) * A.P.C0N * 6 ^ A.P.n * n ^ (5 * A.P.n) * l := k2
            _ = 2 ^ (A.P.n + 2) * A.P.C0N * 6 ^ A.P.n * n ^ (5 * A.P.n) * l * 1 := by ring
            _ < _ := mul_lt_mul_of_pos_left hΩlow hR0
      _ = 2 ^ (A.P.n + 2) * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n := by
          rw [hsplit, e5]
          have hl0 : l ≠ 0 := by linarith
          have hD0 : A.P.D ≠ 0 := by linarith
          have hx0 : xi0 A.P.n A.P.κ ≠ 0 := hxi0.ne'
          have hn4 : n + 4 ≠ 0 := by linarith
          field_simp
      _ ≤ 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n := by
          have : 0 ≤ 2 ^ (A.P.n + 2) * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n := by positivity
          nlinarith
  · -- `T_S ≥ 1`: `T_S + 1 ≤ 2·2^{−S}ξu`, `γ ≤ N`, `c₁ ≥ 2(n + 1)`
    have hT1 : (1 : ℝ) ≤ A.P.T A.P.S := by exact_mod_cast hT
    have hTle := A.T_S_le
    have hT2 : (A.P.T A.P.S : ℝ) + 1 ≤ 2 * (A.P.xi * A.uS / 2 ^ A.P.S) := by linarith
    have hgam := hP.gam_le
    have hgam1 := hP.one_le_gam
    have hc1 : 2 * (n + 1) ≤ A.P.c1 := by unfold MData.c1; have := hP.e0_pos; nlinarith
    have hc10 : 0 < A.P.c1 := by linarith
    have hN0 : (0 : ℝ) < A.P.N := by linarith
    have key := num191_eq1 hP.hn
    rw [← hndef] at key
    have hw2 : w ≤ 2 * exp 3 / n ^ 2 := by
      refine hwle.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : n ^ 2 ≤ n ^ 2 * A.P.D * l := by nlinarith
      nlinarith
    -- `2^{−S}ξu = w·C₀γDΩ/(N²c₁)`
    have hu : A.P.xi * A.uS / 2 ^ A.P.S =
        w * (A.P.C0N * A.P.D * A.P.Ω) * (A.P.gam / ((A.P.N : ℝ) * A.P.N) / A.P.c1) := by
      rw [hw]; unfold uS MData.om; field_simp
    have hgN : A.P.gam / ((A.P.N : ℝ) * A.P.N) ≤ 1 := by
      have h1 : (A.P.N : ℝ) ≤ A.P.N * A.P.N := le_mul_of_one_le_left (by linarith) hN
      rw [div_le_one (mul_pos hN0 hN0)]; linarith
    have hfac : A.P.gam / ((A.P.N : ℝ) * A.P.N) / A.P.c1 ≤ 1 / (2 * (n + 1)) :=
      calc A.P.gam / ((A.P.N : ℝ) * A.P.N) / A.P.c1 ≤ 1 / A.P.c1 :=
            div_le_div_of_nonneg_right hgN hc10.le
        _ ≤ 1 / (2 * (n + 1)) := one_div_le_one_div_of_le (by positivity) hc1
    have hpos : 0 < A.P.C0N * A.P.D * A.P.Ω := mul_pos (mul_pos hC (by linarith)) hΩ
    have hstep : ((A.P.T A.P.S : ℝ) + 1) * w ^ A.P.n ≤
        w ^ (A.P.n + 1) * (A.P.C0N * A.P.D * A.P.Ω) / (n + 1) := by
      calc ((A.P.T A.P.S : ℝ) + 1) * w ^ A.P.n ≤ 2 * (A.P.xi * A.uS / 2 ^ A.P.S) * w ^ A.P.n := by
            gcongr
        _ = 2 * (w * (A.P.C0N * A.P.D * A.P.Ω) * (A.P.gam / ((A.P.N : ℝ) * A.P.N) / A.P.c1)) *
              w ^ A.P.n := by rw [hu]
        _ ≤ 2 * (w * (A.P.C0N * A.P.D * A.P.Ω) * (1 / (2 * (n + 1)))) * w ^ A.P.n := by gcongr
        _ = w ^ (A.P.n + 1) * (A.P.C0N * A.P.D * A.P.Ω) / (n + 1) := by
            rw [pow_succ]; field_simp
    have hwn1 : w ^ (A.P.n + 1) ≤ (2 * exp 3) ^ (A.P.n + 1) / n ^ (2 * A.P.n + 2) := by
      refine (pow_le_pow_left₀ hw0.le hw2 _).trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul]; ring_nf
    have hn2 : 0 < n ^ (2 * A.P.n + 2) := by positivity
    have k := mul_lt_mul_of_pos_right key (by positivity :
      (0 : ℝ) < A.P.C0N * A.P.D * A.P.Ω / n ^ (2 * A.P.n + 2))
    calc ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) * ((A.P.T A.P.S : ℝ) + 1) *
          w ^ A.P.n
        = ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) *
            (((A.P.T A.P.S : ℝ) + 1) * w ^ A.P.n) := by ring
      _ ≤ ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) *
            (w ^ (A.P.n + 1) * (A.P.C0N * A.P.D * A.P.Ω) / (n + 1)) := by gcongr
      _ = ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * w ^ (A.P.n + 1) *
            (A.P.C0N * A.P.D * A.P.Ω) := by field_simp
      _ ≤ ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial *
            ((2 * exp 3) ^ (A.P.n + 1) / n ^ (2 * A.P.n + 2)) * (A.P.C0N * A.P.D * A.P.Ω) := by
          gcongr
      _ = ((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (2 * exp 3) ^ (A.P.n + 1) *
            (A.P.C0N * A.P.D * A.P.Ω / n ^ (2 * A.P.n + 2)) := by ring
      _ < 2 ^ (A.P.n + 2) * 6 ^ A.P.n * n ^ (5 * A.P.n + 2) *
            (A.P.C0N * A.P.D * A.P.Ω / n ^ (2 * A.P.n + 2)) := k
      _ = 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n := by
          rw [hsplit]
          have : n ^ (5 * A.P.n + 2) = n ^ (3 * A.P.n) * n ^ (2 * A.P.n + 2) := by
            rw [← pow_add]; ring_nf
          rw [this]; field_simp

/-- **(19.1), `ν = n`**, as a real inequality. -/
lemma Hyp.case_eq (hA : A.Hyp a) (hΩ : A.P.Ω = ∏ j, a j) :
    ((A.P.n + 1).factorial : ℝ) * ∏ i, (A.Lp a i : ℝ) <
      (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) * (6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ A.P.n /
        A.P.n.factorial := by
  have hP := A.hP
  set n : ℝ := (A.P.n : ℝ) with hndef
  have hn := hP.n_ge
  have hu := A.uS_pos
  have hD := hP.hD
  have hC := hP.C0N_pos
  have hΩ0 := hP.hΩ
  set Q := A.P.W0N * A.P.xi * A.P.om with hQ
  have hQ0 : 0 < Q := by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity
  set w := (A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S with hw
  have hw0 : 0 < w := by have := hP.N_ge; have := hP.xi_pos; positivity
  have hprod := hA.prod_univ_Lp_le hΩ
  have hZ : (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * A.P.L) = w * A.uS := by
    rw [hw, L_eq_xi_uS]; field_simp
  rw [hZ] at hprod
  have hred := A.reduced_eq
  rw [← hndef, ← hw] at hred
  have hX := A.Xp_mul_ge
  have hG : A.P.G = A.P.C0N * Q := by unfold MData.G; rw [hQ]; ring
  set T := (A.P.T A.P.S : ℝ) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hf1 : (0 : ℝ) < (A.P.n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hf2 : (0 : ℝ) < A.P.n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hn1 : 0 < n + 1 := by linarith
  set F := (n + 1) * A.P.n.factorial * T * A.P.Ω with hF
  have hF0 : 0 < F := by positivity
  have hQu : 0 < Q * A.uS ^ A.P.n := by positivity
  -- multiply by `F/(Q uⁿ)`
  have h1 : ((A.P.n + 1).factorial : ℝ) * ∏ i, (A.Lp a i : ℝ) ≤
      ((A.P.n + 1).factorial : ℝ) * (Q * (w * A.uS) ^ A.P.n / A.P.Ω) :=
    mul_le_mul_of_nonneg_left hprod hf1.le
  have h2 : ((A.P.n + 1).factorial : ℝ) * (Q * (w * A.uS) ^ A.P.n / A.P.Ω) =
      (((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) * T * w ^ A.P.n) *
        (Q * A.uS ^ A.P.n) / F := by
    rw [hF, mul_pow]; field_simp
  have h3 : (((A.P.n + 1).factorial : ℝ) * A.P.n.factorial * (n + 1) * T * w ^ A.P.n) *
        (Q * A.uS ^ A.P.n) / F <
      (2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n) *
        (Q * A.uS ^ A.P.n) / F := by
    rw [div_lt_div_iff_of_pos_right hF0]
    exact mul_lt_mul_of_pos_right hred hQu
  have h4 : (2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n) *
        (Q * A.uS ^ A.P.n) / F ≤
      (A.Xp : ℝ) / (n + 1) * (6 * n ^ 3 * A.uS) ^ A.P.n / A.P.n.factorial := by
    have hXT : 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q ≤ (A.Xp : ℝ) * T := by
      calc 2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q = 2 ^ (A.P.n + 2) * A.P.D * A.P.G := by
            rw [hG]; ring
        _ ≤ _ := hX
    have e1 : (2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * A.P.Ω * (6 * n ^ 3) ^ A.P.n) *
        (Q * A.uS ^ A.P.n) / F = (2 ^ (A.P.n + 2) * A.P.D * A.P.C0N * Q) *
          ((6 * n ^ 3 * A.uS) ^ A.P.n / ((n + 1) * A.P.n.factorial * T)) := by
      rw [hF]; simp only [mul_pow]; field_simp
    have e2 : (A.Xp : ℝ) / (n + 1) * (6 * n ^ 3 * A.uS) ^ A.P.n / A.P.n.factorial =
        ((A.Xp : ℝ) * T) * ((6 * n ^ 3 * A.uS) ^ A.P.n / ((n + 1) * A.P.n.factorial * T)) := by
      simp only [mul_pow]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hXT (by positivity)
  linarith

/-- **(19.1)** ([M] §20), for the data `X'_ν = ⌊X'/(n+1)⌋`, `M'_ν = ⌊M'/(n+1)⌋` and the box `L'`,
under (20.1). -/
theorem Hyp.h191 (hA : A.Hyp a) (hΩ : A.P.Ω = ∏ j, a j)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om) :
    ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, A.Lp a i <
        (A.Xp / (Fintype.card ι + 1) + 1) *
          (A.Mp / (Fintype.card ι + 1) + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
            (ν + 1 - (if ν = Fintype.card ι then 1 else 0)) := by
  intro ν hν S hS
  rw [← hA.hn] at hν ⊢
  set q := A.Xp / (A.P.n + 1) with hq
  set r := A.Mp / (A.P.n + 1) with hr
  have hP := A.hP
  have hn := hP.n_ge
  have hu := A.uS_pos
  have hn1 : 0 < A.P.n + 1 := by omega
  have hqR : (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) ≤ (q : ℝ) + 1 := by
    have := natCast_div_le_add_one A.Xp (A.P.n + 1) hn1; push_cast at this; exact this
  have hrR : 6 * (A.P.n : ℝ) ^ 3 * A.uS ≤ (r : ℝ) + 1 := by
    have := natCast_div_le_add_one A.Mp (A.P.n + 1) hn1; push_cast at this
    exact A.Mp_div_ge.trans this
  have hX0 : 0 ≤ (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) := by positivity
  rcases Nat.lt_or_ge ν A.P.n with hlt | hge
  · -- `ν < n`
    rw [ite_eq_right (by omega), Nat.sub_zero, Nat.sub_zero]
    have hc := hA.case_lt h201 hlt S hS
    have hch : ((r : ℝ) + 1) ^ (ν + 1) / (ν + 1).factorial ≤
        ((r + ν + 1).choose (ν + 1) : ℝ) := by
      have := Nat.pow_le_choose (α := ℝ) (ν + 1) (r + ν + 1)
      rwa [show r + ν + 1 + 1 - (ν + 1) = r + 1 by
        rw [show r + ν + 1 + 1 = (r + 1) + (ν + 1) by ring, Nat.add_sub_cancel],
        Nat.cast_add, Nat.cast_one] at this
    have hpow : (6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ (ν + 1) ≤ ((r : ℝ) + 1) ^ (ν + 1) :=
      pow_le_pow_left₀ (by positivity) hrR _
    have hf : (0 : ℝ) < (ν + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have key : ((ν + 1).factorial : ℝ) * ∏ i ∈ S, (A.Lp a i : ℝ) <
        ((q : ℝ) + 1) * ((r + ν + 1).choose (ν + 1) : ℝ) := by
      calc ((ν + 1).factorial : ℝ) * ∏ i ∈ S, (A.Lp a i : ℝ)
          < (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) * (6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ (ν + 1) /
              (ν + 1).factorial := hc
        _ = (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) *
              ((6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ (ν + 1) / (ν + 1).factorial) := by ring
        _ ≤ ((q : ℝ) + 1) * (((r : ℝ) + 1) ^ (ν + 1) / (ν + 1).factorial) := by gcongr
        _ ≤ ((q : ℝ) + 1) * ((r + ν + 1).choose (ν + 1) : ℝ) := by gcongr
    exact_mod_cast key
  · -- `ν = n`: `S` is everything
    obtain rfl : ν = A.P.n := by omega
    rw [ite_eq_left rfl, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hSu : S = univ := by
      apply eq_univ_of_card
      rw [hS, Fintype.card_option, ← hA.hn]
    rw [hSu]
    have hc := hA.case_eq hΩ
    have hch : ((r : ℝ) + 1) ^ A.P.n / A.P.n.factorial ≤ ((r + A.P.n).choose A.P.n : ℝ) := by
      have := Nat.pow_le_choose (α := ℝ) A.P.n (r + A.P.n)
      rwa [show r + A.P.n + 1 - A.P.n = r + 1 by
        rw [show r + A.P.n + 1 = (r + 1) + A.P.n by ring, Nat.add_sub_cancel],
        Nat.cast_add, Nat.cast_one] at this
    have hpow : (6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ A.P.n ≤ ((r : ℝ) + 1) ^ A.P.n :=
      pow_le_pow_left₀ (by positivity) hrR _
    have key : ((A.P.n + 1).factorial : ℝ) * ∏ i, (A.Lp a i : ℝ) <
        ((q : ℝ) + 1) * ((r + A.P.n).choose A.P.n : ℝ) := by
      calc ((A.P.n + 1).factorial : ℝ) * ∏ i, (A.Lp a i : ℝ)
          < (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) * (6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ A.P.n / A.P.n.factorial := hc
        _ = (A.Xp : ℝ) / ((A.P.n : ℝ) + 1) * ((6 * (A.P.n : ℝ) ^ 3 * A.uS) ^ A.P.n / A.P.n.factorial) := by ring
        _ ≤ ((q : ℝ) + 1) * (((r : ℝ) + 1) ^ A.P.n / A.P.n.factorial) := by gcongr
        _ ≤ ((q : ℝ) + 1) * ((r + A.P.n).choose A.P.n : ℝ) := by gcongr
    exact_mod_cast key

end AuxSetup

end Matveev
