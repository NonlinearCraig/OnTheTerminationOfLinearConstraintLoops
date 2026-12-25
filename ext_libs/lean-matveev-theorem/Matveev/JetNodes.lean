module

public import Matveev.CircleBound

/-!
# The jets of `Ψ_s` at the nodes ([M] (17.4)–(17.6), the term `Δ₂`)

Blueprint M6c4e, item 5. If `Φ_s(x, m̃') = 0` for all `‖m̃'‖ ≤ M` (`M ≤ M₀`) and
`‖m̃‖ + τ ≤ M`, then by `jet_psi_eq_diff` the jet `(1/τ!)Ψ_s^{(τ)}(x)` is the sum of
`K_u c^i Δ^{[i]}q_u(cx) β_u^{τ−i}/(τ−i)! (e^{β_u x} − e^{xλ_u·ℓ})`. Each factor is bounded:
* `c^i|Δ^{[i]}q_u(cx)| ≤ q_u⁻¹ · 1.6e^{0.4ε₁G}e^G` (`norm_hasse_qpol_le`, via `poly_bound_R`
  with `k = m₀ + i`, since `binom(m₀ + i, i)c^i ≤ (1 + c)^{m₀+i}`);
* `d₀|Δ(y, m̃)||β|^{τ−i}/(τ−i)! ≤ 0.01e^G` (`binom_jet` with `x = |β| ≤ (n − 1)L(1 + B)`);
* `|e^{βx} − e^{xλ·ℓ}| ≤ e^{2|x|2^{−s}L/η} W e^{W}`, `W = |x|(L/a_{j₀})|Λ|` ((17.4)).

So (`norm_jet_psi_le`):
`|(1/τ!)Ψ_s^{(τ)}(x)| ≤ (τ + 1)(Σ_u |σp_u|q_u⁻¹) c e^{2|x|2^{−s}L/η} W e^{W}`.
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- `binom(k + i, i)c^i ≤ (1 + c)^{k+i}` for `c ≥ 0`. -/
lemma choose_mul_pow_le (c : ℝ) (hc : 0 ≤ c) (k i : ℕ) :
    ((k + i).choose i : ℝ) * c ^ i ≤ (1 + c) ^ (k + i) := by
  rw [add_comm (1 : ℝ) c, add_pow]
  have hi : i ∈ range (k + i + 1) := mem_range.mpr (by omega)
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j ↦ c ^ j * 1 ^ (k + i - j) *
    ((k + i).choose j : ℝ)) (fun j _ ↦ by positivity) hi)
  simp only [one_pow, mul_one]; ring

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `c^i|Δ^{[i]}q_u(cz)| ≤ q_u⁻¹ · 1.6e^{0.4ε₁G}e^G` for `|z| ≤ R_{s,ν}`, `c = 2^{S−s}`. -/
theorem Hyp.norm_hasse_qpol_le (_hA : A.Hyp a) {s : ℕ} {ρ : ℝ}
    (hρ : A.P.PolyOK s ρ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (i : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ ρ) :
    ‖((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * z)‖ ≤
      (A.P.qw u)⁻¹ * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) := by
  have hq0 : 0 < A.P.qw u := exp_pos _
  have hc : ‖(2 : ℂ) ^ (A.P.S - s)‖ = 2 ^ (A.P.S - s) := by rw [norm_pow]; simp
  have hc0 : (0 : ℝ) ≤ 2 ^ (A.P.S - s) := by positivity
  rw [A.qpol_hasse m i u, Polynomial.eval_smul, smul_eq_mul, norm_mul, norm_mul, norm_pow, hc,
    Complex.norm_natCast]
  have hpoly := A.hP.poly_bound_rho A.hP.one_le_H hρ z hz (m A.j₀ + i) u.1
    (Nat.lt_succ_iff.mp u.1.2)
  have hq : A.qpol (Function.update m A.j₀ (m A.j₀ + i)) u =
      Polynomial.hasseDeriv (m A.j₀ + i) (genBinom ℂ A.P.H u.1) := by
    unfold qpol; rw [Function.update_self]
  rw [hq]
  have hqe : A.P.qw u = exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))) := rfl
  have hch := choose_mul_pow_le (2 ^ (A.P.S - s)) hc0 (m A.j₀) i
  rw [add_comm i (m A.j₀)]
  rw [inv_mul_eq_div, le_div_iff₀ hq0, hqe]
  refine le_trans ?_ hpoly
  have hn0 := norm_nonneg ((Polynomial.hasseDeriv (m A.j₀ + i) (genBinom ℂ A.P.H u.1)).eval
    ((2 : ℂ) ^ (A.P.S - s) * z))
  have he0 := (exp_pos (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ)))).le
  calc ((2 : ℝ) ^ (A.P.S - s)) ^ i * ((((m A.j₀ + i).choose i : ℕ) : ℝ) *
        ‖(Polynomial.hasseDeriv (m A.j₀ + i) (genBinom ℂ A.P.H u.1)).eval
          ((2 : ℂ) ^ (A.P.S - s) * z)‖) * exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ)))
      = (((m A.j₀ + i).choose i : ℝ) * (2 ^ (A.P.S - s)) ^ i) *
        ‖(Polynomial.hasseDeriv (m A.j₀ + i) (genBinom ℂ A.P.H u.1)).eval
          ((2 : ℂ) ^ (A.P.S - s) * z)‖ * exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))) := by
        ring
    _ ≤ (1 + 2 ^ (A.P.S - s)) ^ (m A.j₀ + i) *
        ‖(Polynomial.hasseDeriv (m A.j₀ + i) (genBinom ℂ A.P.H u.1)).eval
          ((2 : ℂ) ^ (A.P.S - s) * z)‖ * exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))) := by
        gcongr

/-- The bound on the substitution error at `x`: `e^{2|x|2^{−s}L/η} W e^{W}`,
`W = |x|(L/a_{j₀})|Λ|`. -/
noncomputable def errX (A : AuxSetup K ι) (a : ι → ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  exp (|x| * (2 * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)))) *
    (|x| * (A.P.L / a A.j₀) * ‖A.Lam‖ * exp (|x| * (A.P.L / a A.j₀) * ‖A.Lam‖))

/-- **(17.4) at `x`**: `|e^{xβ(λ)} − e^{xλ·ℓ}| ≤ errX`. -/
lemma Hyp.norm_diff_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) (x : ℝ) :
    ‖Complex.exp (A.beta (A.lam s u) * x) - Complex.exp ((x : ℂ) * A.dot (A.lam s u))‖ ≤
      A.errX a s x := by
  rw [mul_comm (A.beta _)]
  refine (A.norm_exp_beta_sub_le (A.lam s u) x).trans ?_
  have hxn : ‖(x : ℂ)‖ = |x| := Complex.norm_real x
  have hE : ‖Complex.exp ((x : ℂ) * A.dot (A.lam s u))‖ ≤
      exp (|x| * (2 * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)))) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
    rw [norm_mul, hxn]
    exact mul_le_mul_of_nonneg_left (hA.norm_dot_lam_le s u) (abs_nonneg _)
  have hW : ‖A.substW (A.lam s u) x‖ ≤ |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by
    rw [norm_substW, hxn]
    have hb1 := A.one_le_abs_b
    have hl0 := hA.abs_lam_le s u A.j₀
    rw [div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by
      have := A.hP.L_nonneg; have := hA.ha A.j₀; positivity
    calc |x| * |A.lam s u A.j₀| * ‖A.Lam‖ ≤ |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by gcongr
      _ ≤ |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ * |(A.b A.j₀ : ℝ)| := le_mul_of_one_le_right h0 hb1
  unfold errX
  have hw0 := norm_nonneg (A.substW (A.lam s u) x)
  exact mul_le_mul hE (mul_le_mul hW (exp_le_exp.mpr hW) (exp_pos _).le
    (hw0.trans hW)) (by positivity) (exp_pos _).le

/-- **The jets of `Ψ_s` at a node** (the `Δ₂` input): if `Φ_s(x, m̃') = 0` for `‖m̃'‖ ≤ M ≤ M₀`,
`‖m̃‖ + τ ≤ M` and `|x| ≤ R_{s,ν}`, then
`|(1/τ!)Ψ_s^{(τ)}(x)| ≤ (τ + 1)(Σ_u |σp_u|q_u⁻¹) c errX`. -/
theorem Hyp.norm_jet_psi_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (x : ℤ) (hx : ‖((x : ℝ) : ℂ)‖ ≤ ρ) (M : ℕ) (hM : M ≤ A.P.M0)
    (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0) (m : ι → ℕ) (τ : ℕ)
    (hmτ : ∑ j, m j + τ ≤ M) :
    ‖iteratedDeriv τ (A.psi s m) x / τ.factorial‖ ≤
      (τ + 1) * ((∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm * A.errX a s x) := by
  classical
  rw [A.jet_psi_eq_diff s x M hΦ m τ hmτ]
  have hxr : ((x : ℂ)) = ((x : ℝ) : ℂ) := by push_cast; rfl
  rw [hxr]
  set C := A.cTerm * A.errX a s x with hC
  have hC0 : 0 ≤ C := by
    have := A.cTerm_pos; have := A.hP.L_nonneg; have := hA.ha A.j₀
    rw [hC]; unfold errX; positivity
  -- one term
  have hterm : ∀ u, ∀ i ∈ range (τ + 1),
      ‖A.Kc s m u‖ * ‖((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * ((x : ℝ) : ℂ)) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        (Complex.exp (A.beta (A.lam s u.2) * ((x : ℝ) : ℂ)) -
          Complex.exp (((x : ℝ) : ℂ) * A.dot (A.lam s u.2)))‖ ≤
      ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * C := by
    intro u i hi
    have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hq0 : 0 < A.P.qw u := exp_pos _
    have hR : 0 ≤ ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * C := by positivity
    unfold Kc
    by_cases h : A.inLs s u.2
    · simp only [h, ↓reduceDIte]
      have hβ := hA.norm_beta_le s u.2
      have hB := hA.binom_jet s m (τ - i) (by omega) u.2 h (norm_nonneg _) hβ
      have hH := hA.norm_hasse_qpol_le hρ m u i ((x : ℝ) : ℂ) hx
      have hD := hA.norm_diff_le s u.2 x
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ratCast, norm_div, norm_pow, Complex.norm_natCast]
      set hh := ‖((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * ((x : ℝ) : ℂ))‖
        with hhh
      have hb0 : 0 ≤ (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
          (‖A.beta (A.lam s u.2)‖ ^ (τ - i) / (τ - i).factorial) *
          |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
            (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| := by positivity
      calc ‖A.σ (A.p u)‖ * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
            |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
              (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| *
            (hh * (‖A.beta (A.lam s u.2)‖ ^ (τ - i) / (τ - i).factorial) *
              ‖Complex.exp (A.beta (A.lam s u.2) * ((x : ℝ) : ℂ)) -
                Complex.exp (((x : ℝ) : ℂ) * A.dot (A.lam s u.2))‖)
          = ‖A.σ (A.p u)‖ * ((d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
            (‖A.beta (A.lam s u.2)‖ ^ (τ - i) / (τ - i).factorial) *
            |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
              (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)|) * hh *
            ‖Complex.exp (A.beta (A.lam s u.2) * ((x : ℝ) : ℂ)) -
                Complex.exp (((x : ℝ) : ℂ) * A.dot (A.lam s u.2))‖ := by ring
        _ ≤ ‖A.σ (A.p u)‖ * (0.01 * exp A.P.G) *
            ((A.P.qw u)⁻¹ * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G)) *
            A.errX a s x := by gcongr
        _ = ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * C := by rw [hC]; unfold cTerm; ring
    · simp only [h, ↓reduceDIte, norm_zero, zero_mul]
      exact hR
  refine (norm_sum_le _ _).trans ?_
  have hsum : ∀ u, ‖A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
      (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * ((x : ℝ) : ℂ)) *
      (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
      (Complex.exp (A.beta (A.lam s u.2) * ((x : ℝ) : ℂ)) -
        Complex.exp (((x : ℝ) : ℂ) * A.dot (A.lam s u.2)))‖ ≤
      (τ + 1) * (‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * C) := by
    intro u
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (hterm u)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine (sum_le_sum fun u _ ↦ hsum u).trans (le_of_eq ?_)
  rw [← mul_sum, ← sum_mul, hC]; ring

end AuxSetup

end Matveev
