module

public import Matveev.GenBinom
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# [M] Lemma 3.1: binomial and power bases

Blueprint M6c4c, item 1. The binomial polynomials `B_m(y) = Δ(c(y − w), m)` (`c ≠ 0`) have
degree `m` and leading coefficient `c^m/m!`. So every polynomial of degree `≤ t` is a
combination of `B_0, …, B_t` (`exists_eq_sum_binom`), in particular `y^t`. For several
variables, `∏_j y_j^{τ_j}` is a combination of the `∏_j B_{m_j}(y_j)` with `m ≤ τ` componentwise.

Consequence (`lemma31_vanish`): if `Σ_l c_l ∏_j Δ(c(y_{l,j} − w_j), m_j) = 0` for all `‖m‖ ≤ M`,
then `Σ_l c_l ∏_j y_{l,j}^{τ_j} = 0` for all `‖τ‖ ≤ M`. This is how [M] passes between the
equations (9.9) (binomial differential parts) and (9.5) (powers `χ̃(l)^{m̃}`, which come from
differentiating).
-/

@[expose] public section

open Polynomial Finset

namespace Matveev

/-- `B_m = Δ(c(X − w), m)`. -/
noncomputable def binomB (c w : ℂ) (m : ℕ) : ℂ[X] := (mBinom ℂ m).comp (C c * (X - C w))

lemma mBinom_monic_part (m : ℕ) : (∏ i ∈ range m, (X + C (i : ℂ))).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

lemma natDegree_mBinom (m : ℕ) : (mBinom ℂ m).natDegree = m := by
  unfold mBinom
  have hf : ((m.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos m).ne')
  rw [natDegree_C_mul hf, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
  have : ∀ i ∈ range m, (X + C (i : ℂ)).natDegree = 1 := fun i _ ↦ natDegree_X_add_C _
  rw [sum_congr rfl this]
  simp

lemma leadingCoeff_mBinom (m : ℕ) : (mBinom ℂ m).leadingCoeff = (m.factorial : ℂ)⁻¹ := by
  unfold mBinom
  rw [leadingCoeff_mul, leadingCoeff_C, (mBinom_monic_part m).leadingCoeff, mul_one]

lemma natDegree_lin {c w : ℂ} (hc : c ≠ 0) : (C c * (X - C w)).natDegree = 1 := by
  rw [natDegree_C_mul hc, natDegree_X_sub_C]

lemma natDegree_binomB {c w : ℂ} (hc : c ≠ 0) (m : ℕ) : (binomB c w m).natDegree = m := by
  rw [binomB, natDegree_comp, natDegree_mBinom, natDegree_lin hc, mul_one]

lemma leadingCoeff_binomB {c w : ℂ} (hc : c ≠ 0) (m : ℕ) :
    (binomB c w m).leadingCoeff = (m.factorial : ℂ)⁻¹ * c ^ m := by
  rw [binomB, leadingCoeff_comp (by rw [natDegree_lin hc]; norm_num), leadingCoeff_mBinom,
    natDegree_mBinom]
  congr 1
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]

/-- Every polynomial of degree `≤ t` is a combination of `B_0, …, B_t`. -/
lemma exists_eq_sum_binom {c w : ℂ} (hc : c ≠ 0) (t : ℕ) :
    ∀ p : ℂ[X], p.natDegree ≤ t → ∃ a : ℕ → ℂ, p = ∑ m ∈ range (t + 1), C (a m) * binomB c w m := by
  induction t with
  | zero =>
    intro p hp
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    have h0 : binomB c w 0 = 1 := by simp [binomB, mBinom]
    rw [eq_C_of_natDegree_le_zero hp]
    simp [h0]
  | succ t ih =>
    intro p hp
    set B := binomB c w (t + 1)
    have hB : B.natDegree = t + 1 := natDegree_binomB hc (t + 1)
    have hBl : B.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_binomB hc]
      exact mul_ne_zero (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne'))
        (pow_ne_zero _ hc)
    set k := p.coeff (t + 1) / B.leadingCoeff
    set q := p - C k * B
    have hq : q.natDegree ≤ t := by
      have h1 : (C k * B).natDegree ≤ t + 1 := (natDegree_C_mul_le _ _).trans hB.le
      have h2 : q.natDegree ≤ t + 1 := (natDegree_sub_le _ _).trans (max_le hp h1)
      refine Nat.le_of_lt_succ (lt_of_le_of_ne h2 fun h ↦ ?_)
      -- the coefficient of `X^{t+1}` cancels
      have hc1 : q.coeff (t + 1) = 0 := by
        simp only [q, coeff_sub, coeff_C_mul]
        rw [show B.coeff (t + 1) = B.leadingCoeff by rw [leadingCoeff, hB]]
        simp only [k]
        rw [div_mul_cancel₀ _ hBl, sub_self]
      have hq0 : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at h; omega
      have := leadingCoeff_ne_zero.mpr hq0
      rw [leadingCoeff, h] at this
      exact this hc1
    obtain ⟨a, ha⟩ := ih q hq
    refine ⟨Function.update a (t + 1) k, ?_⟩
    rw [sum_range_succ, Function.update_self]
    have : ∑ m ∈ range (t + 1), C (Function.update a (t + 1) k m) * binomB c w m =
        ∑ m ∈ range (t + 1), C (a m) * binomB c w m := by
      refine sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_of_ne (by have := mem_range.mp hm; omega)]
    rw [this, ← ha]
    simp only [q, B]
    ring

/-- `y^t = Σ_{m ≤ t} a_m Δ(c(y − w), m)` for all `y`, with `a` independent of `y`. -/
lemma pow_eq_sum_binom {c : ℂ} (hc : c ≠ 0) (w : ℂ) (t : ℕ) :
    ∃ a : ℕ → ℂ, ∀ y : ℂ,
      y ^ t = ∑ m ∈ range (t + 1), a m * (mBinom ℂ m).eval (c * (y - w)) := by
  obtain ⟨a, ha⟩ := exists_eq_sum_binom (w := w) hc t (X ^ t) (by simp)
  refine ⟨a, fun y ↦ ?_⟩
  have := congrArg (eval y) ha
  simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
  rw [this]
  refine sum_congr rfl fun m _ ↦ ?_
  simp [binomB, eval_comp]

/-- **[M] Lemma 3.1** (vanishing form): binomial equations for all `‖m‖ ≤ M` imply the power
equations for all `‖τ‖ ≤ M`. -/
theorem lemma31_vanish {L : Type*} [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (w : ι → ℂ) (coef : L → ℂ) (y : L → ι → ℂ) (M : ℕ)
    (h : ∀ m : ι → ℕ, ∑ j, m j ≤ M →
      ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) = 0)
    (τ : ι → ℕ) (hτ : ∑ j, τ j ≤ M) : ∑ l, coef l * ∏ j, y l j ^ τ j = 0 := by
  classical
  choose a ha using fun j ↦ pow_eq_sum_binom hc (w j) (τ j)
  -- expand each factor
  have hexp : ∀ l, ∏ j, y l j ^ τ j = ∑ m ∈ Fintype.piFinset fun j ↦ range (τ j + 1),
      ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j))) := by
    intro l
    calc ∏ j, y l j ^ τ j = ∏ j, ∑ m ∈ range (τ j + 1),
          a j m * (mBinom ℂ m).eval (c * (y l j - w j)) := prod_congr rfl fun j _ ↦ ha j (y l j)
      _ = _ := prod_univ_sum _ _
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm ↦ ?_
  have hmτ : ∑ j, m j ≤ M := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) hτ
    have := Fintype.mem_piFinset.mp hm j
    exact Nat.lt_succ_iff.mp (mem_range.mp this)
  have := h m hmτ
  calc ∑ l, coef l * ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j)))
      = (∏ j, a j (m j)) * ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [prod_mul_distrib]; ring
    _ = 0 := by rw [this, mul_zero]

/-- **[M] Lemma 3.1** (polynomial form): binomial equations for all `‖m‖ ≤ M` imply
`Σ_l c_l q(y_l) = 0` for every polynomial `q` of total degree `≤ M`. -/
theorem lemma31_vanish_poly {L : Type*} [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (w : ι → ℂ) (coef : L → ℂ) (y : L → ι → ℂ) (M : ℕ)
    (h : ∀ m : ι → ℕ, ∑ j, m j ≤ M →
      ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) = 0)
    (q : MvPolynomial ι ℂ) (hq : q.totalDegree ≤ M) :
    ∑ l, coef l * MvPolynomial.eval (y l) q = 0 := by
  simp_rw [MvPolynomial.eval_eq', mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd ↦ ?_
  have hdM : ∑ j, d j ≤ M := by
    have := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
    exact this.trans hq
  have h0 := lemma31_vanish hc w coef y M h (fun j ↦ d j) hdM
  calc ∑ l, coef l * (q.coeff d * ∏ j, y l j ^ d j)
      = q.coeff d * ∑ l, coef l * ∏ j, y l j ^ d j := by
        rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [h0, mul_zero]

/-- **[M] Lemma 3.1** (product form): binomial equations for all `‖m‖ ≤ M` imply
`Σ_l c_l ∏_j r_j(y_{l,j}) = 0` for one-variable polynomials `r_j` with `Σ_j deg r_j ≤ M`. -/
theorem lemma31_vanish_prod {L : Type*} [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (w : ι → ℂ) (coef : L → ℂ) (y : L → ι → ℂ) (M : ℕ)
    (h : ∀ m : ι → ℕ, ∑ j, m j ≤ M →
      ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) = 0)
    (r : ι → ℂ[X]) (d : ι → ℕ) (hr : ∀ j, (r j).natDegree ≤ d j) (hd : ∑ j, d j ≤ M) :
    ∑ l, coef l * ∏ j, (r j).eval (y l j) = 0 := by
  classical
  choose a ha using fun j ↦ exists_eq_sum_binom (w := w j) hc (d j) (r j) (hr j)
  have hexp : ∀ l, ∏ j, (r j).eval (y l j) = ∑ m ∈ Fintype.piFinset fun j ↦ range (d j + 1),
      ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j))) := by
    intro l
    calc ∏ j, (r j).eval (y l j) = ∏ j, ∑ m ∈ range (d j + 1),
          a j m * (mBinom ℂ m).eval (c * (y l j - w j)) := by
          refine prod_congr rfl fun j _ ↦ ?_
          rw [ha j]
          simp only [eval_finsetSum, eval_mul, eval_C]
          refine sum_congr rfl fun m _ ↦ ?_
          simp [binomB, eval_comp]
      _ = _ := prod_univ_sum _ _
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm ↦ ?_
  have hmM : ∑ j, m j ≤ M := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) hd
    exact Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hm j))
  have := h m hmM
  calc ∑ l, coef l * ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j)))
      = (∏ j, a j (m j)) * ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [prod_mul_distrib]; ring
    _ = 0 := by rw [this, mul_zero]

end Matveev
