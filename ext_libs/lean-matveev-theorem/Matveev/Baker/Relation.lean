module

public import Matveev.Baker.ValuesFrac
public import Matveev.ShiftVandermonde
public import Matveev.BinomialIndep
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Baker's Chapter 3, §4: from vanishing at `l/k` to an integer relation

Blueprint C10c. Group the proxy at `l/k` by the frequency index `μ = (λ_r)_r, λₙ`:

`ξ'(l) = Σ_μ P_μ(l) w_μ^l`,  `w_μ = ∏_r ω_r^{μ_r} ωₙ^{μₙ}`,
`P_μ(x) = Σ_{a,b} p(a,b,μ) Δ(x/k + a; h)^{b+1}`   (`ξFrac_eq_sum_lam`),

with `deg P_μ ≤ h(L+1)`. If the `w_μ` were pairwise distinct, vanishing at
`l < (L+1)^{N+1}(h(L+1)+1)` would force every `P_μ = 0` (C10a), hence `p = 0` (C10b): so two
frequencies coincide (`frac_coincidence`). For `ω = e^{ℓ/k}` a coincidence `w_μ = w_{μ'}` gives
`Σ (μ − μ')_r ℓ_r + (μ − μ')ₙ ℓₙ = 2πi j k`, and `j = 0` as soon as `(N+1) L B_ℓ < 2πk`
(`int_relation_of_eq`).
-/

@[expose] public section

open Polynomial Finset

namespace Matveev.Baker

/-- The frequency indices `μ ∈ [0, L]^N × [0, L]`. -/
def lamSet (N L : ℕ) : Finset ((Fin N → ℕ) × ℕ) :=
  Fintype.piFinset (fun _ : Fin N ↦ range (L + 1)) ×ˢ range (L + 1)

lemma card_lamSet (N L : ℕ) : (lamSet N L).card = (L + 1) ^ (N + 1) := by
  rw [lamSet, card_product, Fintype.card_piFinset, card_range, prod_const, card_univ,
    Fintype.card_fin, pow_succ]

lemma mem_lamSet {N L : ℕ} {μ : (Fin N → ℕ) × ℕ} :
    μ ∈ lamSet N L ↔ (∀ r, μ.1 r ≤ L) ∧ μ.2 ≤ L := by
  simp [lamSet]

/-- The frequency `w_μ = ∏_r ω_r^{μ_r} ωₙ^{μₙ}`. -/
def wFrac {N : ℕ} (ω : Fin N → ℂ) (ωn : ℂ) (μ : (Fin N → ℕ) × ℕ) : ℂ :=
  (∏ r, ω r ^ μ.1 r) * ωn ^ μ.2

/-- The polynomial `P_μ(x) = Σ_{a,b} p(a,b,μ) F_{a,b}(x/k)`. -/
noncomputable def fracPoly {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    ℂ[X] :=
  ∑ a ∈ range (La + 1), ∑ b ∈ range (L + 1),
    C (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).comp (C ((k : ℂ)⁻¹) * X)

/-- `P_μ` before the substitution `x ↦ x/k`. -/
noncomputable def fracPoly₀ {N : ℕ} (p : Idx3 N → ℤ) (h La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    ℂ[X] :=
  ∑ a ∈ range (La + 1), ∑ b ∈ range (L + 1), C (p (a, b, μ) : ℂ) * F3 ℂ h (a, b, μ)

lemma eval_fracPoly {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) (x : ℂ) :
    (fracPoly p h k La L μ).eval x = (fracPoly₀ p h La L μ).eval (x / k) := by
  simp only [fracPoly, fracPoly₀, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X]
  rw [div_eq_inv_mul]

lemma natDegree_fracPoly_le {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    (fracPoly p h k La L μ).natDegree ≤ h * (L + 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  refine natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  have h1 : (C ((k : ℂ)⁻¹) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (F3 ℂ h (a, b, μ)).natDegree ≤ h * (L + 1) := by
    simp only [F3, bakerF]
    rw [natDegree_taylor]
    refine natDegree_pow_le.trans ?_
    have := natDegree_binomPoly (K := ℂ) h
    rw [this, mul_comm]
    exact Nat.mul_le_mul_left h (by have := mem_range.mp hb; omega)
  calc (F3 ℂ h (a, b, μ)).natDegree * (C ((k : ℂ)⁻¹) * X).natDegree
      ≤ h * (L + 1) * 1 := Nat.mul_le_mul h2 h1
    _ = h * (L + 1) := mul_one _

/-- **Grouping by frequency**: `ξ'(l) = Σ_μ P_μ(l) w_μ^l`. -/
lemma ξFrac_eq_sum_lam {N : ℕ} (p : Idx3 N → ℤ) (h k La L l : ℕ) (ω : Fin N → ℂ) (ωn : ℂ) :
    ξFrac (box3 N La L) p h k l ω ωn =
      ∑ μ ∈ lamSet N L, (fracPoly p h k La L μ).eval (l : ℂ) * wFrac ω ωn μ ^ l := by
  have hbox : box3 N La L = range (La + 1) ×ˢ (range (L + 1) ×ˢ lamSet N L) := rfl
  rw [ξFrac, hbox, sum_product]
  simp_rw [sum_product]
  have e1 : ∀ a, ∑ b ∈ range (L + 1), ∑ μ ∈ lamSet N L,
      (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).eval ((l : ℂ) / k) *
        ((∏ r, ω r ^ (l * (lam3 (a, b, μ)).1 r)) * ωn ^ (l * (lam3 (a, b, μ)).2)) =
      ∑ μ ∈ lamSet N L, ∑ b ∈ range (L + 1),
        (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).eval ((l : ℂ) / k) * wFrac ω ωn μ ^ l := by
    intro a
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp only [lam3, wFrac, mul_pow, ← prod_pow, ← pow_mul, mul_comm l]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [eval_fracPoly, fracPoly₀, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [eval_finsetSum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [eval_mul, eval_C]

/-- **Two frequencies coincide.** If the proxies at `l/k` vanish for
`l < (L+1)^{N+1}(h(L+1)+1)`, `p ≠ 0` on the box and all `ω`'s are nonzero, then
`w_μ = w_{μ'}` for some distinct `μ, μ'` in the box. -/
theorem frac_coincidence {N La L h k : ℕ} (hLa : La + 1 = h) (hk : 0 < k) (p : Idx3 N → ℤ)
    (hp0 : ∃ i ∈ box3 N La L, p i ≠ 0) (ω : Fin N → ℂ) (ωn : ℂ) (hω0 : ∀ r, ω r ≠ 0)
    (hωn0 : ωn ≠ 0)
    (hvan : ∀ l < (L + 1) ^ (N + 1) * (h * (L + 1) + 1),
      ξFrac (box3 N La L) p h k l ω ωn = 0) :
    ∃ μ ∈ lamSet N L, ∃ μ' ∈ lamSet N L, μ ≠ μ' ∧ wFrac ω ωn μ = wFrac ω ωn μ' := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn (wFrac ω ωn) (lamSet N L) := fun μ hμ μ' hμ' heq ↦ by
    by_contra hne; exact hcon μ hμ μ' hμ' hne heq
  have hw0 : ∀ μ ∈ lamSet N L, wFrac ω ωn μ ≠ 0 := fun μ _ ↦
    mul_ne_zero (prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hω0 r)) (pow_ne_zero _ hωn0)
  have hP := eq_zero_of_sum_eval_mul_pow_eq_zero (lamSet N L) (wFrac ω ωn) hinj hw0
    (fracPoly p h k La L) (d := h * (L + 1) + 1)
    (fun μ _ ↦ Nat.lt_succ_of_le (natDegree_fracPoly_le p h k La L μ))
    (fun j hj ↦ by
      rw [card_lamSet] at hj
      rw [← ξFrac_eq_sum_lam]
      exact hvan j hj)
  -- every coefficient vanishes
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hzero : ∀ i ∈ box3 N La L, p i = 0 := by
    intro i hi
    obtain ⟨a, b, μ⟩ := i
    obtain ⟨ha, hi2⟩ := mem_box3.mp hi
    obtain ⟨hb, hμ1, hμ2⟩ := mem_box.mp hi2
    have hμ : μ ∈ lamSet N L := mem_lamSet.mpr ⟨hμ1, hμ2⟩
    have hP₀ : fracPoly₀ p h La L μ = 0 := by
      refine Polynomial.funext fun y ↦ ?_
      have := congrArg (fun P ↦ P.eval ((k : ℂ) * y)) (hP μ hμ)
      simp only [eval_zero] at this
      rw [eval_fracPoly, mul_div_cancel_left₀ y hk0] at this
      rw [this, eval_zero]
    have hsum : ∑ b ∈ range (L + 1), ∑ a ∈ range h,
        C ((p (a, b, μ) : ℤ) : ℂ) * taylor (a : ℂ) (binomPoly ℂ h ^ (b + 1)) = 0 := by
      rw [← hP₀, fracPoly₀, hLa, sum_comm]
      rfl
    have hind := binomFamily_indep (K := ℂ) (h := h) (by omega) L
      (fun a b ↦ (p (a, b, μ) : ℂ)) hsum
    have ha' : a < h := by
      have : a ≤ La := ha
      omega
    exact_mod_cast hind a ha' b hb
  obtain ⟨i, hi, hpi⟩ := hp0
  exact hpi (hzero i hi)

/-- **No `2πi`.** For `ω = e^{ℓ/k}`, a coincidence `w_μ = w_{μ'}` of frequencies in the box gives
the integer relation `Σ_r (μ_r − μ'_r) ℓ_r + (μₙ − μ'ₙ) ℓₙ = 0` when `(N+1) L B_ℓ < 2πk`. -/
theorem int_relation_of_eq {N L k : ℕ} (hk : 0 < k) {ℓ : Fin N → ℂ} {ℓn : ℂ} {Bℓ : ℝ}
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hsmall : ((N : ℝ) + 1) * L * Bℓ < 2 * Real.pi * k)
    {μ μ' : (Fin N → ℕ) × ℕ} (hμ : μ ∈ lamSet N L) (hμ' : μ' ∈ lamSet N L)
    (heq : wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) μ =
      wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) μ') :
    ∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r + (((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn = 0 := by
  set A : ℂ := ∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r + (((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hw : ∀ ν : (Fin N → ℕ) × ℕ,
      wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) ν =
        Complex.exp ((∑ r, (ν.1 r : ℂ) * ℓ r + ν.2 * ℓn) / k) := by
    intro ν
    simp only [wFrac, ← Complex.exp_natCast_mul, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [add_div, sum_div]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by ring
    · ring
  rw [hw, hw] at heq
  have hA : A / k = ((∑ r, (μ.1 r : ℂ) * ℓ r + μ.2 * ℓn) / k) -
      ((∑ r, (μ'.1 r : ℂ) * ℓ r + μ'.2 * ℓn) / k) := by
    rw [← sub_div]
    congr 1
    simp only [A]
    push_cast
    rw [show ∀ x y z w : ℂ, x + y - (z + w) = (x - z) + (y - w) by intros; ring, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by ring
    · ring
  have h1 : Complex.exp (A / k) = 1 := by
    rw [hA, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
  -- the size of `A`
  obtain ⟨hμ1, hμ2⟩ := mem_lamSet.mp hμ
  obtain ⟨hμ1', hμ2'⟩ := mem_lamSet.mp hμ'
  have hd : ∀ x y : ℕ, x ≤ L → y ≤ L → ‖((((x : ℤ) - y : ℤ)) : ℂ)‖ ≤ L := by
    intro x y hx hy
    rw [Complex.norm_intCast]
    have : |((x : ℤ) - y : ℤ)| ≤ (L : ℤ) := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    exact_mod_cast this
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  have hAle : ‖A‖ ≤ (N + 1) * L * Bℓ := by
    refine (norm_add_le _ _).trans ?_
    have hs : ‖∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖(((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ :=
            sum_le_sum fun r _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (hd _ _ (hμ1 r) (hμ1' r)) (hℓB r) (norm_nonneg _)
                (Nat.cast_nonneg _)
        _ = N * (L * Bℓ) := by simp
    have hn : ‖(((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn‖ ≤ L * Bℓ := by
      rw [norm_mul]
      exact mul_le_mul (hd _ _ hμ2 hμ2') hℓnB (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  -- `A = 2πi j k`, so `j = 0`
  have hAj : A = j * (2 * Real.pi * Complex.I) * k := by
    rw [← hj, div_mul_cancel₀ _ hk0]
  have hnorm : ‖A‖ = |(j : ℝ)| * (2 * Real.pi * k) := by
    rw [hAj, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I,
      Complex.norm_natCast, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hj0 : j = 0 := by
    by_contra hj0
    have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
    have hpos : (0 : ℝ) < 2 * Real.pi * k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have : 2 * Real.pi * k ≤ ‖A‖ := by rw [hnorm]; nlinarith
    linarith
  rw [hAj, hj0]
  simp

/-- **Baker's Chapter 3, §4: the relation.** If the proxies at `l/k` (with `ω = e^{ℓ/k}`) vanish for
`l < (L+1)^{N+1}(h(L+1)+1)`, `p ≠ 0` on the box and `(N+1) L B_ℓ < 2πk`, then the logarithms
satisfy an integer relation `Σ_r b_r ℓ_r + bₙ ℓₙ = 0` with `|b_r|, |bₙ| ≤ L`, not all `0`. -/
theorem exists_int_relation {N La L h k : ℕ} (hLa : La + 1 = h) (hk : 0 < k) (p : Idx3 N → ℤ)
    (hp0 : ∃ i ∈ box3 N La L, p i ≠ 0) {ℓ : Fin N → ℂ} {ℓn : ℂ} {Bℓ : ℝ}
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hsmall : ((N : ℝ) + 1) * L * Bℓ < 2 * Real.pi * k)
    (hvan : ∀ l < (L + 1) ^ (N + 1) * (h * (L + 1) + 1),
      ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) = 0) :
    ∃ (b : Fin N → ℤ) (bn : ℤ), ((∃ r, b r ≠ 0) ∨ bn ≠ 0) ∧ (∀ r, |b r| ≤ L) ∧ |bn| ≤ L ∧
      ∑ r, (b r : ℂ) * ℓ r + (bn : ℂ) * ℓn = 0 := by
  obtain ⟨μ, hμ, μ', hμ', hne, heq⟩ := frac_coincidence hLa hk p hp0 _ _
    (fun r ↦ Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hvan
  obtain ⟨hμ1, hμ2⟩ := mem_lamSet.mp hμ
  obtain ⟨hμ1', hμ2'⟩ := mem_lamSet.mp hμ'
  refine ⟨fun r ↦ (μ.1 r : ℤ) - μ'.1 r, (μ.2 : ℤ) - μ'.2, ?_, fun r ↦ ?_, ?_,
    int_relation_of_eq hk hℓB hℓnB hsmall hμ hμ' heq⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hne (Prod.ext (funext fun r ↦ by have := h1 r; omega) (by omega))
  · have := hμ1 r; have := hμ1' r
    dsimp only; rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

end Matveev.Baker
