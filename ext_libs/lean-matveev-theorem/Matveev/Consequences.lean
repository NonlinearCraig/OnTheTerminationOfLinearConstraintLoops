module

public import Matveev.AdditiveForm
public import Mathlib.NumberTheory.NumberField.Units.Basic

/-!
# Matveev's theorem in forms that other projects ask for

* `matveev_rat`: rational numbers, `|∏ a_i^{b_i} − 1| ≥ (2/3) (eB)^{−C}` with
  `C = (e/2) n^{4.5} 30^{n+3} ∏ max(1, log H(a_i))`, and `matveev_rat'`, without the `2/3` (and `C + 1`).
* `prime_lower_bound`, `two_pow_lower_bound`: the hypotheses `hLB` of Tau Ceti's theorems on gaps between `S`-integers and
  between powers (`TauCeti/NumberTheory/ExponentialEquation/Gap.lean`).
* `unit_lower_bound`: the hypothesis `hLB` of `TauCeti.NumberField.Units.max_abs_le_of_mul_add_mul_eq_one`, the bound for the
  solutions of the unit equation `α x + β y = 1`.
* `matveev_lower_bound_rat_const`: the bound with a rational upper estimate for the constant.

The statements of the last four, and the form of the first, come from [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
(`TauCeti/NumberTheory/UnitEquation/ExponentBound.lean`) and the
[Tau Ceti roadmap](https://github.com/TauCetiProject/TauCetiRoadmap) (`DiophantineApproximationAndTranscendence` §3.6,
`EffectiveDiophantineMethods` §2.3), both Apache-2.0.
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

lemma abs_le_sup_natAbs {n : ℕ} (b : Fin n → ℤ) (i : Fin n) :
    (|b i| : ℝ) ≤ ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) := by
  have h : (b i).natAbs ≤ univ.sup fun j ↦ (b j).natAbs :=
    le_sup (f := fun j ↦ (b j).natAbs) (mem_univ i)
  calc (|b i| : ℝ) = (((b i).natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := by exact_mod_cast h

/-! ### Rational numbers -/

lemma chi_rat : chi (algebraMap ℚ ℂ) = 1 := chi_eq_one fun x ↦ by simp

/-- The constant of `matveev_rat`: `(e/2) n^{4.5} 30^{n+3} ∏ max(1, log H(a_i))`. -/
noncomputable def Crat {n : ℕ} (a : Fin n → ℚ) : ℝ :=
  exp 1 / 2 * (n : ℝ) ^ (4.5 : ℝ) * 30 ^ (n + 3) * ∏ i, max 1 (logHeight₁ (a i))

lemma Crat_ge {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℚ) : 1 ≤ Crat a := by
  have he := exp_one_gt_d9
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2 : (1 : ℝ) ≤ 30 ^ (n + 3) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ ∏ i, max 1 (logHeight₁ (a i)) :=
    prod_induction _ (fun x ↦ (1 : ℝ) ≤ x) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl
      fun j _ ↦ le_max_left _ _
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) h1) h2) h3

/-- **Matveev's theorem for rational numbers.** If `B = max |b_i|` and `∏ a_i^{b_i} ≠ 1`, then
`|∏ a_i^{b_i} − 1| ≥ (2/3) (eB)^{−C}`, `C = (e/2) n^{4.5} 30^{n+3} ∏ max(1, log H(a_i))`. -/
theorem matveev_rat {n : ℕ} (a : Fin n → ℚ) (ha : ∀ i, a i ≠ 0) (b : Fin n → ℤ)
    (h1 : ∏ i, a i ^ b i ≠ 1) :
    2 / 3 * (exp 1 * ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ)) ^ (-Crat a) ≤
      |((∏ i, a i ^ b i : ℚ) : ℝ) - 1| := by
  set B : ℝ := ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) with hB
  obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (by simp [h])
  have hn : 1 ≤ n := by have := i₀.2; omega
  have hB1 : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (abs_le_sup_natAbs b i₀)
  have he := exp_one_gt_d9
  have heB : 2 ≤ exp 1 * B := by nlinarith
  have hC := Crat_ge hn a
  set P : ℝ := ((∏ i, a i ^ b i : ℚ) : ℝ) with hP
  -- the bound is at most `1/3`
  have hsmall : 2 / 3 * (exp 1 * B) ^ (-Crat a) ≤ 1 / 3 := by
    have h2 : (exp 1 * B) ^ (-Crat a) ≤ 1 / 2 := by
      calc (exp 1 * B) ^ (-Crat a) ≤ (exp 1 * B) ^ (-1 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (exp 1 * B)⁻¹ := rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) heB
    linarith
  by_cases hbig : 1 / 3 ≤ |P - 1|
  · exact hsmall.trans hbig
  push Not at hbig
  have hPpos : 0 < P := by have := (abs_lt.mp hbig).1; linarith
  have hP1 : P ≠ 1 := fun h ↦ h1 (by rw [hP] at h; exact_mod_cast h)
  -- `log P = Σ b_i log |a_i|`
  have haR : ∀ i, (a i : ℝ) ≠ 0 := fun i ↦ by exact_mod_cast ha i
  have hlogP : log P = ∑ i, (b i : ℝ) * log (a i) := by
    rw [hP]
    push_cast
    rw [log_prod (fun i _ ↦ zpow_ne_zero _ (haR i))]
    exact sum_congr rfl fun i _ ↦ log_zpow _ _
  have hlogP0 : log P ≠ 0 := by
    intro h
    rcases log_eq_zero.mp h with h | h | h
    · linarith
    · exact hP1 h
    · linarith
  have hsumC : ∑ i, (b i : ℂ) * ((log (a i) : ℝ) : ℂ) = ((log P : ℝ) : ℂ) := by
    rw [hlogP]
    push_cast
    rfl
  have key := matveev_additive_of_le (algebraMap ℚ ℂ) (fun i ↦ |a i|)
    (fun i ↦ ((log (a i) : ℝ) : ℂ))
    (fun i ↦ by
      rw [← Complex.ofReal_exp, exp_log_eq_abs (haR i), eq_ratCast,
        show |(a i : ℝ)| = ((|a i| : ℚ) : ℝ) from (Rat.cast_abs _).symm, Complex.ofReal_ratCast])
    b (fun i ↦ max 1 (logHeight₁ (a i)))
    (fun i ↦ by
      have hh : logHeight₁ |a i| = logHeight₁ (a i) := by
        rcases abs_choice (a i) with h | h
        · rw [h]
        · rw [h, logHeight₁_neg]
      refine ⟨hh.trans_le (le_max_right _ _), ?_, le_trans (by norm_num) (le_max_left _ _)⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (le_max_right _ _)
      have hσ : ‖(algebraMap ℚ ℂ) (a i)‖ = |(a i : ℝ)| := by simp
      have h1 := log_norm_le_logHeight₁ (algebraMap ℚ ℂ) (a i)
      have h2 := neg_logHeight₁_le_log_norm (algebraMap ℚ ℂ) (a i)
      rw [hσ, log_abs] at h1 h2
      exact abs_le.mpr ⟨h2, h1⟩)
    B (fun i ↦ abs_le_sup_natAbs b i)
    (by rw [hsumC]; exact_mod_cast hlogP0)
  rw [hsumC, Complex.norm_real, Real.norm_eq_abs, chi_rat, Fintype.card_fin, Module.finrank_self,
    Nat.cast_one, one_pow, mul_one, mul_one, log_exp, mul_one] at key
  have hC1 : C1min n 1 * ∏ i, max 1 (logHeight₁ (a i)) ≤ Crat a := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (0 : ℝ) ≤ ∏ i, max 1 (logHeight₁ (a i)) :=
      prod_nonneg fun i _ ↦ le_trans zero_le_one (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (le_of_eq ?_)
    rw [C1, Crat, show (4.5 : ℝ) = 1 + 3.5 by norm_num, rpow_add hn0, rpow_one]
    push_cast
    ring
  have hlB : 0 ≤ log (exp 1 * B) := log_nonneg (by linarith)
  have hlow : (exp 1 * B) ^ (-Crat a) ≤ |log P| := by
    rw [rpow_def_of_pos (by linarith), ← exp_log (abs_pos.mpr hlogP0)]
    refine exp_le_exp.mpr (le_trans ?_ key.le)
    have := mul_le_mul_of_nonneg_right hC1 hlB
    nlinarith
  have := abs_log_le_of_near_one hbig
  linarith

/-- The same without the factor `2/3`: `|∏ a_i^{b_i} − 1| ≥ (eB)^{−(C+1)}`, also for `B` enlarged to `max 1 B`. -/
theorem matveev_rat' {n : ℕ} (a : Fin n → ℚ) (ha : ∀ i, a i ≠ 0) (b : Fin n → ℤ)
    (h1 : ∏ i, a i ^ b i ≠ 1) :
    (exp 1 * max 1 ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ)) ^ (-(Crat a + 1)) ≤
      |((∏ i, a i ^ b i : ℚ) : ℝ) - 1| := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (by simp [h])
  have hB1 : (1 : ℝ) ≤ ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) :=
    (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (abs_le_sup_natAbs b i₀)
  rw [max_eq_right hB1]
  refine le_trans ?_ (matveev_rat a ha b h1)
  set B : ℝ := ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ)
  have he := exp_one_gt_d9
  have heB : 2 ≤ exp 1 * B := by nlinarith
  rw [neg_add, rpow_add (by linarith), rpow_neg_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by linarith) _)
  calc (exp 1 * B)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) heB
    _ ≤ 2 / 3 := by norm_num

/-- `matveev_rat'` for the members of a finite set of primes: the hypothesis `hLB` of
`TauCeti.mul_rpow_neg_le_sub_of_mem_factoredNumbers` (gaps between `S`-integers). -/
theorem prime_lower_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : S → ℤ, ∏ p : S, ((p : ℕ) : ℝ) ^ e p ≠ 1 →
      (exp 1 * max 1 ((Finset.univ.sup fun p ↦ (e p).natAbs : ℕ) : ℝ)) ^ (-C) ≤
        |∏ p : S, ((p : ℕ) : ℝ) ^ e p - 1| := by
  let f := (Fintype.equivFin S).symm
  let a : Fin (Fintype.card S) → ℚ := fun i ↦ ((f i : ℕ) : ℚ)
  have hC : 0 ≤ Crat a := by
    unfold Crat
    have : 0 ≤ ∏ i, max 1 (logHeight₁ (a i)) :=
      prod_nonneg fun i _ ↦ le_trans zero_le_one (le_max_left _ _)
    positivity
  refine ⟨Crat a + 1, by linarith, fun e he ↦ ?_⟩
  have hprod : ((∏ i, a i ^ e (f i) : ℚ) : ℝ) = ∏ p : S, ((p : ℕ) : ℝ) ^ e p := by
    push_cast
    simp only [a, Rat.cast_natCast]
    exact Equiv.prod_comp f fun p : S ↦ ((p : ℕ) : ℝ) ^ e p
  have hsup : (univ.sup fun i ↦ (e (f i)).natAbs) = univ.sup fun p ↦ (e p).natAbs := by
    rw [← Finset.map_univ_equiv f, Finset.sup_map]
    rfl
  have key := matveev_rat' a
    (fun i ↦ by
      have := (hS _ (f i).2).ne_zero
      simpa [a] using this)
    (fun i ↦ e (f i))
    (fun h ↦ he (by rw [← hprod, h, Rat.cast_one]))
  rwa [hprod, hsup] at key

/-- `matveev_rat'` for two integers: the hypothesis `hLB` of `TauCeti.max_pow_mul_rpow_neg_le_abs_pow_sub_pow` (gaps
between powers). -/
theorem two_pow_lower_bound {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l : ℤ, (b : ℝ) ^ k * (a : ℝ) ^ (-l) ≠ 1 →
      (exp 1 * max 1 (max |(k : ℝ)| |(l : ℝ)|)) ^ (-C) ≤ |(b : ℝ) ^ k * (a : ℝ) ^ (-l) - 1| := by
  have hC := Crat_ge (n := 2) (by norm_num) ![(b : ℚ), (a : ℚ)]
  refine ⟨Crat ![(b : ℚ), (a : ℚ)] + 1, by linarith, fun k l hkl ↦ ?_⟩
  have hprod : ((∏ i, ![(b : ℚ), (a : ℚ)] i ^ ![k, -l] i : ℚ) : ℝ) =
      (b : ℝ) ^ k * (a : ℝ) ^ (-l) := by
    simp [Fin.prod_univ_two]
  have key := matveev_rat' ![(b : ℚ), (a : ℚ)]
    (by intro i; fin_cases i <;> simpa) ![k, -l]
    (fun h ↦ hkl (by rw [← hprod, h, Rat.cast_one]))
  have hsup : ((univ.sup fun j ↦ (![k, -l] j).natAbs : ℕ) : ℝ) = max |(k : ℝ)| |(l : ℝ)| := by
    have : (univ.sup fun j ↦ (![k, -l] j).natAbs) = max k.natAbs l.natAbs := by
      rw [Fin.univ_succ]
      simp [Finset.sup_insert]
    rw [this, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  rwa [hprod, hsup] at key

/-! ### Units -/

section Units

open NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

/-- `|log σx| ≤ D h(x) + π`. -/
lemma norm_log_le (σ : K →+* ℂ) (x : K) : ‖Complex.log (σ x)‖ ≤ logHeight₁ x + 4 := by
  have h1 := log_norm_le_logHeight₁ σ x
  have h2 := neg_logHeight₁_le_log_norm σ x
  have h3 := Complex.norm_le_abs_re_add_abs_im (Complex.log (σ x))
  rw [Complex.log_re, Complex.log_im] at h3
  have h4 := Complex.abs_arg_le_pi (σ x)
  have h5 : |log ‖σ x‖| ≤ logHeight₁ x := abs_le.mpr ⟨h2, h1⟩
  have := pi_lt_d2
  linarith

/-- **The lower bound behind the unit equation.** Let `u_1, …, u_r` be units and `α, β ≠ 0`. There is `C ≥ 0` such that
`|σ(γ ζ ∏ u_j^{e_j}) − 1| ≥ (e · max(1, max |e_j|))^{−C}` for all embeddings `σ`, all `γ ∈ {α, β}`, all roots of unity `ζ` and all
integers `e_j`, unless `γ ζ ∏ u_j^{e_j} = 1`. The constant is given in the proof. -/
theorem unit_lower_bound {r : ℕ} (u : Fin r → (𝓞 K)ˣ) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ σ : K →+* ℂ, ∀ γ ∈ ({α, β} : Set K), ∀ ζ ∈ torsion K, ∀ e : Fin r → ℤ,
      σ (γ * ζ * ∏ j, (u j : K) ^ e j) ≠ 1 →
        (Real.exp 1 * max 1 ((Finset.univ.sup fun j ↦ (e j).natAbs : ℕ) : ℝ)) ^ (-C) ≤
          ‖σ (γ * ζ * ∏ j, (u j : K) ^ e j) - 1‖ := by
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  set n : ℕ := r + 1 with hn
  set A : Fin n → ℝ := Fin.cons (max (logHeight₁ α) (logHeight₁ β) + 4)
    (fun j : Fin r ↦ logHeight₁ (u j : K) + 4) with hA
  have hA4 : ∀ i, 4 ≤ A i := by
    refine Fin.cases ?_ fun j ↦ ?_
    · simp only [hA, Fin.cons_zero]
      have := (zero_le_logHeight₁ α).trans (le_max_left _ (logHeight₁ β))
      linarith
    · simp only [hA, Fin.cons_succ]
      have := zero_le_logHeight₁ (u j : K)
      linarith
  have hP0 : 0 ≤ ∏ i, A i := prod_nonneg fun i _ ↦ by linarith [hA4 i]
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hLD : 0 ≤ 1 + log D := by have := log_nonneg hD1; linarith
  have hLn : 0 ≤ 1 + log (n : ℝ) := by have := log_nonneg hn1; linarith
  have hCn : 0 ≤ C n := by unfold C; positivity
  set c : ℝ := C n * D ^ 2 * (1 + log D) * (1 + log n) * ∏ i, A i with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, hc0, fun σ γ hγ ζ hζ e hne ↦ ?_⟩
  set B : ℝ := max 1 ((Finset.univ.sup fun j ↦ (e j).natAbs : ℕ) : ℝ) with hB
  have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hγ0 : γ ≠ 0 := by
    rcases hγ with rfl | h
    · exact hα
    · rw [Set.mem_singleton_iff.mp h]; exact hβ
  have hζ0 : ((ζ : 𝓞 K) : K) ≠ 0 := coe_ne_zero ζ
  have hζh : logHeight₁ ((ζ : 𝓞 K) : K) = 0 := by
    obtain ⟨m, hm, hζm⟩ := (isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hζ))
    refine StatementCheck.logHeight₁_root_of_unity _ hm ?_
    have := congrArg (fun x : (𝓞 K)ˣ ↦ ((x : 𝓞 K) : K)) hζm
    simpa using this
  have hγh : logHeight₁ (γ * ((ζ : 𝓞 K) : K)) ≤ max (logHeight₁ α) (logHeight₁ β) := by
    have h1 := logHeight₁_mul_le γ ((ζ : 𝓞 K) : K)
    rw [hζh, add_zero] at h1
    refine h1.trans ?_
    rcases hγ with rfl | h
    · exact le_max_left _ _
    · rw [Set.mem_singleton_iff.mp h]; exact le_max_right _ _
  set a : Fin n → K := Fin.cons (γ * ((ζ : 𝓞 K) : K)) (fun j : Fin r ↦ (u j : K)) with ha
  set b : Fin n → ℤ := Fin.cons 1 e with hb
  have hprod : ∏ i, a i ^ b i = γ * ((ζ : 𝓞 K) : K) * ∏ j, (u j : K) ^ e j := by
    rw [Fin.prod_univ_succ]
    simp [ha, hb]
  have key := matveev σ (n := n) (by omega) a
    (by
      refine Fin.cases ?_ fun j ↦ ?_
      · simpa only [ha, Fin.cons_zero] using mul_ne_zero hγ0 hζ0
      · simp only [ha, Fin.cons_succ]
        exact coe_ne_zero (u j))
    b A
    (by
      refine Fin.cases ?_ fun j ↦ ?_
      · have := norm_log_le σ (γ * ((ζ : 𝓞 K) : K))
        have h4 := hA4 0
        simp only [ha, hA, Fin.cons_zero] at this h4 ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      · have := norm_log_le σ (u j : K)
        have h4 := hA4 j.succ
        simp only [ha, hA, Fin.cons_succ] at this h4 ⊢
        exact ⟨by linarith, by linarith, by linarith⟩)
    B
    (by
      refine Fin.cases ?_ fun j ↦ ?_
      · simpa only [hb, Fin.cons_zero, Int.cast_one, abs_one] using hB1
      · simp only [hb, Fin.cons_succ]
        exact (abs_le_sup_natAbs e j).trans (le_max_right _ _))
    (by
      rw [hprod]
      intro h
      exact hne (by rw [h, map_one]))
  simp only at key
  rw [hprod, ← hD] at key
  have hlB : 0 ≤ log B := log_nonneg hB1
  have hnB : 1 + log (n * B) ≤ (1 + log n) * (1 + log B) := by
    rw [log_mul (by linarith) (by linarith)]
    nlinarith [log_nonneg hn1]
  have hcmp : C n * D ^ 2 * (1 + log D) * (1 + log (n * B)) * ∏ i, A i ≤ c * (1 + log B) := by
    calc C n * D ^ 2 * (1 + log D) * (1 + log (n * B)) * ∏ i, A i
        ≤ C n * D ^ 2 * (1 + log D) * ((1 + log n) * (1 + log B)) * ∏ i, A i := by gcongr
      _ = c * (1 + log B) := by rw [hc]; ring
  have hpos : 0 < ‖σ (γ * ((ζ : 𝓞 K) : K) * ∏ j, (u j : K) ^ e j) - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [rpow_def_of_pos (by positivity), log_exp_one_mul (by linarith), ← exp_log hpos]
  refine exp_le_exp.mpr ?_
  linarith

end Units

/-! ### A rational estimate for the constant -/

/-- A rational upper bound for both constants of Corollary 2.3 (Tau Ceti roadmap, `ED2.matveevConstantUpper`). -/
def matveevConstantUpper (n D : ℕ) (A : Fin n → ℚ) (s L : ℚ) : ℚ :=
  let e : ℚ := 27182818286 / 10 ^ 10
  max (min (e * n / 2 * 30 ^ (n + 3) * (n : ℚ) ^ 3 * s) (2 ^ (6 * n + 20)))
      (min ((e * n / 2) ^ 2 / 2 * 30 ^ (n + 3) * (n : ℚ) ^ 3 * s)
        (2 ^ (6 * n + 20))) * D ^ 2 * (1 + L) * ∏ i, A i

lemma C1min_le_upper {n χ : ℕ} (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) (s : ℚ) (hs : 0 ≤ s)
    (hsq : (n : ℚ) ≤ s ^ 2) :
    C1min n χ ≤ ((max (min (27182818286 / 10 ^ 10 * n / 2 * 30 ^ (n + 3) * (n : ℚ) ^ 3 * s)
      (2 ^ (6 * n + 20))) (min ((27182818286 / 10 ^ 10 * n / 2) ^ 2 / 2 * 30 ^ (n + 3) *
        (n : ℚ) ^ 3 * s) (2 ^ (6 * n + 20))) : ℚ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : exp 1 ≤ 27182818286 / 10 ^ 10 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hroot : √(n : ℝ) ≤ s := by
    rw [sqrt_le_left hs']
    exact_mod_cast hsq
  have h35 : (n : ℝ) ^ (3.5 : ℝ) ≤ (n : ℝ) ^ 3 * s := by
    rw [show (3.5 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, rpow_add hn0, rpow_natCast,
      ← sqrt_eq_rpow]
    gcongr
  have he0 := exp_pos 1
  push_cast
  rcases hχ with rfl | rfl
  · refine le_trans (min_le_min ?_ le_rfl) (le_max_left _ _)
    rw [C1, Nat.cast_one, pow_one, div_one, one_mul]
    calc exp 1 * n / 2 * 30 ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ)
        ≤ 27182818286 / 10 ^ 10 * n / 2 * 30 ^ (n + 3) * ((n : ℝ) ^ 3 * s) := by gcongr
      _ = _ := by ring
  · refine le_trans (min_le_min ?_ le_rfl) (le_max_right _ _)
    rw [C1]
    push_cast
    calc 1 / 2 * (exp 1 * n / 2) ^ 2 * 30 ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ)
        ≤ 1 / 2 * (27182818286 / 10 ^ 10 * n / 2) ^ 2 * 30 ^ (n + 3) * ((n : ℝ) ^ 3 * s) := by
          gcongr
      _ = _ := by ring

/-- **Matveev's bound with a rational constant** (Tau Ceti roadmap, `ED2.matveev_lower_bound`; the statement is theirs). -/
theorem matveev_lower_bound_rat_const {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
    (hdegree : Module.finrank ℚ K ≤ D) (α : Fin n → Kˣ) (logs : Fin n → ℂ)
    (hlogs : ∀ i, logs i ≠ 0 ∧ Complex.exp (logs i) = σ (α i))
    (A : Fin n → ℚ) (s L c : ℚ) (hs : 0 ≤ s) (hsq : (n : ℚ) ≤ s ^ 2)
    (hL : Real.log D ≤ (L : ℝ)) (hA : ∀ i, (16 / 100 : ℚ) ≤ A i)
    (hheight : ∀ i, (D : ℝ) * NumberField.absLogHeight₁ (α i : K) ≤ (A i : ℝ))
    (hnorm : ∀ i, ‖logs i‖ ≤ (A i : ℝ))
    (hc : matveevConstantUpper n D A s L ≤ c)
    (b : Fin n → ℤ) (hne : ∑ i, b i • logs i ≠ 0) :
    -(c : ℝ) * (1 + Real.log ((Finset.univ.sup (fun i => (b i).natAbs) : ℕ) : ℝ)) <
      Real.log ‖∑ i, b i • logs i‖ := by
  have _ := hD
  have hsm : ∑ i, b i • logs i = ∑ i, (b i : ℂ) * logs i :=
    sum_congr rfl fun i _ ↦ zsmul_eq_mul _ _
  rw [hsm] at hne ⊢
  have hA' : ∀ i, (0.16 : ℝ) ≤ A i := fun i ↦ by
    have : ((16 / 100 : ℚ) : ℝ) ≤ A i := by exact_mod_cast hA i
    norm_num at this ⊢
    linarith
  have hA0 : ∀ i, (0 : ℝ) ≤ A i := fun i ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA' i)
  have hK1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hKD : (Module.finrank ℚ K : ℝ) ≤ D := by exact_mod_cast hdegree
  have key := matveev_additive_of_le σ (fun i ↦ (α i : K)) logs (fun i ↦ (hlogs i).2) b
    (fun i ↦ (A i : ℝ))
    (fun i ↦ ⟨by
      have h0 := zero_le_logHeight₁ (α i : K)
      rw [StatementCheck.logHeight₁_eq_finrank_mul] at h0 ⊢
      have h1 : 0 ≤ absLogHeight₁ (α i : K) := by
        by_contra h
        push Not at h
        nlinarith
      exact (mul_le_mul_of_nonneg_right hKD h1).trans (hheight i), hnorm i, hA' i⟩)
    ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) (fun i ↦ abs_le_sup_natAbs b i) hne
  set B : ℝ := ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) with hBdef
  obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by simp [h])
  have hB1 : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (abs_le_sup_natAbs b i₀)
  have hlB : 0 ≤ 1 + log B := by have := log_nonneg hB1; linarith
  rw [Fintype.card_fin, log_exp_one_mul (by linarith : (0 : ℝ) < Module.finrank ℚ K),
    log_exp_one_mul (by linarith : (0 : ℝ) < B)] at key
  refine lt_of_le_of_lt ?_ key
  have hU := C1min_le_upper hn (chi_eq_one_or_two σ) s hs hsq
  have hC0 : 0 ≤ C1min n (chi σ) :=
    le_trans (by positivity) (C1min_ge hn (chi_eq_one_or_two σ))
  have hlK : 0 ≤ log (Module.finrank ℚ K : ℝ) := log_nonneg hK1
  have hlD : log (Module.finrank ℚ K : ℝ) ≤ L := (log_le_log (by linarith) hKD).trans hL
  have hP : 0 ≤ ∏ i, (A i : ℝ) := prod_nonneg fun i _ ↦ hA0 i
  have hcR : ((matveevConstantUpper n D A s L : ℚ) : ℝ) ≤ c := by exact_mod_cast hc
  have hmain : C1min n (chi σ) * (Module.finrank ℚ K : ℝ) ^ 2 *
      (1 + log (Module.finrank ℚ K : ℝ)) * ∏ i, (A i : ℝ) ≤ c := by
    refine le_trans ?_ hcR
    have hexp : ((matveevConstantUpper n D A s L : ℚ) : ℝ) =
        ((max (min (27182818286 / 10 ^ 10 * n / 2 * 30 ^ (n + 3) * (n : ℚ) ^ 3 * s)
          (2 ^ (6 * n + 20))) (min ((27182818286 / 10 ^ 10 * n / 2) ^ 2 / 2 * 30 ^ (n + 3) *
          (n : ℚ) ^ 3 * s) (2 ^ (6 * n + 20))) : ℚ) : ℝ) * (D : ℝ) ^ 2 * (1 + L) *
          ∏ i, (A i : ℝ) := by
      rw [matveevConstantUpper]
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
        Rat.cast_prod]
    rw [hexp]
    gcongr
  nlinarith

end Matveev
