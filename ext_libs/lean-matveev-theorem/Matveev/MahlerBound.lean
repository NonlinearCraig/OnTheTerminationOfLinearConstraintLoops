module

public import Matveev.SmallDegree
public import Matveev.HeightBaseChange
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic.NormNum.Prime
set_option linter.unusedVariables false

/-!
# A lower bound for one logarithm ([M] (5.3))

Proves `one_le_mul_max`, the statement of `matveev_53` (`Matveev/Cited/MatveevProp52.lean`):
`max{D h(x), |ℓ|} ≥ 1/(1.5 D ln(eD))` for a nonzero logarithm `ℓ` of `σ x`.

* If `x` is a root of unity of order `N`, then `|ℓ| ≥ 2π/N`, and `N ≤ 2 φ(N)(1 + ln φ(N))`
  (`le_totient_mul`), with `φ(N) ≤ D`.
* If `x` is not an algebraic integer, `D h(x) ≥ ln 2`. The same holds in degree `1`.
* In degree `2, 3, 4`: `SmallDegree.pow_eq_one_of_small`.
* In degree `d ≥ 5`: the determinant inequality `MahlerDet.discr_sq_mul_le` for a prime
  `d + 1 < p ≤ 2d + 2` (Bertrand; `p = 11` for `d = 5, 6`), with Minkowski's bound for the discriminant
  and Stirling's formula (`analytic`).

The proof does not use the weight `|ℓ|` except for the roots of unity: for the other `x` the bound holds
for `D h(x)` alone. [M] takes (5.3) from E. M. Matveev, *On algebraic numbers of small logarithmic
height* (1996), which was not available.
-/

@[expose] public section

open NumberField Module Finset Height

namespace Matveev.MahlerBound

/-- The bound `1/(1.5 d (1 + ln d))`. -/
noncomputable def need (d : ℕ) : ℝ := 1 / (1.5 * d * (1 + Real.log d))

section RootsOfUnity

/-- For a finite set `S` of integers `≥ 2`: `∏ p ≤ (|S| + 1) ∏ (p − 1)` and `2^{|S|} ≤ 2 ∏ (p − 1)`. -/
lemma prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) ∧ 2 ^ S.card ≤ 2 * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    obtain ⟨h1, h2⟩ := ih fun p hp ↦ hS p (mem_insert_of_mem hp)
    have hmem : m ∉ s := fun h ↦ lt_irrefl _ (hm m h)
    have hm2 := hS m (mem_insert_self m s)
    have hcard : s.card + 2 ≤ m := by
      have hsub : s ⊆ Ico 2 m := fun p hp ↦ mem_Ico.mpr ⟨hS p (mem_insert_of_mem hp), hm p hp⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    rw [prod_insert hmem, prod_insert hmem, card_insert_of_notMem hmem]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    constructor
    · calc (k + 1) * ∏ p ∈ s, p ≤ (k + 1) * ((s.card + 1) * ∏ p ∈ s, (p - 1)) := by gcongr
        _ = ((k + 1) * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
        _ ≤ ((s.card + 1 + 1) * k) * ∏ p ∈ s, (p - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = _ := by ring
    · rcases Nat.eq_zero_or_pos s.card with h0 | h0
      · rw [card_eq_zero] at h0
        subst h0
        simp
        omega
      · have hk : 2 ≤ k := by omega
        calc 2 ^ (s.card + 1) = 2 * 2 ^ s.card := by rw [pow_succ, mul_comm]
          _ ≤ k * (2 * ∏ p ∈ s, (p - 1)) := Nat.mul_le_mul hk h2
          _ = _ := by ring

/-- `N ≤ 2 φ(N) (1 + ln φ(N))`. -/
lemma le_totient_mul (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ≤ 2 * N.totient * (1 + Real.log N.totient) := by
  obtain ⟨h1, h2⟩ := prod_le N.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have h3 := Nat.totient_mul_prod_primeFactors N
  set A := ∏ p ∈ N.primeFactors, p with hA
  set B := ∏ p ∈ N.primeFactors, (p - 1) with hB
  set w := N.primeFactors.card with hw
  have hA0 : 0 < A := prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hB0 : 0 < B := prod_pos fun p hp ↦ by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hAN : A ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  -- `B ≤ φ(N)` and `N ≤ φ(N)(w + 1)`
  have hBφ : B ≤ N.totient := by
    have : A * B ≤ A * N.totient := by
      calc A * B ≤ N * B := Nat.mul_le_mul_right _ hAN
        _ = N.totient * A := h3.symm
        _ = A * N.totient := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left this hA0
  have hNw : N ≤ N.totient * (w + 1) := by
    have : N * B ≤ N.totient * (w + 1) * B := by
      calc N * B = N.totient * A := h3.symm
        _ ≤ N.totient * ((w + 1) * B) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hB0
  have hφ0 : 0 < N.totient := Nat.totient_pos.mpr hN
  have hφR : (0 : ℝ) < N.totient := by exact_mod_cast hφ0
  have h4 : 2 ^ w ≤ 2 * N.totient := h2.trans (Nat.mul_le_mul_left _ hBφ)
  have h5 : (w : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log N.totient := by
    have h6 : (2 : ℝ) ^ w ≤ 2 * N.totient := by exact_mod_cast h4
    have h7 := Real.log_le_log (by positivity) h6
    rwa [Real.log_pow, Real.log_mul (by norm_num) hφR.ne'] at h7
  have hl2 := Real.log_two_gt_d9
  have hlφ : 0 ≤ Real.log N.totient := Real.log_natCast_nonneg _
  have h8 : (w : ℝ) ≤ 1 + 2 * Real.log N.totient := by
    by_contra! hcon
    have : (1 + 2 * Real.log N.totient) * Real.log 2 < w * Real.log 2 :=
      mul_lt_mul_of_pos_right hcon (by linarith)
    nlinarith
  have h9 : (N : ℝ) ≤ N.totient * (w + 1) := by exact_mod_cast hNw
  calc (N : ℝ) ≤ N.totient * (w + 1) := h9
    _ ≤ N.totient * (2 + 2 * Real.log N.totient) :=
        mul_le_mul_of_nonneg_left (by linarith) hφR.le
    _ = _ := by ring

variable {K : Type*} [Field K] [NumberField K]

/-- The bound for roots of unity: `|ℓ| ≥ π/(D (1 + ln D))`. -/
lemma pi_le_of_root_of_unity (σ : K →+* ℂ) (x : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0)
    {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    Real.pi ≤ finrank ℚ K * (1 + Real.log (finrank ℚ K)) * ‖ℓ‖ := by
  set N := orderOf x with hN
  have hN0 : 0 < N := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hx⟩)
  have hprim : IsPrimitiveRoot x N := IsPrimitiveRoot.orderOf x
  have hφ : N.totient ≤ finrank ℚ K := by
    have h2 : (minpoly ℚ x).natDegree ≤ finrank ℚ K := minpoly.natDegree_le x
    rwa [← Polynomial.cyclotomic_eq_minpoly_rat hprim hN0, Polynomial.natDegree_cyclotomic] at h2
  -- `N ℓ ∈ 2πi ℤ ∖ 0`
  have h1 : Complex.exp (N * ℓ) = 1 := by
    rw [Complex.exp_natCast_mul, hℓ, ← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hk0 : k ≠ 0 := fun h ↦ by
    rw [h, Int.cast_zero, zero_mul] at hk
    rcases mul_eq_zero.mp hk with h' | h'
    · exact hN0.ne' (by exact_mod_cast h')
    · exact hℓ0 h'
  have h2 : (N : ℝ) * ‖ℓ‖ = |(k : ℝ)| * (2 * Real.pi) := by
    have := congrArg norm hk
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] at this
    simpa using this
  have h3 : 2 * Real.pi ≤ N * ‖ℓ‖ := by
    rw [h2]
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]
  -- the estimate
  have hD : (N.totient : ℝ) ≤ finrank ℚ K := by exact_mod_cast hφ
  have hφ0 : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hD0 : (0 : ℝ) < finrank ℚ K := hφ0.trans_le hD
  have hlog : Real.log N.totient ≤ Real.log (finrank ℚ K) := Real.log_le_log hφ0 hD
  have hlφ : 0 ≤ Real.log N.totient := Real.log_natCast_nonneg _
  have h4 : (N : ℝ) ≤ 2 * finrank ℚ K * (1 + Real.log (finrank ℚ K)) := by
    refine (le_totient_mul N hN0).trans ?_
    gcongr
  set Q : ℝ := finrank ℚ K * (1 + Real.log (finrank ℚ K)) with hQ
  have h5 : 2 * Real.pi ≤ 2 * Q * ‖ℓ‖ := by
    refine h3.trans ?_
    rw [hQ]
    have := mul_le_mul_of_nonneg_right h4 (norm_nonneg ℓ)
    linarith
  linarith

/-- The bound for roots of unity, in the form needed for (5.3). -/
lemma root_of_unity (σ : K →+* ℂ) (x : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : need (finrank ℚ K) ≤ ‖ℓ‖ := by
  have h5 := pi_le_of_root_of_unity σ x ℓ hℓ hℓ0 hn hx
  have hD0 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  have hl : 0 ≤ Real.log (finrank ℚ K : ℝ) := Real.log_natCast_nonneg _
  set Q : ℝ := finrank ℚ K * (1 + Real.log (finrank ℚ K)) with hQ
  have hQ0 : 0 < Q := mul_pos hD0 (by linarith)
  rw [need, div_le_iff₀ (by nlinarith)]
  have hpi := Real.pi_gt_three
  have h6 : ‖ℓ‖ * (1.5 * (finrank ℚ K : ℝ) * (1 + Real.log (finrank ℚ K))) = 1.5 * (Q * ‖ℓ‖) := by
    rw [hQ]; ring
  rw [h6]
  linarith

end RootsOfUnity

section Analytic

/-- `log n! ≤ 1 + ½ log n + n log n − n`. -/
lemma log_factorial_le {n : ℕ} (hn : 0 < n) :
    Real.log n.factorial ≤ 1 + Real.log n / 2 + n * Real.log n - n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  set n := m + 1 with hnd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [div_le_iff₀ hden] at h
  have h1 := Real.log_le_log (by exact_mod_cast n.factorial_pos) h
  have h2 : Real.exp 1 / √2 * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) =
      Real.exp 1 * (√n * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √(2 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt hnR.le, Real.log_pow,
    Real.log_div hnR.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  linarith

lemma log_pi_div : -0.94 ≤ Real.log (Real.pi / 8) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hpi := Real.pi_gt_d4
  have he := Real.exp_one_gt_d9
  have h1 : Real.exp (-0.94) ≤ 0.3926 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h2 : (Real.exp 0.94) ^ 50 = Real.exp 1 ^ 47 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      norm_num
    have h3 : ((0.3926 : ℝ)⁻¹) ^ 50 ≤ (Real.exp 0.94) ^ 50 := by
      rw [h2]
      calc ((0.3926 : ℝ)⁻¹) ^ 50 ≤ (2.7182818283 : ℝ) ^ 47 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) he.le _
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h3
  linarith

/-- The determinant inequality in logarithmic form. -/
lemma analytic {K : Type*} [Field K] [NumberField K] (x : 𝓞 K)
    (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → (x : K) ^ n ≠ 1) {p : ℕ} (hp : p.Prime) (hpd : finrank ℚ K + 1 < p) :
    finrank ℚ K * Real.log (p / finrank ℚ K) + 1.06 * finrank ℚ K - 2 - Real.log (finrank ℚ K) ≤
      (2 * finrank ℚ K - 1) * (p + 1) * Real.log (∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1) := by
  have h := MahlerDet.discr_sq_mul_le x hx hx0 hroot hp hpd
  set d := finrank ℚ K with hd
  set M := ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 with hM
  have hd0 : 0 < d := finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hM1 : 0 < M := prod_pos fun σ _ ↦ by positivity
  have hΔ0 : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  -- Minkowski
  have hmin : 2 * d * Real.log d + d * Real.log (Real.pi / 4) - 2 * Real.log d.factorial ≤
      Real.log |(discr K : ℝ)| := by
    have h1 : ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ (2 * InfinitePlace.nrComplexPlaces K) *
        (d.factorial : ℝ) ^ 2)) ≤ |(discr K : ℝ)| := by
      have := abs_discr_ge' K
      rw [← hd] at this
      refine this.trans_eq ?_
      push_cast
      rfl
    have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    have hpi := Real.pi_pos
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h2
    have hr : 2 * InfinitePlace.nrComplexPlaces K ≤ d := by
      have := InfinitePlace.card_add_two_mul_card_eq_rank K
      omega
    have hl4 : 0 ≤ Real.log (4 / Real.pi) :=
      Real.log_nonneg (by rw [le_div_iff₀ hpi]; linarith [Real.pi_le_four])
    have h3 : ((2 * InfinitePlace.nrComplexPlaces K : ℕ) : ℝ) * Real.log (4 / Real.pi) ≤
        d * Real.log (4 / Real.pi) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hl4
    have h4 : Real.log (Real.pi / 4) = -Real.log (4 / Real.pi) := by
      rw [← Real.log_inv, inv_div]
    rw [h4]
    push_cast at h2 h3 ⊢
    linarith
  -- the logarithm of the determinant inequality
  have h1 := Real.log_le_log (by positivity) h
  have h2d : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h1
  have hcast : ((2 * (2 * d - 1) * (p + 1) : ℕ) : ℝ) = 2 * ((2 * (d : ℝ) - 1) * (p + 1)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at h1
  have hl2d : Real.log ((2 * d : ℕ) : ℝ) = Real.log 2 + Real.log d := by
    push_cast
    exact Real.log_mul (by norm_num) hdR.ne'
  rw [hl2d] at h1
  push_cast at h1
  have hfac := log_factorial_le hd0
  have hpi8 := log_pi_div
  have hsplit : Real.log (Real.pi / 8) = Real.log (Real.pi / 4) - Real.log 2 := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring
  have hlpd : Real.log ((p : ℝ) / d) = Real.log p - Real.log d := Real.log_div hpR.ne' hdR.ne'
  rw [hsplit] at hpi8
  rw [hlpd]
  have h8 : (d : ℝ) * (-0.94) ≤ d * (Real.log (Real.pi / 4) - Real.log 2) :=
    mul_le_mul_of_nonneg_left hpi8 hdR.le
  nlinarith

/-- `log d ≥ a/b` from `e^a ≤ d^b`. -/
lemma le_log_of_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b) (h : (2.7182818286 : ℝ) ^ a ≤ x ^ b) :
    (a : ℝ) / b ≤ Real.log x := by
  have h1 : Real.exp 1 ^ a ≤ x ^ b :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le a).trans h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at h2
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  linarith

/-- `log d ≤ a/b` from `d^b ≤ e^a`. -/
lemma log_le_of_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b) (h : x ^ b ≤ (2.7182818283 : ℝ) ^ a) :
    Real.log x ≤ (a : ℝ) / b := by
  have h1 : x ^ b ≤ Real.exp 1 ^ a :=
    h.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le a)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at h2
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  linarith

/-- The numerical inequality for `d ≥ 7`. -/
lemma numeric {d p : ℝ} (hd : 7 ≤ d) (hp1 : d + 2 ≤ p) (hp2 : p ≤ 2 * d + 2) :
    (2 * d - 1) * (p + 1) * (1 / (1.5 * d * (1 + Real.log d))) ≤
      d * Real.log (p / d) + 1.06 * d - 2 - Real.log d := by
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  set u := Real.log d with hu
  have hu1 : 1.94 ≤ u := by
    have h1 : ((97 : ℕ) : ℝ) / (50 : ℕ) ≤ Real.log 7 :=
      le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log 7 ≤ u := Real.log_le_log (by norm_num) hd
    norm_num at h1 ⊢
    linarith
  have hu2 : u ≤ 0.95 + d / 7 := by
    have h1 : Real.log 7 ≤ ((195 : ℕ) : ℝ) / (100 : ℕ) :=
      log_le_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log (d / 7) ≤ d / 7 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hd0.ne' (by norm_num)] at h2
    norm_num at h1 ⊢
    linarith
  have hlog : d * (p - d) / p ≤ d * Real.log (p / d) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < p / d by positivity)
    rw [inv_div] at h1
    have h2 : d * (p - d) / p = d * (1 - d / p) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hd0.le
  set C := (2 * d - 1) * (p + 1) / (1.5 * d) with hC
  have hC1 : (2 * d - 1) * (p + 1) * (1 / (1.5 * d * (1 + u))) = C / (1 + u) := by
    rw [hC]
    have : (1 : ℝ) + u ≠ 0 := by linarith
    field_simp
  have hClow : 2.94 * (1 + u) ≤ C := by
    rw [hC, le_div_iff₀ (by positivity)]
    have : 2.94 * (1 + u) * (1.5 * d) ≤ 2.94 * (1.95 + d / 7) * (1.5 * d) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    nlinarith
  -- `C/(1+u) + u ≤ C/2.94 + 1.94`
  have hmono : C / (1 + u) + u ≤ C / 2.94 + 1.94 := by
    have h1u : 0 < 1 + u := by linarith
    rw [div_add' _ _ _ h1u.ne', div_le_iff₀ h1u]
    have h2 : 0 ≤ (u - 1.94) * (C / 2.94 - (1 + u)) := by
      refine mul_nonneg (by linarith) ?_
      rw [sub_nonneg, le_div_iff₀ (by norm_num)]
      linarith
    have h3 : (C / 2.94 + 1.94) * (1 + u) - (C + u * (1 + u)) = (u - 1.94) * (C / 2.94 - (1 + u)) := by
      ring
    linarith
  -- the polynomial inequality
  have hpoly : C / 2.94 ≤ d * (p - d) / p + 1.06 * d - 3.94 := by
    have h1 : C / 2.94 = (2 * d - 1) * (p + 1) / (4.41 * d) := by
      rw [hC]
      field_simp
      ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : (d * (p - d) / p + 1.06 * d - 3.94) * (4.41 * d) =
        ((d * (p - d) + (1.06 * d - 3.94) * p) * (4.41 * d)) / p := by
      field_simp
      ring
    rw [h2, le_div_iff₀ hp0]
    have h3 : 0 ≤ (2 * d - 1) * ((p - d - 2) * (2 * d + 2 - p)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have h4 : 0 ≤ (p - d - 2) * (d - 7) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ (p - d - 2) * (d - 7) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h6 : 0 ≤ (2 * d + 2 - p) * (d - 7) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ (2 * d + 2 - p) * (d - 7) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h8 : 0 ≤ (d - 7) ^ 3 := by
      have : 0 ≤ d - 7 := by linarith
      positivity
    nlinarith
  rw [hC1]
  linarith

end Analytic

section Generator

variable {K : Type*} [Field K] [NumberField K]

/-- The bound for an integral generator that is not a root of unity, for the Mahler measure. -/
lemma need_le_log_mahler (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → (x : K) ^ n ≠ 1) (hd2 : 2 ≤ finrank ℚ K) :
    need (finrank ℚ K) ≤ Real.log (∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1) := by
  set d := finrank ℚ K with hd
  set M := ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 with hM
  have hM0 : 0 < M := prod_pos fun σ _ ↦ by positivity
  by_contra! hcon
  -- small degrees
  have hexp : ∀ {r : ℝ}, 0 < r → need d ≤ Real.log r → M ≤ r := fun {r} hr h ↦ by
    have := (hcon.le.trans h)
    exact (Real.log_le_log_iff hM0 hr).mp this
  rcases lt_or_ge d 5 with hd5 | hd5
  · refine hroot 120 (by norm_num) (SmallDegree.pow_eq_one_of_small x hx hx0 ?_)
    obtain h | h : d = 2 ∨ (d = 3 ∨ d = 4) := by omega
    · left
      refine ⟨h, hexp (by norm_num) ?_⟩
      have h1 : ((13 : ℕ) : ℝ) / (66 : ℕ) ≤ Real.log 1.22 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      refine le_trans ?_ h1
      have hl := Real.log_two_gt_d9
      rw [need, h, div_le_div_iff₀ (by push_cast; linarith) (by norm_num)]
      push_cast
      linarith
    · right
      refine ⟨h, hexp (by norm_num) ?_⟩
      have h1 : ((1 : ℕ) : ℝ) / (9 : ℕ) ≤ Real.log 1.12 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      refine le_trans ?_ h1
      have hl : 1 ≤ Real.log (d : ℝ) := by
        have h3 : ((1 : ℕ) : ℝ) / (1 : ℕ) ≤ Real.log 3 :=
          le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
        have h4 : Real.log 3 ≤ Real.log (d : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ d))
        norm_num at h3
        linarith
      have hdR : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      rw [need, div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith
  · -- degree at least `5`
    have key : ∀ p : ℕ, p.Prime → d + 1 < p →
        (2 * (d : ℝ) - 1) * (p + 1) * need d ≤
          d * Real.log (p / d) + 1.06 * d - 2 - Real.log d → False := by
      intro p hp hpd h
      have h1 := analytic x hx hx0 hroot hp hpd
      rw [← hd, ← hM] at h1
      have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd5
      have hc : 0 < (2 * (d : ℝ) - 1) * (p + 1) := mul_pos (by linarith) (by positivity)
      have h2 := h.trans h1
      exact absurd (le_of_mul_le_mul_left h2 hc) (not_le.mpr hcon)
    obtain h | h | h : d = 5 ∨ d = 6 ∨ 7 ≤ d := by omega
    · refine key 11 (by norm_num) (by omega) ?_
      rw [need, h]
      have h1 : ((37 : ℕ) : ℝ) / (23 : ℕ) ≤ Real.log 5 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.log 5 ≤ ((161 : ℕ) : ℝ) / (100 : ℕ) :=
        log_le_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h3 : ((26 : ℕ) : ℝ) / (33 : ℕ) ≤ Real.log (11 / 5) :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      push_cast at h1 h2 h3 ⊢
      have h4 : (2 * 5 - 1) * (11 + 1) * (1 / (1.5 * 5 * (1 + Real.log 5))) ≤ (5.53 : ℝ) := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    · refine key 11 (by norm_num) (by omega) ?_
      rw [need, h]
      have h1 : ((179 : ℕ) : ℝ) / (100 : ℕ) ≤ Real.log 6 :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.log 6 ≤ ((18 : ℕ) : ℝ) / (10 : ℕ) :=
        log_le_of_pow (by norm_num) (by norm_num) (by norm_num)
      have h3 : ((6 : ℕ) : ℝ) / (10 : ℕ) ≤ Real.log (11 / 6) :=
        le_log_of_pow (by norm_num) (by norm_num) (by norm_num)
      push_cast at h1 h2 h3 ⊢
      have h4 : (2 * 6 - 1) * (11 + 1) * (1 / (1.5 * 6 * (1 + Real.log 6))) ≤ (5.3 : ℝ) := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (d + 1) (by omega)
      refine key p hp hp1 ?_
      rw [need]
      refine numeric (by exact_mod_cast h) ?_ ?_
      · exact_mod_cast (by omega : d + 2 ≤ p)
      · exact_mod_cast (by omega : p ≤ 2 * d + 2)

lemma need_le_log_two (d : ℕ) (hd : 0 < d) : need d ≤ Real.log 2 := by
  have hl := Real.log_two_gt_d9
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  rw [need, div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ d * (1 + Real.log d) := by nlinarith
  nlinarith

/-- The bound for a generator that is not a root of unity. -/
lemma need_le_logHeight_of_generator (x : K) (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n, 0 < n → x ^ n ≠ 1) : need (finrank ℚ K) ≤ logHeight₁ x := by
  have hd0 : 0 < finrank ℚ K := finrank_pos
  obtain ⟨n, hn, a, ha, hN⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  have hH := DiscHeight.mulHeight₁_eq_mul x hn ha hN
  set M := ∏ σ : K →+* ℂ, max ‖σ x‖ 1 with hM
  have hM1 : 1 ≤ M := one_le_prod₀ fun σ _ ↦ le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hlogH : logHeight₁ x = Real.log (mulHeight₁ x) := rfl
  have hbig : ∀ {r : ℝ}, 0 < r → r ≤ mulHeight₁ x → Real.log r ≤ logHeight₁ x := fun hr h ↦ by
    rw [hlogH]; exact Real.log_le_log hr h
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `x` is integral
    obtain rfl : n = 1 := by omega
    rw [Nat.cast_one, one_mul] at ha hH
    subst ha
    have ha0 : a ≠ 0 := fun h ↦ hx0 (by rw [h]; rfl)
    rcases Nat.lt_or_ge (finrank ℚ K) 2 with hd | hd
    · -- degree one
      have hd1 : finrank ℚ K = 1 := by omega
      refine (need_le_log_two _ hd0).trans (hbig (by norm_num) ?_)
      have hN : (Algebra.norm ℤ a).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr ha0)
      -- `a` is a rational integer
      obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ K q = (a : K) := by
        have h1 := Subalgebra.bot_eq_top_of_finrank_eq_one hd1
        have h2 : (a : K) ∈ (⊥ : Subalgebra ℚ K) := by rw [h1]; trivial
        exact Algebra.mem_bot.mp h2
      have hqint : IsIntegral ℤ q := by
        have h3 : IsIntegral ℤ (algebraMap ℚ K q) := by rw [hq]; exact a.isIntegral_coe
        exact isIntegral_algebraMap_iff.mp h3
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
      have hma : (a : K) = (m : K) := by
        rw [← hq, ← hm]
        simp
      have hm2 : 2 ≤ |m| := by
        by_contra! hcon
        have : m = 0 ∨ m = 1 ∨ m = -1 := by
          rw [abs_lt] at hcon
          omega
        rcases this with h | h | h
        · rw [h, Int.cast_zero] at hma
          exact hx0 hma
        · exact hroot 1 one_pos (by rw [hma, h]; simp)
        · exact hroot 2 two_pos (by rw [hma, h]; simp)
      have hnorm : ∀ σ : K →+* ℂ, max ‖σ (a : K)‖ 1 = ((|m| : ℤ) : ℝ) := fun σ ↦ by
        rw [hma, map_intCast, Complex.norm_intCast, ← Int.cast_abs]
        refine max_eq_left ?_
        exact_mod_cast (by omega : (1 : ℤ) ≤ |m|)
      rw [hH, hM]
      simp only [hnorm, prod_const, card_univ, Embeddings.card, hd1, pow_one]
      exact_mod_cast hm2
    · have h1 := need_le_log_mahler a hx ha0 hroot hd
      refine h1.trans (hbig hM0 ?_)
      exact hH.ge
  · -- `x` is not integral
    refine (need_le_log_two _ hd0).trans (hbig (by norm_num) ?_)
    rw [hH]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith

end Generator

section Final

variable {K : Type*} [Field K] [NumberField K]

/-- The bound for the height of a number that is not a root of unity. -/
theorem need_le_logHeight (x : K) (hx0 : x ≠ 0) (hroot : ∀ n, 0 < n → x ^ n ≠ 1) :
    need (finrank ℚ K) ≤ logHeight₁ x := by
  set E := IntermediateField.adjoin ℚ {x} with hE
  let y : E := IntermediateField.AdjoinSimple.gen ℚ x
  have hy : (y : K) = x := IntermediateField.AdjoinSimple.coe_gen ℚ x
  have hgen : IntermediateField.adjoin ℚ {y} = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top, hy]
  have hy0 : y ≠ 0 := fun h ↦ hx0 (by rw [← hy, h]; rfl)
  have h1 := need_le_logHeight_of_generator y hgen hy0 fun n hn h ↦ hroot n hn (by
    rw [← hy]
    have := congrArg Subtype.val h
    simpa using this)
  have h2 := HeightBaseChange.logHeight₁_ringHom' (algebraMap E K) y
  have h3 : algebraMap E K y = x := hy
  rw [h3] at h2
  set d := finrank ℚ E with hd
  set D := finrank ℚ K with hD
  have hd0 : 0 < d := finrank_pos
  have hdD : d ≤ D := by
    rw [hd, hD, ← finrank_mul_finrank ℚ E K]
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdDR : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have hDR : (0 : ℝ) < D := hdR.trans_le hdDR
  have hl : Real.log (d : ℝ) ≤ Real.log (D : ℝ) := Real.log_le_log hdR hdDR
  have hl0 : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  have hmono : need D ≤ need d := by
    rw [need, need]
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
  have hn0 : 0 ≤ need d := by rw [need]; positivity
  have hyh : need D ≤ logHeight₁ y := hmono.trans h1
  have hyh0 : 0 ≤ logHeight₁ y := hn0.trans h1
  have h4 : logHeight₁ x = D * logHeight₁ y / d := by
    rw [eq_div_iff hdR.ne']
    linarith
  rw [h4, le_div_iff₀ hdR]
  nlinarith

/-- **[M] (5.3)**. -/
theorem one_div_max_le (σ : K →+* ℂ) (x : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) :
    1 / max (logHeight₁ x) ‖ℓ‖ ≤ 1.5 * finrank ℚ K * Real.log (Real.exp 1 * finrank ℚ K) := by
  have hx0 : x ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hℓ
    exact Complex.exp_ne_zero _ hℓ
  have hD0 : 0 < finrank ℚ K := finrank_pos
  have hDR : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hD0
  have hl0 : 0 ≤ Real.log (finrank ℚ K : ℝ) := Real.log_natCast_nonneg _
  have hmain : need (finrank ℚ K) ≤ max (logHeight₁ x) ‖ℓ‖ := by
    by_cases hroot : ∃ n, 0 < n ∧ x ^ n = 1
    · obtain ⟨n, hn, hx⟩ := hroot
      exact (root_of_unity σ x ℓ hℓ hℓ0 hn hx).trans (le_max_right _ _)
    · push Not at hroot
      exact (need_le_logHeight x hx0 fun n hn ↦ hroot n hn).trans (le_max_left _ _)
  have hneed : 0 < need (finrank ℚ K) := by rw [need]; positivity
  have hlog : Real.log (Real.exp 1 * finrank ℚ K) = 1 + Real.log (finrank ℚ K : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hDR.ne', Real.log_exp]
  rw [hlog]
  calc 1 / max (logHeight₁ x) ‖ℓ‖ ≤ 1 / need (finrank ℚ K) := one_div_le_one_div_of_le hneed hmain
    _ = 1.5 * finrank ℚ K * (1 + Real.log (finrank ℚ K : ℝ)) := by rw [need, one_div_one_div]

end Final

end Matveev.MahlerBound
