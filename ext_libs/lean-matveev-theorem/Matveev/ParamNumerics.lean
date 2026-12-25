module

public import Matveev.Thm21Numerics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The numerical parameters of [M] §12

Blueprint M6c2c. The parameters of [M] §12 that depend only on `n` and `κ`:

* `η = e^{1+(n+0.53)/κ}` (`etaP`), `ξ = (8/n!)(n + 2.1)(2(n + 1))^{n+1}(½nη)^κ` (`xiP`);
* `ε₀ = 3n³/ξ`, `ε₁ = ξ₀(n)/(2ξ)`, `ε₂ = (4(n + 1)(2.25n + 1.5 ln n + 13))^{−1}`.

For `n ≥ 2` and `κ ∈ {1, 2}` we prove:

* the size claims of §12: `ξ ≥ 10⁵`, `ε₀ ≤ 3·10⁻⁴`, `ε₁ ≤ 10⁻⁴` (that is, `2ξ/ξ₀(n) ≥ 10⁴`),
  `ε₂ ≤ 5·10⁻³`. [M]'s `2ξ/ξ₀(n) > 1.3·10⁴` fails slightly at `n = 2`, `κ = 1` (it is
  `≈ 1.26·10⁴`); `10⁴` holds for all `n`;
* the decay `(n + 1)(n + 3) ε₀ ≤ 0.004` and `n(n + 1)(n + 3) ε₁ ≤ 0.012`;
* **(12.1)** (`eq121a`, `eq121b`). [M] checks them "for small `n` directly, for large `n`
  asymptotically"; here they are proved for all `n ≥ 2`;
* `C(n) = 2^{n+2}(2n + 1 + 2κ)(n + 2)/(κ(n + 2.1)e^{0.53}) · ξ` (`Cn_mul_eq`), and the bound
  that the estimate of `Δ₂` in §18 needs (`delta2_numeric`):
  `2^{n+1}/κ · (1 + 2ε₂)(2n + 1 + 2nε₁ + κ/η + 2κ) ξ < C(n)`. With `G = C₀W₀ξDΩ` it says
  `(D/κ)2^{n+1}G(1 + 2ε₂)(…) < C(n)C₀W₀D²Ω`, so the negation of (2.3) suffices there (risk 2
  of the M6c0 audit).

The proofs go through the `κ`-free part `xiCore n = (8/n!)(n + 2.1)(2(n + 1))^{n+1}eⁿ` of `ξ`,
which grows by at least `2e²` at each step (`xiCore_succ`).
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- `η = e^{1 + (n + 0.53)/κ}` ([M] (10.3), §12). -/
noncomputable def etaP (n κ : ℕ) : ℝ := exp (1 + ((n : ℝ) + 0.53) / κ)

/-- `ξ = (8/n!)(n + 2.1)(2(n + 1))^{n+1}(½nη)^κ` ([M] §12). -/
noncomputable def xiP (n κ : ℕ) : ℝ :=
  8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * ((n : ℝ) + 1)) ^ (n + 1) *
    ((n : ℝ) / 2 * etaP n κ) ^ κ

/-- `ε₀ = 3n³/ξ` ([M] §12). -/
noncomputable def eps0 (n κ : ℕ) : ℝ := 3 * (n : ℝ) ^ 3 / xiP n κ

/-- `ε₁ = ξ₀(n)/(2ξ)` ([M] §12). -/
noncomputable def eps1 (n κ : ℕ) : ℝ := xi0 n κ / (2 * xiP n κ)

/-- `ε₂ = (4(n + 1)(2.25n + 1.5 ln n + 13))^{−1}` ([M] §12). -/
noncomputable def eps2 (n : ℕ) : ℝ := (4 * ((n : ℝ) + 1) * (2.25 * n + 1.5 * log n + 13))⁻¹

/-- The `κ`-free part of `ξ`: `(8/n!)(n + 2.1)(2(n + 1))^{n+1} eⁿ`. -/
noncomputable def xiCore (n : ℕ) : ℝ :=
  8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * ((n : ℝ) + 1)) ^ (n + 1) * exp n

lemma xiCore_pos (n : ℕ) : 0 < xiCore n := by unfold xiCore; positivity

lemma etaP_pos (n κ : ℕ) : 0 < etaP n κ := exp_pos _

lemma xiP_eq (n κ : ℕ) (hκ : κ ≠ 0) :
    xiP n κ = xiCore n * ((n : ℝ) / 2) ^ κ * exp (κ + 0.53) := by
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have h : etaP n κ ^ κ = exp n * exp (κ + 0.53) := by
    rw [etaP, ← exp_natCast_mul, ← exp_add]; congr 1; field_simp; ring
  rw [xiP, xiCore, mul_pow ((n : ℝ) / 2) (etaP n κ) κ, h]; ring

lemma xiP_pos (n κ : ℕ) (hn : 1 ≤ n) : 0 < xiP n κ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold xiP; have := etaP_pos n κ; positivity

/-- `2e² ξ̃(n) ≤ ξ̃(n + 1)`. -/
lemma xiCore_succ (n : ℕ) : 2 * exp 1 ^ 2 * xiCore n ≤ xiCore (n + 1) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfac0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1) with hq
  have hq1 := exp_one_le_pow_succ_div n
  rw [← hq] at hq1
  set X : ℝ := (2 * ((n : ℝ) + 1)) ^ (n + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : xiCore (n + 1) = 8 / (n.factorial : ℝ) * ((n : ℝ) + 3.1) * (2 * X) *
      q ^ (n + 2) * exp n * exp 1 := by
    have h4 : (2 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1) =
        2 * ((n : ℝ) + 1) * X * q ^ (n + 2) := by
      push_cast; rw [hX, hq, div_pow, mul_pow, mul_pow]; field_simp; ring
    rw [xiCore, h4, Nat.factorial_succ]
    push_cast
    rw [exp_add]
    field_simp
    ring
  rw [e1, xiCore, ← hX]
  calc 2 * exp 1 ^ 2 * (8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * X * exp n)
      = 8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * X) * exp 1 * exp n * exp 1 := by ring
    _ ≤ 8 / (n.factorial : ℝ) * ((n : ℝ) + 3.1) * (2 * X) * q ^ (n + 2) * exp n * exp 1 := by
        gcongr; linarith

/-- Anything that grows by at most `2e²` per step and starts below `ξ̃(2)` stays below `ξ̃`. -/
lemma le_xiCore {f : ℕ → ℝ} (h2 : f 2 ≤ xiCore 2)
    (hs : ∀ n, 2 ≤ n → f (n + 1) ≤ 2 * exp 1 ^ 2 * f n) {n : ℕ} (hn : 2 ≤ n) :
    f n ≤ xiCore n := by
  induction n, hn using Nat.le_induction with
  | base => exact h2
  | succ k hk ih =>
    calc f (k + 1) ≤ 2 * exp 1 ^ 2 * f k := hs k hk
      _ ≤ 2 * exp 1 ^ 2 * xiCore k := by gcongr
      _ ≤ xiCore (k + 1) := xiCore_succ k

lemma exp_one_sq_gt : (7.389 : ℝ) < exp 1 ^ 2 := by
  have := exp_one_gt_d9; nlinarith

lemma xiCore_two : 26000 ≤ xiCore 2 := by
  have h : exp ((2 : ℕ) : ℝ) = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [xiCore, h]
  have := exp_one_sq_gt
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  nlinarith

lemma two_exp_one_sq_ge : (14.7 : ℝ) ≤ 2 * exp 1 ^ 2 := by
  have := exp_one_sq_gt; linarith

lemma exp_053_le : exp 0.53 ≤ 1.77 := by
  have h := exp_bound_div_one_sub_of_interval (x := 0.1325) (by norm_num) (by norm_num)
  have e : exp 0.53 = exp 0.1325 ^ 4 := by rw [← exp_natCast_mul]; norm_num
  rw [e]
  calc exp 0.1325 ^ 4 ≤ (1 / (1 - 0.1325)) ^ 4 := by gcongr
    _ ≤ 1.77 := by norm_num

lemma exp_153_ge : 4.5 ≤ exp 1.53 := by
  have h := quadratic_le_exp_of_nonneg (x := 0.53) (by norm_num)
  have e : exp 1.53 = exp 1 * exp 0.53 := by rw [← exp_add]; norm_num
  rw [e]
  have := exp_one_gt_d9
  nlinarith

lemma exp_2265_ge : 9 ≤ exp 2.265 := by
  have h := add_one_le_exp (0.265 : ℝ)
  have e : exp 2.265 = exp 1 ^ 2 * exp 0.265 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  rw [e]
  have := exp_one_sq_gt
  nlinarith

/-- `η ≥ 9` for `n ≥ 2`. -/
lemma etaP_ge (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : 9 ≤ etaP n κ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine exp_2265_ge.trans (exp_le_exp.mpr ?_)
  rcases hκ with rfl | rfl <;> norm_num <;> linarith

/-- `ξ ≥ ξ̃(n) (n/2) e^{1.53}` for `n ≥ 2`. -/
lemma xiP_ge (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    xiCore n * ((n : ℝ) / 2) * 4.5 ≤ xiP n κ := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc := xiCore_pos n
  have hκe : 4.5 ≤ exp ((κ : ℝ) + 0.53) :=
    exp_153_ge.trans (exp_le_exp.mpr (by rcases hκ with rfl | rfl <;> norm_num))
  have hpow : (n : ℝ) / 2 ≤ ((n : ℝ) / 2) ^ κ := by
    rcases hκ with rfl | rfl
    · simp
    · nlinarith
  rw [xiP_eq n κ (by rcases hκ with rfl | rfl <;> norm_num)]
  gcongr

/-- `ξ ≥ 10⁵` ([M] §12: `ξ > 1.2·10⁵`). -/
lemma xiP_ge_1e5 (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : 100000 ≤ xiP n κ := by
  have h := xiP_ge n κ hn hκ
  have hc : xiCore 2 ≤ xiCore n := le_xiCore (f := fun _ ↦ xiCore 2) le_rfl
    (fun k _ ↦ le_mul_of_one_le_left (xiCore_pos 2).le (by have := two_exp_one_sq_ge; linarith)) hn
  have h2 := xiCore_two
  have hn' : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 26000 ≤ xiCore n * ((n : ℝ) / 2) := by nlinarith
  linarith

lemma eps1_eq (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ ≠ 0) :
    eps1 n κ = 3.1 ^ n * (2 ^ κ / κ) / (2 * xiCore n * exp (κ + 0.53)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have hc := (xiCore_pos n).ne'
  simp only [eps1, xiP_eq n κ hκ, xi0, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte,
    div_pow]
  field_simp

/-- `ε₁ ≤ 3.1ⁿ/(4.5 ξ̃(n))`. -/
lemma eps1_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    eps1 n κ ≤ 3.1 ^ n / (4.5 * xiCore n) := by
  have hc := xiCore_pos n
  have hκe : 4.5 ≤ exp ((κ : ℝ) + 0.53) :=
    exp_153_ge.trans (exp_le_exp.mpr (by rcases hκ with rfl | rfl <;> norm_num))
  have h2κ : (2 : ℝ) ^ κ / κ = 2 := by rcases hκ with rfl | rfl <;> norm_num
  rw [eps1_eq n κ hn (by rcases hκ with rfl | rfl <;> norm_num), h2κ]
  have e : (3.1 : ℝ) ^ n * 2 / (2 * xiCore n * exp (κ + 0.53)) =
      3.1 ^ n / (exp (κ + 0.53) * xiCore n) := by field_simp
  rw [e]
  gcongr

lemma eps0_pos (n κ : ℕ) (hn : 1 ≤ n) : 0 < eps0 n κ := by
  have := xiP_pos n κ hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold eps0; positivity

lemma eps1_pos (n κ : ℕ) (hn : 1 ≤ n) (hκ : κ = 1 ∨ κ = 2) : 0 < eps1 n κ := by
  have := xiP_pos n κ hn
  have := xi0_pos n κ hκ
  unfold eps1; positivity

lemma eps2_pos (n : ℕ) (hn : 1 ≤ n) : 0 < eps2 n := by
  have : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold eps2; positivity

/-- `(n + 1)(n + 3) ε₀ ≤ 0.004`. -/
lemma eps0_decay (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    ((n : ℝ) + 1) * (n + 3) * eps0 n κ ≤ 0.004 := by
  have hf : 334 * (n : ℝ) ^ 2 * (n + 1) * (n + 3) ≤ xiCore n := by
    refine le_xiCore (f := fun n ↦ 334 * (n : ℝ) ^ 2 * (n + 1) * (n + 3)) ?_ ?_ hn
    · have := xiCore_two; norm_num; linarith
    · intro k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 := two_exp_one_sq_ge
      push_cast
      have hp : 0 ≤ 334 * (k : ℝ) ^ 2 * (k + 1) * (k + 3) := by positivity
      have : 334 * ((k : ℝ) + 1) ^ 2 * (k + 1 + 1) * (k + 1 + 3) ≤
          14.7 * (334 * (k : ℝ) ^ 2 * (k + 1) * (k + 3)) := by nlinarith
      nlinarith
  have hx := xiP_ge n κ hn hκ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxp := xiP_pos n κ (by omega)
  rw [eps0, ← mul_div_assoc, div_le_iff₀ hxp]
  have : 0 ≤ (n : ℝ) := by linarith
  nlinarith

/-- `ε₀ ≤ 3·10⁻⁴` ([M] §12: `ε₀ < 2·10⁻⁴`, which is `1.99·10⁻⁴` at `n = 2`, `κ = 1`). -/
lemma eps0_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : eps0 n κ ≤ 0.0003 := by
  have h := eps0_decay n κ hn hκ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := eps0_pos n κ (by omega)
  have h15 : (15 : ℝ) ≤ ((n : ℝ) + 1) * (n + 3) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h15 h0.le]

/-- `n(n + 1)(n + 3) ε₁ ≤ 0.012`. -/
lemma eps1_decay (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    (n : ℝ) * (n + 1) * (n + 3) * eps1 n κ ≤ 0.012 := by
  have hf : 18.6 * (n : ℝ) * (n + 1) * (n + 3) * 3.1 ^ n ≤ xiCore n := by
    refine le_xiCore (f := fun n ↦ 18.6 * (n : ℝ) * (n + 1) * (n + 3) * 3.1 ^ n) ?_ ?_ hn
    · have := xiCore_two; norm_num; linarith
    · intro k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 := two_exp_one_sq_ge
      push_cast
      have h31 : (0 : ℝ) < 3.1 ^ k := by positivity
      have hp : 0 ≤ 18.6 * (k : ℝ) * (k + 1) * (k + 3) * 3.1 ^ k := by positivity
      have : 18.6 * ((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 3) * 3.1 ^ (k + 1) ≤
          14.7 * (18.6 * (k : ℝ) * (k + 1) * (k + 3) * 3.1 ^ k) := by
        rw [pow_succ]
        have hq : 3.1 * (((k : ℝ) + 2) * (k + 4)) ≤ 14.7 * ((k : ℝ) * (k + 3)) := by nlinarith
        have : 3.1 * (((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 3)) ≤
            14.7 * ((k : ℝ) * (k + 1) * (k + 3)) := by
          calc 3.1 * (((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 3))
              = ((k : ℝ) + 1) * (3.1 * (((k : ℝ) + 2) * (k + 4))) := by ring
            _ ≤ ((k : ℝ) + 1) * (14.7 * ((k : ℝ) * (k + 3))) := by gcongr
            _ = 14.7 * ((k : ℝ) * (k + 1) * (k + 3)) := by ring
        nlinarith
      nlinarith
  have he := eps1_le n κ hn hκ
  have hc := xiCore_pos n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ (n : ℝ) * (n + 1) * (n + 3) := by positivity
  calc (n : ℝ) * (n + 1) * (n + 3) * eps1 n κ ≤ (n : ℝ) * (n + 1) * (n + 3) *
        (3.1 ^ n / (4.5 * xiCore n)) := mul_le_mul_of_nonneg_left he hp
    _ ≤ 0.012 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

/-- `ε₁ ≤ 10⁻⁴`, that is `2ξ/ξ₀(n) ≥ 10⁴` ([M] §12). -/
lemma eps1_le_1e4 (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : eps1 n κ ≤ 0.0001 := by
  have hf : 2223 * (3.1 : ℝ) ^ n ≤ xiCore n := by
    refine le_xiCore (f := fun n ↦ 2223 * (3.1 : ℝ) ^ n) ?_ ?_ hn
    · have := xiCore_two; norm_num; linarith
    · intro k hk
      have h2 := two_exp_one_sq_ge
      have h31 : (0 : ℝ) < 3.1 ^ k := by positivity
      simp only [pow_succ]
      nlinarith
  have he := eps1_le n κ hn hκ
  have hc := xiCore_pos n
  calc eps1 n κ ≤ 3.1 ^ n / (4.5 * xiCore n) := he
    _ ≤ 0.0001 := by rw [div_le_iff₀ (by positivity)]; nlinarith

/-- `ε₂ ≤ 1/(4(n + 1)(2.25n + 13))`. -/
lemma eps2_le (n : ℕ) (hn : 1 ≤ n) :
    eps2 n ≤ (4 * ((n : ℝ) + 1) * (2.25 * n + 13))⁻¹ := by
  have : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold eps2
  gcongr
  linarith

/-- `(4n + 4) ε₂ ≤ 1/17.5` for `n ≥ 2`. -/
lemma eps2_mul_le (n : ℕ) (hn : 2 ≤ n) : (4 * (n : ℝ) + 4) * eps2 n ≤ 1 / 17.5 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := eps2_le n (by omega)
  have hp : 0 < 4 * ((n : ℝ) + 1) * (2.25 * n + 13) := by positivity
  calc (4 * (n : ℝ) + 4) * eps2 n ≤ (4 * (n : ℝ) + 4) * (4 * ((n : ℝ) + 1) * (2.25 * n + 13))⁻¹ :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / (2.25 * n + 13) := by field_simp
    _ ≤ 1 / 17.5 := by gcongr; linarith

/-- `ε₂ ≤ 5·10⁻³` ([M] §12). -/
lemma eps2_le_5e3 (n : ℕ) (hn : 2 ≤ n) : eps2 n ≤ 0.005 := by
  have h := eps2_mul_le n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := eps2_pos n (by omega)
  nlinarith

/-- The common core of (12.1a) and of the `Δ₂` estimate:
`e^{0.53}(n + 2.1)(1 + 2ε₂)(2n + 1 + 2κ + 2nε₁ + κ/η) < 2(n + 2)(2n + 1 + 2κ)`. -/
lemma key_numeric (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ) <
      2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_053_le
  have he0 := exp_pos 0.53
  have h2 := eps2_le_5e3 n hn
  have h20 := eps2_pos n (by omega)
  have h1 := eps1_decay n κ hn hκ
  have h10 := eps1_pos n κ (by omega) hκ
  have hη := etaP_ge n κ hn hκ
  have hηp := etaP_pos n κ
  have hκ1 : (1 : ℝ) ≤ κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκ2 : (κ : ℝ) ≤ 2 := by rcases hκ with rfl | rfl <;> norm_num
  -- `2nε₁ + κ/η ≤ 0.231 ≤ 0.033 (2n + 1 + 2κ)`
  have hne : 2 * (n : ℝ) * eps1 n κ ≤ 0.0016 := by
    have h15 : (15 : ℝ) ≤ ((n : ℝ) + 1) * (n + 3) := by nlinarith
    have : (n : ℝ) * eps1 n κ * 15 ≤ (n : ℝ) * (n + 1) * (n + 3) * eps1 n κ := by
      have h0 : (0 : ℝ) ≤ n * eps1 n κ := by positivity
      calc (n : ℝ) * eps1 n κ * 15 ≤ (n : ℝ) * eps1 n κ * (((n : ℝ) + 1) * (n + 3)) :=
            mul_le_mul_of_nonneg_left h15 h0
        _ = _ := by ring
    linarith
  have hkη : (κ : ℝ) / etaP n κ ≤ 2 / 9 := by
    rw [div_le_div_iff₀ hηp (by norm_num)]; nlinarith
  have hY : 2 * (n : ℝ) + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ ≤
      1.033 * (2 * n + 1 + 2 * κ) := by linarith
  have hY0 : 0 ≤ 2 * (n : ℝ) + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ := by positivity
  calc exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ)
      ≤ 1.77 * ((n : ℝ) + 2.1) * 1.01 * (1.033 * (2 * n + 1 + 2 * κ)) := by
        gcongr; linarith
    _ < 2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ) := by nlinarith

/-- **[M] (12.1), first inequality**:
`2(n + 2)((2n + 1)/κ + 2) > e^{0.53}(n + 2.1)((2n + 1)/κ + 2 + 1/η + nε₁)(1 + 2ε₂)`. -/
theorem eq121a (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    exp 0.53 * ((n : ℝ) + 2.1) * ((2 * n + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) *
        (1 + 2 * eps2 n) < 2 * ((n : ℝ) + 2) * ((2 * n + 1) / κ + 2) := by
  have h := key_numeric n κ hn hκ
  have hκ0 : (0 : ℝ) < κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκ2 : (κ : ℝ) ≤ 2 := by rcases hκ with rfl | rfl <;> norm_num
  have h10 := eps1_pos n κ (by omega) hκ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : κ * ((2 * (n : ℝ) + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) ≤
      2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ := by
    have : (κ : ℝ) * (n * eps1 n κ) ≤ 2 * (n * eps1 n κ) :=
      mul_le_mul_of_nonneg_right hκ2 (by positivity)
    have e : κ * ((2 * (n : ℝ) + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) =
        2 * n + 1 + 2 * κ + κ / etaP n κ + κ * (n * eps1 n κ) := by
      field_simp
    rw [e]; linarith
  have hr : κ * (2 * ((n : ℝ) + 2) * ((2 * n + 1) / κ + 2)) =
      2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ) := by field_simp
  have hp : 0 ≤ exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) := by
    have := eps2_pos n (by omega); positivity
  refine lt_of_mul_lt_mul_left ?_ hκ0.le
  rw [hr]
  calc (κ : ℝ) * (exp 0.53 * ((n : ℝ) + 2.1) *
          ((2 * n + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) * (1 + 2 * eps2 n))
      = exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
          (κ * ((2 * n + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ)) := by ring
    _ ≤ exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
          (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ) :=
        mul_le_mul_of_nonneg_left hm hp
    _ < _ := h

/-- `exp t ≤ 1 + 2t` for `0 ≤ t ≤ 1/2`. -/
lemma exp_le_one_add_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : exp t ≤ 1 + 2 * t := by
  have h := exp_bound_div_one_sub_of_interval h0 (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **[M] (12.1), second inequality**:
`n + 2.1 > (1 + 2ε₂)((1 + ε₀)(1 + nε₁))^{n+1}(n + 2 + 2nε₂ + 3nε₁)`. -/
theorem eq121b (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    (1 + 2 * eps2 n) * ((1 + eps0 n κ) * (1 + n * eps1 n κ)) ^ (n + 1) *
        ((n : ℝ) + 2 + 2 * n * eps2 n + 3 * n * eps1 n κ) < (n : ℝ) + 2.1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set e0 := eps0 n κ with he0
  set e1 := eps1 n κ with he1
  set e2 := eps2 n with he2
  have h00 : 0 < e0 := eps0_pos n κ (by omega)
  have h10 : 0 < e1 := eps1_pos n κ (by omega) hκ
  have h20 : 0 < e2 := eps2_pos n (by omega)
  have hd0 := eps0_decay n κ hn hκ
  have hd1 := eps1_decay n κ hn hκ
  have h2m := eps2_mul_le n hn
  have h25 := eps2_le_5e3 n hn
  -- `t = (n + 1)(ε₀ + nε₁)`, `t(n + 3) ≤ 0.016`
  set t := ((n : ℝ) + 1) * (e0 + n * e1) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht3 : t * ((n : ℝ) + 3) ≤ 0.016 := by
    have : t * ((n : ℝ) + 3) = ((n : ℝ) + 1) * (n + 3) * e0 + (n : ℝ) * (n + 1) * (n + 3) * e1 := by
      rw [ht]; ring
    linarith
  have ht1 : t ≤ 0.0032 := by nlinarith
  have hne1 : (n : ℝ) * e1 ≤ t / 3 := by
    have : (n : ℝ) * e1 * 3 ≤ (n : ℝ) * e1 * (n + 1) := by
      have : (0 : ℝ) ≤ n * e1 := by positivity
      nlinarith
    have : (n : ℝ) * e1 * ((n : ℝ) + 1) ≤ t := by rw [ht]; nlinarith
    linarith
  -- `((1 + ε₀)(1 + nε₁))^{n+1} ≤ 1 + 2t`
  have hQ : ((1 + e0) * (1 + n * e1)) ^ (n + 1) ≤ 1 + 2 * t := by
    have h1 : (1 + e0) * (1 + n * e1) ≤ exp (e0 + n * e1) := by
      rw [exp_add]
      have := add_one_le_exp e0
      have := add_one_le_exp ((n : ℝ) * e1)
      have : (0 : ℝ) ≤ n * e1 := by positivity
      gcongr <;> linarith
    calc ((1 + e0) * (1 + n * e1)) ^ (n + 1) ≤ exp (e0 + n * e1) ^ (n + 1) := by
          gcongr
      _ = exp t := by rw [← exp_natCast_mul, ht]; push_cast; ring_nf
      _ ≤ 1 + 2 * t := exp_le_one_add_two_mul ht0 (by linarith)
  -- `(1 + 2ε₂)(n + 2 + 2nε₂) ≤ n + 2.0575`
  have hP : (1 + 2 * e2) * ((n : ℝ) + 2 + 2 * n * e2) ≤ (n : ℝ) + 2.0575 := by
    have e : (1 + 2 * e2) * ((n : ℝ) + 2 + 2 * n * e2) =
        n + 2 + (4 * n + 4) * e2 + 4 * n * e2 ^ 2 := by ring
    have : 4 * (n : ℝ) * e2 ^ 2 ≤ (4 * n + 4) * e2 * 0.005 := by
      have : 4 * (n : ℝ) * e2 ≤ (4 * n + 4) * e2 := by nlinarith
      nlinarith
    rw [e]; nlinarith
  have hR : (1 + 2 * e2) * (3 * n * e1) ≤ 1.01 * t := by
    have : (0 : ℝ) ≤ n * e1 := by positivity
    nlinarith
  have hQ0 : 0 ≤ ((1 + e0) * (1 + n * e1)) ^ (n + 1) := by positivity
  calc (1 + 2 * e2) * ((1 + e0) * (1 + n * e1)) ^ (n + 1) * ((n : ℝ) + 2 + 2 * n * e2 + 3 * n * e1)
      = ((1 + e0) * (1 + n * e1)) ^ (n + 1) *
          ((1 + 2 * e2) * ((n : ℝ) + 2 + 2 * n * e2) + (1 + 2 * e2) * (3 * n * e1)) := by ring
    _ ≤ (1 + 2 * t) * ((n : ℝ) + 2.0575 + 1.01 * t) := by
        gcongr
    _ < (n : ℝ) + 2.1 := by nlinarith

/-- `C(n) κ (n + 2.1) e^{0.53} = 2^{n+2}(2n + 1 + 2κ)(n + 2) ξ`: [M]'s `C(n)` is `ξ` times the
factor that (12.1) compares. -/
lemma Cn_mul_eq (n κ : ℕ) (hκ : κ ≠ 0) :
    Cn n κ * (κ * ((n : ℝ) + 2.1) * exp 0.53) =
      2 ^ (n + 2) * (2 * n + 1 + 2 * κ) * (n + 2) * xiP n κ := by
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h4 : (4 * ((n : ℝ) + 1)) ^ (n + 1) = 2 ^ (n + 1) * (2 * ((n : ℝ) + 1)) ^ (n + 1) := by
    rw [← mul_pow]; ring
  have he : exp ((κ : ℝ) + 0.53) = exp 1 ^ κ * exp 0.53 := by
    rw [exp_add, ← exp_natCast_mul, mul_one]
  have hen : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_natCast_mul, mul_one]
  rw [xiP_eq n κ hκ, Cn, xiCore, h4, he, hen, mul_pow]
  field_simp
  ring

/-- **The `Δ₂` numerics of [M] §18** (risk 2 of the M6c0 audit):
`2^{n+1}/κ · (1 + 2ε₂)(2n + 1 + 2nε₁ + κ/η + 2κ) ξ < C(n)`. -/
theorem delta2_numeric (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    2 ^ (n + 1) / κ * ((1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * n * eps1 n κ + κ / etaP n κ + 2 * κ)) * xiP n κ < Cn n κ := by
  have hκ0 : (0 : ℝ) < κ := by rcases hκ with rfl | rfl <;> norm_num
  have h := key_numeric n κ hn hκ
  have hC := Cn_mul_eq n κ (by rcases hκ with rfl | rfl <;> norm_num)
  have hx := xiP_pos n κ (by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hF : 0 < κ * ((n : ℝ) + 2.1) * exp 0.53 := by positivity
  rw [← mul_lt_mul_iff_of_pos_right hF, hC]
  have e : 2 ^ (n + 1) / κ * ((1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * n * eps1 n κ + κ / etaP n κ + 2 * κ)) * xiP n κ *
          (κ * ((n : ℝ) + 2.1) * exp 0.53) =
      2 ^ (n + 1) * xiP n κ * (exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ)) := by
    field_simp; ring
  rw [e]
  have e2 : (2 : ℝ) ^ (n + 2) * (2 * n + 1 + 2 * κ) * (n + 2) * xiP n κ =
      2 ^ (n + 1) * xiP n κ * (2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ)) := by ring
  rw [e2]
  exact mul_lt_mul_of_pos_left h (by positivity)

end Matveev
