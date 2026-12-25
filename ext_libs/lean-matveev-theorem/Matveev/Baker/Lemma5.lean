module

public import Matveev.Baker.Lemma2
public import Matveev.ExpPoly

/-!
# Baker's Lemma 5: the derivatives of `φ = f_0` at `0` are tiny

Blueprint B5 (Baker, Ch. 2, Lemma 5). Write `φ(z) = Φ(z, …, z) = f_{0, 0}(z)`. After Lemma 4 at
`J = k²` (`k = 8n`, `h = t^k`), `φ` vanishes to order `> S = ⌊t^{2k}/2^{k²}⌋` at each of
`1, …, X = t^{k+k²}`. The Schwarz lemma with multiplicities on the disc of radius `t X` gives
`|φ(w)| ≤ e^{U} (2/(t−1))^{X S}` for `|w| ≤ X`, and Cauchy's estimate on the unit circle gives,
for `0 ≤ j ≤ t^{k²} = h^{8n}`,

`|φ^{(j)}(0)| ≤ exp(−t^{k²}) = exp(−h^{8n})`

(`lemma5`). The gain `X S log((t−1)/2) ≥ t^{3k+k²} log((t−1)/2)/2^{k²+1}` beats the size bound,
`log j!` and `t^{k²}`, which are all `O(t^{3k+k²−1})` (`lemma5_numerics`).
-/

@[expose] public section

open Real Filter Metric NumberField

namespace Matveev.Baker

/-- The constant in `lemma5_numerics`. -/
noncomputable def lemma5Const (N k : ℕ) (B : ℝ) : ℝ :=
  k ^ 2 + (N + 4) * (8 * B ^ 2 + (k + k ^ 2 + 1)) + 1 + 4 * (N + 1) * B ^ 2 + 1

/-- **The numerical heart of Lemma 5.** For `x ≥ 1`, `k ≥ 1`, `B ≥ 1`, `L = x^{2k−2}` and
`log P ≤ x^{3k}`, the sum of `log j!` (bounded by `k² x^{k²+1}`), the logarithmic size bound of
`f_0` on the disc of radius `x^{k+k²+1}`, and `x^{k²}` is at most `C x^{3k+k²−1}`. -/
lemma lemma5_numerics {N k : ℕ} (hk : 1 ≤ k) {x B L P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hL : L = x ^ (2 * k - 2)) (hP : log P ≤ x ^ (3 * k)) :
    (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) +
        (((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) + log P +
          2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1)) + x ^ (k ^ 2) ≤
      lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1) := by
  unfold lemma5Const
  set e := 3 * k + k ^ 2 - 1 with he
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hkk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hkk : (k : ℝ) + (k : ℝ) ^ 2 + 1 = ((k + k ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
  -- `Λ ≤ (8B² + k + k² + 1) x`
  have hΛ0 : 0 ≤ log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) :=
    log_nonneg (by nlinarith [hpow1 (k + k ^ 2 + 1), one_le_pow₀ hB (n := 2)])
  have hΛ : log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) ≤
      (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x := by
    rw [show 4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1)) = (8 * B ^ 2) * x ^ (k + k ^ 2 + 1) by ring,
      log_mul (by positivity) (by have := hpow1 (k + k ^ 2 + 1); positivity), log_pow, ← hkk]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : ((k : ℝ) + k ^ 2 + 1) * log x ≤ ((k : ℝ) + k ^ 2 + 1) * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (by positivity)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  -- the five terms
  have p1 : (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) ≤ (k : ℝ) ^ 2 * x ^ e :=
    mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : ((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1))) ≤
      ((N : ℝ) + 4) * (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x ^ e := by
    have hA : (N : ℝ) + 3 + 2 * 0 + L ≤ ((N : ℝ) + 4) * x ^ (2 * k - 2) := by
      have := hpow1 (2 * k - 2)
      rw [hL]; nlinarith
    calc ((N : ℝ) + 3 + 2 * 0 + L) * log (4 * B ^ 2 * (2 * x ^ (k + k ^ 2 + 1)))
        ≤ (((N : ℝ) + 4) * x ^ (2 * k - 2)) * ((8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 4) * (8 * B ^ 2 + ((k : ℝ) + k ^ 2 + 1)) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p3 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p4 : 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1) ≤
      4 * ((N : ℝ) + 1) * B ^ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    have h2 : x ^ (2 * k - 2) * x ^ (k + k ^ 2 + 1) = x ^ e := by
      rw [← pow_add]; congr 1; omega
    calc 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1)
        ≤ 2 * ((N : ℝ) + 1) * (2 * x ^ (2 * k - 2)) * B ^ 2 * x ^ (k + k ^ 2 + 1) := by gcongr
      _ = 4 * ((N : ℝ) + 1) * B ^ 2 * (x ^ (2 * k - 2) * x ^ (k + k ^ 2 + 1)) := by ring
      _ = _ := by rw [h2]
  have p5 : x ^ (k ^ 2) ≤ x ^ e := hmono _ _ (by omega)
  nlinarith

namespace Data

variable {N : ℕ} (D : Data N)

/-- **Baker's Lemma 5** (with `h = t^k`). Let `B ≥ 1` bound `|β_r|, |β₀|, |ℓ_r|`. For every
large enough `t`: if `|p(j)| ≤ exp(t^{3k})` on the box `[0, t^{2k−2}]^{N+2}` and `f_m` vanishes at
`1, …, t^{k+k²}` for all orders `≤ ⌊t^{2k}/2^{k²}⌋` (Lemma 4 at `J = k²`), then
`φ = f_{0,0}` satisfies `|φ^{(j)}(0)| ≤ exp(−t^{k²})` for all `0 ≤ j ≤ t^{k²}`. -/
theorem lemma5 {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      D.Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + k ^ 2))
        (t ^ (2 * k) / 2 ^ (k ^ 2)) →
      ∀ j ≤ t ^ (k ^ 2), ‖iteratedDeriv j (D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        0 0) 0‖ ≤ exp (-(t : ℝ) ^ (k ^ 2)) := by
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (k ^ 2 + 1) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 7 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 ^ (k ^ 2 + 1) * lemma5Const N k B ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hev4 : ∀ᶠ t : ℕ in atTop, 2 * exp 1 + 1 ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3, hev4] with t ht1 ht2 ht3 ht4
  intro p hp hvan j hj
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx7 : 7 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hkk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  -- the coefficient bound
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), ‖((p j : ℤ) : ℂ)‖ ≤ Pn := fun j hj' ↦ by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_floor (hp j hj')
  -- the parameters: `ρ = X = t^{k+k²}`, radius `R = t^{k+k²+1}`, multiplicity `S`
  set X : ℝ := 2 * x ^ (k + k ^ 2 + 1) with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) (k + k ^ 2 + 1) (by omega), hpow1 (k + k ^ 2 + 1)]
  have hTX : ((0 : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; push_cast; linarith [hpow1 (k + k ^ 2 + 1)]
  have hRX : x ^ (k + k ^ 2 + 1) ≤ X := by rw [hX]; linarith [hpow1 (k + k ^ 2 + 1)]
  set U : ℝ := ((N : ℝ) + 3 + 2 * ((0 : ℕ) : ℝ) + ((t ^ (2 * k - 2) : ℕ) : ℝ)) *
      log (4 * B ^ 2 * X) + log Pn +
    2 * ((N : ℝ) + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + k ^ 2 + 1) with hU
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (x ^ (k + k ^ 2 + 1)),
      ‖D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0 z‖ ≤ exp U := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact D.norm_f_box_le_exp hB hβ hβ₀ hℓ _ hPn0 hpP (T := 0) (by simp) (hpow1 _) hLX hTX hRX hz
  have hX1 : 1 ≤ X := by simpa using hTX
  have hU0 : 0 ≤ U := by
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (one_le_mul_of_one_le_of_one_le (by nlinarith [one_le_pow₀ hB (n := 2)])
        hX1)))
      (log_nonneg (by exact_mod_cast hPn1))) (by positivity)
  -- the Schwarz step, then Cauchy on the unit circle
  have hsch : ∀ w : ℂ, ‖w‖ ≤ x ^ (k + k ^ 2) →
      ‖D.f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0 w‖ ≤
        exp U * (2 * x ^ (k + k ^ 2) / (x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2))) ^
          (t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) := fun w hw ↦
    D.norm_f_le_of_vanishes hvan (s := t ^ (2 * k) / 2 ^ (k ^ 2)) (m₀ := 0) (m := 0) (by simp)
      (pow_pos hx0 _) (by push_cast; exact le_rfl)
      (by rw [show x ^ (k + k ^ 2 + 1) = x ^ (k + k ^ 2) * x from pow_succ _ _]
          nlinarith [pow_pos hx0 (k + k ^ 2)]) (one_le_exp hU0) hbound hw
  have hcauchy := norm_iteratedDeriv_le_of_differentiable
    (D.differentiable_f (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) 0 0) j (c := 0)
    zero_lt_one (fun z hz ↦ hsch z (by
      rw [mem_sphere, dist_zero_right] at hz; rw [hz]; exact hpow1 _))
  refine hcauchy.trans ?_
  rw [one_pow, div_one]
  -- `q = 2ρ/(R−ρ) = exp(−Lg)` with `Lg = log((x−1)/2) ≥ 1`
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg1 : 1 ≤ Lg := by
    have h := log_le_log (exp_pos 1) (by linarith : exp 1 ≤ (x - 1) / 2)
    rwa [log_exp] at h
  have hq : 2 * x ^ (k + k ^ 2) / (x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2)) = exp (-Lg) := by
    rw [exp_neg, hLg_def, exp_log (by linarith)]
    have : x ^ (k + k ^ 2 + 1) - x ^ (k + k ^ 2) = x ^ (k + k ^ 2) * (x - 1) := by ring
    rw [this]
    field_simp
  -- `j! ≤ exp(k² x^{k²+1})`
  have hfact : (j.factorial : ℝ) ≤ exp ((k : ℝ) ^ 2 * x ^ (k ^ 2 + 1)) := by
    have h1 : j.factorial ≤ (t ^ (k ^ 2)) ^ (t ^ (k ^ 2)) :=
      (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hj _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hj))
    have h1' : (j.factorial : ℝ) ≤ (x ^ (k ^ 2)) ^ (t ^ (k ^ 2)) := by
      rw [hx_def]; exact_mod_cast h1
    refine h1'.trans ?_
    rw [← exp_log (by positivity : (0 : ℝ) < (x ^ (k ^ 2)) ^ (t ^ (k ^ 2))), exp_le_exp, log_pow,
      log_pow]
    have h2 : ((t ^ (k ^ 2) : ℕ) : ℝ) = x ^ (k ^ 2) := by push_cast; rfl
    rw [h2]
    have h3 : log x ≤ x := log_le_self hx0.le
    calc x ^ (k ^ 2) * (((k ^ 2 : ℕ) : ℝ) * log x) ≤ x ^ (k ^ 2) * (((k ^ 2 : ℕ) : ℝ) * x) := by
          gcongr
      _ = (k : ℝ) ^ 2 * x ^ (k ^ 2 + 1) := by push_cast; ring
  -- the gain `n Lg`, with `n = t^{k+k²} S ≥ x^{3k+k²}/2^{k²+1}`
  have hs_lower : x ^ (2 * k) / 2 ^ (k ^ 2 + 1) ≤ ((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (k ^ 2)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (k ^ 2) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (k ^ 2) = 2 ^ (k ^ 2 + 1) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (k ^ 2) * (((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (k ^ 2) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (k ^ 2 + 1) = 2 * 2 ^ (k ^ 2) := by ring
    rw [this]
    nlinarith
  have hnum := lemma5_numerics (N := N) hk hx1 hB hLcast hlogP
  have hC0 : 0 ≤ lemma5Const N k B := by unfold lemma5Const; positivity
  have hgain : lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1) ≤
      ((t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2)) : ℕ) : ℝ) * Lg := by
    have hxe : x ^ (k + k ^ 2) * x ^ (2 * k) = x * x ^ (3 * k + k ^ 2 - 1) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hpe := pow_pos hx0 (3 * k + k ^ 2 - 1)
    calc lemma5Const N k B * x ^ (3 * k + k ^ 2 - 1)
        ≤ (x / 2 ^ (k ^ 2 + 1)) * x ^ (3 * k + k ^ 2 - 1) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = x ^ (k + k ^ 2) * (x ^ (2 * k) / 2 ^ (k ^ 2 + 1)) := by rw [mul_div_assoc', hxe]; ring
      _ ≤ x ^ (k + k ^ 2) * ((t ^ (2 * k) / 2 ^ (k ^ 2) : ℕ) : ℝ) := by gcongr
      _ = ((t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2)) : ℕ) : ℝ) := by
          rw [hx_def]; push_cast; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hLg1
  rw [hq, ← exp_natCast_mul, ← exp_add]
  calc (j.factorial : ℝ) * exp (U + ↑(t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) * -Lg)
      ≤ exp ((k : ℝ) ^ 2 * x ^ (k ^ 2 + 1)) *
          exp (U + ↑(t ^ (k + k ^ 2) * (t ^ (2 * k) / 2 ^ (k ^ 2))) * -Lg) := by gcongr
    _ ≤ exp (-x ^ (k ^ 2)) := by
        rw [← exp_add, exp_le_exp]
        rw [hU] at *
        push_cast at hnum hgain ⊢
        linarith

end Data

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Lemmas 2, 4 and 5 together** (Baker's parameters, `h = t^k`, `k ≥ 2N + 5`). For every large
enough `t` there are integers `p(j)`, not all zero on the box `[0, t^{2k−2}]^{N+2}`, with
`|p(j)| ≤ exp(t^{3k})`, such that `φ = f_{0,0}` satisfies `|φ^{(j)}(0)| ≤ exp(−t^{k²})` for
`0 ≤ j ≤ t^{k²}`. This is the analytic input of Baker's final step (§5). -/
theorem lemma2_to_lemma5 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ j ≤ t ^ (k ^ 2), ‖iteratedDeriv j ((A.toData σ ℓ).f (box N (t ^ (2 * k - 2)))
        (fun j ↦ (p j : ℂ)) 0 0) 0‖ ≤ exp (-(t : ℝ) ^ (k ^ 2)) := by
  filter_upwards [lemma2_lemma4 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hB hβc hβ₀c
    hℓc hlogℓ hα hαn hβ hβ₀ hk,
    (A.toData σ ℓ).lemma5 (by omega : 1 ≤ k) hB hβc hβ₀c hℓc] with t h24 h5
  obtain ⟨p, hp0, hpb, hpv⟩ := h24
  exact ⟨p, hp0, hpb, h5 p hpb (hpv (k ^ 2) le_rfl)⟩

end AlgData

end Matveev.Baker
