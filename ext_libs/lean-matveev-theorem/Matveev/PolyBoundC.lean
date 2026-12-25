module

public import Matveev.CircleNumerics

/-!
# The polynomial part at complex points ([M] Lemma 15.1, (15.5), via Lemma 8.2)

Blueprint M6c4e, item 4. `poly_bound` (Lemma 15.1, `s = 0`) for any `c, z ∈ ℂ` with
`Q = e(1 + |c|(|z| + 1)/H) ≤ e^{C₀}`: for `l₀ ≤ L₀` and every `k`,

`(1 + |c|)^k |Δ^{[k]}(cz, l₀, H)| e^{C₀(L₀−l₀)} ≤ 1.6e^{0.4ε₁G}e^G`  (`Valid.poly_bound_C`).

With `c = 2^{S−s}` and `|z| ≤ R_{s,ν}` (`ν + 1 ≤ n`) the hypothesis is `poly_circle_le`
(`Valid.poly_bound_R`). This covers the big circle, the nodes `x ∈ 𝒳_{s,ν}` and the new points
`z ∈ 𝒳_{s,ν+1}`, all of absolute value `≤ R_{s,ν}`. The factor `(1 + |c|)^k` pays for the
`c^i binom(m₀ + i, i)` of the jets.
-/

@[expose] public section

open Real Finset Polynomial

namespace Matveev

namespace MData

variable {P : MData}

/-- **The polynomial part at a complex point**: if `e(1 + |c|(|z| + 1)/H) ≤ e^{C₀}` and
`l₀ ≤ L₀`, then `(1 + |c|)^k |Δ^{[k]}(cz, l₀, H)| e^{C₀(L₀−l₀)} ≤ 1.6e^{0.4ε₁G}e^G`. -/
theorem Valid.poly_bound_C (hP : P.Valid) (hH : 1 ≤ P.H) (c z : ℂ)
    (hQ : exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / P.H) ≤ exp P.C0N) (k l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) :
    (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by
  set Q : ℝ := exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / P.H) with hQdef
  have hQ0 : 0 < Q := by rw [hQdef]; positivity
  have hRHS : 0 < 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by positivity
  -- Lemma 8.2: `(1 + |c|)^k |Δ^{[k]}| ≤ 1.6e^{H/e}Q^{l₀}`
  have h82 : (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ ≤
      1.6 * exp (P.H / exp 1) * Q ^ l₀ := by
    rcases Nat.lt_or_ge l₀ k with hlt | hge
    · have h0 : hasseDeriv k (genBinom ℂ P.H l₀) = 0 :=
        hasseDeriv_eq_zero_of_lt_natDegree _ _
          (lt_of_le_of_lt (natDegree_genBinom_le ℂ P.H l₀) hlt)
      rw [h0]; simp; positivity
    · have hsum := sum_genBinom_hasse_le P.H hH c z P.L0
      have hterm : (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ /
          Q ^ l₀ ≤ exp 1 / (exp 1 - 1) * exp (P.H / exp 1) := by
        refine le_trans ?_ hsum
        have hin : (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ ≤
            ∑ i ∈ range (l₀ + 1), (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l₀)).eval (c * z)‖ :=
          single_le_sum (f := fun i ↦ (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l₀)).eval (c * z)‖)
            (fun i _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hge))
        calc (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ / Q ^ l₀
            ≤ (∑ i ∈ range (l₀ + 1), (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l₀)).eval (c * z)‖) / Q ^ l₀ :=
              div_le_div_of_nonneg_right hin (by positivity)
          _ ≤ _ := single_le_sum (f := fun l ↦ (∑ i ∈ range (l + 1), (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l)).eval (c * z)‖) / Q ^ l)
              (fun l _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hl₀))
      rw [div_le_iff₀ (by positivity)] at hterm
      have := exp_div_exp_sub_one_le
      have hE := exp_pos (P.H / exp 1)
      calc (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖
          ≤ exp 1 / (exp 1 - 1) * exp (P.H / exp 1) * Q ^ l₀ := hterm
        _ ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ := by gcongr
  -- `Q^{l₀}e^{C₀(L₀−l₀)} ≤ e^{C₀L₀} ≤ e^G`
  have hQL : Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ exp P.G := by
    have hC0L0 : P.C0N * P.L0 ≤ P.G := by
      have : (P.L0 : ℝ) ≤ P.W0N * P.xi * P.om :=
        Nat.floor_le (by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity)
      have h := mul_le_mul_of_nonneg_left this hP.C0N_pos.le
      calc P.C0N * P.L0 ≤ P.C0N * (P.W0N * P.xi * P.om) := h
        _ = P.G := by unfold G; ring
    calc Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀))
        ≤ exp P.C0N ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) := by gcongr
      _ = exp (P.C0N * P.L0) := by rw [← exp_natCast_mul, ← exp_add]; ring_nf
      _ ≤ exp P.G := exp_le_exp.mpr hC0L0
  have hHe : exp (P.H / exp 1) ≤ exp (0.4 * (P.e1 * P.G)) := exp_le_exp.mpr hP.H_div_e_le
  have he0 := exp_pos (P.C0N * ((P.L0 : ℝ) - l₀))
  calc (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀))
      ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) :=
        mul_le_mul_of_nonneg_right h82 he0.le
    _ = 1.6 * exp (P.H / exp 1) * (Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀))) := by ring
    _ ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by gcongr

/-- The radius condition of the polynomial bound: `e(1 + 2^{S−s}(ρ + 1)/H) ≤ e^{C₀}`. -/
def PolyOK (P : MData) (s : ℕ) (ρ : ℝ) : Prop :=
  exp 1 * (1 + 2 ^ (P.S - s) * (ρ + 1) / P.H) ≤ exp P.C0N

/-- `R_{s,ν}` satisfies the radius condition for `ν + 1 ≤ n` (`poly_circle_le`). -/
lemma Valid.polyOK_R (hP : P.Valid) {s ν : ℕ} (hs : s ≤ P.S) (hν : ν + 1 ≤ P.n) :
    P.PolyOK s (P.R s ν) :=
  hP.poly_circle_le hs hν

/-- A smaller radius also satisfies the condition. -/
lemma PolyOK.mono {s : ℕ} {ρ ρ' : ℝ} (h : P.PolyOK s ρ) (hρ : ρ' ≤ ρ) (hH : 1 ≤ P.H) :
    P.PolyOK s ρ' := by
  have hH0 : (0 : ℝ) < P.H := by exact_mod_cast hH
  refine le_trans ?_ h
  gcongr

/-- **The polynomial part for `|z| ≤ ρ`**, with `c = 2^{S−s}` and `PolyOK s ρ`. -/
theorem Valid.poly_bound_rho (hP : P.Valid) (hH : 1 ≤ P.H) {s : ℕ} {ρ : ℝ}
    (hρ : P.PolyOK s ρ) (z : ℂ) (hz : ‖z‖ ≤ ρ) (k l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) :
    (1 + 2 ^ (P.S - s)) ^ k *
        ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval ((2 : ℂ) ^ (P.S - s) * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by
  have hc : ‖(2 : ℂ) ^ (P.S - s)‖ = 2 ^ (P.S - s) := by rw [norm_pow]; simp
  have hH0 : (0 : ℝ) < P.H := by exact_mod_cast hH
  have hQ : exp 1 * (1 + ‖(2 : ℂ) ^ (P.S - s)‖ * (‖z‖ + 1) / P.H) ≤ exp P.C0N := by
    refine le_trans ?_ hρ
    rw [hc]
    gcongr
  have h := hP.poly_bound_C hH ((2 : ℂ) ^ (P.S - s)) z hQ k l₀ hl₀
  rwa [hc] at h

/-- **The polynomial part for `|z| ≤ R_{s,ν}`**, with `c = 2^{S−s}`. -/
theorem Valid.poly_bound_R (hP : P.Valid) (hH : 1 ≤ P.H) {s ν : ℕ} (hs : s ≤ P.S)
    (hν : ν + 1 ≤ P.n) (z : ℂ) (hz : ‖z‖ ≤ P.R s ν) (k l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) :
    (1 + 2 ^ (P.S - s)) ^ k *
        ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval ((2 : ℂ) ^ (P.S - s) * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G :=
  hP.poly_bound_rho hH (hP.polyOK_R hs hν) z hz k l₀ hl₀

end MData

end Matveev
