module

public import Matveev.LamSmall

/-!
# The induction of §17: `(s, ν) → (s, ν + 1)` ([M] (17.1))

Blueprint M6c4f, items 3–4. For fixed `s ≤ S`, (17.1) at `ν` is: `Φ_s(x, m̃') = 0` for
`x ∈ 𝒳_{s,ν}` and `‖m̃'‖ ≤ M_{s,ν}`.
* `Hyp.vanish_succ`: (17.1) at `ν` implies (17.1) at `ν + 1` (`ν + 1 ≤ n`). Points of
  `𝒳_{s,ν+1}` in `𝒳_{s,ν}` are covered since `M_{s,ν+1} ≤ M_{s,ν}`. The others are off the
  nodes, and `phiS_eq_zero_177` applies with `M = M_{s,ν}`, `z₀ = max(Xδ/2, |z|)` and `LamSmall`
  from (12.2).
* `Hyp.vanish_all`: (17.1) at `ν = 0` implies it for all `ν ≤ n`.
* `Hyp.vanish_zero_base`: the base case `s = 0`, from the equations of `initial_aux`
  (`phiS_zero`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

lemma Mnu_le_M0 (hP : P.Valid) (s ν : ℕ) : P.Mnu s ν ≤ P.M0 := by
  have _ := hP
  unfold Mnu M
  have h1 : (0 : ℤ) ≤ ((P.n : ℤ) + 1) * ∑ t ∈ range s, (P.T t : ℤ) := by positivity
  have h2 : (0 : ℤ) ≤ (ν : ℤ) * P.T s := by positivity
  linarith

lemma Mnu_pos (hP : P.Valid) (s : ℕ) {ν : ℕ} (hν : ν ≤ P.n) : 0 < P.Mnu s ν := by
  have h := hP.Mnu_ge s
  have h0 : 0 < P.e0 * P.mu / (1 + P.e0) + P.n := by
    have := hP.e0_pos; have := hP.mu_pos; positivity
  have h1 : (0 : ℝ) < P.Mnu s P.n := lt_of_lt_of_le h0 h
  have h2 : 0 < P.Mnu s P.n := by exact_mod_cast h1
  exact lt_of_lt_of_le h2 (Mnu_anti s hν)

lemma Mnu_succ (s ν : ℕ) : P.Mnu s (ν + 1) = P.Mnu s ν - P.T s := by
  unfold Mnu; push_cast; ring

end MData

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- (17.1) at `(s, ν)`. -/
def Van (A : AuxSetup K ι) (s ν : ℕ) : Prop :=
  ∀ x ∈ A.P.Xset s ν, ∀ m : ι → ℕ, ((∑ j, m j : ℕ) : ℤ) ≤ A.P.Mnu s ν → A.phiS s x m = 0

/-- **The induction step** `(s, ν) → (s, ν + 1)` ([M] §17). -/
theorem Hyp.vanish_succ (hA : A.Hyp a) {s ν : ℕ} (hs : s ≤ A.P.S) (hν : ν + 1 ≤ A.P.n)
    (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : log ‖A.Lam‖ <
      -(2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G))
    (hind : A.Van s ν) : A.Van s (ν + 1) := by
  intro z hz m hm
  have hsucc := MData.Mnu_succ (P := A.P) s ν
  by_cases hzν : z ∈ A.P.Xset s ν
  · refine hind z hzν m (hm.trans ?_)
    rw [hsucc]
    have : (0 : ℤ) ≤ A.P.T s := Nat.cast_nonneg _
    linarith
  -- `z` is off the nodes
  have hMpos := MData.Mnu_pos A.hP s (show ν ≤ A.P.n by omega)
  set M : ℕ := (A.P.Mnu s ν).toNat with hMdef
  have hMc : (M : ℤ) = A.P.Mnu s ν := Int.toNat_of_nonneg hMpos.le
  have hM0 : M ≤ A.P.M0 := by
    have := MData.Mnu_le_M0 A.hP s ν
    omega
  set X := (A.P.Xset s ν).card with hXdef
  set δ := MData.nodeδ s ν with hδdef
  have hX1 : 1 ≤ X := MData.one_le_card_Xset A.hP s ν
  have hδ1 : 1 ≤ δ := MData.one_le_nodeδ s ν
  have hδ2 : δ ≤ 2 := MData.nodeδ_le_two s ν
  have hnodes : ∀ k < X, ∃ x : ℤ, (x : ℝ) = apPt X δ k ∧
      ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0 := by
    intro k hk
    obtain ⟨x, hx, hxX⟩ := MData.nodes_mem (P := A.P) s ν hk
    refine ⟨x, hx, fun m' hm' ↦ hind x hxX m' ?_⟩
    rw [← hMc]; exact_mod_cast hm'
  have hmT : ∑ j, m j + A.P.T s ≤ M := by
    have : ((∑ j, m j : ℕ) : ℤ) + A.P.T s ≤ M := by rw [hMc]; rw [hsucc] at hm; linarith
    exact_mod_cast this
  have hzn : ∀ k < X, (z : ℝ) ≠ apPt X δ k := by
    intro k hk h
    obtain ⟨x, hx, hxX⟩ := MData.nodes_mem (P := A.P) s ν hk
    rw [← hx] at h
    have : z = x := by exact_mod_cast h
    exact hzν (this ▸ hxX)
  set z₀ := max ((X : ℝ) / 2 * δ) |(z : ℝ)| with hz₀def
  have hzX : |(z : ℝ)| ≤ X := MData.abs_le_card s ν hz
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hz₀X : z₀ ≤ X := max_le (by nlinarith) hzX
  have hzδ : z₀ ≤ δ * X := max_le (by nlinarith) (by nlinarith)
  have hsmall := hA.lamSmall_of_log hs hν hΛ
  exact hA.phiS_eq_zero_177 hs hν M hM0 X hX1 rfl (by linarith) hδ2 hnodes m hmT z hzn
    (le_max_right _ _) (le_max_left _ _) hz₀X hzδ hp hLp hL₀c hκ hsmall

/-- **(17.1) for all `ν ≤ n`**, from `ν = 0`. -/
theorem Hyp.vanish_all (hA : A.Hyp a) {s : ℕ} (hs : s ≤ A.P.S) (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : log ‖A.Lam‖ <
      -(2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G))
    (h0 : A.Van s 0) : ∀ ν ≤ A.P.n, A.Van s ν := by
  intro ν hν
  induction ν with
  | zero => exact h0
  | succ ν ih => exact hA.vanish_succ hs hν hp hLp hL₀c hκ hΛ (ih (by omega))

/-- **The base case `s = 0`**: the equations of `initial_aux` are (17.1) at `(0, 0)`. -/
theorem vanish_zero_base (A : AuxSetup K ι)
    (heq : ∀ x ∈ A.P.Xset 0 0, ∀ m : ι → ℕ, ∑ j, m j ≤ A.P.M0 →
      ∑ u, coeff A.P.H A.hP.one_le_H A.P.L0 A.P.S A.b A.j₀ A.v₀ A.L₀ A.hL₀ A.hN x m u *
        A.p u = 0) : A.Van 0 0 := by
  intro x hx m hm
  rw [A.phiS_zero]
  refine heq x hx m ?_
  have e : A.P.Mnu 0 0 = A.P.M0 := by unfold MData.Mnu MData.M; simp
  rw [e] at hm
  exact_mod_cast hm

end AuxSetup

end Matveev
