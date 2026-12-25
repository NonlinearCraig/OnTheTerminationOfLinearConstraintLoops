module

public import Matveev.Baker.QFormula
public import Matveev.Baker.Values
public import Matveev.PolynomialHeight
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Place-by-place height bound for the values of the auxiliary function

Blueprint B3b, sharp form. `logHeight₁_ξ_le` (in `ValuesHeight.lean`) bounds `h(ξ)` by the *sum*
of the heights of the `#S ≈ L^{n+1}` terms, which is far too weak for Baker's parameters. Here we
bound `ξ` at each place `v` of `K` instead, uniformly over the terms:

`v(ξ) ≤ C_v · ∏_r max(v α_r, 1)^{lL} · max(v αₙ, 1)^{lL} · ∏_r max(v β_r, 1)^{m_r}
  · max(v β₀, 1)^{m₀}`,

where `C_v = #S · P̄ · (m₀ + 1) · 2^{m₀} L^{m₀} (l+1)^L · (2L)^{Σ m_r}` at the archimedean places
and `C_v = 1` at the nonarchimedean ones. (`L` bounds the entries of the indices `j ∈ S`, and
`P̄` bounds the coefficients `|p(j)|`.) Then `mulHeight₁_le_of_abv_le` gives

`h(ξ) ≤ D log C + lL (Σ_r h(α_r) + h(αₙ)) + Σ_r m_r h(β_r) + m₀ h(β₀)`

(`logHeight₁_ξ_le_places`), which is Baker's bound `h(ξ) ≪ h³ + L l`.

The two kinds of places are handled at once by a function `κ : ℕ → ℝ` with `v(n) ≤ κ(n)` and
`v(Σ_{j ∈ s} y_j) ≤ κ(#s) · max_j v(y_j)`: `κ = id` works for every absolute value and `κ = 1` for
nonarchimedean ones (`IsSumBound`).
-/

@[expose] public section

open Height Real Polynomial NumberField AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K]

/-- `κ` majorizes `v` on the naturals and controls finite sums:
`v(Σ_{j ∈ s} y_j) ≤ κ(#s) · B` whenever every `v(y_j) ≤ B`. -/
structure IsSumBound (v : AbsoluteValue K ℝ) (κ : ℕ → ℝ) : Prop where
  mono : Monotone κ
  natCast_le : ∀ n : ℕ, v n ≤ κ n
  sum_le : ∀ {α : Type} (s : Finset α) (y : α → K) {B : ℝ}, 0 ≤ B →
    (∀ j ∈ s, v (y j) ≤ B) → v (∑ j ∈ s, y j) ≤ κ s.card * B

namespace IsSumBound

variable {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ}

lemma nonneg (h : IsSumBound v κ) (n : ℕ) : 0 ≤ κ n := (v.nonneg _).trans (h.natCast_le n)

/-- Every absolute value is controlled by `κ = id`. -/
lemma natCast (v : AbsoluteValue K ℝ) : IsSumBound v (fun n ↦ (n : ℝ)) where
  mono := fun _ _ h ↦ Nat.cast_le.mpr h
  natCast_le := v.apply_nat_le_self
  sum_le s y B _ hy := (v.sum_le s y).trans <| by
    simpa using Finset.sum_le_card_nsmul s (fun j ↦ v (y j)) B hy

/-- A nonarchimedean absolute value is controlled by `κ = 1`. -/
lemma one (hv : IsNonarchimedean v) : IsSumBound v (fun _ ↦ 1) where
  mono := fun _ _ _ ↦ le_rfl
  natCast_le n := IsNonarchimedean.apply_natCast_le_one (by simp) v.map_one hv
  sum_le s y B hB hy := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty y hs
    simpa using hle.trans (hy d hd)

end IsSumBound

section Places

variable {ι : Type*} [Fintype ι] [NumberField K]

/-- **Height from place-wise bounds.** If `v y ≤ C · ∏ᵢ max(v xᵢ, 1)^{eᵢ}` at every archimedean
place and `v y ≤ ∏ᵢ max(v xᵢ, 1)^{eᵢ}` at every nonarchimedean place, with `C ≥ 1`, then
`H(y) ≤ C^D · ∏ᵢ H(xᵢ)^{eᵢ}`. -/
theorem mulHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    mulHeight₁ y ≤ C ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ e i := by
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ e i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · -- archimedean part
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ C * M w.val := fun w ↦
      max_le (harch w) (one_le_mul_of_one_le_of_one_le hC (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (C * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = C ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ e i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · -- nonarchimedean part
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ e i).HasFiniteMulSupport := fun i ↦
      (hasFiniteMulSupport_max_one (x i)).fun_pow _
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ max_le (hnon v) (hM _)
          simp only [hM_def]
          exact .prod hfin _
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ e i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

/-- Logarithmic form of `mulHeight₁_le_of_abv_le`:
`h(y) ≤ D log C + Σᵢ eᵢ h(xᵢ)` (with `h = logHeight₁`). -/
theorem logHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    logHeight₁ y ≤ Module.finrank ℚ K * log C + ∑ i, (e i : ℝ) * logHeight₁ (x i) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := log_le_log (by positivity) (mulHeight₁_le_of_abv_le x e hC harch hnon)
  rw [log_mul (pow_pos hC0 _).ne' (by positivity), log_pow, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

end Places

namespace Baker.AlgData

variable {N : ℕ} (A : AlgData K N)

/-- The variables of `ξ`: `inl (some r) ↦ α_r`, `inl none ↦ αₙ`, `inr (some r) ↦ β_r`,
`inr none ↦ β₀`. -/
def vars : Option (Fin N) ⊕ Option (Fin N) → K
  | .inl (some r) => A.α r
  | .inl none => A.αn
  | .inr (some r) => A.β r
  | .inr none => A.β₀

/-- The exponents of the variables in the bound for `ξ`. -/
def expo (L l m₀ : ℕ) (m : Fin N → ℕ) : Option (Fin N) ⊕ Option (Fin N) → ℕ
  | .inl _ => l * L
  | .inr (some r) => m r
  | .inr none => m₀

/-- The integer bound `2^{m₀} L^{m₀} (l+1)^L` for the coefficients of `Q_j(l)` as a polynomial
in `β₀`. -/
def qBound (L l m₀ : ℕ) : ℕ := 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L

variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

lemma abv_γ_le {L : ℕ} {j : Idx N} (hj : (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) (r : Fin N) :
    v (A.γ j r) ≤ κ 2 * (κ L * max (v (A.β r)) 1) := by
  have h := hκ.sum_le Finset.univ ![(j.2.1 r : K), j.2.2 * A.β r]
    (B := κ L * max (v (A.β r)) 1) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa [Fin.sum_univ_two, γ] using h
  intro i _
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (j.2.1 r : K) ≤ κ L := (hκ.natCast_le _).trans (hκ.mono (hj.1 r))
      _ ≤ κ L * max (v (A.β r)) 1 := le_mul_of_one_le_right (hκ.nonneg _) (le_max_right _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, v.map_mul]
    exact mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hj.2)) (le_max_left _ _) (v.nonneg _)
      (hκ.nonneg _)

lemma abv_eval_Q_le {L l m₀ : ℕ} {j : Idx N} (hj : j.1 ≤ L ∧ j.2.2 ≤ L) :
    v ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) := by
  rw [eval_Q]
  have h := hκ.sum_le (Finset.range (m₀ + 1))
    (fun μ ↦ ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ))
    (B := κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa using h
  intro μ hμ
  rw [Finset.mem_range] at hμ
  have hN : m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) ≤
      qBound L l m₀ := by
    unfold qBound
    have h1 : m₀.choose μ ≤ 2 ^ m₀ := Nat.choose_le_two_pow m₀ μ
    have h2 : j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ m₀ := by
      calc j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ μ * L ^ (m₀ - μ) :=
            Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hj.1 _))
              (Nat.pow_le_pow_left hj.2 _)
        _ = L ^ m₀ := by rw [← pow_add]; congr 1; omega
    have h3 : l ^ (j.1 - μ) ≤ (l + 1) ^ L :=
      (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos l) (by omega))
    calc m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ)
        = m₀.choose μ * (j.1.descFactorial μ * j.2.2 ^ (m₀ - μ)) * l ^ (j.1 - μ) := by ring
      _ ≤ 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L := by gcongr
  have heq : ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ) =
      ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (by positivity) (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (by omega)

omit hκ in
lemma _root_.Matveev.IsSumBound.abv_intCast_le (hκ : IsSumBound v κ) (z : ℤ) :
    v (z : K) ≤ κ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hκ.natCast_le n

omit hκ in
/-- The product `∏ᵢ max(v xᵢ, 1)^{eᵢ}` over the variables of `ξ`, split into its four parts. -/
lemma prod_vars_expo (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i =
      (max (v A.αn) 1 ^ (l * L) * ∏ r, max (v (A.α r)) 1 ^ (l * L)) *
        (max (v A.β₀) 1 ^ m₀ * ∏ r, max (v (A.β r)) 1 ^ m r) := by
  simp [Fintype.prod_sum_type, Fintype.prod_option, vars, expo]

lemma abv_τ_le {L l m₀ : ℕ} (m : Fin N → ℕ) {j : Idx N}
    (hj : j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) :
    v (A.τ j m₀ m l) ≤ κ (m₀ + 1) * κ (qBound L l m₀) * (κ 2 * κ L) ^ (∑ r, m r) *
      ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i := by
  have hQ := abv_eval_Q_le (A := A) (l := l) (m₀ := m₀) hκ ⟨hj.1, hj.2.2⟩
  have hγ : v (∏ r, A.γ j r ^ m r) ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ ⟨hj.2.1, hj.2.2⟩ r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) := fun x e he ↦ by
    rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hj.2.1 r))
      (hpow _ _ hj.2.2) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  calc v (A.τ j m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        unfold τ
        rw [v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring

/-- **Place-wise bound for `ξ`.** If the entries of every `j ∈ S` are at most `L` and
`|p(j)| ≤ P̄`, then
`v(ξ) ≤ κ(#S) κ(P̄) κ(m₀+1) κ(2^{m₀} L^{m₀} (l+1)^L) (κ(2) κ(L))^{Σ m_r} · ∏ᵢ max(v xᵢ, 1)^{eᵢ}`. -/
theorem abv_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ} (m : Fin N → ℕ)
    (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    v (A.ξ S p m₀ m l) ≤ κ S.card * (κ P * (κ (m₀ + 1) * κ (qBound L l m₀) *
      (κ 2 * κ L) ^ (∑ r, m r) * ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  refine hκ.sum_le S _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax _) _))) fun j hj ↦ ?_
  rw [v.map_mul]
  exact mul_le_mul ((hκ.abv_intCast_le _).trans (hκ.mono (hp j hj))) (abv_τ_le hκ m (hS j hj))
    (v.nonneg _) (h0 _)

omit hκ

variable [NumberField K]

/-- `Σᵢ eᵢ h(xᵢ)` over the variables of `ξ`, written out. -/
lemma sum_expo_logHeight₁ (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∑ i, (expo L l m₀ m i : ℝ) * logHeight₁ (A.vars i) =
      ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r)) := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, vars, expo, Finset.mul_sum, mul_add]

/-- **Height of `ξ`, sharp form** (Baker's Lemma 3, arithmetic part). If the entries of every
`j ∈ S` are at most `L` and `|p(j)| ≤ P̄`, then
`h(ξ) ≤ D log max(#S · P̄ · (m₀+1) · 2^{m₀} L^{m₀} (l+1)^L · (2L)^{Σ m_r}, 1)
  + lL (h(αₙ) + Σ_r h(α_r)) + m₀ h(β₀) + Σ_r m_r h(β_r)`. -/
theorem logHeight₁_ξ_le_places (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ}
    (m : Fin N → ℕ) (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    logHeight₁ (A.ξ S p m₀ m l) ≤
      Module.finrank ℚ K * log (max ((S.card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ_le (IsSumBound.natCast w.val) S p m hS hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ_le (IsSumBound.one (isNonarchimedean _ v.prop)) S p m hS hp (A := A)

end Baker.AlgData

end Matveev
