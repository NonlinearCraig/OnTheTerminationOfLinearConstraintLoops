import SLC.Paper.CentralSlacks
import SLC.Paper.IntegerLiftRates
import SLC.Paper.IntegerLiftMidpoint
import SLC.Paper.PolyaAndDepthComplete
import SLC.Paper.ComplexityClasses

/-!
# Complete Lemma 33: Exact Paper Parameter Bounds, Integer Extension, and Complexity Scaling

This file completes item #33 of the paper formalization:

1. **Exact paper pigeonhole alignment and ceiling bound (`SLC.Slacks`)**:
   - `rhsInfNorm` for `‖c‖_∞` and `rowsRhsInf` for integer right-hand sides `Rows n r`.
   - `exists_peak_alignment`: if `μ ≤ ∑ j ∈ range (d + 1), u j i`, some alignment `b ≤ d`
     satisfies `μ / (d + 1 : ℚ) ≤ u b i`.
   - `normalized_rhs_sum_le`: `-(∑ j ∈ range (d + 1), ∑ k, u j k * c k) ≤ mass * rhsInfNorm c`.
   - `paper_window_bound` and `paper_slack_ceiling`: the exact paper formula
     `0 ≤ s_{t, i} ≤ (D₀ + 1) * ‖c‖_∞ / ε ≤ ⌈(D₀ + 1) * ‖c‖_∞ / ε⌉₊`.

2. **Two-part Lemma 33 package on `Rows n r` (`SLC.IntegerLift`)**:
   - Part (a): Specialization to `ε = 1 / 2 ^ (midpointWidth n L + 1)` with
     `U₀ = (D₀ + 1) * rowsRhsInf P * 2 ^ (midpointWidth n L + 1) ≤ 2 ^ (dBits + 1 + L + midpointWidth n L + 1)`,
     including `paper_central_slacks`, `paper_quantitative_trim`, and `lemma33_complete`.
   - Part (b): `extend_integer_rows` for modifying any integer sequence satisfying the
     supported rows `J` to a same-length integer path on all rows, together with
     `empty_support_all_lengths` / `length_of_empty_support` when `J = ∅`.

3. **Explicit `PolyBounded` and fixed-dimension `O_n(L)` linear-exponent bounds**:
   - Polynomial bounds in `n + L` (and `n + L + dBits` / `n + L + W` / `n + L + H_bits`)
     and affine `O_n(L)` bounds for `midpointWidth`, `paperSlackBits`, `runtimeExponent`,
     and the specialized Pólya degree cutoff `Saturated.Averaging.cutoffN`.
-/

namespace SLC.Slacks

open Finset Dual Chain

section InfNorm

variable {I : Type} [Fintype I]

/-- The `ℓ_∞` norm `‖c‖_∞ = sup_k |c k|` of a rational right-hand side vector,
defaulting to `0` on an empty index type. -/
def rhsInfNorm (c : I → ℚ) : ℚ :=
  Finset.univ.fold max 0 (fun i => |c i|)

theorem rhsInfNorm_nonneg (c : I → ℚ) : 0 ≤ rhsInfNorm c := by
  classical
  unfold rhsInfNorm
  refine Finset.induction_on (Finset.univ : Finset I) ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

theorem abs_le_rhsInfNorm (c : I → ℚ) (i : I) : |c i| ≤ rhsInfNorm c := by
  classical
  unfold rhsInfNorm
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  rw [← Finset.insert_erase hi, Finset.fold_insert (Finset.notMem_erase i Finset.univ)]
  exact le_max_left _ _

theorem neg_rhsInfNorm_le (c : I → ℚ) (i : I) : -rhsInfNorm c ≤ c i := by
  have h := (abs_le.mp (abs_le_rhsInfNorm c i)).1
  exact h

theorem rhsInfNorm_le {c : I → ℚ} {H : ℚ} (hH : 0 ≤ H) (hc : ∀ i, |c i| ≤ H) :
    rhsInfNorm c ≤ H := by
  classical
  unfold rhsInfNorm
  refine Finset.induction_on (Finset.univ : Finset I) ?_ ?_
  · simpa using hH
  · intro a s ha ih
    rw [Finset.fold_insert ha]
    exact max_le (hc a) ih

end InfNorm

section PaperWindow

/-- Pigeonhole alignment: if the total row-`i` weight over `0 ≤ j ≤ d` is at least `μ`,
then at least one index `b ≤ d` attains `μ / (d + 1)`. -/
theorem exists_peak_alignment {I : Type} (d : ℕ) (u : ℕ → I → ℚ) (i : I) (μ : ℚ)
    (hμ : μ ≤ ∑ j ∈ Finset.range (d + 1), u j i) :
    ∃ b ≤ d, μ / (d + 1 : ℚ) ≤ u b i := by
  by_contra! hlt
  have hsum : ∑ j ∈ Finset.range (d + 1), u j i <
      ∑ _j ∈ Finset.range (d + 1), μ / (d + 1 : ℚ) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_add_one) fun j hj => ?_
    exact hlt j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hd : (d + 1 : ℚ) ≠ 0 := by positivity
  have hmul : ((d + 1 : ℕ) : ℚ) * (μ / (d + 1 : ℚ)) = μ := by
    push_cast
    exact mul_div_cancel₀ μ hd
  rw [hmul] at hsum
  exact hsum.not_ge hμ

variable {n : ℕ} {I : Type} [Fintype I]

/-- Cancellation bound for a nonnegative polynomial kernel against `‖c‖_∞`. -/
theorem normalized_rhs_sum_le (A B : I → (Fin n → ℚ) →ₗ[ℚ] ℚ) (c : I → ℚ)
    {d : ℕ} {u : ℕ → I → ℚ} (h : Kernel A B d u) :
    -(∑ j ∈ Finset.range (d + 1), ∑ k, u j k * c k) ≤
      (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) * rhsInfNorm c := by
  have hlow : (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) * (-rhsInfNorm c) ≤
      ∑ j ∈ Finset.range (d + 1), ∑ k, u j k * c k := by
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k _ => ?_
    have hujk : 0 ≤ u j k := h.1 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k
    exact mul_le_mul_of_nonneg_left (neg_rhsInfNorm_le c k) hujk
  have hneg := neg_le_neg hlow
  simpa only [mul_neg, neg_neg] using hneg

/-- Exact paper window bound from a single witness of relative row-`i` mass `≥ ε`. -/
theorem paper_window_bound (A B : I → (Fin n → ℚ) →ₗ[ℚ] ℚ) (c : I → ℚ)
    {d : ℕ} {u : ℕ → I → ℚ} {i : I} {ε : ℚ} (hε : 0 < ε)
    (h : Kernel A B d u)
    (hmass : 0 < ∑ j ∈ Finset.range (d + 1), ∑ k, u j k)
    (hμ : ε * (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) ≤ ∑ j ∈ Finset.range (d + 1), u j i)
    (x : ℕ → Fin n → ℚ) (l : ℕ) (hx : ∀ t < l, Edge A B c (x t) (x (t + 1)))
    (t : ℕ) (lo : d ≤ t) (up : t + d < l) :
    0 ≤ slack A B c x t i ∧
      slack A B c x t i ≤ ((d + 1 : ℕ) : ℚ) * rhsInfNorm c / ε := by
  have hslack_nn : 0 ≤ slack A B c x t i := sub_nonneg.mpr (hx t (by omega) i)
  refine ⟨hslack_nn, ?_⟩
  let mass := ∑ j ∈ Finset.range (d + 1), ∑ k, u j k
  obtain ⟨b, hb, hpeak⟩ := exists_peak_alignment d u i (ε * mass) hμ
  have hden : (0 : ℚ) < (d + 1 : ℚ) := by positivity
  have hub_pos : 0 < u b i := lt_of_lt_of_le (div_pos (mul_pos hε hmass) hden) hpeak
  have hw := window A B c h hb hub_pos (fun j => x (t - b + j))
    (fun j hj => by simpa only [← Nat.add_assoc] using hx (t - b + j) (by omega))
  have hw' : slack A B c x t i ≤ (-(∑ j ∈ Finset.range (d + 1), ∑ k, u j k * c k)) / u b i := by
    simpa only [slack, ← Nat.add_assoc, Nat.sub_add_cancel (hb.trans lo)] using hw
  have hnum := normalized_rhs_sum_le A B c h
  have hstep1 : (-(∑ j ∈ Finset.range (d + 1), ∑ k, u j k * c k)) / u b i ≤
      (mass * rhsInfNorm c) / u b i :=
    div_le_div_of_nonneg_right hnum hub_pos.le
  have hstep2 : (mass * rhsInfNorm c) / u b i ≤
      ((d + 1 : ℕ) : ℚ) * rhsInfNorm c / ε := by
    rw [div_le_div_iff₀ hub_pos hε]
    have hnorm : 0 ≤ rhsInfNorm c := rhsInfNorm_nonneg c
    have hpeak' : ε * mass ≤ u b i * (d + 1 : ℚ) := (div_le_iff₀ hden).mp hpeak
    have hmul : (ε * mass) * rhsInfNorm c ≤ (u b i * ((d + 1 : ℕ) : ℚ)) * rhsInfNorm c := by
      have hpeak'' : ε * mass ≤ u b i * ((d + 1 : ℕ) : ℚ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hpeak'
      exact mul_le_mul_of_nonneg_right hpeak'' hnorm
    linarith [hmul]
  exact hw'.trans (hstep1.trans hstep2)

/-- Exact paper central-slack ceiling bound across all supported rows `i`:
`0 ≤ s_{t, i} ≤ (D₀ + 1) * ‖c‖_∞ / ε ≤ ⌈(D₀ + 1) * ‖c‖_∞ / ε⌉₊`. -/
theorem paper_slack_ceiling (A B : I → (Fin n → ℚ) →ₗ[ℚ] ℚ) (c : I → ℚ)
    {ε : ℚ} (hε : 0 < ε) (D₀ : ℕ)
    (hw : ∀ i, Supported A B i → ∃ (d : ℕ) (u : ℕ → I → ℚ), d ≤ D₀ ∧ Kernel A B d u ∧
      0 < (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) ∧
      ε * (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) ≤ ∑ j ∈ Finset.range (d + 1), u j i)
    (x : ℕ → Fin n → ℚ) (l : ℕ) (hx : ∀ t < l, Edge A B c (x t) (x (t + 1)))
    (t : ℕ) (lo : D₀ ≤ t) (up : t + D₀ < l) (i : I) (hi : Supported A B i) :
    0 ≤ slack A B c x t i ∧
      slack A B c x t i ≤ ((D₀ + 1 : ℕ) : ℚ) * rhsInfNorm c / ε ∧
      slack A B c x t i ≤ (⌈((D₀ + 1 : ℕ) : ℚ) * rhsInfNorm c / ε⌉₊ : ℚ) := by
  obtain ⟨d, u, hd, hker, hmass, hμ⟩ := hw i hi
  have hwb := paper_window_bound A B c hε hker hmass hμ x l hx t (hd.trans lo) (by omega)
  have hd_le : ((d + 1 : ℕ) : ℚ) ≤ ((D₀ + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_succ hd
  have hrhs_nn : 0 ≤ rhsInfNorm c / ε := div_nonneg (rhsInfNorm_nonneg c) hε.le
  have hmono : ((d + 1 : ℕ) : ℚ) * rhsInfNorm c / ε ≤
      ((D₀ + 1 : ℕ) : ℚ) * rhsInfNorm c / ε := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hd_le hrhs_nn
  have hup := hwb.2.trans hmono
  exact ⟨hwb.1, hup, hup.trans (Nat.le_ceil _)⟩

end PaperWindow

end SLC.Slacks

namespace SLC.IntegerLift

open Chain Slacks Dual Finset

section RowsInfNorm

variable {n r : ℕ}

/-- The maximum absolute value of an integer right-hand side in `P : Rows n r`. -/
def rowsRhsInf (P : Rows n r) : ℕ :=
  Finset.univ.sup (fun i => (P.rhs i).natAbs)

theorem natAbs_rhs_le_rowsRhsInf (P : Rows n r) (i : Fin r) :
    (P.rhs i).natAbs ≤ rowsRhsInf P :=
  Finset.le_sup (f := fun j => (P.rhs j).natAbs) (Finset.mem_univ i)

theorem abs_rhs_le_rowsRhsInf (P : Rows n r) (i : Fin r) :
    |(P.rhs i : ℚ)| ≤ (rowsRhsInf P : ℚ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast natAbs_rhs_le_rowsRhsInf P i

theorem rowsRhsInf_le {P : Rows n r} {H : ℕ} (hH : ∀ i, (P.rhs i).natAbs ≤ H) :
    rowsRhsInf P ≤ H :=
  Finset.sup_le fun i _ => hH i

theorem rhsInfNorm_rows_le (P : Rows n r) :
    Slacks.rhsInfNorm (fun i => (P.rhs i : ℚ)) ≤ (rowsRhsInf P : ℚ) :=
  Slacks.rhsInfNorm_le (Nat.cast_nonneg _) (abs_rhs_le_rowsRhsInf P)

theorem neg_rowsRhsInf_le_rhs (P : Rows n r) (i : Fin r) :
    -((rowsRhsInf P : ℤ)) ≤ P.rhs i := by
  have h : (P.rhs i).natAbs ≤ rowsRhsInf P := natAbs_rhs_le_rowsRhsInf P i
  omega

end RowsInfNorm

section Lemma33Package

variable {n r : ℕ}

/-- The exact paper slack ceiling `U₀ = (D₀ + 1) * ‖c‖_∞ * 2 ^ (midpointWidth n L + 1)`
specialized to `ε = 1 / 2 ^ (midpointWidth n L + 1)`. -/
def paperSlackCap (n L D₀ : ℕ) (P : Rows n r) : ℕ :=
  (D₀ + 1) * rowsRhsInf P * 2 ^ (midpointWidth n L + 1)

/-- Bit-exponent bound for `paperSlackCap` when `D₀ ≤ 2 ^ dBits` and `rowsRhsInf P ≤ 2 ^ L`. -/
def paperSlackBits (n L dBits : ℕ) : ℕ :=
  dBits + L + midpointWidth n L + 2

theorem paperSlackCap_le_pow {L D₀ dBits : ℕ} {P : Rows n r}
    (hd : D₀ ≤ 2 ^ dBits) (hrhs : rowsRhsInf P ≤ 2 ^ L) :
    paperSlackCap n L D₀ P ≤ 2 ^ (dBits + 1 + L + midpointWidth n L + 1) := by
  unfold paperSlackCap
  have hpos : 0 < 2 ^ dBits := Nat.pow_pos (by decide)
  have hd1 : D₀ + 1 ≤ 2 ^ (dBits + 1) := by
    rw [pow_succ]
    omega
  calc
    (D₀ + 1) * rowsRhsInf P * 2 ^ (midpointWidth n L + 1)
        ≤ 2 ^ (dBits + 1) * 2 ^ L * 2 ^ (midpointWidth n L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hd1 hrhs)
    _ = 2 ^ (dBits + 1 + L + midpointWidth n L + 1) := by
      rw [← pow_add, ← pow_add, ← add_assoc]

theorem paperSlackCap_le_bits {L D₀ dBits : ℕ} {P : Rows n r}
    (hd : D₀ ≤ 2 ^ dBits) (hrhs : rowsRhsInf P ≤ 2 ^ L) :
    paperSlackCap n L D₀ P ≤ 2 ^ (paperSlackBits n L dBits) := by
  refine (paperSlackCap_le_pow hd hrhs).trans_eq ?_
  congr 1
  unfold paperSlackBits
  omega

theorem paperSlackCap_succ_le_bits {L D₀ dBits : ℕ} {P : Rows n r}
    (hd : D₀ ≤ 2 ^ dBits) (hrhs : rowsRhsInf P ≤ 2 ^ L) :
    paperSlackCap n L D₀ P + 1 ≤ 2 ^ (paperSlackBits n L dBits + 1) := by
  have h := paperSlackCap_le_bits hd hrhs (n := n)
  rw [pow_succ]
  have hpos : 0 < 2 ^ paperSlackBits n L dBits := Nat.pow_pos (by decide)
  omega

private theorem embedQ_rows (P : Rows n r) (i : Fin r) (x y : Vec n) :
    overQ (P.A i) (castVec x) + overQ (P.B i) (castVec y) = (P.lhs i (x, y) : ℚ) := by
  rw [P.lhs_eq]
  simp [overQ, castVec]

private theorem edgeQ_rows (P : Rows n r) (x y : Vec n) :
    Edge (overQ ∘ P.A) (overQ ∘ P.B) (fun i => (P.rhs i : ℚ)) (castVec x) (castVec y) ↔
      P.Step x y := by
  simp only [Edge, Function.comp_apply, embedQ_rows, Int.cast_le, Rows.Step]

/-- Converting `KernelBounds` with `K = 2 ^ (midpointWidth n L + 1)` into the exact
`ε = 1 / 2 ^ (midpointWidth n L + 1)` mass hypothesis of `paper_slack_ceiling`. -/
theorem midpoint_kernel_witness {L D₀ : ℕ} {P : Rows n r}
    (hk : KernelBounds (overQ ∘ P.A) (overQ ∘ P.B) D₀ (2 ^ (midpointWidth n L + 1))) :
    ∀ i, Supported (overQ ∘ P.A) (overQ ∘ P.B) i →
      ∃ (d : ℕ) (u : ℕ → Fin r → ℚ), d ≤ D₀ ∧ Kernel (overQ ∘ P.A) (overQ ∘ P.B) d u ∧
        0 < (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) ∧
        ((1 : ℚ) / 2 ^ (midpointWidth n L + 1)) *
          (∑ j ∈ Finset.range (d + 1), ∑ k, u j k) ≤ ∑ j ∈ Finset.range (d + 1), u j i := by
  intro i hi
  obtain ⟨d, u, hd, hker, hpos, hm⟩ := hk i hi
  refine ⟨d, u, hd, hker, hpos, ?_⟩
  have hK : (0 : ℚ) < (2 : ℚ) ^ (midpointWidth n L + 1) := by positivity
  rw [one_div, inv_mul_le_iff₀ hK]
  rw [Nat.cast_pow, Nat.cast_ofNat] at hm
  exact hm

/-- Part (a) of Lemma 33 on `Rows n r` with the exact paper ceiling `paperSlackCap`
and the `⌈(D₀ + 1) * ‖c‖_∞ / ε⌉₊` bound at `ε = 1 / 2 ^ (midpointWidth n L + 1)`. -/
theorem paper_central_slacks {L D₀ : ℕ} (P : Rows n r)
    (hk : KernelBounds (overQ ∘ P.A) (overQ ∘ P.B) D₀ (2 ^ (midpointWidth n L + 1)))
    (x : ℕ → Vec n) (l : ℕ) (hx : ∀ t < l, P.Step (x t) (x (t + 1)))
    (t : ℕ) (lo : D₀ ≤ t) (up : t + D₀ < l)
    (i : Fin r) (hi : Supported (overQ ∘ P.A) (overQ ∘ P.B) i) :
    0 ≤ P.lhs i (x t, x (t + 1)) - P.rhs i ∧
      P.lhs i (x t, x (t + 1)) - P.rhs i ≤ (paperSlackCap n L D₀ P : ℤ) ∧
      ((P.lhs i (x t, x (t + 1)) - P.rhs i : ℤ) : ℚ) ≤
        (⌈((D₀ + 1 : ℕ) : ℚ) * Slacks.rhsInfNorm (fun j => (P.rhs j : ℚ)) /
          ((1 : ℚ) / 2 ^ (midpointWidth n L + 1))⌉₊ : ℚ) := by
  let A := overQ ∘ P.A
  let B := overQ ∘ P.B
  let c : Fin r → ℚ := fun j => (P.rhs j : ℚ)
  let ε : ℚ := (1 : ℚ) / 2 ^ (midpointWidth n L + 1)
  have hε : 0 < ε := by positivity
  have hw := midpoint_kernel_witness hk
  have hceil := paper_slack_ceiling A B c hε D₀ hw (fun s => castVec (x s)) l
    (fun s hs => (edgeQ_rows P _ _).mpr (hx s hs)) t lo up i hi
  have hslack_eq : slack A B c (fun s => castVec (x s)) t i =
      ((P.lhs i (x t, x (t + 1)) - P.rhs i : ℤ) : ℚ) := by
    simp only [slack, A, B, c, Function.comp_apply, embedQ_rows, Int.cast_sub]
  rw [hslack_eq] at hceil
  have hnorm_le : ((D₀ + 1 : ℕ) : ℚ) * Slacks.rhsInfNorm c / ε ≤
      (paperSlackCap n L D₀ P : ℚ) := by
    have h1 : Slacks.rhsInfNorm c ≤ (rowsRhsInf P : ℚ) := rhsInfNorm_rows_le P
    have hmul : ((D₀ + 1 : ℕ) : ℚ) * Slacks.rhsInfNorm c ≤
        ((D₀ + 1 : ℕ) : ℚ) * (rowsRhsInf P : ℚ) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    calc
      ((D₀ + 1 : ℕ) : ℚ) * Slacks.rhsInfNorm c / ε
          = ((D₀ + 1 : ℕ) : ℚ) * Slacks.rhsInfNorm c * (2 : ℚ) ^ (midpointWidth n L + 1) := by
        dsimp only [ε]
        rw [one_div, div_inv_eq_mul]
      _ ≤ ((D₀ + 1 : ℕ) : ℚ) * (rowsRhsInf P : ℚ) * (2 : ℚ) ^ (midpointWidth n L + 1) := by
        exact mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (paperSlackCap n L D₀ P : ℚ) := by
        rw [paperSlackCap, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hq0 : (0 : ℚ) ≤ ((P.lhs i (x t, x (t + 1)) - P.rhs i : ℤ) : ℚ) := hceil.1
  have hq1 : ((P.lhs i (x t, x (t + 1)) - P.rhs i : ℤ) : ℚ) ≤
      (paperSlackCap n L D₀ P : ℚ) := hceil.2.1.trans hnorm_le
  have hz0 : 0 ≤ P.lhs i (x t, x (t + 1)) - P.rhs i := by exact_mod_cast hq0
  have hz1 : P.lhs i (x t, x (t + 1)) - P.rhs i ≤ (paperSlackCap n L D₀ P : ℤ) := by
    exact_mod_cast hq1
  exact ⟨hz0, hz1, hceil.2.2⟩

/-- `CentralBounds` on `Rows n r` with the exact paper slack cap `paperSlackCap`. -/
theorem paper_quantitative_trim {L D₀ : ℕ} (P : Rows n r)
    (hk : KernelBounds (overQ ∘ P.A) (overQ ∘ P.B) D₀ (2 ^ (midpointWidth n L + 1))) :
    CentralBounds P D₀ (paperSlackCap n L D₀ P) := by
  classical
  let A := overQ ∘ P.A
  let B := overQ ∘ P.B
  let c : Fin r → ℚ := fun j => (P.rhs j : ℚ)
  let J := {i // Supported A B i}
  letI : Fintype J := by unfold J; infer_instance
  let s := Fintype.card J
  let e : Fin s ≃ J := (Fintype.equivFin J).symm
  let p : Fin s → Fin r := fun j => (e j).val
  refine ⟨s, p, fun i j g => e.injective (Subtype.ext g), ?_, ?_⟩
  · rintro k ⟨_, x, _, hx⟩
    refine ⟨fun t => x (D₀ + t), fun t ht j => ?_⟩
    have hcs := paper_central_slacks P hk x (k + D₀ + D₀) hx (D₀ + t)
      (by omega) (by omega) (p j) (e j).property
    rw [sub_eq, Function.comp_apply]
    simp only [← Nat.add_assoc]
    omega
  · rintro k ⟨x, hx⟩
    have g : ∀ t < k, ∀ i, Supported A B i →
        c i ≤ A i (castVec (x t)) + B i (castVec (x (t + 1))) := by
      intro t ht i hi
      obtain ⟨j, hj⟩ := e.surjective (⟨i, hi⟩ : J)
      have eq : p j = i := congrArg Subtype.val hj
      have a := (hx t ht j).1
      rw [sub_eq, Function.comp_apply, eq] at a
      simp only [A, B, c, Function.comp_apply, embedQ_rows, Int.cast_le]
      exact a
    obtain ⟨z, hz⟩ := extend_integer A B c k x g
    exact ⟨_, z, rfl, fun t ht => (edgeQ_rows P _ _).mp (hz t ht)⟩

/-- Part (b) of Lemma 33 on `Rows n r`: any length-`l` integer sequence satisfying
the supported rows `J` can be repaired to an integer path of the same length `l`
satisfying all rows of `P`. -/
theorem extend_integer_rows (P : Rows n r) (l : ℕ) (x : ℕ → Vec n)
    (hx : ∀ t < l, ∀ i, Supported (overQ ∘ P.A) (overQ ∘ P.B) i →
      P.rhs i ≤ P.lhs i (x t, x (t + 1))) :
    ∃ z : ℕ → Vec n, ∀ t < l, P.Step (z t) (z (t + 1)) := by
  have hx' : ∀ t < l, ∀ i, Supported (overQ ∘ P.A) (overQ ∘ P.B) i →
      (P.rhs i : ℚ) ≤ (overQ ∘ P.A) i (castVec (x t)) + (overQ ∘ P.B) i (castVec (x (t + 1))) := by
    intro t ht i hi
    simp only [Function.comp_apply, embedQ_rows, Int.cast_le]
    exact hx t ht i hi
  obtain ⟨z, hz⟩ := extend_integer (overQ ∘ P.A) (overQ ∘ P.B) (fun i => (P.rhs i : ℚ)) l x hx'
  exact ⟨z, fun t ht => (edgeQ_rows P _ _).mp (hz t ht)⟩

/-- Length-`l` consequence of `extend_integer_rows`. -/
theorem length_of_supported_path (P : Rows n r) (l : ℕ) (x : ℕ → Vec n)
    (hx : ∀ t < l, ∀ i, Supported (overQ ∘ P.A) (overQ ∘ P.B) i →
      P.rhs i ≤ P.lhs i (x t, x (t + 1))) :
    Length P l := by
  obtain ⟨z, hz⟩ := extend_integer_rows P l x hx
  exact ⟨z 0, z, rfl, hz⟩

/-- Empty-`J` specialization of Part (b): when no row is supported, an integer path
of every length `l` exists unconditionally. -/
theorem empty_support_all_lengths (P : Rows n r)
    (hJ : ∀ i : Fin r, ¬ Supported (overQ ∘ P.A) (overQ ∘ P.B) i) :
    ∀ l : ℕ, ∃ z : ℕ → Vec n, ∀ t < l, P.Step (z t) (z (t + 1)) := by
  intro l
  refine extend_integer_rows P l (fun _ => 0) fun _ _ i hi => (hJ i hi).elim

/-- When `J = ∅`, `Length P l` holds unconditionally for all `l : ℕ`. -/
theorem length_of_empty_support (P : Rows n r)
    (hJ : ∀ i : Fin r, ¬ Supported (overQ ∘ P.A) (overQ ∘ P.B) i) :
    ∀ l : ℕ, Length P l := by
  intro l
  obtain ⟨z, hz⟩ := empty_support_all_lengths P hJ l
  exact ⟨z 0, z, rfl, hz⟩

/-- Complete two-part Lemma 33 package on `Rows n r` from `InputBits P L` and
`Degree24 (qrows P.A) (qrows P.B) (midpointWidth n L + 1) D`. -/
theorem lemma33_complete {L D : ℕ} (P : Rows n r) (bits : InputBits P L)
    (degree : Degree24 (qrows P.A) (qrows P.B) (midpointWidth n L + 1) D) :
    (∃ (s : ℕ) (p : Fin s → Fin r), Function.Injective p ∧
      (∀ j, Supported (overQ ∘ P.A) (overQ ∘ P.B) (p j)) ∧
      (∀ i, Supported (overQ ∘ P.A) (overQ ∘ P.B) i → i ∈ Set.range p) ∧
      Trim P p (2 ^ D) (paperSlackCap n L (2 ^ D) P)) ∧
    (∀ (l : ℕ) (x : ℕ → Vec n),
      (∀ t < l, ∀ i, Supported (overQ ∘ P.A) (overQ ∘ P.B) i →
        P.rhs i ≤ P.lhs i (x t, x (t + 1))) →
      ∃ z : ℕ → Vec n, ∀ t < l, P.Step (z t) (z (t + 1))) ∧
    ((∀ i : Fin r, ¬ Supported (overQ ∘ P.A) (overQ ∘ P.B) i) → ∀ l : ℕ, Length P l) := by
  classical
  have hk := row_mass P bits degree
  let A := overQ ∘ P.A
  let B := overQ ∘ P.B
  let J := {i // Supported A B i}
  letI : Fintype J := by unfold J; infer_instance
  let s := Fintype.card J
  let e : Fin s ≃ J := (Fintype.equivFin J).symm
  let p : Fin s → Fin r := fun j => (e j).val
  refine ⟨⟨s, p, fun i j g => e.injective (Subtype.ext g), fun j => (e j).property, ?_, ?_⟩,
    extend_integer_rows P, length_of_empty_support P⟩
  · intro i hi
    obtain ⟨j, hj⟩ := e.surjective (⟨i, hi⟩ : J)
    exact ⟨j, congrArg Subtype.val hj⟩
  · refine ⟨?_, ?_⟩
    · rintro k ⟨_, x, _, hx⟩
      refine ⟨fun t => x (2 ^ D + t), fun t ht j => ?_⟩
      have hcs := paper_central_slacks P hk x (k + 2 ^ D + 2 ^ D) hx (2 ^ D + t)
        (by omega) (by omega) (p j) (e j).property
      rw [sub_eq, Function.comp_apply]
      simp only [← Nat.add_assoc]
      omega
    · rintro k ⟨x, hx⟩
      have g : ∀ t < k, ∀ i, Supported A B i →
          P.rhs i ≤ P.lhs i (x t, x (t + 1)) := by
        intro t ht i hi
        obtain ⟨j, hj⟩ := e.surjective (⟨i, hi⟩ : J)
        have eq : p j = i := congrArg Subtype.val hj
        have a := (hx t ht j).1
        rw [sub_eq, Function.comp_apply, eq] at a
        exact a
      exact length_of_supported_path P k x g

/-- Finite runtime check and explicit exponential length bound using the exact
paper slack cap `paperSlackCap` and `paperSlackBits`. -/
theorem lemma33_time_bound {L D : ℕ} (P : Rows n r) (bits : InputBits P L)
    (hrhs : rowsRhsInf P ≤ 2 ^ L)
    (degree : Degree24 (qrows P.A) (qrows P.B) (midpointWidth n L + 1) D) :
    (runtimeCheck P L (2 ^ D) (paperSlackCap n L (2 ^ D) P) = true ↔ FiniteRuntime P) ∧
    (FiniteRuntime P → ∀ k, Length P k →
      k < 2 ^ (exponent n L (max D (paperSlackBits n L D + 1)))) := by
  have hk := row_mass P bits degree
  have htrim := paper_quantitative_trim P hk
  have hd : 2 ^ D ≤ 2 ^ (max D (paperSlackBits n L D + 1)) :=
    Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have hu : paperSlackCap n L (2 ^ D) P + 1 ≤
      2 ^ (max D (paperSlackBits n L D + 1)) :=
    (paperSlackCap_succ_le_bits (le_refl (2 ^ D)) hrhs).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact ⟨runtimeCheck_iff P bits htrim,
    fun hfin k hklen => (uniform_bound P bits htrim hfin k hklen).trans_le (bound_bits hd hu)⟩

end Lemma33Package

section ComplexityBounds

open SLC.Complexity

private theorem multWidth_mono {n₁ n₂ L₁ L₂ : ℕ} (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) :
    PencilBasis.multWidth n₁ L₁ ≤ PencilBasis.multWidth n₂ L₂ := by
  unfold PencilBasis.multWidth
  gcongr

private theorem rowWidth_mono {n₁ n₂ L₁ L₂ : ℕ} (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) :
    PencilBasis.rowWidth n₁ L₁ ≤ PencilBasis.rowWidth n₂ L₂ := by
  unfold PencilBasis.rowWidth
  have hm := multWidth_mono hn hL
  omega

private theorem reverseWidth_mono {n₁ n₂ L₁ L₂ : ℕ} (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) :
    reverseWidth n₁ L₁ ≤ reverseWidth n₂ L₂ := by
  unfold reverseWidth
  have hr := rowWidth_mono hn hL
  gcongr

private theorem sumWidth_mono {n₁ n₂ L₁ L₂ W₁ W₂ : ℕ}
    (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) (hW : W₁ ≤ W₂) :
    sumWidth n₁ L₁ W₁ ≤ sumWidth n₂ L₂ W₂ := by
  unfold sumWidth
  gcongr

private theorem midpointWidth_mono {n₁ n₂ L₁ L₂ : ℕ} (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) :
    midpointWidth n₁ L₁ ≤ midpointWidth n₂ L₂ :=
  sumWidth_mono hn hL (reverseWidth_mono hn (Nat.succ_le_succ hL))

private theorem modulusWidth_mono {n₁ n₂ L₁ L₂ : ℕ} (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) :
    modulusWidth n₁ L₁ ≤ modulusWidth n₂ L₂ := by
  unfold modulusWidth
  have hr := rowWidth_mono hn hL
  gcongr

private theorem exponent_mono {n₁ n₂ L₁ L₂ K₁ K₂ : ℕ}
    (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) (hK : K₁ ≤ K₂) :
    exponent n₁ L₁ K₁ ≤ exponent n₂ L₂ K₂ := by
  unfold exponent
  have hm := modulusWidth_mono hn hL
  gcongr

private theorem runtimeExponent_mono {n₁ n₂ L₁ L₂ W₁ W₂ : ℕ}
    (hn : n₁ ≤ n₂) (hL : L₁ ≤ L₂) (hW : W₁ ≤ W₂) :
    runtimeExponent n₁ L₁ W₁ ≤ runtimeExponent n₂ L₂ W₂ := by
  unfold runtimeExponent
  exact exponent_mono hn hL (by omega)

private theorem multWidth_diag_polyTime :
    PolyTime (fun m => PencilBasis.multWidth m m) :=
  ((polyTime_id.add ((polyTime_id_add 1).mul polyTime_id)).add
    (polyTime_id_add 1) |>.addConst 3).mul
    ((polyTime_id.add ((polyTime_id_add 1).mul polyTime_id)).addConst 1)

private theorem rowWidth_diag_polyTime :
    PolyTime (fun m => PencilBasis.rowWidth m m) :=
  ((polyTime_id.constMul 2).add multWidth_diag_polyTime).addConst 2

private theorem reverseWidth_diag_polyBounded :
    PolyBounded (fun m => reverseWidth m (m + 1)) := by
  have hr : PolyBounded (fun m => PencilBasis.rowWidth m (m + 1)) :=
    polyBounded_of_le (fun m => rowWidth_mono (Nat.le_succ m) le_rfl)
      ((polyTime_id_add 1).comp rowWidth_diag_polyTime).poly
  have hf1 : PolyBounded (fun m => m * 3 + PencilBasis.rowWidth m (m + 1) + 3) :=
    polyBounded_add (polyBounded_add (polyBounded_mul polyBounded_id (polyBounded_const 3)) hr)
      (polyBounded_const 3)
  have hf2 : PolyBounded (fun m => m * 3 + 1) :=
    ((polyTime_id.mul (polyTime_const 3)).addConst 1).poly
  exact polyBounded_mul hf1 hf2

/-- `midpointWidth m m` is polynomially bounded in `m`. -/
theorem midpointWidth_diag_polyBounded :
    PolyBounded (fun m => midpointWidth m m) := by
  have hW : PolyBounded (fun m => reverseWidth m (m + 1)) := reverseWidth_diag_polyBounded
  have h1 : PolyBounded (fun m => m + (1 + 2 * reverseWidth m (m + 1))) :=
    polyBounded_add polyBounded_id
      (polyBounded_add (polyBounded_const 1) (polyBounded_mul (polyBounded_const 2) hW))
  have h2 : PolyBounded (fun m =>
      (m + (m + (2 + 2 * reverseWidth m (m + 1))) + 3) * (m + 1) + 1) :=
    polyBounded_add
      (polyBounded_mul
        (polyBounded_add
          (polyBounded_add polyBounded_id
            (polyBounded_add polyBounded_id
              (polyBounded_add (polyBounded_const 2) (polyBounded_mul (polyBounded_const 2) hW))))
          (polyBounded_const 3))
        (polyTime_id_add 1).poly)
      (polyBounded_const 1)
  exact polyBounded_add h1 h2

/-- `midpointWidth n L` is polynomially bounded in `n + L`. -/
theorem midpointWidth_polyBounded :
    ∃ p : Polynomial ℕ, ∀ n L : ℕ, midpointWidth n L ≤ p.eval (n + L) := by
  obtain ⟨p, hp⟩ := midpointWidth_diag_polyBounded
  exact ⟨p, fun n L => (midpointWidth_mono (Nat.le_add_right n L) (Nat.le_add_left L n)).trans
    (hp (n + L))⟩

/-- For fixed dimension `n`, `midpointWidth n L` is linear in `L` (`O_n(L)`). -/
theorem midpointWidth_linear (n : ℕ) :
    ∃ α β : ℕ, ∀ L : ℕ, midpointWidth n L ≤ α * L + β := by
  refine ⟨(2 * ((n + (n + 1) * n + 3) * (n * 3 + 1)) + 1) * (n + 2), midpointWidth n 0,
    fun L => ?_⟩
  rw [midpointWidth_affine n L]

/-- `paperSlackBits m m m` is polynomially bounded in `m`. -/
theorem paperSlackBits_diag_polyBounded :
    PolyBounded (fun m => paperSlackBits m m m) :=
  polyBounded_add
    (polyBounded_add (polyBounded_add polyBounded_id polyBounded_id) midpointWidth_diag_polyBounded)
    (polyBounded_const 2)

/-- `paperSlackBits n L dBits` is polynomially bounded in `n + L + dBits`. -/
theorem paperSlackBits_polyBounded :
    ∃ p : Polynomial ℕ, ∀ n L dBits : ℕ,
      paperSlackBits n L dBits ≤ p.eval (n + L + dBits) := by
  obtain ⟨p, hp⟩ := midpointWidth_polyBounded
  refine ⟨Polynomial.X + p + Polynomial.C 2, fun n L dBits => ?_⟩
  unfold paperSlackBits
  have hm := (hp n L).trans (monotone_eval_nat p (Nat.le_add_right (n + L) dBits))
  dsimp only at hm
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- For fixed `n` and `dBits`, `paperSlackBits n L dBits` is linear in `L` (`O_n(L)`). -/
theorem paperSlackBits_linear (n dBits : ℕ) :
    ∃ α β : ℕ, ∀ L : ℕ, paperSlackBits n L dBits ≤ α * L + β := by
  obtain ⟨α, β, h⟩ := midpointWidth_linear n
  refine ⟨α + 1, dBits + β + 2, fun L => ?_⟩
  unfold paperSlackBits
  have hm := h L
  nlinarith

/-- For fixed `n`, `paperSlackBits n L dBits` is linear in `L + dBits` (`O_n(L + dBits)`). -/
theorem paperSlackBits_joint_linear (n : ℕ) :
    ∃ α β : ℕ, ∀ L dBits : ℕ, paperSlackBits n L dBits ≤ α * (L + dBits) + β := by
  obtain ⟨α, β, h⟩ := midpointWidth_linear n
  refine ⟨α + 1, β + 2, fun L dBits => ?_⟩
  unfold paperSlackBits
  have hm := h L
  nlinarith

private theorem modulusWidth_diag_polyTime :
    PolyTime (fun m => modulusWidth m m) :=
  ((polyTime_id.add (rowWidth_diag_polyTime.addConst 1)).mul polyTime_id).addConst 1

/-- `runtimeExponent m m m` is polynomially bounded in `m`. -/
theorem runtimeExponent_diag_polyBounded :
    PolyBounded (fun m => runtimeExponent m m m) := by
  have hm := modulusWidth_diag_polyTime
  have hK : PolyTime (fun m => 2 * m + m + 2) :=
    ((polyTime_id.constMul 2).add polyTime_id).addConst 2
  have ht1 : PolyTime (fun m => modulusWidth m m * m) := hm.mul polyTime_id
  have ht2 : PolyTime (fun m => (2 * m + m + 2) * (2 * m * (m + 1))) :=
    hK.mul ((polyTime_id.constMul 2).mul (polyTime_id_add 1))
  have ht3 : PolyTime (fun m => m + 1) := polyTime_id_add 1
  exact (((ht1.add ht2).add ht3).add hK).addConst 2 |>.poly

/-- `runtimeExponent n L W` is polynomially bounded in `n + L + W`. -/
theorem runtimeExponent_polyBounded :
    ∃ p : Polynomial ℕ, ∀ n L W : ℕ, runtimeExponent n L W ≤ p.eval (n + L + W) := by
  obtain ⟨p, hp⟩ := runtimeExponent_diag_polyBounded
  refine ⟨p, fun n L W => ?_⟩
  refine (runtimeExponent_mono (by omega) (by omega) (by omega)).trans (hp (n + L + W))

/-- For fixed `n` and `W`, `runtimeExponent n L W` is linear in `L` (`O_n(L)`). -/
theorem runtimeExponent_linear (n W : ℕ) :
    ∃ α β : ℕ, ∀ L : ℕ, runtimeExponent n L W ≤ α * L + β := by
  refine ⟨(n + (n + 1) * n + 3) * n * n + (2 * n * (n + 1) + 1),
    2 * (2 * n * (n + 1) + 1) * W + runtimeExponent n 0 0, fun L => ?_⟩
  rw [runtimeExponent_affine n L W]
  omega

/-- For fixed `n`, `runtimeExponent n L W` is linear in `L + W` (`O_n(L + W)`). -/
theorem runtimeExponent_joint_linear (n : ℕ) :
    ∃ α β : ℕ, ∀ L W : ℕ, runtimeExponent n L W ≤ α * (L + W) + β := by
  refine ⟨((n + (n + 1) * n + 3) * n * n + (2 * n * (n + 1) + 1)) +
      2 * (2 * n * (n + 1) + 1),
    runtimeExponent n 0 0, fun L W => ?_⟩
  rw [runtimeExponent_affine n L W]
  simp only [add_mul, mul_add]
  omega

/-- Specialized Pólya degree cutoff from `PolyaAndDepthComplete` at degree `2 * n`,
grid height `2 ^ H_bits`, mesh/radius `2⁻¹ ^ H_bits`, and midpoint tolerance
`2⁻¹ ^ (midpointWidth n L + 2)`. -/
noncomputable def paperPolyaCutoff (n L H_bits : ℕ) : ℕ :=
  Saturated.Averaging.cutoffN (2 * n) (2 ^ H_bits) ((2 : ℝ)⁻¹ ^ H_bits)
    ((2 : ℝ)⁻¹ ^ (midpointWidth n L + 2))

/-- Bit-exponent bounding `paperPolyaCutoff n L H_bits`. -/
def polyaCutoffBits (n L H_bits : ℕ) : ℕ :=
  2 * n + 2 * H_bits + 2 * midpointWidth n L + 4

theorem paperPolyaCutoff_le_pow (n L H_bits : ℕ) :
    paperPolyaCutoff n L H_bits ≤ 2 ^ polyaCutoffBits n L H_bits := by
  unfold paperPolyaCutoff
  let M : ℕ := 2 * n + 2 * H_bits + 2 * midpointWidth n L + 2
  have hρ : (0 : ℝ) < (2 : ℝ)⁻¹ ^ H_bits := by positivity
  have hle := Saturated.Averaging.cutoffN_le (D := 2 * n) (H := (2 : ℝ) ^ H_bits)
    (ρ := (2 : ℝ)⁻¹ ^ H_bits) (ε := (2 : ℝ)⁻¹ ^ (midpointWidth n L + 2)) hρ
  have h2pow : ∀ a b : ℕ, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun a b hab =>
    pow_le_pow_right₀ (by norm_num) hab
  have hterm0 : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
    simpa only [pow_one] using h2pow 1 M (by dsimp [M]; omega)
  have hn_pow : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hterm1 : 2 * ((2 * n : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ H_bits)⁻¹ ≤ (2 : ℝ) ^ M := by
    have hinv : ((2 : ℝ)⁻¹ ^ H_bits)⁻¹ = (2 : ℝ) ^ H_bits := by
      rw [inv_pow, inv_inv]
    have h4n : 2 * (2 * n) ≤ 2 ^ (n + 2) := by
      have : 4 * n ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 (by omega)
      calc
        2 * (2 * n) = 4 * n := by ring
        _ ≤ 4 * 2 ^ n := this
        _ = 2 ^ (n + 2) := by rw [pow_add]; ring
    have h4nr : 2 * ((2 * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      have hcast : (((2 * (2 * n) : ℕ) : ℝ)) ≤ (((2 ^ (n + 2) : ℕ) : ℝ)) :=
        Nat.cast_le.mpr h4n
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    rw [hinv]
    calc
      2 * ((2 * n : ℕ) : ℝ) * (2 : ℝ) ^ H_bits
          ≤ (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ H_bits :=
        mul_le_mul_of_nonneg_right h4nr (by positivity)
      _ = (2 : ℝ) ^ (n + 2 + H_bits) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ M := h2pow _ M (by dsimp [M]; omega)
  have hterm2 : ((2 : ℝ) ^ H_bits) ^ 2 *
      (((2 * n : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ) ^ M := by
    have hsq : ((2 : ℝ) ^ H_bits) ^ 2 = (2 : ℝ) ^ (2 * H_bits) := by
      rw [← pow_mul, mul_comm]
    have hDnat : 2 * n + (2 * n) ^ 2 ≤ 2 ^ (2 * n + 2) := by
      have hlin : 2 * n + 1 ≤ 2 ^ (n + 1) := by
        rw [pow_succ']
        omega
      have hsq_id : (2 * n + 1) ^ 2 = 2 * n + (2 * n) ^ 2 + (2 * n + 1) := by ring
      calc
        2 * n + (2 * n) ^ 2 ≤ (2 * n + 1) ^ 2 := by omega
        _ ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
        _ = 2 ^ (2 * n + 2) := by rw [← pow_mul]; congr 1; ring
    have hDr : ((2 * n : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n + 2) := by
      have hcast : (((2 * n + (2 * n) ^ 2 : ℕ) : ℝ)) ≤ (((2 ^ (2 * n + 2) : ℕ) : ℝ)) :=
        Nat.cast_le.mpr hDnat
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcast
    rw [hsq]
    calc
      (2 : ℝ) ^ (2 * H_bits) * (((2 * n : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (2 * H_bits) * (2 : ℝ) ^ (2 * n + 2) :=
        mul_le_mul_of_nonneg_left hDr (by positivity)
      _ = (2 : ℝ) ^ (2 * H_bits + (2 * n + 2)) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ M := h2pow _ M (by dsimp [M]; omega)
  have hterm3 : ((2 : ℝ) ^ H_bits * (2 * (2 : ℝ)⁻¹ ^ (midpointWidth n L + 2))⁻¹) ^ 2 ≤
      (2 : ℝ) ^ M := by
    have h2ε : 2 * (2 : ℝ)⁻¹ ^ (midpointWidth n L + 2) =
        (2 : ℝ)⁻¹ ^ (midpointWidth n L + 1) := by
      rw [pow_succ']
      ring
    have hinv : ((2 : ℝ)⁻¹ ^ (midpointWidth n L + 1))⁻¹ =
        (2 : ℝ) ^ (midpointWidth n L + 1) := by
      rw [inv_pow, inv_inv]
    rw [h2ε, hinv, ← pow_add, ← pow_mul]
    have hexp : (H_bits + (midpointWidth n L + 1)) * 2 ≤ M := by
      dsimp [M]
      omega
    exact h2pow _ M hexp
  have hsum : (Saturated.Averaging.cutoffN (2 * n) (2 ^ H_bits) ((2 : ℝ)⁻¹ ^ H_bits)
      ((2 : ℝ)⁻¹ ^ (midpointWidth n L + 2)) : ℝ) ≤
      (2 : ℝ) ^ (polyaCutoffBits n L H_bits) := by
    calc
      (Saturated.Averaging.cutoffN (2 * n) (2 ^ H_bits) ((2 : ℝ)⁻¹ ^ H_bits)
          ((2 : ℝ)⁻¹ ^ (midpointWidth n L + 2)) : ℝ)
          ≤ 2 + 2 * ((2 * n : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ H_bits)⁻¹ +
              ((2 : ℝ) ^ H_bits) ^ 2 * (((2 * n : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) ^ 2) +
              ((2 : ℝ) ^ H_bits * (2 * (2 : ℝ)⁻¹ ^ (midpointWidth n L + 2))⁻¹) ^ 2 := hle
      _ ≤ (2 : ℝ) ^ M + (2 : ℝ) ^ M + (2 : ℝ) ^ M + (2 : ℝ) ^ M := by linarith
      _ = (2 : ℝ) ^ (M + 2) := by rw [pow_add]; ring
      _ = (2 : ℝ) ^ (polyaCutoffBits n L H_bits) :=
        congrArg ((2 : ℝ) ^ ·) (by dsimp [M, polyaCutoffBits])
  exact (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsum)

/-- `polyaCutoffBits m m m` is polynomially bounded in `m`. -/
theorem polyaCutoffBits_diag_polyBounded :
    PolyBounded (fun m => polyaCutoffBits m m m) :=
  polyBounded_add
    (polyBounded_add
      (polyBounded_add (polyBounded_mul (polyBounded_const 2) polyBounded_id)
        (polyBounded_mul (polyBounded_const 2) polyBounded_id))
      (polyBounded_mul (polyBounded_const 2) midpointWidth_diag_polyBounded))
    (polyBounded_const 4)

/-- `polyaCutoffBits n L H_bits` is polynomially bounded in `n + L + H_bits`. -/
theorem polyaCutoffBits_polyBounded :
    ∃ p : Polynomial ℕ, ∀ n L H_bits : ℕ,
      polyaCutoffBits n L H_bits ≤ p.eval (n + L + H_bits) := by
  obtain ⟨p, hp⟩ := midpointWidth_polyBounded
  refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p + Polynomial.C 4,
    fun n L H_bits => ?_⟩
  unfold polyaCutoffBits
  have hm : midpointWidth n L ≤ p.eval (n + L + H_bits) :=
    (hp n L).trans (monotone_eval_nat p (Nat.le_add_right (n + L) H_bits))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- `paperPolyaCutoff n L H_bits ≤ 2 ^ p.eval (n + L + H_bits)` for a polynomial `p`. -/
theorem paperPolyaCutoff_polyExp_bound :
    ∃ p : Polynomial ℕ, ∀ n L H_bits : ℕ,
      paperPolyaCutoff n L H_bits ≤ 2 ^ (p.eval (n + L + H_bits)) := by
  obtain ⟨p, hp⟩ := polyaCutoffBits_polyBounded
  exact ⟨p, fun n L H_bits =>
    (paperPolyaCutoff_le_pow n L H_bits).trans (Nat.pow_le_pow_right (by decide) (hp n L H_bits))⟩

/-- For fixed `n`, `polyaCutoffBits n L H_bits` is linear in `L + H_bits` (`O_n(L + H_bits)`). -/
theorem polyaCutoffBits_linear (n : ℕ) :
    ∃ α β : ℕ, ∀ L H_bits : ℕ, polyaCutoffBits n L H_bits ≤ α * (L + H_bits) + β := by
  obtain ⟨α, β, h⟩ := midpointWidth_linear n
  refine ⟨2 * α + 2, 2 * n + 2 * β + 4, fun L H_bits => ?_⟩
  unfold polyaCutoffBits
  have hm := h L
  nlinarith

/-- For fixed `n`, `paperPolyaCutoff n L H_bits ≤ 2 ^ (α * (L + H_bits) + β)`. -/
theorem paperPolyaCutoff_fixed_dim_bound (n : ℕ) :
    ∃ α β : ℕ, ∀ L H_bits : ℕ,
      paperPolyaCutoff n L H_bits ≤ 2 ^ (α * (L + H_bits) + β) := by
  obtain ⟨α, β, h⟩ := polyaCutoffBits_linear n
  exact ⟨α, β, fun L H_bits =>
    (paperPolyaCutoff_le_pow n L H_bits).trans (Nat.pow_le_pow_right (by decide) (h L H_bits))⟩

/-- For fixed `n` and `H_bits`, `paperPolyaCutoff n L H_bits ≤ 2 ^ (α * L + β)`. -/
theorem paperPolyaCutoff_linear_in_L (n H_bits : ℕ) :
    ∃ α β : ℕ, ∀ L : ℕ,
      paperPolyaCutoff n L H_bits ≤ 2 ^ (α * L + β) := by
  obtain ⟨α, β, h⟩ := polyaCutoffBits_linear n
  refine ⟨α, α * H_bits + β, fun L => ?_⟩
  refine (paperPolyaCutoff_le_pow n L H_bits).trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (h L H_bits).trans_eq (by ring)

end ComplexityBounds

end SLC.IntegerLift
