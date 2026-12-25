import SLC.Unconditional.VerifiersNPAndExpFinal2

/-!
# Complexity Membership Verifiers A (Final Module 3: Integer Depth `EXPTIME` Exports)

Proves `InEXPTIME Turing.turingCostModel` for:
- `SLC.Master.intDepthLeLang`,
- `SLC.Complexity.Thresholds.integerDepthThresholdLang`.
-/

namespace SLC.Unconditional.VerifiersA

open Matrix Finset
open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional
open SLC.Unconditional.Arith

section IntQRowsAndEquiv

private def intColEquiv (n s : ℕ) : Fin n ⊕ Fin s ≃ Fin (n + s) :=
  finSumFinEquiv

private def intQA {n r s : ℕ} (P : Rows n r) (v : Fin s → SLC.IntegerHull.ZEdge n)
    (i : Fin (3 * s + r + 2)) (j : Fin (n + s)) : ℤ :=
  if h1 : i.val < s then
    if hj : j.val < n then 0 else if j.val - n = i.val then 1 else 0
  else if h2 : i.val = s then
    if hj : j.val < n then 0 else 1
  else if h3 : i.val = s + 1 then
    if hj : j.val < n then 0 else -1
  else if h4 : i.val < 2 * s + 2 then
    if hj : j.val < n then 0 else if j.val - n = i.val - (s + 2) then 1 else 0
  else if h5 : i.val < 3 * s + 2 then
    if hj : j.val < n then 0 else if j.val - n = i.val - (2 * s + 2) then -1 else 0
  else
    let pi : Fin r := ⟨i.val - (3 * s + 2), by omega⟩
    if hj : j.val < n then P.A pi ⟨j.val, hj⟩
    else - P.lhs pi (v ⟨j.val - n, by omega⟩)

private def intQB {n r s : ℕ} (P : Rows n r)
    (i : Fin (3 * s + r + 2)) (j : Fin (n + s)) : ℤ :=
  if h12 : i.val < s + 2 then 0
  else if h4 : i.val < 2 * s + 2 then
    if hj : j.val < n then 0 else if j.val - n = i.val - (s + 2) then -1 else 0
  else if h5 : i.val < 3 * s + 2 then
    if hj : j.val < n then 0 else if j.val - n = i.val - (2 * s + 2) then 1 else 0
  else
    let pi : Fin r := ⟨i.val - (3 * s + 2), by omega⟩
    if hj : j.val < n then P.B pi ⟨j.val, hj⟩ else 0

private def intQc (r s : ℕ) (i : Fin (3 * s + r + 2)) : ℤ :=
  if i.val = s then 1
  else if i.val = s + 1 then -1
  else 0

def intQRows {n r s : ℕ} (P : Rows n r) (v : Fin s → SLC.IntegerHull.ZEdge n) :
    Rows (n + s) (3 * s + r + 2) :=
  SLC.Separations.Sync.rows (intQA P v) (intQB P) (intQc r s)

private theorem intQRows_over_iff {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n)
    (x y : SLC.IntegerHull.QVec (n + s)) :
    SLC.Separations.Over ℚ (intQRows P v) x y ↔
      SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1
        (SLC.IntegerHull.Box.decode (intColEquiv n s) x)
        (SLC.IntegerHull.Box.decode (intColEquiv n s) y) := by
  rw [SLC.IntegerHull.Aux.edge_iff]
  let x1 : Fin n → ℚ := fun j => x ⟨j.val, by omega⟩
  let x2 : Fin s → ℚ := fun k => x ⟨n + k.val, by omega⟩
  let y1 : Fin n → ℚ := fun j => y ⟨j.val, by omega⟩
  let y2 : Fin s → ℚ := fun k => y ⟨n + k.val, by omega⟩
  have hdecx : SLC.IntegerHull.Box.decode (intColEquiv n s) x = (x1, x2) := rfl
  have hdecy : SLC.IntegerHull.Box.decode (intColEquiv n s) y = (y1, y2) := rfl
  rw [hdecx, hdecy]
  dsimp only
  have hsum_split : ∀ (f : Fin (n + s) → ℚ),
      ∑ j : Fin (n + s), f j =
        (∑ j : Fin n, f ⟨j.val, by omega⟩) + ∑ k : Fin s, f ⟨n + k.val, by omega⟩ := fun f => by
    rw [Fin.sum_univ_add]; rfl
  have hrow_eval : ∀ (i : Fin (3 * s + r + 2)),
      (∑ j : Fin (n + s), (intQA P v i j : ℚ) * x j) +
        (∑ j : Fin (n + s), (intQB P i j : ℚ) * y j) =
      if h1 : i.val < s then x2 ⟨i.val, h1⟩
      else if h2 : i.val = s then ∑ k : Fin s, x2 k
      else if h3 : i.val = s + 1 then -(∑ k : Fin s, x2 k)
      else if h4 : i.val < 2 * s + 2 then x2 ⟨i.val - (s + 2), by omega⟩ - y2 ⟨i.val - (s + 2), by omega⟩
      else if h5 : i.val < 3 * s + 2 then -x2 ⟨i.val - (2 * s + 2), by omega⟩ + y2 ⟨i.val - (2 * s + 2), by omega⟩
      else
        let pi : Fin r := ⟨i.val - (3 * s + 2), by omega⟩
        (∑ j : Fin n, ((P.A pi j : ℚ) * x1 j + (P.B pi j : ℚ) * y1 j)) -
          ∑ k : Fin s, x2 k * (P.lhs pi (v k) : ℚ) := by
    intro i
    rw [hsum_split, hsum_split]
    by_cases h1 : i.val < s
    · have h1B : i.val < s + 2 := by omega
      simp only [intQA, intQB, h1, h1B, ↓reduceDIte,
        show ∀ j : Fin n, j.val < n from fun j => j.isLt,
        show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
        Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single ⟨i.val, h1⟩]
      · simp [x2]
      · intro k _ hk
        have hne : k.val ≠ i.val := fun heq => hk (Fin.ext heq)
        simp [Nat.add_sub_cancel_left, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · by_cases h2 : i.val = s
      · have h2B : i.val < s + 2 := by omega
        simp only [intQA, intQB, h1, h2B, ↓reduceDIte, dif_pos h2,
          show ∀ j : Fin n, j.val < n from fun j => j.isLt,
          show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
          Int.cast_zero, Int.cast_one, zero_mul, one_mul, Finset.sum_const_zero,
          add_zero, zero_add, x2]
      · by_cases h3 : i.val = s + 1
        · have h3B : i.val < s + 2 := by omega
          simp only [intQA, intQB, h1, h2, h3B, ↓reduceDIte, dif_pos h3,
            show ∀ j : Fin n, j.val < n from fun j => j.isLt,
            show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
            Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, neg_mul, one_mul,
            Finset.sum_const_zero, add_zero, zero_add, x2, Finset.sum_neg_distrib]
        · by_cases h4 : i.val < 2 * s + 2
          · have hnB : ¬ i.val < s + 2 := by omega
            simp only [intQA, intQB, h1, h2, h3, h4, hnB, ↓reduceDIte,
              show ∀ j : Fin n, j.val < n from fun j => j.isLt,
              show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
              Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
            rw [Finset.sum_eq_single ⟨i.val - (s + 2), by omega⟩,
              Finset.sum_eq_single ⟨i.val - (s + 2), by omega⟩]
            · simp [x2, y2, sub_eq_add_neg]
            · intro k _ hk
              have hne : k.val ≠ i.val - (s + 2) := fun heq => hk (Fin.ext heq)
              simp [Nat.add_sub_cancel_left, hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro k _ hk
              have hne : k.val ≠ i.val - (s + 2) := fun heq => hk (Fin.ext heq)
              simp [Nat.add_sub_cancel_left, hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · by_cases h5 : i.val < 3 * s + 2
            · have hnB : ¬ i.val < s + 2 := by omega
              simp only [intQA, intQB, h1, h2, h3, h4, h5, hnB, ↓reduceDIte,
                show ∀ j : Fin n, j.val < n from fun j => j.isLt,
                show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
                Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
              rw [Finset.sum_eq_single ⟨i.val - (2 * s + 2), by omega⟩,
                Finset.sum_eq_single ⟨i.val - (2 * s + 2), by omega⟩]
              · simp [x2, y2]
              · intro k _ hk
                have hne : k.val ≠ i.val - (2 * s + 2) := fun heq => hk (Fin.ext heq)
                simp [Nat.add_sub_cancel_left, hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro k _ hk
                have hne : k.val ≠ i.val - (2 * s + 2) := fun heq => hk (Fin.ext heq)
                simp [Nat.add_sub_cancel_left, hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · have hnB : ¬ i.val < s + 2 := by omega
              simp only [intQA, intQB, h1, h2, h3, h4, h5, hnB, ↓reduceDIte, Int.cast_zero, zero_mul,
                Finset.sum_const_zero, add_zero, Nat.add_sub_cancel_left]
              simp only [show ∀ j : Fin n, j.val < n from fun j => j.isLt, ↓reduceDIte,
                show ∀ k : Fin s, ¬ n + k.val < n from fun k => by omega,
                Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_zero, zero_mul,
                Finset.sum_const_zero, add_zero]
              have hsumAB :
                  (∑ j : Fin n, (P.A ⟨i.val - (3 * s + 2), by omega⟩ ⟨j.val, j.isLt⟩ : ℚ) * x1 j) +
                  (∑ j : Fin n, (P.B ⟨i.val - (3 * s + 2), by omega⟩ ⟨j.val, j.isLt⟩ : ℚ) * y1 j) =
                  ∑ j : Fin n, ((P.A ⟨i.val - (3 * s + 2), by omega⟩ j : ℚ) * x1 j +
                    (P.B ⟨i.val - (3 * s + 2), by omega⟩ j : ℚ) * y1 j) := by
                rw [← Finset.sum_add_distrib]
              have hsumL :
                  (∑ k : Fin s, (P.lhs ⟨i.val - (3 * s + 2), by omega⟩ (v k) : ℚ) * x2 k) =
                  ∑ k : Fin s, x2 k * (P.lhs ⟨i.val - (3 * s + 2), by omega⟩ (v k) : ℚ) :=
                Finset.sum_congr rfl fun k _ => mul_comm _ _
              dsimp only [x1, x2, y1] at hsumAB hsumL
              rw [← hsumAB, hsumL]
              ring
  constructor
  · intro hover
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hk := hover ⟨k.val, by omega⟩
      unfold intQRows at hk
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hk
      rw [hrow_eval] at hk
      simp [intQc, k.isLt, show ¬ k.val = s by omega, show ¬ k.val = s + 1 by omega] at hk
      exact hk
    · have hs_lo := hover ⟨s, by omega⟩
      have hs_hi := hover ⟨s + 1, by omega⟩
      unfold intQRows at hs_lo hs_hi
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hs_lo hs_hi
      rw [hrow_eval] at hs_lo hs_hi
      simp only [intQc, ↓reduceIte, ↓reduceDIte, show ¬ s < s by omega, show s + 1 ≠ s by omega,
        show ¬ s + 1 < s by omega, Int.cast_one, Int.cast_neg] at hs_lo hs_hi
      linarith
    · ext k
      have hlo := hover ⟨s + 2 + k.val, by omega⟩
      have hhi := hover ⟨2 * s + 2 + k.val, by omega⟩
      unfold intQRows at hlo hhi
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hlo hhi
      rw [hrow_eval] at hlo hhi
      simp only [intQc, show s + 2 + k.val ≠ s by omega, show s + 2 + k.val ≠ s + 1 by omega,
        show ¬ s + 2 + k.val < s by omega, show s + 2 + k.val < 2 * s + 2 by omega,
        show 2 * s + 2 + k.val ≠ s by omega, show 2 * s + 2 + k.val ≠ s + 1 by omega,
        show ¬ 2 * s + 2 + k.val < s by omega, show ¬ 2 * s + 2 + k.val < 2 * s + 2 by omega,
        show 2 * s + 2 + k.val < 3 * s + 2 by omega,
        ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Int.cast_zero] at hlo hhi
      linarith
    · intro pi
      have hpi := hover ⟨3 * s + 2 + pi.val, by omega⟩
      unfold intQRows at hpi
      rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B] at hpi
      rw [hrow_eval] at hpi
      simp only [intQc, show 3 * s + 2 + pi.val ≠ s by omega, show 3 * s + 2 + pi.val ≠ s + 1 by omega,
        show ¬ 3 * s + 2 + pi.val < s by omega, show ¬ 3 * s + 2 + pi.val < 2 * s + 2 by omega,
        show ¬ 3 * s + 2 + pi.val < 3 * s + 2 by omega, ↓reduceIte, ↓reduceDIte,
        Nat.add_sub_cancel_left, Int.cast_zero] at hpi
      change 0 ≤ SLC.IntegerHull.form P pi (((x1, y1) - ∑ k : Fin s, x2 k • SLC.IntegerHull.liftPair (v k)))
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, SLC.IntegerHull.form_lift]
      change 0 ≤ (SLC.Chain.row (fun j => (P.A pi j : ℚ)) x1 +
          SLC.Chain.row (fun j => (P.B pi j : ℚ)) y1) -
        ∑ k : Fin s, x2 k * (P.lhs pi (v k) : ℚ)
      simp only [SLC.Chain.row_apply, ← Finset.sum_add_distrib]
      exact hpi
  · rintro ⟨hnn, hmass, hstay, hray⟩ i
    unfold intQRows
    rw [SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B]
    rw [hrow_eval]
    by_cases h1 : i.val < s
    · simpa [intQc, h1, show i.val ≠ s by omega, show i.val ≠ s + 1 by omega] using hnn ⟨i.val, h1⟩
    · by_cases h2 : i.val = s
      · simpa [intQc, h1, h2] using hmass.ge
      · by_cases h3 : i.val = s + 1
        · simp [intQc, h1, h2, h3, hmass]
        · by_cases h4 : i.val < 2 * s + 2
          · have hk := congrFun hstay ⟨i.val - (s + 2), by omega⟩
            simp only [intQc, h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Int.cast_zero]
            change 0 ≤ x2 ⟨i.val - (s + 2), _⟩ - y2 ⟨i.val - (s + 2), _⟩
            linarith
          · by_cases h5 : i.val < 3 * s + 2
            · have hk := congrFun hstay ⟨i.val - (2 * s + 2), by omega⟩
              simp only [intQc, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte, Int.cast_zero]
              change 0 ≤ -x2 ⟨i.val - (2 * s + 2), _⟩ + y2 ⟨i.val - (2 * s + 2), _⟩
              linarith
            · have hpi := hray ⟨i.val - (3 * s + 2), by omega⟩
              change 0 ≤ SLC.IntegerHull.form P ⟨i.val - (3 * s + 2), _⟩
                (((x1, y1) - ∑ k : Fin s, x2 k • SLC.IntegerHull.liftPair (v k))) at hpi
              rw [map_sub, map_sum] at hpi
              simp only [map_smul, smul_eq_mul, SLC.IntegerHull.form_lift] at hpi
              change 0 ≤ (SLC.Chain.row (fun j => (P.A ⟨i.val - (3 * s + 2), _⟩ j : ℚ)) x1 +
                  SLC.Chain.row (fun j => (P.B ⟨i.val - (3 * s + 2), _⟩ j : ℚ)) y1) -
                ∑ k : Fin s, x2 k * (P.lhs ⟨i.val - (3 * s + 2), _⟩ (v k) : ℚ) at hpi
              simp only [SLC.Chain.row_apply, ← Finset.sum_add_distrib] at hpi
              simp only [intQc, h1, h2, h3, h4, h5, ↓reduceIte, ↓reduceDIte, Int.cast_zero]
              exact hpi

theorem intQRows_depth_iff {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n) (k : ℕ) :
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ (intQRows P v)) k ↔
      ∃ a b, SLC.Chain.Rank (K := ℚ)
        (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1) k a b := by
  constructor
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp (SLC.IntegerHull.Box.encodeAux (intColEquiv n s)), b, fun x y hx => ?_⟩
    apply rk _ _
    rw [intQRows_over_iff, SLC.IntegerHull.Box.decode_encode, SLC.IntegerHull.Box.decode_encode]
    exact hx
  · rintro ⟨a, b, rk⟩
    exact ⟨fun i => (a i).comp (SLC.IntegerHull.Box.decode (intColEquiv n s)), b,
      fun x y hx => rk _ _ ((intQRows_over_iff P v x y).mp hx)⟩

theorem intDepth_allEdges_equiv {n r s b ρ : ℕ} (P : Rows n r)
    (hht : SLC.IntegerHull.Box.Height P (2 ^ b)) (hr : r < 2 ^ ρ)
    (v : Fin s → SLC.IntegerHull.ZEdge n)
    (hok : ∀ i : Fin s, SLC.IntegerHull.valid P (v i))
    (hcov : ∀ z : SLC.IntegerHull.ZEdge n,
      SLC.IntegerHull.valid P z →
      SLC.IntegerHull.Box.Fits (SLC.IntegerHull.Box.edgeBits n b ρ) z →
      ∃ i : Fin s, v i = z) :
    (SLC.IntegerHull.IntegerDepth P.Step 0 ↔ s = 0) ∧
    (∀ k' : ℕ, SLC.IntegerHull.IntegerRank P.Step k' ↔
      SLC.IntegerHull.Depth (SLC.Separations.Over ℚ (intQRows P v)) (k' + 1)) := by
  classical
  have hlist := SLC.IntegerHull.Box.integer_list P (Nat.one_le_two_pow) hht
  obtain ⟨I, _, w, _, hw_ok, hne, hw_rank⟩ := hlist
  have hfits_w : ∀ i : I, SLC.IntegerHull.Box.Fits (SLC.IntegerHull.Box.edgeBits n b ρ) (w i) :=
    fun i => (hw_ok i).2.fits hr
  constructor
  · rw [SLC.IntegerHull.integerDepth_zero]
    constructor
    · intro no
      by_contra hs0
      have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      have hv0 := hok ⟨0, hs_pos⟩
      exact no (v ⟨0, hs_pos⟩).1 (v ⟨0, hs_pos⟩).2 hv0
    · intro hs0 x y hxy
      obtain ⟨i₀⟩ := hne ⟨x, y, hxy⟩
      obtain ⟨j, _⟩ := hcov (w i₀) (hw_ok i₀).1 (hfits_w i₀)
      subst hs0
      exact Fin.elim0 j
  · intro k'
    rw [intQRows_depth_iff, ← SLC.IntegerHull.Aux.rank_iff]
    constructor
    · intro hrank
      rw [SLC.IntegerHull.rank_iff_hull] at hrank
      exact hrank.mono fun x y hgen =>
        SLC.IntegerHull.generated_in_hull (fun i => SLC.IntegerHull.Conv.single (hok i)) hgen
    · intro hrank
      choose idx hidx using fun i : I => hcov (w i) (hw_ok i).1 (hfits_w i)
      refine (hw_rank k').mpr (hrank.mono fun x y ⟨z, hconv, hray⟩ => ?_)
      obtain ⟨c, hc_nn, hc_sum, rfl⟩ := (SLC.IntegerHull.fixed_weights _ _).mp hconv
      refine ⟨_, (SLC.IntegerHull.fixed_weights _ _).mpr
        ⟨fun j => ∑ i : I, if idx i = j then c i else 0,
          fun j => Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hc_nn i; exact le_rfl],
          ?_, ?_⟩, hray⟩
      · rw [Finset.sum_comm]
        simp [hc_sum]
      · simp_rw [Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hidx i]

end IntQRowsAndEquiv

section IntBuildQ

theorem not_isEmpty_ite_boolWord (b : Bool) :
    (!(if b = true then ([true] : Word) else []).isEmpty) = b := by
  cases b <;> rfl

lemma unaryLtWord_unary (a b : ℕ) :
    unaryLtWord (unary a) (unary b) = boolWord (decide (a < b)) := by
  rw [unaryLtWord_eq, length_unary, length_unary]

def intDotWord (wa wb : Word) : Word :=
  fst (ratDotWord (listMapWord (fun z => pair z [true]) wa) (listMapWord (fun z => pair z [true]) wb))

theorem polyTime_intDot (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intDotWord (fa x) (fb x)) :=
  kit.comp kit.fst (polyTime_ratDot kit
    (polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) ha)
    (polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) hb))

private theorem encodeRat_intCast (z : ℤ) : encodeRat (z : ℚ) = pair (encodeInt z) [true] := by
  have h1 : encodeNat 1 = [true] := by decide
  simp [encodeRat, h1]

theorem intDotWord_encodeFinVec {n : ℕ} (u v : Fin n → ℤ) :
    intDotWord (encodeList encodeInt (List.ofFn u)) (encodeList encodeInt (List.ofFn v)) =
      encodeInt (∑ i : Fin n, u i * v i) := by
  unfold intDotWord
  rw [encodeList_eq_encodeList_id encodeInt, listMapWord_encodeList,
    encodeList_eq_encodeList_id encodeInt, listMapWord_encodeList]
  have hmap : ∀ (f : Fin n → ℤ),
      encodeList id ((List.ofFn f).map (fun z => pair (encodeInt z) [true])) =
        encodeFinVec encodeRat (fun i => (f i : ℚ)) := by
    intro f
    rw [encodeFinVec_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn, encodeRat_intCast]
  have hcomp : ((fun z => pair z [true]) ∘ encodeInt) = fun z => pair (encodeInt z) [true] := rfl
  rw [List.map_map, hcomp, hmap u, List.map_map, hcomp, hmap v, ratDotWord_encodeFinVec]
  have hsum : (∑ i : Fin n, (u i : ℚ) * (v i : ℚ)) = ((∑ i : Fin n, u i * v i : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hsum, encodeRat_intCast, fst_pair]

private def intBuildQAColCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst (fst st))
  let uS := sndWord (fst (fst st))
  let ui := fst (sndWord (fst st))
  let wRows := fst (sndWord st)
  let wv := sndWord (sndWord st)
  let uj := sndWord p
  let u2s2 := true :: true :: (uS ++ uS)
  let u3s2 := true :: true :: (uS ++ uS ++ uS)
  if !(unaryLtWord ui uS).isEmpty then
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == ui) then [false, true] else [false, false]
  else if (ui == uS) then
    if !(unaryLtWord uj uN).isEmpty then [false, false] else [false, true]
  else if (ui == true :: uS) then
    if !(unaryLtWord uj uN).isEmpty then [false, false] else [true, true]
  else if !(unaryLtWord ui u2s2).isEmpty then
    let uk := unarySubWord ui (true :: true :: uS)
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [false, true] else [false, false]
  else if !(unaryLtWord ui u3s2).isEmpty then
    let uk := unarySubWord ui u2s2
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [true, true] else [false, false]
  else
    let upi := unarySubWord ui u3s2
    let wRow := listGetWord upi wRows
    let wa := snd3 wRow
    let wb := thd3 wRow
    if !(unaryLtWord uj uN).isEmpty then listGetWord uj wa
    else
      let uk := unarySubWord uj uN
      let wEdge := listGetWord uk wv
      intNegWord (intAddWord (intDotWord wa (fst wEdge)) (intDotWord wb (sndWord wEdge)))

private theorem polyTime_intBuildQAColCand (kit : PolyTimeKit) :
    TMPolyTime intBuildQAColCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst st))
  have uS := kit.comp kit.snd (kit.comp kit.fst (kit.comp kit.fst st))
  have ui := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.fst st))
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have wv := kit.comp kit.snd (kit.comp kit.snd st)
  have uj := kit.snd
  have uS1 := kit.comp (kit.cons true) uS
  have uS2 := kit.comp (kit.cons true) uS1
  have u2S := kit.append uS uS
  have u2s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u2S)
  have u3S := kit.append u2S uS
  have u3s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u3S)
  have hjN := polyTime_unaryLt kit uj uN
  have hjk := polyTime_unarySub kit uj uN
  have hb0 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk ui) (kit.const [false, true]) (kit.const [false, false]))
  have hb1 := kit.ite hjN (kit.const [false, false]) (kit.const [false, true])
  have hb2 := kit.ite hjN (kit.const [false, false]) (kit.const [true, true])
  have uk3 := polyTime_unarySub kit ui uS2
  have hb3 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk3) (kit.const [false, true]) (kit.const [false, false]))
  have uk4 := polyTime_unarySub kit ui u2s2
  have hb4 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk4) (kit.const [true, true]) (kit.const [false, false]))
  have upi := polyTime_unarySub kit ui u3s2
  have wRow := polyTime_listGet kit upi wRows
  have wa := polyTime_snd3 kit wRow
  have wb := polyTime_thd3 kit wRow
  have wEdge := polyTime_listGet kit hjk wv
  have hdotNeg := polyTime_intNeg kit (polyTime_intAdd kit
    (polyTime_intDot kit wa (kit.comp kit.fst wEdge))
    (polyTime_intDot kit wb (kit.comp kit.snd wEdge)))
  have hb5 := kit.ite hjN (polyTime_listGet kit uj wa) hdotNeg
  have hall := kit.ite (polyTime_unaryLt kit ui uS) hb0
    (kit.ite (kit.wordEq ui uS) hb1
      (kit.ite (kit.wordEq ui uS1) hb2
        (kit.ite (polyTime_unaryLt kit ui u2s2) hb3
          (kit.ite (polyTime_unaryLt kit ui u3s2) hb4 hb5))))
  refine tmpoly_congr (fun p => ?_) hall
  unfold intBuildQAColCand
  dsimp only
  simp only [not_isEmpty_ite_boolWord]

private def intBuildQBColCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst (fst st))
  let uS := sndWord (fst (fst st))
  let ui := fst (sndWord (fst st))
  let wRows := fst (sndWord st)
  let uj := sndWord p
  let u2s2 := true :: true :: (uS ++ uS)
  let u3s2 := true :: true :: (uS ++ uS ++ uS)
  if !(unaryLtWord ui (true :: true :: uS)).isEmpty then [false, false]
  else if !(unaryLtWord ui u2s2).isEmpty then
    let uk := unarySubWord ui (true :: true :: uS)
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [true, true] else [false, false]
  else if !(unaryLtWord ui u3s2).isEmpty then
    let uk := unarySubWord ui u2s2
    if !(unaryLtWord uj uN).isEmpty then [false, false]
    else if (unarySubWord uj uN == uk) then [false, true] else [false, false]
  else
    let upi := unarySubWord ui u3s2
    let wRow := listGetWord upi wRows
    let wb := thd3 wRow
    if !(unaryLtWord uj uN).isEmpty then listGetWord uj wb else [false, false]

private theorem polyTime_intBuildQBColCand (kit : PolyTimeKit) :
    TMPolyTime intBuildQBColCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst st))
  have uS := kit.comp kit.snd (kit.comp kit.fst (kit.comp kit.fst st))
  have ui := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.fst st))
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have uj := kit.snd
  have uS2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) uS)
  have u2S := kit.append uS uS
  have u2s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u2S)
  have u3S := kit.append u2S uS
  have u3s2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u3S)
  have hjN := polyTime_unaryLt kit uj uN
  have hjk := polyTime_unarySub kit uj uN
  have uk3 := polyTime_unarySub kit ui uS2
  have hb3 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk3) (kit.const [true, true]) (kit.const [false, false]))
  have uk4 := polyTime_unarySub kit ui u2s2
  have hb4 := kit.ite hjN (kit.const [false, false])
    (kit.ite (kit.wordEq hjk uk4) (kit.const [false, true]) (kit.const [false, false]))
  have upi := polyTime_unarySub kit ui u3s2
  have wRow := polyTime_listGet kit upi wRows
  have wb := polyTime_thd3 kit wRow
  have hb5 := kit.ite hjN (polyTime_listGet kit uj wb) (kit.const [false, false])
  have hall := kit.ite (polyTime_unaryLt kit ui uS2) (kit.const [false, false])
    (kit.ite (polyTime_unaryLt kit ui u2s2) hb3
      (kit.ite (polyTime_unaryLt kit ui u3s2) hb4 hb5))
  refine tmpoly_congr (fun p => ?_) hall
  unfold intBuildQBColCand
  dsimp only
  simp only [not_isEmpty_ite_boolWord]

private def intBuildQRowCand (p : Word) : Word :=
  let st := fst p
  let uN := fst (fst st)
  let uS := sndWord (fst st)
  let wRows := fst (sndWord st)
  let wv := sndWord (sndWord st)
  let ui := sndWord p
  let uNS := uN ++ uS
  let wc := if (ui == uS) then [false, true]
    else if (ui == true :: uS) then [true, true]
    else [false, false]
  let stRow := pair (pair (pair uN uS) (pair ui uNS)) (pair wRows wv)
  let wa := ofFnUnaryWithWord intBuildQAColCand uNS stRow
  let wb := ofFnUnaryWithWord intBuildQBColCand uNS stRow
  pair wc (pair wa wb)

private theorem polyTime_intBuildQRowCand (kit : PolyTimeKit) :
    TMPolyTime intBuildQRowCand := by
  have st := kit.fst
  have uN := kit.comp kit.fst (kit.comp kit.fst st)
  have uS := kit.comp kit.snd (kit.comp kit.fst st)
  have wRows := kit.comp kit.fst (kit.comp kit.snd st)
  have wv := kit.comp kit.snd (kit.comp kit.snd st)
  have ui := kit.snd
  have uNS := kit.append uN uS
  have uS1 := kit.comp (kit.cons true) uS
  have wc := kit.ite (kit.wordEq ui uS) (kit.const [false, true])
    (kit.ite (kit.wordEq ui uS1) (kit.const [true, true]) (kit.const [false, false]))
  have stRow := kit.pair_fun (kit.pair_fun (kit.pair_fun uN uS) (kit.pair_fun ui uNS))
    (kit.pair_fun wRows wv)
  have wa := polyTime_ofFnUnaryWith2 kit (polyTime_intBuildQAColCand kit) uNS stRow
  have wb := polyTime_ofFnUnaryWith2 kit (polyTime_intBuildQBColCand kit) uNS stRow
  refine tmpoly_congr (fun p => ?_) (kit.pair_fun wc (kit.pair_fun wa wb))
  unfold intBuildQRowCand
  dsimp only
  simp only [not_isEmpty_ite_boolWord]

def intBuildQWord (uN uR wRows uS wv : Word) : Word :=
  let uNS := uN ++ uS
  let u3s_r_2 := true :: true :: (uS ++ uS ++ uS ++ uR)
  let wRowsQ := ofFnUnaryWithWord intBuildQRowCand u3s_r_2
    (pair (pair uN uS) (pair wRows wv))
  pair uNS (pair u3s_r_2 wRowsQ)

theorem polyTime_intBuildQ (kit : PolyTimeKit) {fN fR fRows fS fv : Word → Word}
    (hN : TMPolyTime fN) (hR : TMPolyTime fR) (hRows : TMPolyTime fRows)
    (hS : TMPolyTime fS) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => intBuildQWord (fN x) (fR x) (fRows x) (fS x) (fv x)) := by
  have uNS := kit.append hN hS
  have u3sr := kit.append (kit.append (kit.append hS hS) hS) hR
  have u3s_r_2 := kit.comp (kit.cons true) (kit.comp (kit.cons true) u3sr)
  have st := kit.pair_fun (kit.pair_fun hN hS) (kit.pair_fun hRows hv)
  have wRowsQ := polyTime_ofFnUnaryWith2 kit (polyTime_intBuildQRowCand kit) u3s_r_2 st
  exact kit.pair_fun uNS (kit.pair_fun u3s_r_2 wRowsQ)

theorem intBuildQWord_encode {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n) :
    intBuildQWord (unary n) (unary r) (thd3 (encodePackedRows ⟨n, r, P⟩)) (unary s)
        (encodeList encodeZEdge (List.ofFn v)) =
      encodePackedRows ⟨n + s, 3 * s + r + 2, intQRows P v⟩ := by
  have h0 : encodeInt 0 = [false, false] := by decide
  have h1 : encodeInt 1 = [false, true] := by decide
  have hm1 : encodeInt (-1) = [true, true] := by decide
  unfold intBuildQWord encodePackedRows
  dsimp only
  have huNS : unary n ++ unary s = unary (n + s) := (List.replicate_add n s true).symm
  have hu3sr2 : true :: true :: (unary s ++ unary s ++ unary s ++ unary r) = unary (3 * s + r + 2) := by
    change true :: true :: (List.replicate s true ++ List.replicate s true ++ List.replicate s true ++ List.replicate r true) =
      List.replicate (3 * s + r + 2) true
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
      ← List.replicate_succ, ← List.replicate_succ]
    congr 1; omega
  have hwRows : thd3 (pair (unary n) (pair (unary r)
      (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))))) =
      encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) := by
    simp [thd3, fst_pair, sndWord_pair]
  have hu2s : unary s ++ unary s = unary (2 * s) := by
    change List.replicate s true ++ List.replicate s true = List.replicate (2 * s) true
    rw [← List.replicate_add]; congr 1; omega
  have hu2s2 : true :: true :: unary (2 * s) = unary (2 * s + 2) := by
    change true :: true :: List.replicate (2 * s) true = List.replicate (2 * s + 2) true
    rw [← List.replicate_succ, ← List.replicate_succ]
  have hu3s : unary s ++ unary s ++ unary s = unary (3 * s) := by
    change List.replicate s true ++ List.replicate s true ++ List.replicate s true = List.replicate (3 * s) true
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
  have hu3s2 : true :: true :: unary (3 * s) = unary (3 * s + 2) := by
    change true :: true :: List.replicate (3 * s) true = List.replicate (3 * s + 2) true
    rw [← List.replicate_succ, ← List.replicate_succ]
  have hus1 : true :: unary s = unary (s + 1) := List.replicate_succ.symm
  have hus2 : true :: unary (s + 1) = unary (s + 2) := List.replicate_succ.symm
  rw [huNS, hu3sr2, hwRows, ofFnUnaryWithWord_eq]
  congr 2
  rw [encodeList_eq_encodeList_id (fun t : (Fin (n + s) → ℤ) × (Fin (n + s) → ℤ) × ℤ =>
    encodeRow (n + s) t.1 t.2.1 t.2.2)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_lt : i < 3 * s + r + 2 := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
    let i_fin : Fin (3 * s + r + 2) := ⟨i, hi_lt⟩
    change intBuildQRowCand _ =
      encodeRow (n + s) ((intQRows P v).A i_fin) ((intQRows P v).B i_fin) ((intQRows P v).rhs i_fin)
    unfold intBuildQRowCand
    rw [show encodeRow (n + s) ((intQRows P v).A i_fin) ((intQRows P v).B i_fin) ((intQRows P v).rhs i_fin) =
      pair (encodeInt ((intQRows P v).rhs i_fin))
        (pair (encodeList encodeInt (List.ofFn ((intQRows P v).A i_fin)))
          (encodeList encodeInt (List.ofFn ((intQRows P v).B i_fin)))) from rfl]
    simp only [fst_pair, sndWord_pair]
    rw [huNS, ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
    have hwc : (if (unary i == unary s) then [false, true]
        else if (unary i == true :: unary s) then [true, true] else [false, false]) =
        encodeInt ((intQRows P v).rhs i_fin) := by
      unfold intQRows
      rw [SLC.Separations.Sync.rows_rhs]
      dsimp only [intQc, i_fin]
      rw [hus1]
      by_cases his : i = s
      · simp [his, h1]
      · have hne : (unary i == unary s) = false := beq_false_of_ne (fun h => his (unary_injective h))
        by_cases his1 : i = s + 1
        · rw [hne, if_neg (by decide), if_pos (by simp [his1]), if_neg his, if_pos his1, hm1]
        · have hne1 : (unary i == unary (s + 1)) = false := beq_false_of_ne (fun h => his1 (unary_injective h))
          simp [hne, hne1, his, his1, h0]
    rw [hwc]
    apply congrArg (pair (encodeInt ((intQRows P v).rhs i_fin)))
    congr 1
    · rw [encodeList_eq_encodeList_id encodeInt]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_lt : j < n + s := by simpa using hj
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
        let j_fin : Fin (n + s) := ⟨j, hj_lt⟩
        change intBuildQAColCand _ = encodeInt ((intQRows P v).A i_fin j_fin)
        unfold intBuildQAColCand intQRows
        rw [SLC.Separations.Sync.rows_A]
        simp only [fst_pair, sndWord_pair]
        rw [hu3s, hu3s2, hu2s, hu2s2, hus1, hus2,
          unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary]
        dsimp only [intQA, i_fin, j_fin]
        by_cases hi1 : i < s
        · simp only [hi1, decide_true, not_isEmpty_boolWord, ↓reduceIte, ↓reduceDIte]
          by_cases hj1 : j < n
          · simp [hj1, h0]
          · rw [if_neg (by simp [hj1]), unarySubWord_unary]
            by_cases hji : j - n = i
            · simp [hj1, hji, h1]
            · have hne : (unary (j - n) == unary i) = false := beq_false_of_ne (fun h => hji (unary_injective h))
              simp [hj1, hne, hji, h0]
        · by_cases hi2 : i = s
          · simp only [hi1, hi2, decide_false, not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, ↓reduceDIte]
            by_cases hj1 : j < n <;> simp [hj1, h0, h1]
          · have hne2 : (unary i == unary s) = false := beq_false_of_ne (fun h => hi2 (unary_injective h))
            by_cases hi3 : i = s + 1
            · simp only [hi1, hi3, decide_false, not_isEmpty_boolWord, Bool.false_eq_true,
                ↓reduceIte, beq_self_eq_true, ↓reduceDIte, show ¬ s + 1 < s by omega,
                show ¬ s + 1 = s by omega, show (unary (s + 1) == unary s) = false from
                  beq_false_of_ne (fun h => by have := unary_injective h; omega)]
              by_cases hj1 : j < n <;> simp [hj1, h0, hm1]
            · have hne3 : (unary i == unary (s + 1)) = false := beq_false_of_ne (fun h => hi3 (unary_injective h))
              by_cases hi4 : i < 2 * s + 2
              · simp only [hi1, hi2, hi3, hi4, hne2, hne3, decide_false, decide_true,
                  not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
                by_cases hj1 : j < n
                · simp [hj1, h0]
                · rw [if_neg (by simp [hj1])]
                  by_cases hjk : j - n = i - (s + 2)
                  · simp [hj1, hjk, h1]
                  · have hne : (unary (j - n) == unary (i - (s + 2))) = false :=
                      beq_false_of_ne (fun h => hjk (unary_injective h))
                    simp [hj1, hne, hjk, h0]
              · by_cases hi5 : i < 3 * s + 2
                · simp only [hi1, hi2, hi3, hi4, hi5, hne2, hne3, decide_false, decide_true,
                    not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
                  by_cases hj1 : j < n
                  · simp [hj1, h0]
                  · rw [if_neg (by simp [hj1])]
                    by_cases hjk : j - n = i - (2 * s + 2)
                    · simp [hj1, hjk, hm1]
                    · have hne : (unary (j - n) == unary (i - (2 * s + 2))) = false :=
                        beq_false_of_ne (fun h => hjk (unary_injective h))
                      simp [hj1, hne, hjk, h0]
                · simp only [hi1, hi2, hi3, hi4, hi5, hne2, hne3, decide_false, not_isEmpty_boolWord,
                    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
                  have hpi_lt : i - (3 * s + 2) < r := by omega
                  rw [encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
                    listGetWord_encodeList (i - (3 * s + 2)) _ (by simp; exact hpi_lt),
                    List.getElem_map, List.getElem_ofFn]
                  unfold encodeRow
                  rw [snd3_pair3, thd3_pair3]
                  by_cases hj1 : j < n
                  · simp only [hj1, decide_true, not_isEmpty_boolWord, ↓reduceIte, ↓reduceDIte]
                    rw [encodeList_eq_encodeList_id encodeInt, listGetWord_encodeList j _ (by simp; exact hj1),
                      List.getElem_map, List.getElem_ofFn]
                  · simp only [hj1, decide_false, not_isEmpty_boolWord, Bool.false_eq_true, ↓reduceIte,
                      ↓reduceDIte, unarySubWord_unary]
                    have hk_lt : j - n < s := by omega
                    rw [encodeList_eq_encodeList_id encodeZEdge,
                      listGetWord_encodeList (j - n) _ (by simp; exact hk_lt), List.getElem_map,
                      List.getElem_ofFn]
                    unfold Decision.encodeZEdge
                    rw [fst_pair, sndWord_pair, intDotWord_encodeFinVec, intDotWord_encodeFinVec,
                      intAddWord_encodeInt, intNegWord_encodeInt]
                    apply congrArg encodeInt
                    apply congrArg Neg.neg
                    rw [Rows.lhs_eq]
    · rw [encodeList_eq_encodeList_id encodeInt]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_lt : j < n + s := by simpa using hj
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
        let j_fin : Fin (n + s) := ⟨j, hj_lt⟩
        change intBuildQBColCand _ = encodeInt ((intQRows P v).B i_fin j_fin)
        unfold intBuildQBColCand intQRows
        rw [SLC.Separations.Sync.rows_B]
        simp only [fst_pair, sndWord_pair]
        rw [hu3s, hu3s2, hu2s, hu2s2, hus1, hus2,
          unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary, unaryLtWord_unary]
        dsimp only [intQB, i_fin, j_fin]
        by_cases hi12 : i < s + 2
        · simp [hi12, h0]
        · by_cases hi4 : i < 2 * s + 2
          · simp only [hi12, hi4, decide_false, decide_true, not_isEmpty_boolWord, Bool.false_eq_true,
              ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
            by_cases hj1 : j < n
            · simp [hj1, h0]
            · rw [if_neg (by simp [hj1])]
              by_cases hjk : j - n = i - (s + 2)
              · simp [hj1, hjk, hm1]
              · have hne : (unary (j - n) == unary (i - (s + 2))) = false :=
                  beq_false_of_ne (fun h => hjk (unary_injective h))
                simp [hj1, hne, hjk, h0]
          · by_cases hi5 : i < 3 * s + 2
            · simp only [hi12, hi4, hi5, decide_false, decide_true, not_isEmpty_boolWord, Bool.false_eq_true,
                ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
              by_cases hj1 : j < n
              · simp [hj1, h0]
              · rw [if_neg (by simp [hj1])]
                by_cases hjk : j - n = i - (2 * s + 2)
                · simp [hj1, hjk, h1]
                · have hne : (unary (j - n) == unary (i - (2 * s + 2))) = false :=
                    beq_false_of_ne (fun h => hjk (unary_injective h))
                  simp [hj1, hne, hjk, h0]
            · simp only [hi12, hi4, hi5, decide_false, not_isEmpty_boolWord, Bool.false_eq_true,
                ↓reduceIte, ↓reduceDIte, unarySubWord_unary]
              have hpi_lt : i - (3 * s + 2) < r := by omega
              rw [encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
                listGetWord_encodeList (i - (3 * s + 2)) _ (by simp; exact hpi_lt),
                List.getElem_map, List.getElem_ofFn]
              unfold encodeRow
              rw [thd3_pair3]
              by_cases hj1 : j < n
              · simp only [hj1, decide_true, not_isEmpty_boolWord, ↓reduceIte, ↓reduceDIte]
                rw [encodeList_eq_encodeList_id encodeInt, listGetWord_encodeList j _ (by simp; exact hj1),
                  List.getElem_map, List.getElem_ofFn]
              · simp [hj1, h0]

end IntBuildQ

section IntEXPTIME

lemma unary_add (a b : ℕ) : unary a ++ unary b = unary (a + b) :=
  (List.replicate_add a b true).symm

def edgeBitsUnaryWord (uN uX : Word) : Word :=
  let u4n := uN ++ uN ++ uN ++ uN
  let u4n1 := true :: u4n
  let u2_4n_x := true :: true :: (u4n ++ uX)
  u4n1 ++ uX ++ lpUnaryMulWord u2_4n_x u4n1

theorem edgeBitsUnaryWord_unary (n b : ℕ) :
    edgeBitsUnaryWord (unary n) (unary b) = unary (SLC.IntegerHull.Box.edgeBits n b b) := by
  unfold edgeBitsUnaryWord SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  have h4n : unary n ++ unary n ++ unary n ++ unary n = unary (4 * n) := by
    simp only [unary_add]; congr 1; omega
  have h4n1 : true :: unary (4 * n) = unary (4 * n + 1) := (List.replicate_succ).symm
  have h2_4n_x : true :: true :: (unary (4 * n) ++ unary b) = unary (1 + (4 * n + 1) + b) := by
    rw [unary_add]
    change unary (4 * n + b + 2) = _
    congr 1; omega
  dsimp only
  rw [h4n, h4n1, h2_4n_x, lpUnaryMulWord_unary, unary_add, unary_add]

theorem polyTime_edgeBitsUnary (kit : PolyTimeKit) {fn fx : Word → Word}
    (hn : TMPolyTime fn) (hx : TMPolyTime fx) :
    TMPolyTime (fun x => edgeBitsUnaryWord (fn x) (fx x)) := by
  have u4n := kit.append (kit.append (kit.append hn hn) hn) hn
  have u4n1 := kit.comp (kit.cons true) u4n
  have u2_4n_x := kit.comp (kit.cons true) (kit.comp (kit.cons true) (kit.append u4n hx))
  exact kit.append (kit.append u4n1 hx) (polyTime_lpUnaryMul kit u2_4n_x u4n1)

def intExpBits (x : Word) : ℕ :=
  2 * x.length * (SLC.IntegerHull.Box.edgeBits x.length x.length x.length + 1) + x.length + 1

theorem polyTime_intExpBits (kit : PolyTimeKit) :
    TMPolyTime (fun x => unary (intExpBits x)) := by
  have uL := kit.unaryLen
  have u2L := kit.append uL uL
  have uE1 := kit.comp (kit.cons true) (polyTime_edgeBitsUnary kit uL uL)
  have hres := kit.append (kit.append (polyTime_lpUnaryMul kit u2L uE1) uL) (kit.const [true])
  refine tmpoly_congr (fun x => ?_) hres
  unfold intExpBits
  rw [unary_add, show x.length + x.length = 2 * x.length by omega,
    edgeBitsUnaryWord_unary,
    show true :: unary (SLC.IntegerHull.Box.edgeBits x.length x.length x.length) =
      unary (SLC.IntegerHull.Box.edgeBits x.length x.length x.length + 1) from (List.replicate_succ).symm,
    lpUnaryMulWord_unary, show ([true] : Word) = unary 1 from rfl, unary_add, unary_add]

lemma edgeBits_mono_n {n L : ℕ} (hn : n ≤ L) :
    SLC.IntegerHull.Box.edgeBits n L L ≤ SLC.IntegerHull.Box.edgeBits L L L := by
  unfold SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  have h1 : 4 * n + 1 ≤ 4 * L + 1 := by omega
  have h2 : 1 + (4 * n + 1) + L ≤ 1 + (4 * L + 1) + L := by omega
  have h3 : (1 + (4 * n + 1) + L) * (4 * n + 1) ≤ (1 + (4 * L + 1) + L) * (4 * L + 1) :=
    Nat.mul_le_mul h2 h1
  omega

private def takePad (k : ℕ) (w : Word) : Word :=
  w.take k ++ List.replicate (k - w.length) false

private lemma length_takePad (k : ℕ) (w : Word) : (takePad k w).length = k := by
  unfold takePad
  rw [List.length_append, List.length_take, List.length_replicate]
  omega

private lemma takePad_zero (w : Word) : takePad 0 w = [] := by
  simp [takePad]

private lemma takePad_succ_cons (k : ℕ) (b : Bool) (bs : Word) :
    takePad (k + 1) (b :: bs) = b :: takePad k bs := by
  simp [takePad, List.take_succ_cons]

private lemma takePad_nil (k : ℕ) : takePad k [] = List.replicate k false := by
  simp [takePad]

private lemma takePad_succ_nil (k : ℕ) :
    takePad (k + 1) [] = List.replicate (k + 1) false := by
  simp [takePad]

private lemma takePad_append_exact (xs ys : Word) :
    takePad xs.length (xs ++ ys) = xs := by
  unfold takePad
  rw [List.take_left, List.length_append, show xs.length - (xs.length + ys.length) = 0 by omega,
    List.replicate_zero, List.append_nil]

private lemma drop_append_exact (xs ys : Word) :
    (xs ++ ys).drop xs.length = ys :=
  List.drop_left

private lemma getElem_takePad (k : ℕ) (w : Word) (i : ℕ) (hi : i < k) :
    (takePad k w)[i]'(by rw [length_takePad]; exact hi) =
      if h : i < w.length then w[i] else false := by
  unfold takePad
  simp only [List.getElem_append, List.length_take, List.getElem_take, List.getElem_replicate]
  by_cases hw : i < w.length
  · simp [hw, hi]
  · simp [hw, show ¬ i < min k w.length by omega]

private lemma takePad_drop (a b : ℕ) (w : Word) :
    takePad b (w.drop a) = (takePad (a + b) w).drop a := by
  apply List.ext_getElem
  · simp [length_takePad]
  · intro i hi1 hi2
    have hib : i < b := by rw [length_takePad] at hi1; exact hi1
    rw [getElem_takePad b (w.drop a) i hib, List.getElem_drop,
      getElem_takePad (a + b) w (a + i) (by omega)]
    by_cases hw : a + i < w.length
    · have hw' : i < (w.drop a).length := by rw [List.length_drop]; omega
      simp only [hw, hw', ↓reduceDIte, List.getElem_drop]
    · have hw' : ¬ i < (w.drop a).length := by rw [List.length_drop]; omega
      simp only [hw, hw', ↓reduceDIte]

private lemma takePad_eq_of_eq_max {K : ℕ} (w₁ w₂ : Word) (h : takePad K w₁ = takePad K w₂)
    {k : ℕ} (hk : k ≤ K) : takePad k w₁ = takePad k w₂ := by
  apply List.ext_getElem
  · simp [length_takePad]
  · intro i hi1 _
    have hik : i < k := by rw [length_takePad] at hi1; exact hi1
    have hiK : i < K := hik.trans_le hk
    have h1 := getElem_takePad k w₁ i hik
    have h2 := getElem_takePad k w₂ i hik
    have h3 := congrArg (fun l => l[i]?) h
    rw [List.getElem?_eq_getElem (by rw [length_takePad]; exact hiK),
      List.getElem?_eq_getElem (by rw [length_takePad]; exact hiK)] at h3
    injection h3 with h3
    rw [getElem_takePad K w₁ i hiK, getElem_takePad K w₂ i hiK] at h3
    rw [h1, h2, h3]

private lemma takePad_encodeNat_bitsToNat (xs : Word) :
    takePad xs.length (encodeNat (bitsToNat xs)) = xs := by
  let L := max (encodeNat (bitsToNat xs)).length xs.length
  have hL : takePad L (encodeNat (bitsToNat xs)) = takePad L xs := by
    have hb : bitsToNat (takePad L (encodeNat (bitsToNat xs))) = bitsToNat (takePad L xs) := by
      unfold takePad
      rw [bitsToNat_append_replicate_false, bitsToNat_append_replicate_false]
      rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _)]
      exact natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ (bitsToNat xs))
    have h1 := natToBits_length_bitsToNat (takePad L (encodeNat (bitsToNat xs)))
    have h2 := natToBits_length_bitsToNat (takePad L xs)
    rw [length_takePad] at h1 h2
    rw [← h1, ← h2, hb]
  have heq := takePad_eq_of_eq_max _ _ hL (le_max_right _ _)
  have heq_x : takePad xs.length xs = xs := by
    unfold takePad; simp
  rwa [heq_x] at heq

private def peelBitsStep (s : Word) : Word :=
  pair (fst s).tail (headBit (fst s) :: sndWord s)

private theorem polyTime_peelBitsStep (kit : PolyTimeKit) : TMPolyTime peelBitsStep := by
  refine tmpoly_congr (fun s => ?_) (kit.pair_fun (kit.comp kit.tail kit.fst)
    (kit.ite (polyTime_headBitWord kit kit.fst)
      (kit.comp (kit.cons true) kit.snd) (kit.comp (kit.cons false) kit.snd)))
  unfold peelBitsStep
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases headBit (fst s) <;> rfl

private lemma peelBitsStep_spec (i : ℕ) :
    ∀ rem acc : Word, (peelBitsStep^[i]) (pair rem acc) =
      pair (rem.drop i) ((takePad i rem).reverse ++ acc) := by
  induction i with
  | zero => intro rem acc; simp [takePad_zero]
  | succ i ih =>
    intro rem acc
    rw [Function.iterate_succ_apply]
    dsimp only [peelBitsStep]
    rw [fst_pair, sndWord_pair, ih]
    cases rem with
    | nil =>
      simp [headBit, takePad_nil, takePad_succ_nil, List.reverse_replicate, List.replicate_succ]
    | cons b bs =>
      simp [headBit_cons, takePad_succ_cons, List.reverse_cons, List.append_assoc]

private lemma length_peelBitsStep_le (rem0 acc0 : Word) (i : ℕ) :
    ((peelBitsStep^[i]) (pair rem0 acc0)).length ≤ 2 * (rem0.length + i + acc0.length) + 2 := by
  rw [peelBitsStep_spec, length_pair, List.length_append, List.length_reverse, length_takePad,
    List.length_drop]
  omega

private def peelBitsWord (uK rem : Word) : Word :=
  let st := (peelBitsStep^[uK.length]) (pair rem [])
  pair (sndWord st).reverse (fst st)

private theorem peelBitsWord_unary (k : ℕ) (rem : Word) :
    peelBitsWord (unary k) rem = pair (takePad k rem) (rem.drop k) := by
  unfold peelBitsWord
  dsimp only
  rw [length_unary, peelBitsStep_spec, fst_pair, sndWord_pair, List.append_nil, List.reverse_reverse]

private theorem polyTime_peelBits (kit : PolyTimeKit) {fuK frem : Word → Word}
    (huK : TMPolyTime fuK) (hrem : TMPolyTime frem) :
    TMPolyTime (fun x => peelBitsWord (fuK x) (frem x)) := by
  obtain ⟨ck, kk, hbk⟩ := tmpoly_length_bound huK
  obtain ⟨cr, kr, hbr⟩ := tmpoly_length_bound hrem
  have hloop : TMPolyTime (fun x => (peelBitsStep^[(fuK x).length]) (pair (frem x) [])) := by
    refine kit.boundedLoop (kit.pair_fun hrem (kit.const []))
      (polyTime_peelBitsStep kit) (kit.comp kit.unaryLen huK)
      (polyBound_add (polyBound_constMul 2 (polyBound_add (polyBound_power cr kr) (polyBound_power ck kk)))
        (polyBound_const 2)) ?_
    intro x i hi
    have h1 := length_peelBitsStep_le (frem x) [] i
    have h2 := hbr x
    have h3 := hbk x
    simp only [List.length_nil, Nat.add_zero] at h1
    omega
  exact kit.pair_fun (kit.comp kit.reverse (kit.comp kit.snd hloop)) (kit.comp kit.fst hloop)

private def decodeCoordWord (uE rem : Word) : Word :=
  let sSign := headBit rem
  let p := peelBitsWord uE rem.tail
  let wMag := canonBitsWord (fst p)
  let wInt := if wMag == [false] then [false, false] else sSign :: wMag
  pair wInt (sndWord p)

private theorem decodeCoordWord_spec (E : ℕ) (rem : Word) :
    let mag := bitsToNat (takePad E rem.tail)
    decodeCoordWord (unary E) rem =
      pair (encodeInt (if headBit rem then -(mag : ℤ) else (mag : ℤ))) (rem.drop (E + 1)) := by
  intro mag
  unfold decodeCoordWord
  dsimp only
  rw [peelBitsWord_unary, fst_pair, sndWord_pair, canonBitsWord_eq_encodeNat]
  change pair (if encodeNat mag == [false] then [false, false] else headBit rem :: encodeNat mag) _ = _
  have hdrop : rem.tail.drop E = rem.drop (E + 1) := by
    cases rem <;> simp [List.drop_succ_cons]
  rw [hdrop]
  congr 1
  by_cases hm0 : mag = 0
  · have h0 : encodeNat mag = [false] := by rw [hm0]; rfl
    simp [h0, hm0]; rfl
  · have hne : (encodeNat mag == [false]) = false := beq_false_of_ne fun h => by
      exact hm0 (encodeNat_injective (h.trans (rfl : [false] = encodeNat 0).symm))
    rw [if_neg (by simp [hne])]
    have hfrom := intFromSignAbs_encodeNat (headBit rem) mag
    unfold intFromSignAbs at hfrom
    rw [canonBitsWord_eq_encodeNat] at hfrom
    have hbt : bitsToNat (encodeNat mag) = mag := natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ mag)
    rw [hbt, if_neg (by simp [hne])] at hfrom
    exact hfrom

private theorem polyTime_decodeCoord (kit : PolyTimeKit) {fuE frem : Word → Word}
    (huE : TMPolyTime fuE) (hrem : TMPolyTime frem) :
    TMPolyTime (fun x => decodeCoordWord (fuE x) (frem x)) := by
  have hs := polyTime_headBitWord kit hrem
  have hp := polyTime_peelBits kit huE (kit.comp kit.tail hrem)
  have hwMag := polyTime_canonBits kit (kit.comp kit.fst hp)
  have hwInt := kit.ite (kit.wordEq hwMag (kit.const [false])) (kit.const [false, false])
    (kit.ite hs (kit.comp (kit.cons true) hwMag) (kit.comp (kit.cons false) hwMag))
  refine tmpoly_congr (fun x => ?_) (kit.pair_fun hwInt (kit.comp kit.snd hp))
  unfold decodeCoordWord
  dsimp only
  cases (canonBitsWord (fst (peelBitsWord (fuE x) (frem x).tail)) == [false]) <;>
    cases headBit (frem x) <;> rfl

private def decodeVecStep (s : Word) : Word :=
  let uE := fst3 s
  let acc := snd3 s
  let rem := thd3 s
  let c := decodeCoordWord uE rem
  pair3 uE (pair (fst c) acc) (sndWord c)

private theorem polyTime_decodeVecStep (kit : PolyTimeKit) : TMPolyTime decodeVecStep :=
  have huE := polyTime_fst3 kit kit.id
  have hacc := polyTime_snd3 kit kit.id
  have hrem := polyTime_thd3 kit kit.id
  have hc := polyTime_decodeCoord kit huE hrem
  polyTime_pair3 kit huE (kit.pair_fun (kit.comp kit.fst hc) hacc) (kit.comp kit.snd hc)

private def decodeVecWord (uN uE rem : Word) : Word :=
  let st := (decodeVecStep^[uN.length]) (pair3 uE [] rem)
  pair (listRevWord (snd3 st)) (thd3 st)

private lemma decodeVecStep_iter (E : ℕ) :
    ∀ (t : ℕ) (acc : List Word) (rem : Word),
      (decodeVecStep^[t]) (pair3 (unary E) (encodeList id acc) rem) =
        pair3 (unary E)
          (encodeList id ((List.ofFn fun j : Fin t =>
            let seg := rem.drop (j.val * (E + 1))
            let mag := bitsToNat (takePad E seg.tail)
            encodeInt (if headBit seg then -(mag : ℤ) else (mag : ℤ))).reverse ++ acc))
          (rem.drop (t * (E + 1))) := by
  intro t
  induction t with
  | zero => intro acc rem; simp
  | succ t ih =>
    intro acc rem
    change (decodeVecStep^[t]) (decodeVecStep (pair3 (unary E) (encodeList id acc) rem)) = _
    simp only [decodeVecStep, fst3_pair3, snd3_pair3, thd3_pair3]
    rw [decodeCoordWord_spec]
    rw [fst_pair, sndWord_pair]
    change (decodeVecStep^[t]) (pair3 (unary E)
        (encodeList id (encodeInt (if headBit rem then -(bitsToNat (takePad E rem.tail) : ℤ) else (bitsToNat (takePad E rem.tail) : ℤ)) :: acc))
        (rem.drop (E + 1))) = _
    rw [ih _ (rem.drop (E + 1))]
    simp only [List.drop_drop]
    have hmul1 : E + 1 + t * (E + 1) = (t + 1) * (E + 1) := by ring
    rw [hmul1]
    congr 2
    rw [List.ofFn_succ, List.reverse_cons, List.append_assoc]
    congr 2
    · congr 1; funext j
      simp [show E + 1 + j.val * (E + 1) = (j.val + 1) * (E + 1) by ring]
    · simp

private lemma length_peelBitsWord (uE w : Word) :
    (fst (peelBitsWord uE w)).length = uE.length ∧ (sndWord (peelBitsWord uE w)).length ≤ w.length := by
  unfold peelBitsWord
  dsimp only
  rw [fst_pair, sndWord_pair, peelBitsStep_spec, fst_pair, sndWord_pair,
    List.length_reverse, List.length_append, List.length_reverse, length_takePad, List.length_drop]
  exact ⟨by simp, by omega⟩

private lemma length_decodeVecStep_one (uE acc rem : Word) :
    ∃ acc' rem', decodeVecStep (pair3 uE acc rem) = pair3 uE acc' rem' ∧
      acc'.length ≤ acc.length + 2 * uE.length + 8 ∧ rem'.length ≤ rem.length := by
  unfold decodeVecStep decodeCoordWord
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3, fst_pair, sndWord_pair]
  obtain ⟨hp1, hp2⟩ := length_peelBitsWord uE rem.tail
  have hrem_tail : rem.tail.length ≤ rem.length := by cases rem <;> simp
  have hmag_len := length_canonBitsWord_le (fst (peelBitsWord uE rem.tail))
  have hwint_len : (if canonBitsWord (fst (peelBitsWord uE rem.tail)) == [false]
      then ([false, false] : Word)
      else headBit rem :: canonBitsWord (fst (peelBitsWord uE rem.tail))).length ≤ uE.length + 2 := by
    split_ifs
    · simp
    · simp [List.length_cons]; omega
  refine ⟨_, _, rfl, ?_, hp2.trans hrem_tail⟩
  rw [length_pair]
  omega

private lemma length_decodeVecStep_le (uE rem0 : Word) (i : ℕ) :
    ((decodeVecStep^[i]) (pair3 uE [] rem0)).length ≤
      4 * uE.length + 4 * i * (uE.length + 4) + 2 * rem0.length + 12 := by
  have hinv : ∀ t, ∃ acc rem : Word,
      (decodeVecStep^[t]) (pair3 uE [] rem0) = pair3 uE acc rem ∧
      acc.length ≤ t * (2 * uE.length + 8) ∧ rem.length ≤ rem0.length := by
    intro t
    induction t with
    | zero => exact ⟨[], rem0, rfl, by simp, le_rfl⟩
    | succ t ih =>
      obtain ⟨acc, rem, hst, ha, hr⟩ := ih
      rw [Function.iterate_succ_apply', hst]
      obtain ⟨acc', rem', h1, ha', hr'⟩ := length_decodeVecStep_one uE acc rem
      refine ⟨acc', rem', h1, ?_, hr'.trans hr⟩
      have hmul : (t + 1) * (2 * uE.length + 8) = t * (2 * uE.length + 8) + (2 * uE.length + 8) := by ring
      omega
  obtain ⟨acc, rem, hst, ha, hr⟩ := hinv i
  rw [hst]
  change (pair uE (pair acc rem)).length ≤ _
  rw [length_pair, length_pair]
  have h2a : 2 * acc.length ≤ 4 * i * (uE.length + 4) := by
    calc 2 * acc.length ≤ 2 * (i * (2 * uE.length + 8)) := Nat.mul_le_mul_left 2 ha
      _ = 4 * i * (uE.length + 4) := by ring
  omega

private theorem polyTime_decodeVec (kit : PolyTimeKit) {fuN fuE frem : Word → Word}
    (huN : TMPolyTime fuN) (huE : TMPolyTime fuE) (hrem : TMPolyTime frem) :
    TMPolyTime (fun x => decodeVecWord (fuN x) (fuE x) (frem x)) := by
  obtain ⟨cn, kn, hbn⟩ := tmpoly_length_bound huN
  obtain ⟨ce, ke, hbe⟩ := tmpoly_length_bound huE
  obtain ⟨cr, kr, hbr⟩ := tmpoly_length_bound hrem
  have hloop : TMPolyTime (fun x => (decodeVecStep^[(fuN x).length]) (pair3 (fuE x) [] (frem x))) := by
    refine kit.boundedLoop (polyTime_pair3 kit huE (kit.const []) hrem)
      (polyTime_decodeVecStep kit) (kit.comp kit.unaryLen huN)
      (polyBound_add (polyBound_add (polyBound_add (polyBound_constMul 4 (polyBound_power ce ke))
        (polyBound_constMul 4 (polyBound_mul (polyBound_power cn kn) (polyBound_addConst (polyBound_power ce ke) 4))))
        (polyBound_constMul 2 (polyBound_power cr kr))) (polyBound_const 12)) ?_
    intro x i hi
    have h1 := length_decodeVecStep_le (fuE x) (frem x) i
    have h2 := hbn x
    have h3 := hbe x
    have h4 := hbr x
    have hmul : 4 * i * ((fuE x).length + 4) ≤
        4 * (_root_.Complexity.powerBound cn kn x.length * (_root_.Complexity.powerBound ce ke x.length + 4)) := by
      calc 4 * i * ((fuE x).length + 4) = 4 * (i * ((fuE x).length + 4)) := by ring
        _ ≤ 4 * (_root_.Complexity.powerBound cn kn x.length *
              (_root_.Complexity.powerBound ce ke x.length + 4)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (hi.trans h2) (by omega))
    omega
  exact kit.pair_fun (polyTime_listRev kit (polyTime_snd3 kit hloop)) (polyTime_thd3 kit hloop)

def decodeZEdgeWord (uN uE idx : Word) : Word :=
  let p1 := decodeVecWord uN uE idx
  let p2 := decodeVecWord uN uE (sndWord p1)
  pair (fst p1) (fst p2)

theorem polyTime_decodeZEdge (kit : PolyTimeKit) {fuN fuE fidx : Word → Word}
    (huN : TMPolyTime fuN) (huE : TMPolyTime fuE) (hidx : TMPolyTime fidx) :
    TMPolyTime (fun x => decodeZEdgeWord (fuN x) (fuE x) (fidx x)) :=
  have p1 := polyTime_decodeVec kit huN huE hidx
  have p2 := polyTime_decodeVec kit huN huE (kit.comp kit.snd p1)
  kit.pair_fun (kit.comp kit.fst p1) (kit.comp kit.fst p2)

private theorem decodeVecWord_unary (n E : ℕ) (rem : Word) :
    decodeVecWord (unary n) (unary E) rem =
      pair (encodeList encodeInt (List.ofFn fun j : Fin n =>
        let seg := rem.drop (j.val * (E + 1))
        let mag := bitsToNat (takePad E seg.tail)
        if headBit seg then -(mag : ℤ) else (mag : ℤ))) (rem.drop (n * (E + 1))) := by
  unfold decodeVecWord
  rw [length_unary, ← encodeList_nil id, decodeVecStep_iter]
  dsimp only
  rw [snd3_pair3, thd3_pair3, List.append_nil, listRevWord_encodeList, List.reverse_reverse,
    encodeList_eq_encodeList_id encodeInt, List.map_ofFn]
  rfl

theorem decodeZEdgeWord_unary (n E : ℕ) (idx : Word) :
    ∃ z : SLC.IntegerHull.ZEdge n,
      SLC.IntegerHull.Box.Fits E z ∧
      decodeZEdgeWord (unary n) (unary E) idx = encodeZEdge z := by
  let z1 : Fin n → ℤ := fun j =>
    let seg := idx.drop (j.val * (E + 1))
    let mag := bitsToNat (takePad E seg.tail)
    if headBit seg then -(mag : ℤ) else (mag : ℤ)
  let z2 : Fin n → ℤ := fun j =>
    let seg := (idx.drop (n * (E + 1))).drop (j.val * (E + 1))
    let mag := bitsToNat (takePad E seg.tail)
    if headBit seg then -(mag : ℤ) else (mag : ℤ)
  have hfit1 : ∀ j : Fin n, (z1 j).natAbs < 2 ^ E := fun j => by
    dsimp only [z1]
    have hlt : bitsToNat (takePad E (idx.drop (j.val * (E + 1))).tail) < 2 ^ E := by
      simpa [length_takePad] using bitsToNat_lt_two_pow (takePad E (idx.drop (j.val * (E + 1))).tail)
    split_ifs <;> simpa using hlt
  have hfit2 : ∀ j : Fin n, (z2 j).natAbs < 2 ^ E := fun j => by
    dsimp only [z2]
    have hlt : bitsToNat (takePad E ((idx.drop (n * (E + 1))).drop (j.val * (E + 1))).tail) < 2 ^ E := by
      simpa [length_takePad] using bitsToNat_lt_two_pow
        (takePad E ((idx.drop (n * (E + 1))).drop (j.val * (E + 1))).tail)
    split_ifs <;> simpa using hlt
  refine ⟨(z1, z2), ⟨hfit1, hfit2⟩, ?_⟩
  unfold decodeZEdgeWord Decision.encodeZEdge
  dsimp only
  rw [decodeVecWord_unary, sndWord_pair, fst_pair, decodeVecWord_unary, fst_pair]

private lemma takePad_append_left (k : ℕ) (xs ys : Word) (hk : k ≤ xs.length) :
    takePad k (xs ++ ys) = takePad k xs := by
  unfold takePad
  rw [List.take_append_of_le_length hk, List.length_append,
    show k - (xs.length + ys.length) = 0 by omega, show k - xs.length = 0 by omega]

private lemma flatten_drop_takePad (L : ℕ) : ∀ (k : ℕ) (g : Fin k → Word),
    (∀ i, (g i).length = L) →
    ∀ j : Fin k, takePad L ((List.ofFn g).flatten.drop (j.val * L)) = g j := by
  intro k
  induction k with
  | zero => intro _ _ j; exact Fin.elim0 j
  | succ k ih =>
    intro g hg j
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, ← hg 0]
      exact takePad_append_exact (g 0) _
    · intro j'
      have hdrop : (g 0 ++ (List.ofFn fun i : Fin k => g i.succ).flatten).drop ((j'.val + 1) * L) =
          (List.ofFn fun i : Fin k => g i.succ).flatten.drop (j'.val * L) := by
        rw [show (j'.val + 1) * L = (g 0).length + j'.val * L by rw [hg 0]; ring,
          ← List.drop_drop, drop_append_exact]
      simp only [Fin.val_succ, hdrop]
      exact ih (fun i => g i.succ) (fun i => hg i.succ) j'

theorem decodeZEdgeWord_surj {n E : ℕ} (z : SLC.IntegerHull.ZEdge n)
    (hz : SLC.IntegerHull.Box.Fits E z) :
    ∃ idx < 2 ^ (2 * n * (E + 1)),
      decodeZEdgeWord (unary n) (unary E) (encodeNat idx) = encodeZEdge z := by
  let encZ : ℤ → Word := fun v => decide (v < 0) :: natToBits E v.natAbs
  have hlenZ : ∀ v : ℤ, (encZ v).length = E + 1 := fun v => by
    simp [encZ, length_natToBits]
  let chunks1 := List.ofFn fun j : Fin n => encZ (z.1 j)
  let chunks2 := List.ofFn fun j : Fin n => encZ (z.2 j)
  let allBits : Word := chunks1.flatten ++ chunks2.flatten
  have hc1_len : chunks1.flatten.length = n * (E + 1) := by
    rw [List.length_flatten]
    have hmap : chunks1.map List.length = List.replicate n (E + 1) := by
      apply List.ext_getElem
      · simp [chunks1]
      · simp [chunks1, hlenZ]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hc2_len : chunks2.flatten.length = n * (E + 1) := by
    rw [List.length_flatten]
    have hmap : chunks2.map List.length = List.replicate n (E + 1) := by
      apply List.ext_getElem
      · simp [chunks2]
      · simp [chunks2, hlenZ]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hall_len : allBits.length = 2 * n * (E + 1) := by
    dsimp only [allBits]; rw [List.length_append, hc1_len, hc2_len]; ring
  let idx := bitsToNat allBits
  have hidx_lt : idx < 2 ^ (2 * n * (E + 1)) := by
    simpa [hall_len] using bitsToNat_lt_two_pow allBits
  refine ⟨idx, hidx_lt, ?_⟩
  have hpad : takePad (2 * n * (E + 1)) (encodeNat idx) = takePad (2 * n * (E + 1)) allBits := by
    rw [← hall_len, takePad_encodeNat_bitsToNat allBits]
    unfold takePad
    simp
  have hseg_eval : ∀ (v : ℤ) (hv : v.natAbs < 2 ^ E) (seg : Word) (hseg : takePad (E + 1) seg = encZ v),
      (let mag := bitsToNat (takePad E seg.tail);
       if headBit seg then -(mag : ℤ) else (mag : ℤ)) = v := by
    intro v hv seg hseg
    have hhead : headBit seg = decide (v < 0) := by
      have h0 := congrArg headBit hseg
      have heq0 : headBit (takePad (E + 1) seg) = headBit seg := by
        cases seg <;> simp [takePad, List.replicate_succ, headBit]
      rw [heq0] at h0
      exact h0.trans rfl
    have htail : takePad E seg.tail = natToBits E v.natAbs := by
      have ht := congrArg List.tail hseg
      have heq : (takePad (E + 1) seg).tail = takePad E seg.tail := by
        cases seg <;> simp [takePad, List.take_succ_cons, List.replicate_succ]
      rwa [heq] at ht
    have hmag : bitsToNat (takePad E seg.tail) = v.natAbs := by
      rw [htail, natToBits_bitsToNat_of_lt hv]
    rw [hhead, hmag]
    by_cases hlt : v < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hlt), neg_neg]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Int.natAbs_of_nonneg (not_lt.mp hlt)
  unfold decodeZEdgeWord Decision.encodeZEdge
  dsimp only
  rw [decodeVecWord_unary, sndWord_pair, fst_pair, decodeVecWord_unary, fst_pair]
  congr 1
  · congr 1
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_lt : j < n := by simpa using hj
      simp only [List.getElem_ofFn]
      let jf : Fin n := ⟨j, hj_lt⟩
      have hseg : takePad (E + 1) ((encodeNat idx).drop (j * (E + 1))) = encZ (z.1 jf) := by
        rw [takePad_drop]
        have hle : j * (E + 1) + (E + 1) ≤ 2 * n * (E + 1) := by
          have : j + 1 ≤ 2 * n := by omega
          calc j * (E + 1) + (E + 1) = (j + 1) * (E + 1) := by ring
            _ ≤ 2 * n * (E + 1) := Nat.mul_le_mul_right _ this
        rw [takePad_eq_of_eq_max _ _ hpad hle, ← takePad_drop]
        have h1 : takePad (E + 1) (allBits.drop (j * (E + 1))) =
            takePad (E + 1) (chunks1.flatten.drop (j * (E + 1))) := by
          dsimp only [allBits]
          rw [takePad_drop, takePad_drop]
          have hsub : j * (E + 1) + (E + 1) ≤ chunks1.flatten.length := by
            rw [hc1_len]
            have : j + 1 ≤ n := hj_lt
            calc j * (E + 1) + (E + 1) = (j + 1) * (E + 1) := by ring
              _ ≤ n * (E + 1) := Nat.mul_le_mul_right _ this
          have hta := congrArg (List.drop (j * (E + 1)))
            (takePad_append_left (j * (E + 1) + (E + 1)) chunks1.flatten chunks2.flatten hsub)
          exact hta
        rw [h1]
        exact flatten_drop_takePad (E + 1) n (fun i => encZ (z.1 i)) (fun i => hlenZ _) jf
      exact hseg_eval (z.1 jf) (hz.1 jf) _ hseg
  · congr 1
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_lt : j < n := by simpa using hj
      simp only [List.getElem_ofFn]
      let jf : Fin n := ⟨j, hj_lt⟩
      have hseg : takePad (E + 1) (((encodeNat idx).drop (n * (E + 1))).drop (j * (E + 1))) = encZ (z.2 jf) := by
        rw [List.drop_drop, takePad_drop]
        have hle : n * (E + 1) + j * (E + 1) + (E + 1) ≤ 2 * n * (E + 1) := by
          have : n + j + 1 ≤ 2 * n := by omega
          calc n * (E + 1) + j * (E + 1) + (E + 1) = (n + j + 1) * (E + 1) := by ring
            _ ≤ 2 * n * (E + 1) := Nat.mul_le_mul_right _ this
        rw [takePad_eq_of_eq_max _ _ hpad hle, ← takePad_drop]
        dsimp only [allBits]
        rw [← List.drop_drop, ← hc1_len, drop_append_exact]
        exact flatten_drop_takePad (E + 1) n (fun i => encZ (z.2 i)) (fun i => hlenZ _) jf
      exact hseg_eval (z.2 jf) (hz.2 jf) _ hseg

end IntEXPTIME

end SLC.Unconditional.VerifiersA
