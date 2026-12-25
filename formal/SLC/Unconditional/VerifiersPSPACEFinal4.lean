import SLC.Unconditional.VerifiersPSPACEFinal3

/-! # Unconditional Proposition 68 Certificate Completeness (`VerifiersPSPACEFinal4`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation SLC.Unconditional.MatveevBounds
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight

section Prop68Completeness4

lemma encodeRat_num_den_le {q : ℚ} {B : ℕ} (hlen : (Decision.encodeRat q).length ≤ B) :
    q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
  have heq : (Decision.encodeRat q).length =
      2 * (Decision.encodeInt q.num).length + 2 + (Decision.encodeNat q.den).length := by
    unfold Decision.encodeRat
    simp [length_pair]
  have h1 : (Decision.encodeInt q.num).length ≤ B := by omega
  have h2 : (Decision.encodeNat q.den).length ≤ B := by omega
  exact ⟨(Decision.natAbs_lt_two_pow_encodeInt q.num).le.trans (Nat.pow_le_pow_right (by decide) h1),
    (Decision.lt_two_pow_length_encodeNat q.den).le.trans (Nat.pow_le_pow_right (by decide) h2)⟩

lemma sturm_boundedBy_mono {D w₁ w₂ : ℕ} {st : SturmData} (hw : w₁ ≤ w₂)
    (hb : st.BoundedBy D w₁) : st.BoundedBy D w₂ := by
  have hp : 2 ^ w₁ ≤ 2 ^ w₂ := Nat.pow_le_pow_right (by decide) hw
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    fun i => ⟨(hb.2.2.2.2.2.1 i).1, fun j => ((hb.2.2.2.2.2.1 i).2 j).trans hp⟩,
    fun k => ⟨(hb.2.2.2.2.2.2.1 k).1, fun j => ((hb.2.2.2.2.2.2.1 k).2.1 j).trans hp,
      (hb.2.2.2.2.2.2.1 k).2.2.1, (hb.2.2.2.2.2.2.1 k).2.2.2.1.trans hp,
      (hb.2.2.2.2.2.2.1 k).2.2.2.2.1, (hb.2.2.2.2.2.2.1 k).2.2.2.2.2.trans hp⟩,
    hb.2.2.2.2.2.2.2.1, fun j => (hb.2.2.2.2.2.2.2.2.1 j).trans hp,
    hb.2.2.2.2.2.2.2.2.2.1, fun j => (hb.2.2.2.2.2.2.2.2.2.2.1 j).trans hp,
    hb.2.2.2.2.2.2.2.2.2.2.2.1, (hb.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hp,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun j => (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans hp,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun j => (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans hp,
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hp⟩

lemma pos_on_of_no_roots {f : ℤ[X]} {a b r : ℝ} (har : a ≤ r) (hrb : r ≤ b)
    (hf_pos : 0 < Polynomial.aeval r f)
    (hno0 : ∀ x : ℝ, a ≤ x → x ≤ b → Polynomial.aeval x f ≠ 0) :
    ∀ x : ℝ, a ≤ x → x ≤ b → 0 < Polynomial.aeval x f := by
  intro x hax hxb
  by_contra hle
  push Not at hle
  have hne := hno0 x hax hxb
  rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hle hne
  have hlt : (f.map (algebraMap ℤ ℝ)).eval x < 0 := lt_of_le_of_ne hle hne
  have hr_pos : 0 < (f.map (algebraMap ℤ ℝ)).eval r := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hf_pos
  rcases le_total x r with hxr | hrx
  · obtain ⟨y, hy_mem, hy0⟩ := intermediate_value_Icc hxr (f.map (algebraMap ℤ ℝ)).continuous.continuousOn
      ⟨hlt.le, hr_pos.le⟩
    have hy0' : Polynomial.aeval y f = 0 := by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hy0
    exact hno0 y (hax.trans hy_mem.1) (hy_mem.2.trans hrb) hy0'
  · obtain ⟨y, hy_mem, hy0⟩ := intermediate_value_Icc' hrx (f.map (algebraMap ℤ ℝ)).continuous.continuousOn
      ⟨hlt.le, hr_pos.le⟩
    have hy0' : Polynomial.aeval y f = 0 := by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hy0
    exact hno0 y (har.trans hy_mem.1) (hy_mem.2.trans hxb) hy0'

lemma irr_unique_root_opp_sign {p : ℤ[X]} (hp_irr : Irreducible (p.map (algebraMap ℤ ℚ)))
    {r : ℝ} (hr0 : Polynomial.aeval r p = 0) {a b : ℚ} (har : (a : ℝ) < r) (hrb : r < (b : ℝ))
    (huniq : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → Polynomial.aeval x p = 0 → x = r) :
    Polynomial.aeval (a : ℝ) p * Polynomial.aeval (b : ℝ) p < 0 := by
  let pQ := p.map (algebraMap ℤ ℚ)
  let pR := p.map (algebraMap ℤ ℝ)
  have hsep : pQ.Separable := hp_irr.separable
  obtain ⟨u, v, huv⟩ := hsep
  have hc1_ne : pR.derivative.eval r ≠ 0 := by
    intro hd0
    have huvR := congrArg (Polynomial.eval r ∘ Polynomial.map (algebraMap ℚ ℝ)) huv
    simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at huvR
    have hpR_eq : pQ.map (algebraMap ℚ ℝ) = pR := by rw [Polynomial.map_map]; congr 1
    have hpdR_eq : pQ.derivative.map (algebraMap ℚ ℝ) = pR.derivative := by
      rw [← Polynomial.derivative_map, hpR_eq]
    have hp0 : pR.eval r = 0 := by simpa [pR, Polynomial.aeval_def, Polynomial.eval_map] using hr0
    rw [hpR_eq, hpdR_eq, hp0, hd0, mul_zero, mul_zero, add_zero] at huvR
    exact zero_ne_one huvR
  let Q : ℝ[X] := pR.comp (Polynomial.X + Polynomial.C r)
  have hQ_eval : ∀ h : ℝ, Q.eval h = pR.eval (r + h) := fun h => by
    simp [Q, Polynomial.eval_comp, add_comm]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval, add_zero]
    simpa [pR, Polynomial.aeval_def, Polynomial.eval_map] using hr0
  have hQ1 : Q.coeff 1 = pR.derivative.eval r := by
    have hd : Q.derivative = pR.derivative.comp (Polynomial.X + Polynomial.C r) := by
      simp [Q, Polynomial.derivative_comp]
    have h0 := congrArg (Polynomial.eval (0 : ℝ)) hd
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add] at h0
    rw [← h0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  let c1 : ℝ := Q.coeff 1
  have hc1_nz : c1 ≠ 0 := by simpa [c1, hQ1] using hc1_ne
  let M : ℝ := 1 + ∑ k ∈ Finset.range (Q.natDegree + 1), |Q.coeff k|
  have hM_pos : 0 < M := by
    have := Finset.sum_nonneg (s := Finset.range (Q.natDegree + 1)) (fun k _ => abs_nonneg (Q.coeff k))
    linarith
  let δ : ℝ := min ((r - a) / 2) (min ((b - r) / 2) (min (1 / 2) (|c1| / (2 * M))))
  have hδ_pos : 0 < δ := by
    have hc1_abs : 0 < |c1| := abs_pos.mpr hc1_nz
    positivity
  have hδ_a : (a : ℝ) ≤ r - δ := by have : δ ≤ (r - a) / 2 := min_le_left _ _; linarith
  have hδ_b : r + δ ≤ (b : ℝ) := by
    have : δ ≤ (b - r) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_M : δ ≤ |c1| / (2 * M) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hQ_near : ∀ h : ℝ, |h| = δ → (0 < h * c1 → 0 < Q.eval h) ∧ (h * c1 < 0 → Q.eval h < 0) := by
    intro h hh
    let rem : ℝ := ∑ k ∈ Finset.range (Q.natDegree + 1),
      if 2 ≤ k then Q.coeff k * h ^ (k - 2) else 0
    have hsplit : Q.eval h = h * (c1 + h * rem) := by
      rw [Polynomial.eval_eq_sum_range]
      rcases lt_or_ge Q.natDegree 1 with hd0 | hd1
      · have hQ_d : Q.natDegree = 0 := by omega
        rw [hQ_d, Finset.sum_range_one, pow_zero, mul_one, hQ0]
        have hc1_0 : c1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        exact absurd hc1_0 hc1_nz
      · rw [show Q.natDegree + 1 = 2 + (Q.natDegree - 1) by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, hQ0, zero_add, pow_one]
        change c1 * h + ∑ x ∈ Finset.range (Q.natDegree - 1), Q.coeff (2 + x) * h ^ (2 + x) = _
        have hrem_eq : h * (h * rem) = ∑ x ∈ Finset.range (Q.natDegree - 1), Q.coeff (2 + x) * h ^ (2 + x) := by
          dsimp only [rem]
          rw [show Q.natDegree + 1 = 2 + (Q.natDegree - 1) by omega, Finset.sum_range_add,
            Finset.sum_range_succ, Finset.sum_range_one]
          simp only [show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte, zero_add,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [if_pos (by omega), show 2 + x - 2 = x by omega, show 2 + x = x + 2 by omega, pow_add]
          ring
        rw [← hrem_eq]; ring
    have hrem_bd : |rem| ≤ M := by
      dsimp only [rem, M]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_add_of_nonneg_left zero_le_one)
      split_ifs with hk
      · rw [abs_mul, abs_pow, hh]
        have hpow_le : δ ^ (k - 2) ≤ 1 := pow_le_one₀ hδ_pos.le (by linarith)
        exact mul_le_of_le_one_right (abs_nonneg _) hpow_le
      · simp
    have hrem_small : |h * rem| ≤ |c1| / 2 := by
      rw [abs_mul, hh]
      calc δ * |rem| ≤ (|c1| / (2 * M)) * M := mul_le_mul hδ_M hrem_bd (abs_nonneg _) (by positivity)
        _ = |c1| / 2 := by field_simp [hM_pos.ne']
    have hsgn : (0 < c1 → 0 < c1 + h * rem) ∧ (c1 < 0 → c1 + h * rem < 0) := by
      rcases abs_cases (h * rem) with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> intro hc <;>
        [linarith [abs_of_pos hc]; linarith [abs_of_neg hc]; linarith [abs_of_pos hc]; linarith [abs_of_neg hc]]
    rw [hsplit]
    constructor
    · intro hhc
      rcases lt_or_gt_of_ne hc1_nz with hc1_neg | hc1_pos
      · exact mul_pos_of_neg_of_neg (by nlinarith) (hsgn.2 hc1_neg)
      · exact mul_pos (by nlinarith) (hsgn.1 hc1_pos)
    · intro hhc
      rcases lt_or_gt_of_ne hc1_nz with hc1_neg | hc1_pos
      · exact mul_neg_of_pos_of_neg (by nlinarith) (hsgn.2 hc1_neg)
      · exact mul_neg_of_neg_of_pos (by nlinarith) (hsgn.1 hc1_pos)
  have hQ_neg := hQ_near (-δ) (by simp [abs_of_pos hδ_pos])
  have hQ_pos := hQ_near δ (abs_of_pos hδ_pos)
  have hp_neg_val : Polynomial.aeval (r - δ) p = Q.eval (-δ) := by
    rw [hQ_eval, sub_eq_add_neg]; simp [pR, Polynomial.aeval_def, Polynomial.eval_map]
  have hp_pos_val : Polynomial.aeval (r + δ) p = Q.eval δ := by
    rw [hQ_eval]; simp [pR, Polynomial.aeval_def, Polynomial.eval_map]
  have hno_left : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ r - δ → Polynomial.aeval x p ≠ 0 := fun x hx1 hx2 hx0 => by
    have := huniq x hx1 (hx2.trans (by linarith)) hx0; linarith
  have hno_right : ∀ x : ℝ, r + δ ≤ x → x ≤ (b : ℝ) → Polynomial.aeval x p ≠ 0 := fun x hx1 hx2 hx0 => by
    have := huniq x ((by linarith : (a : ℝ) ≤ r + δ).trans hx1) hx2 hx0; linarith
  rcases lt_or_gt_of_ne hc1_nz with hc1_neg | hc1_pos
  · have h1 : 0 < Polynomial.aeval (r - δ) p := by rw [hp_neg_val]; exact hQ_neg.1 (by nlinarith)
    have h2 : Polynomial.aeval (r + δ) p < 0 := by rw [hp_pos_val]; exact hQ_pos.2 (by nlinarith)
    have ha_pos : 0 < Polynomial.aeval (a : ℝ) p := pos_on_of_no_roots hδ_a le_rfl h1 hno_left a le_rfl hδ_a
    have hb_neg : Polynomial.aeval (b : ℝ) p < 0 := by
      have := pos_on_of_no_roots (f := -p) le_rfl hδ_b (by simpa using h2)
        (fun x hx1 hx2 hx0 => hno_right x hx1 hx2 (by simpa using hx0)) b hδ_b le_rfl
      simpa using this
    exact mul_neg_of_pos_of_neg ha_pos hb_neg
  · have h1 : Polynomial.aeval (r - δ) p < 0 := by rw [hp_neg_val]; exact hQ_neg.2 (by nlinarith)
    have h2 : 0 < Polynomial.aeval (r + δ) p := by rw [hp_pos_val]; exact hQ_pos.1 (by nlinarith)
    have ha_neg : Polynomial.aeval (a : ℝ) p < 0 := by
      have := pos_on_of_no_roots (f := -p) hδ_a le_rfl (by simpa using h1)
        (fun x hx1 hx2 hx0 => hno_left x hx1 hx2 (by simpa using hx0)) a le_rfl hδ_a
      simpa using this
    have hb_pos : 0 < Polynomial.aeval (b : ℝ) p := pos_on_of_no_roots le_rfl hδ_b h2 hno_right b hδ_b le_rfl
    exact mul_neg_of_neg_of_pos ha_neg hb_pos

private lemma finset_sum_coeff {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma prod_monic_coeff_bound {D B₁ B₂ : ℕ} {f g : ℤ[X]}
    (hf_deg : f.natDegree ≤ D) (hf_bd : ∀ k, (f.coeff k).natAbs ≤ 2 ^ B₁)
    (hg_bd : ∀ k, (g.coeff k).natAbs ≤ 2 ^ B₂) (k : ℕ) :
    ((f * g).coeff k).natAbs ≤ 2 ^ (D + 1 + B₁ + B₂) := by
  rw [Polynomial.coeff_mul]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (f.coeff a * g.coeff b).natAbs)]
  calc ∑ a ∈ Finset.range (k + 1), (f.coeff a * g.coeff (k - a)).natAbs
      = ∑ a ∈ (Finset.range (k + 1)).filter (· ≤ D), (f.coeff a).natAbs * (g.coeff (k - a)).natAbs := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (· ≤ D)]
        have h0 : ∑ a ∈ (Finset.range (k + 1)).filter (¬ · ≤ D),
            (f.coeff a * g.coeff (k - a)).natAbs = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hlt : f.natDegree < a := lt_of_le_of_lt hf_deg (Nat.lt_of_not_le (Finset.mem_filter.mp ha).2)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, Int.natAbs_zero]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun a _ => Int.natAbs_mul _ _
    _ ≤ ∑ _a ∈ (Finset.range (k + 1)).filter (· ≤ D), 2 ^ B₁ * 2 ^ B₂ :=
        Finset.sum_le_sum fun a _ => Nat.mul_le_mul (hf_bd a) (hg_bd (k - a))
    _ ≤ (D + 1) * (2 ^ B₁ * 2 ^ B₂) := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        have hsub : (Finset.range (k + 1)).filter (· ≤ D) ⊆ Finset.range (D + 1) := fun a ha =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
        exact (Finset.card_le_card hsub).trans (by simp)
    _ ≤ 2 ^ (D + 1) * (2 ^ B₁ * 2 ^ B₂) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := D + 1)).le
    _ = 2 ^ (D + 1 + B₁ + B₂) := by rw [← pow_add, ← pow_add]; congr 1; omega

private lemma certGuardRow_bd' {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    ∀ j i, (certGuardRow P M_mat j i).natAbs ≤ 2 ^ guardMatWidthPoly.eval L := by
  intro L j i
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hP_ht : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  set M_W := matrixWidthPoly.eval L
  have hG : (certGuardRow P M_mat j i).natAbs ≤ 2 ^ L + n * (2 ^ L * 2 ^ M_W) := by
    dsimp only [certGuardRow]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((hP_ht j).2.1 i) ((Int.natAbs_sum_le _ _).trans ?_))
    calc ∑ k : Fin n, (P.B j k * M_mat k i).natAbs
        = ∑ k : Fin n, (P.B j k).natAbs * (M_mat k i).natAbs :=
          Finset.sum_congr rfl fun k _ => Int.natAbs_mul _ _
      _ ≤ ∑ _k : Fin n, 2 ^ L * 2 ^ M_W := Finset.sum_le_sum fun k _ => Nat.mul_le_mul ((hP_ht j).2.2 k) (hM_bd k i)
      _ = n * (2 ^ L * 2 ^ M_W) := by simp
  have h1 : 2 ^ L + n * (2 ^ L * 2 ^ M_W) ≤ (n + 1) * 2 ^ (L + M_W) := by
    rw [pow_add]; have : 2 ^ L ≤ 2 ^ L * 2 ^ M_W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)); nlinarith
  have h2 : (n + 1) * 2 ^ (L + M_W) ≤ 2 ^ (2 * L + M_W) := by
    calc (n + 1) * 2 ^ (L + M_W) ≤ 2 ^ n * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
      _ ≤ 2 ^ L * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn_L)
      _ = 2 ^ (2 * L + M_W) := by rw [← pow_add]; congr 1; omega
  have hgw : 2 * L + M_W ≤ guardMatWidthPoly.eval L := by
    dsimp only [guardMatWidthPoly]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2 * L + M_W ≤ L + L * (L + M_W) + 2
    have hLM : L + M_W ≤ L * (L + M_W) := Nat.le_mul_of_pos_left _ hL_pos
    omega
  exact hG.trans (h1.trans (h2.trans (Nat.pow_le_pow_right (by decide) hgw)))

private lemma certChainMat_and_guard_bd' {n r : ℕ} (P : Rows n r) (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A : ℕ)
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hCbas_bd : ∀ i j, (C_bas i j).natAbs ≤ 2 ^ kerSubspaceWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let B_chain := chainCoeffWidthPoly.eval L
    (∀ (k : ℕ), k ≤ n → ∀ i l c, ((certChainMat M_mat C_bas d_A k i l).coeff c).natAbs ≤ 2 ^ B_chain) ∧
    (∀ (j : Fin r) (k : ℕ), k ≤ n → ∀ l c,
      (((∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
        certChainMat M_mat C_bas d_A k i l)).coeff c).natAbs ≤ 2 ^ B_chain) := by
  intro L B_chain
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  set M_W := matrixWidthPoly.eval L
  set B_kb := kerSubspaceWidthPoly.eval L
  have hpow_M : ∀ (s : ℕ) (a b : Fin n), ((M_mat ^ s) a b).natAbs ≤ 2 ^ (s * (L + M_W)) := by
    intro s
    induction s with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ s ihs =>
      intro a b; rw [pow_succ', Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ c : Fin n, ((M_mat a c * (M_mat ^ s) c b)).natAbs
          = ∑ c : Fin n, (M_mat a c).natAbs * ((M_mat ^ s) c b).natAbs := Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _
        _ ≤ ∑ _c : Fin n, 2 ^ M_W * 2 ^ (s * (L + M_W)) := Finset.sum_le_sum fun c _ => Nat.mul_le_mul (hM_bd a c) (ihs c b)
        _ = n * (2 ^ M_W * 2 ^ (s * (L + M_W))) := by simp
        _ ≤ 2 ^ L * (2 ^ M_W * 2 ^ (s * (L + M_W))) := Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L))
        _ = 2 ^ ((s + 1) * (L + M_W)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hchain_bd : ∀ (k : ℕ), k ≤ n → ∀ i l c,
      ((certChainMat M_mat C_bas d_A k i l).coeff c).natAbs ≤ 2 ^ (L + L + L * (L + M_W) + B_kb) := by
    intro k hk i l c; dsimp only [certChainMat]; rw [finset_sum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hck : c ≤ k
    · let s0 : ℕ := k - c
      have hs0_lt : s0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single s0 (fun s hs hne => if_neg (by have := Finset.mem_range.mp hs; dsimp [s0] at hne; omega))
        (fun hns0 => absurd hs0_lt hns0), if_pos (by dsimp [s0]; omega)]
      split_ifs with hd
      · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
          Int.natAbs_natCast, Matrix.mulVec, dotProduct]
        have hmv : (∑ b : Fin n, (M_mat ^ s0) i b * C_bas b ⟨d_A + l.val, hd⟩).natAbs ≤ n * (2 ^ (s0 * (L + M_W)) * 2 ^ B_kb) := by
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ b : Fin n, ((M_mat ^ s0) i b * C_bas b ⟨d_A + l.val, hd⟩).natAbs
              = ∑ b : Fin n, ((M_mat ^ s0) i b).natAbs * (C_bas b _).natAbs := Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _
            _ ≤ ∑ _b : Fin n, 2 ^ (s0 * (L + M_W)) * 2 ^ B_kb := Finset.sum_le_sum fun b _ => Nat.mul_le_mul (hpow_M s0 i b) (hCbas_bd b _)
            _ = n * (2 ^ (s0 * (L + M_W)) * 2 ^ B_kb) := by simp
        have hch : k.choose s0 ≤ 2 ^ L := by
          have := Nat.choose_le_two_pow k s0
          exact (by simpa using this : k.choose s0 ≤ 2 ^ k).trans (Nat.pow_le_pow_right (by decide) (hk.trans hn_L))
        calc k.choose s0 * (∑ b : Fin n, (M_mat ^ s0) i b * C_bas b ⟨d_A + l.val, hd⟩).natAbs
            ≤ 2 ^ L * (2 ^ L * (2 ^ (L * (L + M_W)) * 2 ^ B_kb)) :=
              Nat.mul_le_mul hch
                (hmv.trans (Nat.mul_le_mul ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L))
                  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp [s0]; omega))))))
          _ = 2 ^ (L + L + L * (L + M_W) + B_kb) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      · simp
    · rw [Finset.sum_eq_zero (fun s hs => if_neg (by have := Finset.mem_range.mp hs; omega))]; simp
  have hP_ht : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  have hBchain_eq : B_chain = L + L * (L + M_W) + B_kb + (L + L * (L + M_W) + 2) + 2 := by
    dsimp only [B_chain, chainCoeffWidthPoly, guardMatWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rfl
  have hchain_sub : L + L + L * (L + M_W) + B_kb ≤ B_chain := by
    rw [hBchain_eq]
    have : L ≤ L * (L + M_W) := Nat.le_mul_of_pos_right L (by omega)
    omega
  refine ⟨fun k hk i l c => (hchain_bd k hk i l c).trans (Nat.pow_le_pow_right (by decide) hchain_sub), ?_⟩
  intro j k hk l c
  rw [finset_sum_coeff]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hsum_bd : ∑ i : Fin n, ((Polynomial.C (certGuardRow P M_mat j i) *
        certChainMat M_mat C_bas d_A k i l).coeff c).natAbs ≤
      n * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb)) := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
    have hGi : (certGuardRow P M_mat j i).natAbs ≤ 2 ^ (2 * L + M_W + 1) := by
      dsimp only [certGuardRow]
      have h0 : (P.A j i + ∑ k0 : Fin n, P.B j k0 * M_mat k0 i).natAbs ≤ 2 ^ L + n * (2 ^ L * 2 ^ M_W) := by
        refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((hP_ht j).2.1 i) ((Int.natAbs_sum_le _ _).trans ?_))
        calc ∑ k0 : Fin n, (P.B j k0 * M_mat k0 i).natAbs
            = ∑ k0 : Fin n, (P.B j k0).natAbs * (M_mat k0 i).natAbs := Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _
          _ ≤ ∑ _k0 : Fin n, 2 ^ L * 2 ^ M_W := Finset.sum_le_sum fun k0 _ => Nat.mul_le_mul ((hP_ht j).2.2 k0) (hM_bd k0 i)
          _ = n * (2 ^ L * 2 ^ M_W) := by simp
      have h1 : 2 ^ L + n * (2 ^ L * 2 ^ M_W) ≤ (n + 1) * 2 ^ (L + M_W) := by
        rw [pow_add]; have : 2 ^ L ≤ 2 ^ L * 2 ^ M_W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)); nlinarith
      have h2 : n + 1 ≤ 2 ^ (L + 1) :=
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans (Nat.pow_le_pow_right (by decide) (by omega))
      calc (P.A j i + ∑ k0 : Fin n, P.B j k0 * M_mat k0 i).natAbs
          ≤ (n + 1) * 2 ^ (L + M_W) := h0.trans h1
        _ ≤ 2 ^ (L + 1) * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (2 * L + M_W + 1) := by rw [← pow_add]; congr 1; omega
    exact Nat.mul_le_mul hGi (hchain_bd k hk i l c)
  by_cases hL1 : L = 1
  · have hn_2 : n ≤ 2 ^ 0 := by omega
    calc ∑ i : Fin n, ((Polynomial.C (certGuardRow P M_mat j i) * certChainMat M_mat C_bas d_A k i l).coeff c).natAbs
        ≤ 1 * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb)) :=
          hsum_bd.trans (Nat.mul_le_mul_right _ (by simpa using hn_2))
      _ ≤ 2 ^ (5 * L + M_W + L * (L + M_W) + B_kb + 1) := by
          rw [one_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 ^ B_chain := by
          refine Nat.pow_le_pow_right (by decide) ?_
          rw [hBchain_eq, hL1]; omega
  · have hL2 : 2 ≤ L := by omega
    have hn_2L : n ≤ 2 ^ L := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L)
    calc ∑ i : Fin n, ((Polynomial.C (certGuardRow P M_mat j i) * certChainMat M_mat C_bas d_A k i l).coeff c).natAbs
        ≤ 2 ^ L * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb)) :=
          hsum_bd.trans (Nat.mul_le_mul_right _ hn_2L)
      _ ≤ 2 ^ (5 * L + M_W + L * (L + M_W) + B_kb + 1) := by
          rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 ^ B_chain := by
          refine Nat.pow_le_pow_right (by decide) ?_
          rw [hBchain_eq]
          have h2LM : 2 * (L + M_W) ≤ L * (L + M_W) := Nat.mul_le_mul_right _ hL2
          nlinarith

set_option maxHeartbeats 600000 in
lemma cert_sturm_and_quots {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (Φ_F : ℤ[X]) (hΦF_m : Φ_F.Monic) (hΦF_deg : Φ_F.natDegree ≤ n)
    (hΦF_coeff : ∀ k, (Φ_F.coeff k).natAbs ≤
      2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤
      2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (d_A d_V : ℕ) (C_bas : Matrix (Fin n) (Fin n) ℤ)
    (_hd_le : d_A + d_V ≤ n)
    (hCbas_bd : ∀ i j, (C_bas i j).natAbs ≤
      2 ^ kerSubspaceWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (σ_isE : Fin r → Bool)
    (r_raw : Fin r → ℝ) (k_raw : Fin r → ℕ)
    (p_raw ψ ψ_rest ψ_eq ψ_div_quot : Fin r → ℤ[X])
    (hE_spec : ∀ j : Fin r, σ_isE j = true →
      1 < r_raw j ∧ k_raw j < n ∧
      (p_raw j).Monic ∧ 0 < (p_raw j).natDegree ∧ p_raw j ∣ Φ_F ∧
      Irreducible ((p_raw j).map (algebraMap ℤ ℚ)) ∧
      Polynomial.aeval (r_raw j) (p_raw j) = 0 ∧
      (ψ j).Monic ∧ (ψ_rest j).Monic ∧ (ψ_eq j).Monic ∧
      ψ j ∣ Φ_F ∧ ψ_rest j ∣ Φ_F ∧ ψ_eq j ∣ Φ_F ∧ p_raw j ∣ ψ_eq j ∧
      ψ j * ψ_div_quot j = ψ_rest j * ψ_eq j ^ (k_raw j + 1) ∧
      IsCoprime ((ψ_eq j).map (algebraMap ℤ ℚ)) ((ψ_eq j).derivative.map (algebraMap ℤ ℚ)) ∧
      (∀ μ : ℂ, Polynomial.aeval μ (ψ_rest j) = 0 → ‖μ‖ < r_raw j) ∧
      (∀ μ : ℂ, Polynomial.aeval μ (ψ_eq j) = 0 → ‖μ‖ ≤ r_raw j))
    (m_roots : ℕ) (r_sort : Fin n → ℝ) (roots_p roots_q : Fin n → ℤ[X])
    (roots_a roots_b : Fin n → ℚ)
    (roots_w_poly : Fin n → Fin n → ℤ[X]) (roots_d_poly : Fin n → ℤ[X])
    (σ_rootIdx σ_order : Fin r → Fin n)
    (_hm_le : m_roots ≤ n)
    (hroots_spec : ∀ idx : Fin n, idx.val < m_roots →
      (∀ hnxt : idx.val + 1 < n, idx.val + 1 < m_roots → roots_b idx < roots_a ⟨idx.val + 1, hnxt⟩) ∧
      (roots_p idx).Monic ∧ 0 < (roots_p idx).natDegree ∧ (roots_p idx).natDegree ≤ n ∧
      (∀ k, ((roots_p idx).coeff k).natAbs ≤ 2 ^ psiWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
      (roots_q idx).natDegree ≤ n ∧
      (∀ k, ((roots_q idx).coeff k).natAbs ≤ 2 ^ psiWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
      roots_p idx * roots_q idx = Φ_F ∧
      Irreducible ((roots_p idx).map (algebraMap ℤ ℚ)) ∧
      1 < r_sort idx ∧ Polynomial.aeval (r_sort idx) (roots_p idx) = 0 ∧
      1 ≤ roots_a idx ∧ roots_a idx < roots_b idx ∧
      (roots_a idx : ℝ) < r_sort idx ∧ r_sort idx < (roots_b idx : ℝ) ∧
      (Decision.encodeRat (roots_a idx)).length ≤ rootIntervalWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
      (Decision.encodeRat (roots_b idx)).length ≤ rootIntervalWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
      (∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
        Polynomial.aeval x (roots_p idx) = 0 → x = r_sort idx) ∧
      (roots_d_poly idx).natDegree ≤ sysSolDegPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
      (∀ k, ((roots_d_poly idx).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
      0 < Polynomial.aeval (r_sort idx) (roots_d_poly idx) ∧
      (∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
        Polynomial.aeval x (roots_d_poly idx) ≠ 0) ∧
      (∀ l, (roots_w_poly idx l).natDegree ≤ sysSolDegPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
        (∀ k, ((roots_w_poly idx l).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)) ∧
      (∀ i : Fin n, Polynomial.aeval (r_sort idx)
        (∑ l : Fin n, if l.val < d_V then
          certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0) = 0) ∧
      (∀ y : ℝ, (roots_a idx : ℝ) ^ 2 ≤ y → y ≤ (roots_b idx : ℝ) ^ 2 → y ≠ r_sort idx ^ 2 →
        Polynomial.aeval y ((monicKronMat Φ_F).charpoly) ≠ 0))
    (hσ_spec : ∀ j : Fin r, σ_isE j = true →
      0 < n ∧ (σ_rootIdx j).val < m_roots ∧
      (σ_order j).val = k_raw j ∧ r_raw j = r_sort (σ_rootIdx j) ∧
      let idx := σ_rootIdx j
      let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < d_V then
        (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
          certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l
        else 0
      0 < Polynomial.aeval (r_sort idx) (inPoly - roots_d_poly idx) ∧
      ∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
        Polynomial.aeval x (inPoly - roots_d_poly idx) ≠ 0) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let D_max := certDegMaxPoly.eval L
    let W := certMainWidthPoly.eval L
    ∃ (roots_W roots_d_W : Fin n → SturmData) (roots_eq_quots : Fin n → Fin n → ℤ[X])
      (U_sq V_sq : Fin r → ℤ[X]) (c_sq : Fin r → ℕ)
      (K_rest K_eq : Fin r → ℤ[X])
      (W_Krest_int W_Krest_ray W_Keq_int W_Keq_ray W_in_pos : Fin r → SturmData)
      (ψ' ψ_rest' ψ_eq' ψ_div_quot' : Fin r → ℤ[X]),
      (∀ idx : Fin n, idx.val < m_roots →
        IntervalUniqueRoot (roots_p idx) (roots_a idx) (roots_b idx) (roots_W idx) ∧
        (roots_W idx).BoundedBy D_max W ∧
        IntervalPosOn (roots_d_poly idx) (roots_a idx) (roots_b idx) (roots_d_W idx) ∧
        (roots_d_W idx).BoundedBy D_max W ∧
        (∀ i : Fin n, (roots_p idx) * (roots_eq_quots idx i) =
          ∑ l : Fin n, if l.val < d_V then certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0) ∧
        (∀ i : Fin n, (roots_eq_quots idx i).natDegree ≤ D_max ∧
          ∀ k, ((roots_eq_quots idx i).coeff k).natAbs ≤ 2 ^ W)) ∧
      (∀ j : Fin r,
        (σ_isE j = true → ψ' j = ψ j ∧ ψ_rest' j = ψ_rest j ∧ ψ_eq' j = ψ_eq j ∧ ψ_div_quot' j = ψ_div_quot j) ∧
        (ψ' j).natDegree ≤ n ∧ (∀ k, ((ψ' j).coeff k).natAbs ≤ 2 ^ W) ∧
        (ψ_rest' j).natDegree ≤ n ∧ (∀ k, ((ψ_rest' j).coeff k).natAbs ≤ 2 ^ W) ∧
        (ψ_eq' j).natDegree ≤ n ∧ (∀ k, ((ψ_eq' j).coeff k).natAbs ≤ 2 ^ W) ∧
        (ψ_div_quot' j).natDegree ≤ D_max ∧ (∀ k, ((ψ_div_quot' j).coeff k).natAbs ≤ 2 ^ W) ∧
        (U_sq j).natDegree ≤ n ∧ (∀ k, ((U_sq j).coeff k).natAbs ≤ 2 ^ W) ∧
        (V_sq j).natDegree ≤ n ∧ (∀ k, ((V_sq j).coeff k).natAbs ≤ 2 ^ W) ∧
        0 < c_sq j ∧ c_sq j ≤ 2 ^ W ∧
        (K_rest j).natDegree ≤ n * n ∧ (∀ k, ((K_rest j).coeff k).natAbs ≤ 2 ^ W) ∧
        (K_eq j).natDegree ≤ n * n ∧ (∀ k, ((K_eq j).coeff k).natAbs ≤ 2 ^ W) ∧
        (W_Krest_int j).BoundedBy D_max W ∧
        (W_Krest_ray j).BoundedBy D_max W ∧
        (W_Keq_int j).BoundedBy D_max W ∧
        (W_Keq_ray j).BoundedBy D_max W ∧
        (W_in_pos j).BoundedBy D_max W ∧
        (σ_isE j = true →
          let idx := σ_rootIdx j
          let p_r := roots_p idx
          let a_r := roots_a idx
          let b_r := roots_b idx
          (ψ' j).Monic ∧ (ψ_rest' j).Monic ∧ (ψ_eq' j).Monic ∧
          ψ' j * ψ_div_quot' j = ψ_rest' j * (ψ_eq' j) ^ ((σ_order j).val + 1) ∧
          0 < c_sq j ∧
          U_sq j * ψ_eq' j + V_sq j * (ψ_eq' j).derivative = Polynomial.C (c_sq j : ℤ) ∧
          ((ψ_rest' j).natDegree = 0 ∨
            (0 < (ψ_rest' j).natDegree ∧ K_rest j = (monicKronMat (ψ_rest' j)).charpoly ∧
             IntervalNoRoots (K_rest j) (a_r ^ 2) (b_r ^ 2) (W_Krest_int j) ∧
             RayNoRootsGe (K_rest j) (b_r ^ 2) (W_Krest_ray j))) ∧
          ((ψ_eq' j).natDegree = 0 ∨
            (0 < (ψ_eq' j).natDegree ∧ K_eq j = (monicKronMat (ψ_eq' j)).charpoly ∧
             IntervalAtMostOneRoot (evenSquarePoly p_r * K_eq j) (a_r ^ 2) (b_r ^ 2) (W_Keq_int j) ∧
             RayNoRootsGe (K_eq j) (b_r ^ 2) (W_Keq_ray j))) ∧
          let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < d_V then
            (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
              certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l
            else 0
          IntervalPosOn (inPoly - roots_d_poly idx) a_r b_r (W_in_pos j))) := by
  classical
  intro L D_max W
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  set C_W := cycFactorWidthPoly.eval L
  set M_W := matrixWidthPoly.eval L
  set psiW := psiWidthPoly.eval L
  set kpsiW := kronPsiWidthPoly.eval L
  set sysDegW := sysSolDegPoly.eval L
  set sysBitsW := sysSolBitsPoly.eval L
  set rIntW := rootIntervalWidthPoly.eval L
  set B_chain := chainCoeffWidthPoly.eval L
  have ⟨hchain_bd, hGchain_bd⟩ := certChainMat_and_guard_bd' P M_mat C_bas d_A hM_bd hCbas_bd
  let b_base := C_W + bezoutAFWidthPoly.eval L + bezoutCycWidthPoly.eval L + cycQuotWidthPoly.eval L +
    psiW + kpsiW + sysBitsW + rIntW + 4
  have hSturm_base : certSturmCoeffPoly.eval L = D_max * (4 * rIntW + 4) + 4 * b_base + 4 := by
    simp only [certSturmCoeffPoly, b_base, D_max, C_W, psiW, kpsiW, sysBitsW, rIntW,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hSturmW_eq : certSturmWidthPoly.eval L = sturmWidthPoly.eval (D_max + certSturmCoeffPoly.eval L) := by
    simp only [certSturmWidthPoly, D_max, Polynomial.eval_comp, Polynomial.eval_add]
  have hSturm_le_W : certSturmWidthPoly.eval L ≤ W := by
    dsimp only [W, certMainWidthPoly]; simp only [Polynomial.eval_add]; omega
  have h_sysDeg_le_Dmax : sysDegW ≤ D_max := by
    dsimp only [D_max, certDegMaxPoly, sysDegW]; simp only [Polynomial.eval_add]; omega
  have h_n_sys_le_Dmax : n + sysDegW ≤ D_max := by
    dsimp only [D_max, certDegMaxPoly, sysDegW]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have h_nn_le_Dmax : n * n ≤ D_max := by
    dsimp only [D_max, certDegMaxPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have : n * n ≤ L * L := Nat.mul_le_mul hn_L hn_L
    nlinarith
  have h_n_nn_le_Dmax : n + n * n ≤ D_max := by
    dsimp only [D_max, certDegMaxPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have : n * n ≤ L * L := Nat.mul_le_mul hn_L hn_L
    nlinarith
  have hBchain_le_sysBits : B_chain ≤ sysBitsW := by
    dsimp only [B_chain, sysBitsW, sysSolBitsPoly, sysBitsPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    set x0 := 2 * L + L + L + Polynomial.eval L chainCoeffWidthPoly
    have hx0 : Polynomial.eval L chainCoeffWidthPoly ≤ x0 := by dsimp only [x0]; omega
    change Polynomial.eval L chainCoeffWidthPoly ≤ 8 * x0 ^ 2 + 20 * x0 + 16 + 1
    nlinarith
  have hL_le_sysBits : 8 * L ≤ sysBitsW := by
    dsimp only [sysBitsW, sysSolBitsPoly, sysBitsPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    set x0 := 2 * L + L + L + Polynomial.eval L chainCoeffWidthPoly
    have hx0 : 4 * L ≤ x0 := by dsimp only [x0]; omega
    have h1 : 1 ≤ x0 := by omega
    nlinarith
  have h_sturm_mono_le : ∀ {A : ℕ}, A ≤ D_max + certSturmCoeffPoly.eval L →
      sturmWidthPoly.eval A ≤ W := fun hA =>
    ((poly_nat_mono sturmWidthPoly hA).trans hSturmW_eq.symm.le).trans hSturm_le_W
  have h_sturm_quad_le : ∀ {u : ℕ}, u ≤ 2 * (D_max + certSturmCoeffPoly.eval L) ^ 2 → u ≤ W := by
    intro u hu
    set A := D_max + certSturmCoeffPoly.eval L
    have h1 : 2 * A ^ 2 ≤ sturmWidthPoly.eval A := by
      unfold sturmWidthPoly kerBasisWidthPoly
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      set t1 := 6 * A + 2
      set w1 := (t1 + 1) * t1 + t1 * t1 + 1
      have hw1 : 2 * A ^ 2 ≤ w1 := by dsimp only [w1, t1]; nlinarith
      omega
    exact hu.trans (h1.trans (hSturmW_eq.symm.le.trans hSturm_le_W))
  have h_roots_out : ∀ idx : Fin n, idx.val < m_roots →
      ∃ (W_p W_d : SturmData) (quots : Fin n → ℤ[X]),
        IntervalUniqueRoot (roots_p idx) (roots_a idx) (roots_b idx) W_p ∧
        W_p.BoundedBy D_max W ∧
        IntervalPosOn (roots_d_poly idx) (roots_a idx) (roots_b idx) W_d ∧
        W_d.BoundedBy D_max W ∧
        (∀ i : Fin n, (roots_p idx) * (quots i) =
          ∑ l : Fin n, if l.val < d_V then certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0) ∧
        (∀ i : Fin n, (quots i).natDegree ≤ D_max ∧ ∀ k, ((quots i).coeff k).natAbs ≤ 2 ^ W) := by
    intro idx hidx
    rcases hroots_spec idx hidx with ⟨_, hp_m, hp_dpos, hp_d, hp_c, hq_d, hq_c, h_pq, hp_irr,
      hr_gt1, hr_p0, ha_ge1, hab, ha_lt, hr_lt, ha_len, hb_len, hp_uniq, hd_deg, hd_c,
      hd_pos, hd_no0, hw_bd, h_eq0, hKF_no⟩
    have hopp : Polynomial.aeval (roots_a idx : ℝ) (roots_p idx) *
        Polynomial.aeval (roots_b idx : ℝ) (roots_p idx) < 0 :=
      irr_unique_root_opp_sign hp_irr hr_p0 ha_lt hr_lt hp_uniq
    obtain ⟨W_p, hWp_v, hWp_bd⟩ := intervalUniqueRoot_complete hp_dpos
      (hp_d.trans (by omega : n ≤ D_max)) hp_c hab hopp
      (fun x1 x2 h1a h1b h2a h2b hx1 hx2 => by rw [hp_uniq x1 h1a h1b hx1, hp_uniq x2 h2a h2b hx2])
    have hWp_bd' : W_p.BoundedBy D_max W :=
      sturm_boundedBy_mono (h_sturm_mono_le (by dsimp only [psiW, b_base]; rw [hSturm_base]; omega)) hWp_bd
    have hd_pos_on : ∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
        0 < Polynomial.aeval x (roots_d_poly idx) :=
      pos_on_of_no_roots ha_lt.le hr_lt.le hd_pos hd_no0
    have hd_ne : roots_d_poly idx ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hd_pos; exact lt_irrefl 0 hd_pos
    obtain ⟨W_d, hWd_v, hWd_bd⟩ := intervalPosOn_complete hd_ne
      (hd_deg.trans h_sysDeg_le_Dmax) hd_c hab hd_pos_on
    have hWd_bd' : W_d.BoundedBy D_max W :=
      sturm_boundedBy_mono (h_sturm_mono_le (by dsimp only [sysBitsW, b_base]; rw [hSturm_base]; omega)) hWd_bd
    have h_quot : ∀ i : Fin n, ∃ q : ℤ[X],
        (roots_p idx) * q = (∑ l : Fin n, if l.val < d_V then certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0) ∧
        q.natDegree ≤ D_max ∧ ∀ k, (q.coeff k).natAbs ≤ 2 ^ W := by
      intro i
      let R_sum := ∑ l : Fin n, if l.val < d_V then certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0
      have hR_root : Polynomial.aeval (r_sort idx) R_sum = 0 := h_eq0 i
      have hmin_eq : minpoly ℚ (r_sort idx) = (roots_p idx).map (algebraMap ℤ ℚ) := by
        refine (minpoly.eq_of_irreducible_of_monic hp_irr ?_ (hp_m.map _)).symm
        rw [Polynomial.aeval_map_algebraMap]; exact hr_p0
      have hdvdQ : (roots_p idx).map (algebraMap ℤ ℚ) ∣ R_sum.map (algebraMap ℤ ℚ) := by
        rw [← hmin_eq]
        exact minpoly.dvd ℚ (r_sort idx) (by rw [Polynomial.aeval_map_algebraMap]; exact hR_root)
      obtain ⟨q, hq_mul⟩ := int_dvd_of_monic_rat_dvd hp_m hdvdQ
      have hR_deg : R_sum.natDegree ≤ n + sysDegW := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
        split_ifs
        · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hw_bd l).1)
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hs; omega)
        · simp
      have hR_bd : ∀ k, (R_sum.coeff k).natAbs ≤ 2 ^ (L + n + 1 + B_chain + sysBitsW) := by
        intro k
        dsimp only [R_sum]; rw [finset_sum_coeff]
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ l : Fin n, ((if l.val < d_V then certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0).coeff k).natAbs
            ≤ ∑ _l : Fin n, 2 ^ (n + 1 + B_chain + sysBitsW) := by
              refine Finset.sum_le_sum fun l _ => ?_
              split_ifs
              · refine prod_monic_coeff_bound (D := n) (B₁ := B_chain) (B₂ := sysBitsW) ?_
                  (hchain_bd n le_rfl i l) (hw_bd l).2 k
                refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
                exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hs; omega)
              · simp
          _ = n * 2 ^ (n + 1 + B_chain + sysBitsW) := by simp
          _ ≤ 2 ^ L * 2 ^ (n + 1 + B_chain + sysBitsW) :=
              Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L))
          _ = 2 ^ (L + n + 1 + B_chain + sysBitsW) := by rw [← pow_add]; congr 1; omega
      have hdiv_bd := divByMonic_coeff_bound hp_m hp_d hp_c (hR_deg.trans h_n_sys_le_Dmax) hR_bd hq_mul
      have hq_deg : q.natDegree ≤ D_max := hdiv_bd.1
      have hq_bd : ∀ k, (q.coeff k).natAbs ≤ 2 ^ W := fun k => by
        refine (hdiv_bd.2 k).trans (Nat.pow_le_pow_right (by decide) (h_sturm_quad_le ?_))
        set A := D_max + certSturmCoeffPoly.eval L
        have h1 : n + 1 + psiW ≤ A := by dsimp only [A, psiW, b_base]; rw [hSturm_base]; omega
        have h2 : L + n + 1 + B_chain + sysBitsW ≤ A := by dsimp only [A, sysBitsW, b_base]; rw [hSturm_base]; omega
        calc L + n + 1 + B_chain + sysBitsW + D_max * (n + 1 + psiW)
            ≤ A + A * A := Nat.add_le_add h2 (Nat.mul_le_mul (by dsimp [A]; omega) h1)
          _ ≤ 2 * A ^ 2 := by rw [sq]; have : A ≤ A * A := Nat.le_mul_of_pos_left A (by dsimp [A]; omega); omega
      exact ⟨q, hq_mul, hq_deg, hq_bd⟩
    choose quots hquots using h_quot
    exact ⟨W_p, W_d, quots, hWp_v, hWp_bd', hWd_v, hWd_bd', fun i => (hquots i).1, fun i => (hquots i).2⟩
  let roots_W : Fin n → SturmData := fun idx => if h : idx.val < m_roots then Classical.choose (h_roots_out idx h) else SturmData.dummy
  let roots_d_W : Fin n → SturmData := fun idx => if h : idx.val < m_roots then Classical.choose (Classical.choose_spec (h_roots_out idx h)) else SturmData.dummy
  let roots_eq_quots : Fin n → Fin n → ℤ[X] := fun idx => if h : idx.val < m_roots then Classical.choose (Classical.choose_spec (Classical.choose_spec (h_roots_out idx h))) else fun _ => 0
  have hroots_final : ∀ idx : Fin n, idx.val < m_roots →
      IntervalUniqueRoot (roots_p idx) (roots_a idx) (roots_b idx) (roots_W idx) ∧
      (roots_W idx).BoundedBy D_max W ∧
      IntervalPosOn (roots_d_poly idx) (roots_a idx) (roots_b idx) (roots_d_W idx) ∧
      (roots_d_W idx).BoundedBy D_max W ∧
      (∀ i : Fin n, (roots_p idx) * (roots_eq_quots idx i) =
        ∑ l : Fin n, if l.val < d_V then certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0) ∧
      (∀ i : Fin n, (roots_eq_quots idx i).natDegree ≤ D_max ∧ ∀ k, ((roots_eq_quots idx i).coeff k).natAbs ≤ 2 ^ W) := fun idx hidx => by
    simpa only [roots_W, roots_d_W, roots_eq_quots, dif_pos hidx] using
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_roots_out idx hidx)))
  have h_row_out : ∀ j : Fin r,
      ∃ (U_j V_j : ℤ[X]) (c_j : ℕ) (Kr_j Ke_j : ℤ[X])
        (Wkr_i Wkr_r Wke_i Wke_r Win : SturmData)
        (ψ_j ψr_j ψe_j ψq_j : ℤ[X]),
        (σ_isE j = true → ψ_j = ψ j ∧ ψr_j = ψ_rest j ∧ ψe_j = ψ_eq j ∧ ψq_j = ψ_div_quot j) ∧
        ψ_j.natDegree ≤ n ∧ (∀ k, (ψ_j.coeff k).natAbs ≤ 2 ^ W) ∧
        ψr_j.natDegree ≤ n ∧ (∀ k, (ψr_j.coeff k).natAbs ≤ 2 ^ W) ∧
        ψe_j.natDegree ≤ n ∧ (∀ k, (ψe_j.coeff k).natAbs ≤ 2 ^ W) ∧
        ψq_j.natDegree ≤ D_max ∧ (∀ k, (ψq_j.coeff k).natAbs ≤ 2 ^ W) ∧
        U_j.natDegree ≤ n ∧ (∀ k, (U_j.coeff k).natAbs ≤ 2 ^ W) ∧
        V_j.natDegree ≤ n ∧ (∀ k, (V_j.coeff k).natAbs ≤ 2 ^ W) ∧
        0 < c_j ∧ c_j ≤ 2 ^ W ∧
        Kr_j.natDegree ≤ n * n ∧ (∀ k, (Kr_j.coeff k).natAbs ≤ 2 ^ W) ∧
        Ke_j.natDegree ≤ n * n ∧ (∀ k, (Ke_j.coeff k).natAbs ≤ 2 ^ W) ∧
        Wkr_i.BoundedBy D_max W ∧ Wkr_r.BoundedBy D_max W ∧
        Wke_i.BoundedBy D_max W ∧ Wke_r.BoundedBy D_max W ∧ Win.BoundedBy D_max W ∧
        (σ_isE j = true →
          let idx := σ_rootIdx j
          let p_r := roots_p idx
          let a_r := roots_a idx
          let b_r := roots_b idx
          ψ_j.Monic ∧ ψr_j.Monic ∧ ψe_j.Monic ∧
          ψ_j * ψq_j = ψr_j * ψe_j ^ ((σ_order j).val + 1) ∧
          0 < c_j ∧
          U_j * ψe_j + V_j * ψe_j.derivative = Polynomial.C (c_j : ℤ) ∧
          (ψr_j.natDegree = 0 ∨
            (0 < ψr_j.natDegree ∧ Kr_j = (monicKronMat ψr_j).charpoly ∧
             IntervalNoRoots Kr_j (a_r ^ 2) (b_r ^ 2) Wkr_i ∧
             RayNoRootsGe Kr_j (b_r ^ 2) Wkr_r)) ∧
          (ψe_j.natDegree = 0 ∨
            (0 < ψe_j.natDegree ∧ Ke_j = (monicKronMat ψe_j).charpoly ∧
             IntervalAtMostOneRoot (evenSquarePoly p_r * Ke_j) (a_r ^ 2) (b_r ^ 2) Wke_i ∧
             RayNoRootsGe Ke_j (b_r ^ 2) Wke_r)) ∧
          let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < d_V then
            (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
              certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l
            else 0
          IntervalPosOn (inPoly - roots_d_poly idx) a_r b_r Win) := by
    intro j
    by_cases hjE : σ_isE j = true
    · rcases hE_spec j hjE with ⟨hr_gt, hk_lt, hpj_m, hpj_dpos, hpj_dvd, hpj_irr, hrj_p0,
        hψ_m, hψr_m, hψe_m, hψ_dvd, hψr_dvd, hψe_dvd, hpj_dvd_e, hψ_mul, hψe_cop, hψr_lt, hψe_le⟩
      rcases hσ_spec j hjE with ⟨_, hidx_lt, hord_eq, hr_eq, hin_pos, hin_no0⟩
      let idx := σ_rootIdx j
      rcases hroots_spec idx hidx_lt with ⟨_, hp_m, hp_dpos, hp_d, hp_c, hq_d, hq_c, h_pq, hp_irr,
        hr_gt1, hr_p0, ha_ge1, hab, ha_lt, hr_lt, ha_len, hb_len, hp_uniq, hd_deg, hd_c,
        hd_pos, hd_no0, hw_bd, h_eq0, hKF_no⟩
      have hψ_bd := vieta_monic_factor_bound hΦF_m.ne_zero hΦF_deg hΦF_coeff hψ_m
        (Polynomial.map_dvd (algebraMap ℤ ℚ) hψ_dvd)
      have hψr_bd := vieta_monic_factor_bound hΦF_m.ne_zero hΦF_deg hΦF_coeff hψr_m
        (Polynomial.map_dvd (algebraMap ℤ ℚ) hψr_dvd)
      have hψe_bd := vieta_monic_factor_bound hΦF_m.ne_zero hΦF_deg hΦF_coeff hψe_m
        (Polynomial.map_dvd (algebraMap ℤ ℚ) hψe_dvd)
      have hpsi_mono : n * (C_W + 2) + n ≤ psiW := by
        dsimp only [psiW, psiWidthPoly, C_W]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have := Nat.mul_le_mul_right (cycFactorWidthPoly.eval L + 2) hn_L; omega
      have hψ_c : ∀ k, ((ψ j).coeff k).natAbs ≤ 2 ^ psiW := fun k =>
        (hψ_bd.2 k).trans (Nat.pow_le_pow_right (by decide) hpsi_mono)
      have hψr_c : ∀ k, ((ψ_rest j).coeff k).natAbs ≤ 2 ^ psiW := fun k =>
        (hψr_bd.2 k).trans (Nat.pow_le_pow_right (by decide) hpsi_mono)
      have hψe_c : ∀ k, ((ψ_eq j).coeff k).natAbs ≤ 2 ^ psiW := fun k =>
        (hψe_bd.2 k).trans (Nat.pow_le_pow_right (by decide) hpsi_mono)
      have hpsi_le_W : psiW ≤ W := by
        have h1 : psiW ≤ D_max + certSturmCoeffPoly.eval L := by dsimp only [psiW, b_base]; rw [hSturm_base]; omega
        have h2 : D_max + certSturmCoeffPoly.eval L ≤ 2 * (D_max + certSturmCoeffPoly.eval L) ^ 2 := by
          set A := D_max + certSturmCoeffPoly.eval L
          rw [sq]; have : A ≤ A * A := Nat.le_mul_of_pos_left A (by dsimp [A]; omega); omega
        exact h_sturm_quad_le (h1.trans h2)
      have hpow_eq := pow_monic_coeff_bound hψe_m hψe_bd.1 hψe_c (k_raw j + 1)
      let R_rhs := ψ_rest j * ψ_eq j ^ (k_raw j + 1)
      have hR_deg : R_rhs.natDegree ≤ n + n * n := by
        refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add hψr_bd.1 ?_)
        exact hpow_eq.2.1.trans (Nat.mul_le_mul_right _ (by omega))
      have hR_bd : ∀ k, (R_rhs.coeff k).natAbs ≤ 2 ^ (n + 1 + psiW + n * (n + 1 + psiW)) := fun k =>
        (prod_monic_coeff_bound hψr_bd.1 hψr_c hpow_eq.2.2 k).trans (Nat.pow_le_pow_right (by decide) (by
          have : k_raw j + 1 ≤ n := hk_lt
          have := Nat.mul_le_mul_right (n + 1 + psiW) this
          omega))
      have hdiv_ψ := divByMonic_coeff_bound hψ_m hψ_bd.1 hψ_c (hR_deg.trans h_n_nn_le_Dmax) hR_bd hψ_mul
      have hψq_deg : (ψ_div_quot j).natDegree ≤ D_max := hdiv_ψ.1
      have hψq_bd : ∀ k, ((ψ_div_quot j).coeff k).natAbs ≤ 2 ^ W := fun k => by
        refine (hdiv_ψ.2 k).trans (Nat.pow_le_pow_right (by decide) (h_sturm_quad_le ?_))
        set A := D_max + certSturmCoeffPoly.eval L
        have h1 : n + 1 + psiW ≤ A := by dsimp only [A, psiW, b_base]; rw [hSturm_base]; omega
        have h2 : D_max + n + 1 ≤ A := by dsimp only [A]; rw [hSturm_base]; dsimp only [b_base]; omega
        calc n + 1 + psiW + n * (n + 1 + psiW) + D_max * (n + 1 + psiW)
            ≤ (n + 1) * (n + 1 + psiW) + D_max * (n + 1 + psiW) := by ring_nf; omega
          _ = (D_max + n + 1) * (n + 1 + psiW) := by ring
          _ ≤ A * A := Nat.mul_le_mul h2 h1
          _ ≤ 2 * A ^ 2 := by rw [sq]; omega
      let f_bz : Fin 2 → ℤ[X] := ![ψ_eq j, (ψ_eq j).derivative]
      have hf_bz_deg : ∀ l : Fin 2, (f_bz l).natDegree ≤ n := fun l => by
        fin_cases l; exacts [hψe_bd.1, (Polynomial.natDegree_derivative_le (ψ_eq j)).trans (Nat.sub_le _ _ |>.trans hψe_bd.1)]
      have hf_bz_bd : ∀ (l : Fin 2) (c : ℕ), ((f_bz l).coeff c).natAbs ≤ 2 ^ (L + psiW) := fun l c => by
        fin_cases l
        · exact (hψe_c c).trans (Nat.pow_le_pow_right (by decide) (by omega))
        · change ((ψ_eq j).derivative.coeff c).natAbs ≤ 2 ^ (L + psiW)
          rw [Polynomial.coeff_derivative, Int.natAbs_mul, ← Int.natCast_succ, Int.natAbs_natCast]
          by_cases hc : (ψ_eq j).coeff (c + 1) = 0
          · rw [hc, Int.natAbs_zero, zero_mul]; exact Nat.zero_le _
          · have hc_le : c + 1 ≤ n := (Polynomial.le_natDegree_of_ne_zero hc).trans hψe_bd.1
            calc ((ψ_eq j).coeff (c + 1)).natAbs * (c + 1)
                ≤ 2 ^ psiW * n := Nat.mul_le_mul (hψe_c _) hc_le
              _ ≤ 2 ^ psiW * 2 ^ L := Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L))
              _ = 2 ^ (L + psiW) := by rw [← pow_add, add_comm]
      obtain ⟨U0, V0, hUV0⟩ := hψe_cop
      obtain ⟨U_bz, c_sq_j, hcsq_pos, hU_bz_deg, hU_bz_bd, hcsq_bd, hbz_eq⟩ :=
        multi_bezout_int_bound f_bz hψe_m hf_bz_deg hf_bz_bd 1 Polynomial.monic_one
          (one_dvd _) (fun c => by rw [Polynomial.coeff_one]; split_ifs <;> simp [Nat.one_le_pow])
          ⟨![U0, V0], by simpa [f_bz] using hUV0⟩
      have hbz_mono : kerBasisWidthPoly.eval ((2 * n + 1) + ((1 + 1) * (n + 1) + 1) + (L + psiW)) ≤ W := by
        set A := D_max + certSturmCoeffPoly.eval L
        have h_arg : (2 * n + 1) + ((1 + 1) * (n + 1) + 1) + (L + psiW) ≤ 6 * A + 2 := by
          dsimp only [A, psiW, b_base]; rw [hSturm_base]; omega
        have h1 := poly_nat_mono kerBasisWidthPoly h_arg
        have h2 : kerBasisWidthPoly.eval (6 * A + 2) ≤ sturmWidthPoly.eval A := by
          unfold sturmWidthPoly
          simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
        exact h1.trans (h2.trans (hSturmW_eq.symm.le.trans hSturm_le_W))
      have hbz_eq' : U_bz 0 * ψ_eq j + U_bz 1 * (ψ_eq j).derivative = Polynomial.C (c_sq_j : ℤ) := by
        simpa [f_bz, mul_one] using hbz_eq
      -- Kronecker polynomials and Sturm data for `K_rest` and `K_eq`
      let Kr := (monicKronMat (ψ_rest j)).charpoly
      let Ke := (monicKronMat (ψ_eq j)).charpoly
      have hKr_bd := monicKronMat_charpoly_bound hψr_bd.1 hψr_c
      have hKe_bd := monicKronMat_charpoly_bound hψe_bd.1 hψe_c
      have hkpsi_mono : kronCharpolyWidthPoly.eval (n + psiW) ≤ kpsiW := by
        dsimp only [kpsiW, kronPsiWidthPoly, psiW]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact poly_nat_mono _ (by omega)
      have hKr_c : ∀ k, (Kr.coeff k).natAbs ≤ 2 ^ kpsiW := fun k => (hKr_bd.2.2 k).trans (Nat.pow_le_pow_right (by decide) hkpsi_mono)
      have hKe_c : ∀ k, (Ke.coeff k).natAbs ≤ 2 ^ kpsiW := fun k => (hKe_bd.2.2 k).trans (Nat.pow_le_pow_right (by decide) hkpsi_mono)
      have hkpsi_le_W : kpsiW ≤ W := by
        set A := D_max + certSturmCoeffPoly.eval L
        have h1 : kpsiW ≤ A := by dsimp only [A, kpsiW, b_base]; rw [hSturm_base]; omega
        have h2 : A ≤ 2 * A ^ 2 := by rw [sq]; have : A ≤ A * A := Nat.le_mul_of_pos_left A (by dsimp [A]; omega); omega
        exact h_sturm_quad_le (h1.trans h2)
      let a_r := roots_a idx
      let b_r := roots_b idx
      have ha_r_pos : 0 < a_r := lt_of_lt_of_le zero_lt_one ha_ge1
      have ha_lt_b_sq : a_r ^ 2 < b_r ^ 2 := by
        rw [sq, sq]; exact mul_self_lt_mul_self ha_r_pos.le hab
      have hbr_sq_pos : 0 < b_r ^ 2 := pow_pos (ha_r_pos.trans hab) 2
      obtain ⟨b_num, b_den⟩ := encodeRat_num_den_le hb_len
      have hb2_parts := rat_parts_le_of_eq_div (q := b_r ^ 2) (z := b_r.num ^ 2) (d := (b_r.den : ℤ) ^ 2)
        (by have := b_r.den_nz; positivity) (by (conv_lhs => rw [← Rat.num_div_den b_r]); push_cast; ring)
      have hb2_num : (b_r ^ 2).num.natAbs ≤ 2 ^ (2 * rIntW) := hb2_parts.1.trans (by
        rw [Int.natAbs_pow, show 2 * rIntW = rIntW * 2 by ring, pow_mul]
        exact Nat.pow_le_pow_left b_num 2)
      have hb2_den : (b_r ^ 2).den ≤ 2 ^ (2 * rIntW) := hb2_parts.2.trans (by
        rw [Int.natAbs_pow, Int.natAbs_natCast, show 2 * rIntW = rIntW * 2 by ring, pow_mul]
        exact Nat.pow_le_pow_left b_den 2)
      have haev_C : ∀ (y : ℝ) (p : ℤ[X]), Polynomial.aeval (y : ℂ) p = ((Polynomial.aeval y p : ℝ) : ℂ) := by
        intro y p
        rw [Polynomial.aeval_def, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self p.natDegree),
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self p.natDegree),
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eq_intCast, eq_intCast, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow]
      have h_no_Kr : ∀ y : ℝ, (a_r : ℝ) ^ 2 ≤ y → Polynomial.aeval y Kr ≠ 0 := by
        intro y hay hy0
        by_cases hyb : y ≤ (b_r : ℝ) ^ 2
        · have hy_ne : y ≠ r_sort idx ^ 2 := by
            by_contra heq
            by_cases hr0 : (ψ_rest j).natDegree = 0
            · have h1 : ψ_rest j = 1 := Polynomial.eq_one_of_monic_natDegree_zero hψr_m hr0
              have hKr1 : Kr = 1 := by dsimp only [Kr]; rw [h1]; simp [monicKronMat]
              rw [hKr1, map_one] at hy0; exact one_ne_zero hy0
            · have hy0C : Polynomial.aeval (y : ℂ) (monicKronMat (ψ_rest j)).charpoly = 0 := by
                rw [haev_C]; change ((Polynomial.aeval y Kr : ℝ) : ℂ) = 0; rw [hy0, Complex.ofReal_zero]
              obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hy_eq⟩ := monicKronMat_eigenvalue_factor hψr_m
                (Nat.pos_of_ne_zero hr0) hy0C
              have h1 := hψr_lt μ₁ hμ₁
              have h2 := hψr_lt μ₂ hμ₂
              have hy_nn : 0 ≤ y := le_trans (sq_nonneg _) hay
              have hnorm : y = ‖μ₁‖ * ‖μ₂‖ := by
                have := congrArg norm hy_eq
                rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy_nn] at this
              have hlt1 : ‖μ₁‖ * ‖μ₂‖ < r_raw j * r_raw j := by
                rcases eq_or_lt_of_le (norm_nonneg μ₁) with h0 | hpos1
                · rw [← h0, zero_mul]; exact mul_pos (by linarith) (by linarith)
                · exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
              rw [← sq] at hlt1
              rw [heq, ← hr_eq] at hnorm
              linarith
          obtain ⟨q_r, hqr⟩ := hψr_dvd
          by_cases hr0 : (ψ_rest j).natDegree = 0
          · have h1 : ψ_rest j = 1 := Polynomial.eq_one_of_monic_natDegree_zero hψr_m hr0
            have hKr1 : Kr = 1 := by dsimp only [Kr]; rw [h1]; simp [monicKronMat]
            rw [hKr1, map_one] at hy0; exact one_ne_zero hy0
          · have hy0C : Polynomial.aeval (y : ℂ) (monicKronMat (ψ_rest j)).charpoly = 0 := by
              rw [haev_C]; change ((Polynomial.aeval y Kr : ℝ) : ℂ) = 0; rw [hy0, Complex.ofReal_zero]
            obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hy_eq⟩ := monicKronMat_eigenvalue_factor hψr_m
              (Nat.pos_of_ne_zero hr0) hy0C
            have hF1 : Polynomial.aeval μ₁ Φ_F = 0 := by rw [hqr, map_mul, hμ₁, zero_mul]
            have hF2 : Polynomial.aeval μ₂ Φ_F = 0 := by rw [hqr, map_mul, hμ₂, zero_mul]
            have hKF := monicKronMat_root_of_roots hΦF_m (lt_of_lt_of_le hp_dpos (Polynomial.natDegree_le_of_dvd
              ⟨roots_q idx, h_pq.symm⟩ hΦF_m.ne_zero)) hF1 hF2
            rw [← hy_eq, haev_C] at hKF
            exact hKF_no y hay hyb hy_ne (Complex.ofReal_eq_zero.mp hKF)
        · push Not at hyb
          by_cases hr0 : (ψ_rest j).natDegree = 0
          · have h1 : ψ_rest j = 1 := Polynomial.eq_one_of_monic_natDegree_zero hψr_m hr0
            have hKr1 : Kr = 1 := by dsimp only [Kr]; rw [h1]; simp [monicKronMat]
            rw [hKr1, map_one] at hy0; exact one_ne_zero hy0
          · have hy0C : Polynomial.aeval (y : ℂ) (monicKronMat (ψ_rest j)).charpoly = 0 := by
              rw [haev_C]; change ((Polynomial.aeval y Kr : ℝ) : ℂ) = 0; rw [hy0, Complex.ofReal_zero]
            obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hy_eq⟩ := monicKronMat_eigenvalue_factor hψr_m
              (Nat.pos_of_ne_zero hr0) hy0C
            have h1 := hψr_lt μ₁ hμ₁
            have h2 := hψr_lt μ₂ hμ₂
            have hy_nn : 0 ≤ y := le_trans (sq_nonneg _) hay
            have hnorm : y = ‖μ₁‖ * ‖μ₂‖ := by
              have := congrArg norm hy_eq
              rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy_nn] at this
            have hlt1 : ‖μ₁‖ * ‖μ₂‖ < r_raw j * r_raw j := by
              rcases eq_or_lt_of_le (norm_nonneg μ₁) with h0 | hpos1
              · rw [← h0, zero_mul]; exact mul_pos (by linarith) (by linarith)
              · exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
            have hrb_lt : r_raw j ^ 2 < (b_r : ℝ) ^ 2 := by
              rw [hr_eq]
              have hnn : 0 ≤ r_sort idx := by linarith
              exact sq_lt_sq' (by linarith) hr_lt
            rw [← sq] at hlt1
            linarith
      obtain ⟨Wkr_i, hWkr_i_v, hWkr_i_bd⟩ := intervalNoRoots_complete hKr_bd.1.ne_zero
        (hKr_bd.2.1.trans h_nn_le_Dmax) hKr_c ha_lt_b_sq
        (fun y hy1 _ => h_no_Kr y (by simpa [Rat.cast_pow] using hy1))
      obtain ⟨Wkr_r, hWkr_r_v, hWkr_r_bd⟩ := rayNoRootsGe_complete hKr_bd.1.ne_zero
        (hKr_bd.2.1.trans h_nn_le_Dmax) hKr_c hbr_sq_pos hb2_num hb2_den
        (fun y hy => h_no_Kr y ((show (a_r : ℝ) ^ 2 ≤ ((b_r ^ 2 : ℚ) : ℝ) by exact_mod_cast ha_lt_b_sq.le).trans hy))
      have hψe_pos : 0 < (ψ_eq j).natDegree :=
        Nat.lt_of_lt_of_le hpj_dpos (Polynomial.natDegree_le_of_dvd hpj_dvd_e hψe_m.ne_zero)
      let P_sq := evenSquarePoly (roots_p idx) * Ke
      have hP_sq_ne : P_sq ≠ 0 := mul_ne_zero (evenSquarePoly_ne_zero hp_m.ne_zero) hKe_bd.1.ne_zero
      have hev_bd := evenSquarePoly_bounds hp_d hp_c
      have hP_sq_deg : P_sq.natDegree ≤ D_max :=
        Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hev_bd.1 hKe_bd.2.1).trans h_n_nn_le_Dmax)
      have hev_c : ∀ k, ((evenSquarePoly (roots_p idx)).coeff k).natAbs ≤ 2 ^ (L + 1 + 2 * psiW) := fun k =>
        (hev_bd.2 k).trans (by
          calc (n + 1) * 2 ^ (2 * psiW) ≤ 2 ^ (L + 1) * 2 ^ (2 * psiW) :=
                Nat.mul_le_mul_right _ ((Nat.add_le_add_right hn_L 1).trans Nat.lt_two_pow_self.le)
            _ = 2 ^ (L + 1 + 2 * psiW) := (pow_add _ _ _).symm)
      have hP_sq_c : ∀ k, (P_sq.coeff k).natAbs ≤ 2 ^ (n + 1 + (L + 1 + 2 * psiW) + kpsiW) := fun k =>
        prod_monic_coeff_bound hev_bd.1 hev_c hKe_c k
      have h_sq_unique : ∀ y : ℝ, (a_r : ℝ) ^ 2 ≤ y → y ≤ (b_r : ℝ) ^ 2 →
          Polynomial.aeval y P_sq = 0 → y = r_sort idx ^ 2 := by
        intro y hay hyb hy0
        by_contra hy_ne
        rw [map_mul, mul_eq_zero] at hy0
        have hKF_deg : 0 < Φ_F.natDegree :=
          Nat.lt_of_lt_of_le hp_dpos (Polynomial.natDegree_le_of_dvd ⟨roots_q idx, h_pq.symm⟩ hΦF_m.ne_zero)
        rcases hy0 with hev0 | hke0
        · have hy_nn : 0 ≤ y := le_trans (sq_nonneg _) hay
          rw [← Real.sq_sqrt hy_nn, evenSquarePoly_eval, mul_eq_zero] at hev0
          have hKF : Polynomial.aeval y (monicKronMat Φ_F).charpoly = 0 := by
            rcases hev0 with hs0 | hs0
            · have hF0 : Polynomial.aeval ((Real.sqrt y : ℝ) : ℂ) Φ_F = 0 := by
                rw [haev_C, ← h_pq, map_mul, hs0, zero_mul, Complex.ofReal_zero]
              have hKFC := monicKronMat_root_of_roots hΦF_m hKF_deg hF0 hF0
              have heq_sq : (Real.sqrt y : ℂ) * (Real.sqrt y : ℂ) = (y : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt hy_nn
              rw [heq_sq, haev_C] at hKFC
              exact Complex.ofReal_eq_zero.mp hKFC
            · have hF0 : Polynomial.aeval ((-Real.sqrt y : ℝ) : ℂ) Φ_F = 0 := by
                rw [haev_C, ← h_pq, map_mul, hs0, zero_mul, Complex.ofReal_zero]
              have hKFC := monicKronMat_root_of_roots hΦF_m hKF_deg hF0 hF0
              have heq_sq : ((-Real.sqrt y : ℝ) : ℂ) * ((-Real.sqrt y : ℝ) : ℂ) = (y : ℂ) := by
                exact_mod_cast (by rw [neg_mul_neg]; exact Real.mul_self_sqrt hy_nn)
              rw [heq_sq, haev_C] at hKFC
              exact Complex.ofReal_eq_zero.mp hKFC
          exact hKF_no y hay hyb hy_ne hKF
        · have hke0C : Polynomial.aeval (y : ℂ) (monicKronMat (ψ_eq j)).charpoly = 0 := by
            rw [haev_C]; change ((Polynomial.aeval y Ke : ℝ) : ℂ) = 0; rw [hke0, Complex.ofReal_zero]
          obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hy_eq⟩ := monicKronMat_eigenvalue_factor hψe_m hψe_pos hke0C
          obtain ⟨q_e, hqe⟩ := hψe_dvd
          have hF1 : Polynomial.aeval μ₁ Φ_F = 0 := by rw [hqe, map_mul, hμ₁, zero_mul]
          have hF2 : Polynomial.aeval μ₂ Φ_F = 0 := by rw [hqe, map_mul, hμ₂, zero_mul]
          have hKF := monicKronMat_root_of_roots hΦF_m hKF_deg hF1 hF2
          rw [← hy_eq, haev_C] at hKF
          exact hKF_no y hay hyb hy_ne (Complex.ofReal_eq_zero.mp hKF)
      have ha_r_lt_r : (a_r : ℝ) ^ 2 < r_sort idx ^ 2 :=
        sq_lt_sq' (by have : (0 : ℝ) ≤ a_r := by exact_mod_cast ha_r_pos.le
                      linarith [hr_gt1]) ha_lt
      have hr_lt_b_r : r_sort idx ^ 2 < (b_r : ℝ) ^ 2 :=
        sq_lt_sq' (by have : (0 : ℝ) ≤ b_r := by exact_mod_cast (ha_r_pos.trans hab).le
                      linarith [hr_gt1]) hr_lt
      obtain ⟨Wke_i, hWke_i_v, hWke_i_bd⟩ := intervalAtMostOneRoot_complete hP_sq_ne hP_sq_deg hP_sq_c
        ha_lt_b_sq (fun h => ha_r_lt_r.ne (h_sq_unique _ le_rfl (by exact_mod_cast ha_lt_b_sq.le)
          (by simpa [Rat.cast_pow] using h)))
        (fun h => hr_lt_b_r.ne' (h_sq_unique _ (by exact_mod_cast ha_lt_b_sq.le) le_rfl
          (by simpa [Rat.cast_pow] using h)))
        (fun y1 y2 h1a h1b h2a h2b hy1 hy2 => by
          rw [h_sq_unique y1 (by simpa [Rat.cast_pow] using h1a) (by simpa [Rat.cast_pow] using h1b) hy1,
              h_sq_unique y2 (by simpa [Rat.cast_pow] using h2a) (by simpa [Rat.cast_pow] using h2b) hy2])
      have h_no_Ke_ray : ∀ y : ℝ, (b_r : ℝ) ^ 2 ≤ y → Polynomial.aeval y Ke ≠ 0 := fun y hy =>
        (kron_norm_sq_spec hψe_m hψe_pos (by linarith)).1.mp hψe_le y
          (by have hrb_sq : r_raw j ^ 2 < (b_r : ℝ) ^ 2 := by rw [hr_eq]; exact hr_lt_b_r
              linarith)
      obtain ⟨Wke_r, hWke_r_v, hWke_r_bd⟩ := rayNoRootsGe_complete hKe_bd.1.ne_zero
        (hKe_bd.2.1.trans h_nn_le_Dmax) hKe_c hbr_sq_pos hb2_num hb2_den
        (fun y hy => h_no_Ke_ray y (by simpa [Rat.cast_pow] using hy))
      let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < d_V then
        (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
          certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l
        else 0
      have hin_deg : (inPoly - roots_d_poly idx).natDegree ≤ D_max := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hd_deg.trans h_sysDeg_le_Dmax))
        refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_).trans h_n_sys_le_Dmax
        split_ifs
        · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hw_bd l).1)
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_)
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
            have := Finset.mem_range.mp hs; have hk_lt' : (σ_order j).val < n := (σ_order j).isLt; omega)
        · simp
      have hin_ne : inPoly - roots_d_poly idx ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hin_pos; exact lt_irrefl 0 hin_pos
      have hin_c : ∀ k, ((inPoly - roots_d_poly idx).coeff k).natAbs ≤
          2 ^ (L + n + 1 + B_chain + sysBitsW + 1) := by
        intro k; rw [Polynomial.coeff_sub]
        refine (Int.natAbs_sub_le _ _).trans ?_
        have hin_bd : (inPoly.coeff k).natAbs ≤ 2 ^ (L + n + 1 + B_chain + sysBitsW) := by
          dsimp only [inPoly]; rw [finset_sum_coeff]
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ l : Fin n, ((if l.val < d_V then (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                  certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l else 0).coeff k).natAbs
              ≤ ∑ _l : Fin n, 2 ^ (n + 1 + B_chain + sysBitsW) := by
                refine Finset.sum_le_sum fun l _ => ?_
                split_ifs
                · refine prod_monic_coeff_bound (D := n) (B₁ := B_chain) (B₂ := sysBitsW) ?_
                    (hGchain_bd j (σ_order j).val (σ_order j).isLt.le l) (hw_bd l).2 k
                  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
                  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_)
                  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
                    have := Finset.mem_range.mp hs; have := (σ_order j).isLt; omega)
                · simp
            _ = n * 2 ^ (n + 1 + B_chain + sysBitsW) := by simp
            _ ≤ 2 ^ L * 2 ^ (n + 1 + B_chain + sysBitsW) :=
                Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L))
            _ = 2 ^ (L + n + 1 + B_chain + sysBitsW) := by rw [← pow_add]; congr 1; omega
        have hd_bd' : ((roots_d_poly idx).coeff k).natAbs ≤ 2 ^ (L + n + 1 + B_chain + sysBitsW) :=
          (hd_c k).trans (Nat.pow_le_pow_right (by decide) (by omega))
        rw [pow_succ, mul_two]
        exact Nat.add_le_add hin_bd hd_bd'
      have hin_pos_on : ∀ x : ℝ, (a_r : ℝ) ≤ x → x ≤ (b_r : ℝ) →
          0 < Polynomial.aeval x (inPoly - roots_d_poly idx) :=
        pos_on_of_no_roots ha_lt.le hr_lt.le hin_pos hin_no0
      obtain ⟨Win, hWin_v, hWin_bd⟩ := intervalPosOn_complete hin_ne hin_deg hin_c hab hin_pos_on
      have hKr_bd_W : ∀ k, (Kr.coeff k).natAbs ≤ 2 ^ W := fun k => (hKr_c k).trans (Nat.pow_le_pow_right (by decide) hkpsi_le_W)
      have hKe_bd_W : ∀ k, (Ke.coeff k).natAbs ≤ 2 ^ W := fun k => (hKe_c k).trans (Nat.pow_le_pow_right (by decide) hkpsi_le_W)
      have hU_bd_W : ∀ k, ((U_bz 0).coeff k).natAbs ≤ 2 ^ W := fun k => (hU_bz_bd 0 k).trans (Nat.pow_le_pow_right (by decide) hbz_mono)
      have hV_bd_W : ∀ k, ((U_bz 1).coeff k).natAbs ≤ 2 ^ W := fun k => (hU_bz_bd 1 k).trans (Nat.pow_le_pow_right (by decide) hbz_mono)
      have hcsq_W : c_sq_j ≤ 2 ^ W := hcsq_bd.trans (Nat.pow_le_pow_right (by decide) hbz_mono)
      have h_ray_arg : D_max + (D_max + 1 + kpsiW + D_max * (2 * rIntW)) ≤ D_max + certSturmCoeffPoly.eval L := by
        rw [hSturm_base]
        have hmul1 : D_max * (2 * rIntW) ≤ D_max * (4 * rIntW) := Nat.mul_le_mul_left D_max (by omega)
        have hmul2 : D_max * (4 * rIntW + 4) = D_max * (4 * rIntW) + 4 * D_max := by ring
        dsimp only [kpsiW, b_base]; omega
      refine ⟨U_bz 0, U_bz 1, c_sq_j, Kr, Ke, Wkr_i, Wkr_r, Wke_i, Wke_r, Win,
        ψ j, ψ_rest j, ψ_eq j, ψ_div_quot j, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        hψ_bd.1, fun k => (hψ_c k).trans (Nat.pow_le_pow_right (by decide) hpsi_le_W),
        hψr_bd.1, fun k => (hψr_c k).trans (Nat.pow_le_pow_right (by decide) hpsi_le_W),
        hψe_bd.1, fun k => (hψe_c k).trans (Nat.pow_le_pow_right (by decide) hpsi_le_W),
        hψq_deg, hψq_bd, hU_bz_deg 0, hU_bd_W, hU_bz_deg 1, hV_bd_W, hcsq_pos, hcsq_W,
        hKr_bd.2.1, hKr_bd_W, hKe_bd.2.1, hKe_bd_W,
        sturm_boundedBy_mono (h_sturm_mono_le (by dsimp only [kpsiW, b_base]; rw [hSturm_base]; omega)) hWkr_i_bd,
        sturm_boundedBy_mono (h_sturm_mono_le h_ray_arg) hWkr_r_bd,
        sturm_boundedBy_mono (h_sturm_mono_le (by dsimp only [psiW, kpsiW, b_base]; rw [hSturm_base]; omega)) hWke_i_bd,
        sturm_boundedBy_mono (h_sturm_mono_le h_ray_arg) hWke_r_bd,
        sturm_boundedBy_mono (h_sturm_mono_le (by dsimp only [B_chain, sysBitsW, b_base] at *; rw [hSturm_base]; omega)) hWin_bd,
        fun _ => ⟨hψ_m, hψr_m, hψe_m,
          by rw [hord_eq]; exact hψ_mul, hcsq_pos, hbz_eq',
          (if hr0 : (ψ_rest j).natDegree = 0 then Or.inl hr0 else
            Or.inr ⟨Nat.pos_of_ne_zero hr0, rfl, hWkr_i_v, hWkr_r_v⟩),
          Or.inr ⟨hψe_pos, rfl, hWke_i_v, hWke_r_v⟩, hWin_v⟩⟩
    · have h1_c : ∀ k, ((1 : ℤ[X]).coeff k).natAbs ≤ 2 ^ W := fun k => by
        rw [Polynomial.coeff_one]; split_ifs <;> [exact Nat.one_le_pow _ _ (by decide); exact Nat.zero_le _]
      have h0_c : ∀ k, ((0 : ℤ[X]).coeff k).natAbs ≤ 2 ^ W := fun _ => by simp
      refine ⟨1, 0, 1, 0, 0, SturmData.dummy, SturmData.dummy, SturmData.dummy, SturmData.dummy, SturmData.dummy,
        1, 1, 1, 1, fun h => absurd h hjE,
        by simp, h1_c, by simp, h1_c, by simp, h1_c, by simp, h1_c, by simp, h1_c, by simp, h0_c,
        one_pos, Nat.one_le_pow _ _ (by decide), by simp, h0_c, by simp, h0_c,
        SturmData.dummy_bounded _ _, SturmData.dummy_bounded _ _, SturmData.dummy_bounded _ _,
        SturmData.dummy_bounded _ _, SturmData.dummy_bounded _ _, fun h => absurd h hjE⟩
  choose U_sq V_sq c_sq K_rest K_eq W_Krest_int W_Krest_ray W_Keq_int W_Keq_ray W_in_pos
    ψ' ψ_rest' ψ_eq' ψ_div_quot' hrow_final using h_row_out
  exact ⟨roots_W, roots_d_W, roots_eq_quots, U_sq, V_sq, c_sq, K_rest, K_eq,
    W_Krest_int, W_Krest_ray, W_Keq_int, W_Keq_ray, W_in_pos, ψ', ψ_rest', ψ_eq', ψ_div_quot',
    hroots_final, hrow_final⟩

end Prop68Completeness4
end SLC.Unconditional.VerifiersB
end

