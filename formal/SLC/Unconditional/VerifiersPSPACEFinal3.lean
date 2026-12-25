import SLC.Unconditional.VerifiersPSPACEFinal2

/-! # Unconditional Proposition 68 Certificate Completeness (`VerifiersPSPACEFinal3`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation SLC.Unconditional.MatveevBounds
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight

section Prop68Completeness3

private lemma monic_cauchy_strict_lt {f : ℤ[X]} (hf : f.Monic) {B : ℕ} (hB : 1 ≤ B)
    (hcoeff : ∀ k, (f.coeff k).natAbs ≤ 2 ^ B) {r : ℝ} (hr : Polynomial.aeval r f = 0) :
    r < (2 : ℝ) ^ (B + 1) := by
  by_contra hge
  push Not at hge
  have hB_ge : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast Nat.le_self_pow (by omega : B ≠ 0) 2
  have h2_lt : (2 : ℝ) < (2 : ℝ) ^ (B + 1) := by
    rw [pow_succ]; linarith
  have hr_gt2 : (2 : ℝ) < r := lt_of_lt_of_le h2_lt hge
  have hr_pos : 0 < r := by linarith
  have hsub_pos : (2 : ℝ) ^ B < r - 1 := by
    have : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by rw [pow_succ']
    linarith
  let d := f.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hf1 : f = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0', ← hd0',
        show f.coeff f.natDegree = f.leadingCoeff from rfl, hf.leadingCoeff, map_one]
    rw [hf1, map_one] at hr
    exact one_ne_zero hr
  have hf_sum : r ^ d + ∑ k ∈ Finset.range d, (f.coeff k : ℝ) * r ^ k = 0 := by
    have h0 := hr
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self d),
      Finset.sum_range_succ, show f.coeff d = 1 from hf.leadingCoeff] at h0
    simpa [add_comm] using h0
  have hpow_le : r ^ d ≤ ∑ k ∈ Finset.range d, ((f.coeff k).natAbs : ℝ) * r ^ k := by
    have h1 : r ^ d = -∑ k ∈ Finset.range d, (f.coeff k : ℝ) * r ^ k := eq_neg_of_add_eq_zero_left hf_sum
    calc r ^ d = |r ^ d| := (abs_of_pos (pow_pos hr_pos d)).symm
      _ = |∑ k ∈ Finset.range d, (f.coeff k : ℝ) * r ^ k| := by rw [h1, abs_neg]
      _ ≤ ∑ k ∈ Finset.range d, |(f.coeff k : ℝ) * r ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, ((f.coeff k).natAbs : ℝ) * r ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_pos (pow_pos hr_pos k), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hgeom : (r - 1) * ∑ k ∈ Finset.range d, r ^ k = r ^ d - 1 := by
    have hshift : ∑ k ∈ Finset.range d, r * r ^ k = ∑ k ∈ Finset.range d, r ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    calc (r - 1) * ∑ k ∈ Finset.range d, r ^ k
        = ∑ k ∈ Finset.range d, r ^ (k + 1) - ∑ k ∈ Finset.range d, r ^ k := by
          rw [sub_mul, one_mul, Finset.mul_sum, hshift]
      _ = ∑ k ∈ Finset.range d, (r ^ (k + 1) - r ^ k) := (Finset.sum_sub_distrib _ _).symm
      _ = r ^ d - 1 := by rw [Finset.sum_range_sub (fun k => r ^ k) d, pow_zero]
  have hsum_le : ∑ k ∈ Finset.range d, ((f.coeff k).natAbs : ℝ) * r ^ k ≤
      (2 : ℝ) ^ B * ∑ k ∈ Finset.range d, r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : ((f.coeff k).natAbs : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hcoeff k
    exact mul_le_mul_of_nonneg_right hk (pow_nonneg hr_pos.le k)
  have hmul_sum : (2 : ℝ) ^ B * ∑ k ∈ Finset.range d, r ^ k < (r - 1) * ∑ k ∈ Finset.range d, r ^ k := by
    have hsum_pos : 0 < ∑ k ∈ Finset.range d, r ^ k :=
      Finset.sum_pos (fun k _ => pow_pos hr_pos k) ⟨0, Finset.mem_range.mpr hd_pos⟩
    exact mul_lt_mul_of_pos_right hsub_pos hsum_pos
  linarith

private lemma sum_coeff {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma evenSquarePoly_deg_coeff {p : ℤ[X]} {D B : ℕ}
    (hp_deg : p.natDegree ≤ D) (hp_bd : ∀ k, (p.coeff k).natAbs ≤ 2 ^ B) :
    (evenSquarePoly p).natDegree ≤ D ∧
    ∀ k, ((evenSquarePoly p).coeff k).natAbs ≤ 2 ^ (D + 2 * B + 1) := by
  have hdeg_le : (evenSquarePoly p).natDegree ≤ D := by
    dsimp only [evenSquarePoly]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_).trans hp_deg
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk'
  refine ⟨hdeg_le, fun k => ?_⟩
  dsimp only [evenSquarePoly]
  rw [sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k (fun b _ hb => if_neg (Ne.symm hb)) (fun hk' => absurd (Finset.mem_range.mpr hk) hk')]
    rw [if_pos rfl, Polynomial.coeff_mul]
    have hneg_bd : ∀ m, ((p.comp (-Polynomial.X)).coeff m).natAbs ≤ 2 ^ B := fun m => by
      have hneg_eq : ∀ q : ℤ[X], ∀ t, (q.comp (-Polynomial.X)).coeff t = (-1 : ℤ) ^ t * q.coeff t := by
        intro q
        induction q using Polynomial.induction_on' with
        | add f g hf hg => intro t; rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg, mul_add]
        | monomial d a =>
          intro t
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow,
            show (-1 : ℤ[X]) = Polynomial.C (-1 : ℤ) from (map_neg Polynomial.C 1).symm,
            ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X_pow]
          split_ifs with htd
          · subst htd; ring
          · simp
      rw [hneg_eq p m, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      exact hp_bd m
    calc (((Finset.antidiagonal (2 * k)).sum fun xy => p.coeff xy.1 * (p.comp (-Polynomial.X)).coeff xy.2)).natAbs
        ≤ ∑ xy ∈ Finset.antidiagonal (2 * k), (p.coeff xy.1 * (p.comp (-Polynomial.X)).coeff xy.2).natAbs :=
          Int.natAbs_sum_le _ _
      _ ≤ ∑ xy ∈ (Finset.antidiagonal (2 * k)).filter (fun xy => xy.1 ≤ p.natDegree),
            (p.coeff xy.1).natAbs * ((p.comp (-Polynomial.X)).coeff xy.2).natAbs := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (2 * k)) (fun xy => xy.1 ≤ p.natDegree)]
          have h0 : ∑ xy ∈ (Finset.antidiagonal (2 * k)).filter (fun xy => ¬ xy.1 ≤ p.natDegree),
              (p.coeff xy.1 * (p.comp (-Polynomial.X)).coeff xy.2).natAbs = 0 := by
            refine Finset.sum_eq_zero fun xy hxy => ?_
            have hlt : p.natDegree < xy.1 := Nat.lt_of_not_le (Finset.mem_filter.mp hxy).2
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, Int.natAbs_zero]
          rw [h0, add_zero]
          refine Finset.sum_le_sum fun xy _ => (Int.natAbs_mul _ _).le
      _ ≤ ∑ _xy ∈ (Finset.antidiagonal (2 * k)).filter (fun xy => xy.1 ≤ p.natDegree), 2 ^ B * 2 ^ B :=
          Finset.sum_le_sum fun xy _ => Nat.mul_le_mul (hp_bd _) (hneg_bd _)
      _ ≤ (p.natDegree + 1) * (2 ^ B * 2 ^ B) := by
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          have hmap : ((Finset.antidiagonal (2 * k)).filter (fun xy => xy.1 ≤ p.natDegree)).image Prod.fst ⊆
              Finset.range (p.natDegree + 1) := by
            intro a ha
            obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp ha
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hxy).2)
          have hinj : Set.InjOn Prod.fst
              (((Finset.antidiagonal (2 * k)).filter (fun xy => xy.1 ≤ p.natDegree) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
            intro x hx y hy hxy
            have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
            have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
            ext <;> [exact hxy; omega]
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hmap).trans (by simp)
      _ ≤ 2 ^ (D + 1) * (2 ^ B * 2 ^ B) :=
          Nat.mul_le_mul_right _ ((Nat.add_le_add_right hp_deg 1).trans (Nat.lt_two_pow_self (n := D + 1)).le)
      _ = 2 ^ (D + 2 * B + 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega))]
    simp

private lemma certGuardRow_bd {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    ∀ j i, (certGuardRow P M_mat j i).natAbs ≤ 2 ^ guardMatWidthPoly.eval L := by
  intro L j i
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hP_ht : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  set M_W := matrixWidthPoly.eval L
  have hA : (P.A j i).natAbs ≤ 2 ^ L := (hP_ht j).2.1 i
  have hB : ∀ k, (P.B j k).natAbs ≤ 2 ^ L := (hP_ht j).2.2
  have hG : (certGuardRow P M_mat j i).natAbs ≤ 2 ^ L + n * (2 ^ L * 2 ^ M_W) := by
    dsimp only [certGuardRow]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add hA ?_)
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ k : Fin n, (P.B j k * M_mat k i).natAbs
        = ∑ k : Fin n, (P.B j k).natAbs * (M_mat k i).natAbs :=
          Finset.sum_congr rfl fun k _ => Int.natAbs_mul _ _
      _ ≤ ∑ _k : Fin n, 2 ^ L * 2 ^ M_W := Finset.sum_le_sum fun k _ => Nat.mul_le_mul (hB k) (hM_bd k i)
      _ = n * (2 ^ L * 2 ^ M_W) := by simp
  have h1 : 2 ^ L + n * (2 ^ L * 2 ^ M_W) ≤ (n + 1) * 2 ^ (L + M_W) := by
    rw [pow_add]
    have hle : 2 ^ L ≤ 2 ^ L * 2 ^ M_W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    nlinarith
  have hn1 : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  have h2 : (n + 1) * 2 ^ (L + M_W) ≤ 2 ^ (2 * L + M_W) := by
    calc (n + 1) * 2 ^ (L + M_W) ≤ 2 ^ n * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ hn1
      _ ≤ 2 ^ L * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn_L)
      _ = 2 ^ (2 * L + M_W) := by rw [← pow_add]; congr 1; omega
  have hgw : 2 * L + M_W ≤ guardMatWidthPoly.eval L := by
    dsimp only [guardMatWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2 * L + M_W ≤ L + L * (L + M_W) + 2
    have hLM : L + M_W ≤ L * (L + M_W) := Nat.le_mul_of_pos_left _ hL_pos
    omega
  exact hG.trans (h1.trans (h2.trans (Nat.pow_le_pow_right (by decide) hgw)))

private lemma certChainMat_and_guard_bd {n r : ℕ} (P : Rows n r) (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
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
  have hP_ht : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  set M_W := matrixWidthPoly.eval L
  set B_kb := kerSubspaceWidthPoly.eval L
  have hpow_M : ∀ (s : ℕ) (a b : Fin n), ((M_mat ^ s) a b).natAbs ≤ 2 ^ (s * (L + M_W)) := by
    intro s
    induction s with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ s ihs =>
      intro a b
      rw [pow_succ', Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ c : Fin n, ((M_mat a c * (M_mat ^ s) c b)).natAbs
          = ∑ c : Fin n, (M_mat a c).natAbs * ((M_mat ^ s) c b).natAbs :=
            Finset.sum_congr rfl fun c _ => Int.natAbs_mul _ _
        _ ≤ ∑ _c : Fin n, 2 ^ M_W * 2 ^ (s * (L + M_W)) :=
            Finset.sum_le_sum fun c _ => Nat.mul_le_mul (hM_bd a c) (ihs c b)
        _ = n * (2 ^ M_W * 2 ^ (s * (L + M_W))) := by simp
        _ ≤ 2 ^ L * (2 ^ M_W * 2 ^ (s * (L + M_W))) :=
            Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L))
        _ = 2 ^ ((s + 1) * (L + M_W)) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
  have hchain_bd : ∀ (k : ℕ), k ≤ n → ∀ i l c,
      ((certChainMat M_mat C_bas d_A k i l).coeff c).natAbs ≤
        2 ^ (L + L + L * (L + M_W) + B_kb) := by
    intro k hk i l c
    dsimp only [certChainMat]
    rw [sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hck : c ≤ k
    · let s0 : ℕ := k - c
      have hs0_lt : s0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single s0
        (fun s hs hne => if_neg (by have := Finset.mem_range.mp hs; dsimp [s0] at hne; omega))
        (fun hns0 => absurd hs0_lt hns0)]
      rw [if_pos (by dsimp [s0]; omega)]
      split_ifs with hd
      · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
          one_mul, Int.natAbs_natCast, Matrix.mulVec, dotProduct]
        have hch : k.choose s0 ≤ 2 ^ k := by
          have := Nat.choose_le_two_pow k s0; simpa using this
        have hmv : (∑ b : Fin n, (M_mat ^ s0) i b * C_bas b ⟨d_A + l.val, hd⟩).natAbs ≤
            n * (2 ^ (s0 * (L + M_W)) * 2 ^ B_kb) := by
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ b : Fin n, ((M_mat ^ s0) i b * C_bas b ⟨d_A + l.val, hd⟩).natAbs
              = ∑ b : Fin n, ((M_mat ^ s0) i b).natAbs * (C_bas b _).natAbs :=
                Finset.sum_congr rfl fun b _ => Int.natAbs_mul _ _
            _ ≤ ∑ _b : Fin n, 2 ^ (s0 * (L + M_W)) * 2 ^ B_kb :=
                Finset.sum_le_sum fun b _ => Nat.mul_le_mul (hpow_M s0 i b) (hCbas_bd b _)
            _ = n * (2 ^ (s0 * (L + M_W)) * 2 ^ B_kb) := by simp
        have hn_2L : n ≤ 2 ^ L := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L)
        have h2k_2L : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (hk.trans hn_L)
        have hs0_L : s0 * (L + M_W) ≤ L * (L + M_W) :=
          Nat.mul_le_mul_right _ (by dsimp [s0]; omega)
        calc k.choose s0 * (∑ b : Fin n, (M_mat ^ s0) i b * C_bas b ⟨d_A + l.val, hd⟩).natAbs
            ≤ 2 ^ L * (2 ^ L * (2 ^ (L * (L + M_W)) * 2 ^ B_kb)) :=
              Nat.mul_le_mul (hch.trans h2k_2L) (hmv.trans (Nat.mul_le_mul hn_2L
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs0_L))))
          _ = 2 ^ (L + L + L * (L + M_W) + B_kb) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      · simp
    · rw [Finset.sum_eq_zero (fun s hs => if_neg (by have := Finset.mem_range.mp hs; omega))]
      simp
  have hG_bd := certGuardRow_bd P M_mat hM_bd
  have hchain_sub : L + L + L * (L + M_W) + B_kb ≤ B_chain := by
    dsimp only [B_chain, chainCoeffWidthPoly, guardMatWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change L + L + L * (L + M_W) + B_kb ≤ L + L * (L + M_W) + B_kb + (L + L * (L + M_W) + 2) + 2
    have : L ≤ L * (L + M_W) := Nat.le_mul_of_pos_right L (by omega)
    omega
  refine ⟨fun k hk i l c => (hchain_bd k hk i l c).trans (Nat.pow_le_pow_right (by decide) hchain_sub), ?_⟩
  intro j k hk l c
  rw [sum_coeff]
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
        rw [pow_add]
        have : 2 ^ L ≤ 2 ^ L * 2 ^ M_W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        nlinarith
      have h2 : n + 1 ≤ 2 ^ (L + 1) :=
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans (Nat.pow_le_pow_right (by decide) (by omega))
      calc (P.A j i + ∑ k0 : Fin n, P.B j k0 * M_mat k0 i).natAbs
          ≤ (n + 1) * 2 ^ (L + M_W) := h0.trans h1
        _ ≤ 2 ^ (L + 1) * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (2 * L + M_W + 1) := by rw [← pow_add]; congr 1; omega
    exact Nat.mul_le_mul hGi (hchain_bd k hk i l c)
  by_cases hL1 : L = 1
  · have hn_2 : n ≤ 2 ^ 0 := by omega
    have hpow_le : n * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb)) ≤ 2 ^ B_chain := by
      calc n * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb))
          ≤ 1 * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb)) :=
            Nat.mul_le_mul_right _ (by simpa using hn_2)
        _ ≤ 2 ^ (5 * L + M_W + L * (L + M_W) + B_kb + 1) := by
            rw [one_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 2 ^ B_chain := by
            refine Nat.pow_le_pow_right (by decide) ?_
            dsimp only [B_chain, chainCoeffWidthPoly, guardMatWidthPoly]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            change 5 * L + M_W + L * (L + M_W) + B_kb + 1 ≤ L + L * (L + M_W) + B_kb + (L + L * (L + M_W) + 2) + 2
            rw [hL1]; omega
    exact hsum_bd.trans hpow_le
  · have hL2 : 2 ≤ L := by omega
    have hn_2L : n ≤ 2 ^ L := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L)
    calc ∑ i : Fin n, ((Polynomial.C (certGuardRow P M_mat j i) *
          certChainMat M_mat C_bas d_A k i l).coeff c).natAbs
        ≤ 2 ^ L * (2 ^ (2 * L + M_W + 1) * 2 ^ (L + L + L * (L + M_W) + B_kb)) :=
          hsum_bd.trans (Nat.mul_le_mul_right _ hn_2L)
      _ ≤ 2 ^ (5 * L + M_W + L * (L + M_W) + B_kb + 1) := by
          rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 ^ B_chain := by
          refine Nat.pow_le_pow_right (by decide) ?_
          dsimp only [B_chain, chainCoeffWidthPoly, guardMatWidthPoly]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          change 5 * L + M_W + L * (L + M_W) + B_kb + 1 ≤ L + L * (L + M_W) + B_kb + (L + L * (L + M_W) + 2) + 2
          have h2LM : 2 * (L + M_W) ≤ L * (L + M_W) := Nat.mul_le_mul_right _ hL2
          nlinarith

set_option maxHeartbeats 600000 in
lemma cert_root_intervals {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F : ℤ[X]) (hΦF_m : Φ_F.Monic) (hΦF_deg : Φ_F.natDegree ≤ n)
    (hΦF_coeff : ∀ k, (Φ_F.coeff k).natAbs ≤
      2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤
      2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (d_A d_V : ℕ) (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ)
    (hd_le : d_A + d_V ≤ n) (hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hCbas_bd : ∀ i j, (C_bas i j).natAbs ≤
      2 ^ kerSubspaceWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (_hbas_A : ∀ k : Fin n, k.val < d_A → intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0)
    (_hbas_F : ∀ k : Fin n, d_A ≤ k.val → intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0)
    (hV_inv : ∀ i j : Fin n, d_A ≤ j.val → j.val < d_A + d_V → (i.val < d_A ∨ d_A + d_V ≤ i.val) →
      (C_inv * M_mat * C_bas) i j = 0)
    (v₀ : QVec n)
    (hv₀_V : v₀ ∈ Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
      if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
    (σ_isE : Fin r → Bool)
    (r_raw : Fin r → ℝ) (k_raw : Fin r → ℕ)
    (p_raw ψ ψ_rest ψ_eq ψ_div_quot : Fin r → ℤ[X])
    (hE_spec : ∀ j : Fin r, σ_isE j = true →
      1 < r_raw j ∧ k_raw j < n ∧
      0 < (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (M_mat.map Int.cast))
        (SLC.Spectral.realRowLinear (fun i => (certGuardRow P M_mat j i : ℝ)))
        (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) z
          (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) (r_raw j) (k_raw j)).re ∧
      (p_raw j).Monic ∧ 0 < (p_raw j).natDegree ∧ p_raw j ∣ Φ_F ∧
      Irreducible ((p_raw j).map (algebraMap ℤ ℚ)) ∧
      Polynomial.aeval (r_raw j) (p_raw j) = 0 ∧
      (ψ j).Monic ∧ (ψ_rest j).Monic ∧ (ψ_eq j).Monic ∧
      ψ j ∣ Φ_F ∧ ψ_rest j ∣ Φ_F ∧ ψ_eq j ∣ Φ_F ∧ p_raw j ∣ ψ_eq j ∧
      ψ j * ψ_div_quot j = ψ_rest j * ψ_eq j ^ (k_raw j + 1) ∧
      IsCoprime ((ψ_eq j).map (algebraMap ℤ ℚ)) ((ψ_eq j).derivative.map (algebraMap ℤ ℚ)) ∧
      (∀ μ : ℂ, Polynomial.aeval μ (ψ_rest j) = 0 → ‖μ‖ < r_raw j) ∧
      (∀ μ : ℂ, Polynomial.aeval μ (ψ_eq j) = 0 → ‖μ‖ ≤ r_raw j)) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    ∃ (m_roots : ℕ) (r_sort : Fin n → ℝ) (roots_p roots_q : Fin n → ℤ[X])
      (roots_a roots_b : Fin n → ℚ)
      (roots_w_poly : Fin n → Fin n → ℤ[X]) (roots_d_poly : Fin n → ℤ[X])
      (σ_rootIdx σ_order : Fin r → Fin n),
      m_roots ≤ n ∧
      (∀ idx : Fin n, idx.val < m_roots →
        (∀ hnxt : idx.val + 1 < n, idx.val + 1 < m_roots → roots_b idx < roots_a ⟨idx.val + 1, hnxt⟩) ∧
        (roots_p idx).Monic ∧ 0 < (roots_p idx).natDegree ∧ (roots_p idx).natDegree ≤ n ∧
        (∀ k, ((roots_p idx).coeff k).natAbs ≤ 2 ^ psiWidthPoly.eval L) ∧
        (roots_q idx).natDegree ≤ n ∧
        (∀ k, ((roots_q idx).coeff k).natAbs ≤ 2 ^ psiWidthPoly.eval L) ∧
        roots_p idx * roots_q idx = Φ_F ∧
        Irreducible ((roots_p idx).map (algebraMap ℤ ℚ)) ∧
        1 < r_sort idx ∧ Polynomial.aeval (r_sort idx) (roots_p idx) = 0 ∧
        1 ≤ roots_a idx ∧ roots_a idx < roots_b idx ∧
        (roots_a idx : ℝ) < r_sort idx ∧ r_sort idx < (roots_b idx : ℝ) ∧
        (Decision.encodeRat (roots_a idx)).length ≤ rootIntervalWidthPoly.eval L ∧
        (Decision.encodeRat (roots_b idx)).length ≤ rootIntervalWidthPoly.eval L ∧
        (∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
          Polynomial.aeval x (roots_p idx) = 0 → x = r_sort idx) ∧
        (roots_d_poly idx).natDegree ≤ sysSolDegPoly.eval L ∧
        (∀ k, ((roots_d_poly idx).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval L) ∧
        0 < Polynomial.aeval (r_sort idx) (roots_d_poly idx) ∧
        (∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
          Polynomial.aeval x (roots_d_poly idx) ≠ 0) ∧
        (∀ l, (roots_w_poly idx l).natDegree ≤ sysSolDegPoly.eval L ∧
          (∀ k, ((roots_w_poly idx l).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval L)) ∧
        (∀ i : Fin n, Polynomial.aeval (r_sort idx)
          (∑ l : Fin n, if l.val < d_V then
            certChainMat M_mat C_bas d_A n i l * roots_w_poly idx l else 0) = 0) ∧
        (∀ y : ℝ, (roots_a idx : ℝ) ^ 2 ≤ y → y ≤ (roots_b idx : ℝ) ^ 2 → y ≠ r_sort idx ^ 2 →
          Polynomial.aeval y ((monicKronMat Φ_F).charpoly) ≠ 0)) ∧
      (∀ j : Fin r, σ_isE j = true →
        0 < n ∧ (σ_rootIdx j).val < m_roots ∧
        (σ_order j).val = k_raw j ∧ r_raw j = r_sort (σ_rootIdx j) ∧
        let idx := σ_rootIdx j
        let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < d_V then
          (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
            certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l
          else 0
        0 < Polynomial.aeval (r_sort idx) (inPoly - roots_d_poly idx) ∧
        ∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
          Polynomial.aeval x (inPoly - roots_d_poly idx) ≠ 0) := by
  classical
  intro L
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hr_L : r ≤ L := hconv.2.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  set C_W := cycFactorWidthPoly.eval L
  set M_W := matrixWidthPoly.eval L
  have hΦF_ne : Φ_F ≠ 0 := hΦF_m.ne_zero
  have hΦF_R_ne : Φ_F.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
    hΦF_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
  let E_set : Finset (Fin r) := Finset.univ.filter fun j => σ_isE j = true
  let R_fin : Finset ℝ := E_set.image r_raw
  let m_roots : ℕ := R_fin.card
  let r_sort : Fin m_roots ↪o ℝ := R_fin.orderEmbOfFin rfl
  have hR_sub : R_fin ⊆ (Φ_F.map (algebraMap ℤ ℝ)).roots.toFinset := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjE : σ_isE j = true := (Finset.mem_filter.mp hj).2
    have hsp := hE_spec j hjE
    obtain ⟨q, hq⟩ := hsp.2.2.2.2.2.1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hΦF_R_ne, Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def, hq, map_mul, hsp.2.2.2.2.2.2.2.1, zero_mul]
  have hm_le : m_roots ≤ n := by
    calc m_roots = R_fin.card := rfl
      _ ≤ (Φ_F.map (algebraMap ℤ ℝ)).roots.toFinset.card := Finset.card_le_card hR_sub
      _ ≤ (Φ_F.map (algebraMap ℤ ℝ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Φ_F.map (algebraMap ℤ ℝ)).natDegree := Polynomial.card_roots' _
      _ ≤ Φ_F.natDegree := Polynomial.natDegree_map_le
      _ ≤ n := hΦF_deg
  let j_rep : Fin m_roots → Fin r := fun idx =>
    Classical.choose (Finset.mem_image.mp (R_fin.orderEmbOfFin_mem rfl idx))
  have hj_rep_spec : ∀ idx : Fin m_roots, σ_isE (j_rep idx) = true ∧ r_raw (j_rep idx) = r_sort idx := by
    intro idx
    have h := Classical.choose_spec (Finset.mem_image.mp (R_fin.orderEmbOfFin_mem rfl idx))
    exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩
  let roots_p : Fin n → ℤ[X] := fun idx =>
    if h : idx.val < m_roots then p_raw (j_rep ⟨idx.val, h⟩) else 1
  let roots_q : Fin n → ℤ[X] := fun idx =>
    if h : idx.val < m_roots then Φ_F /ₘ p_raw (j_rep ⟨idx.val, h⟩) else Φ_F
  have hp_spec : ∀ idx : Fin m_roots,
      let p := roots_p ⟨idx.val, idx.isLt.trans_le hm_le⟩
      let q := roots_q ⟨idx.val, idx.isLt.trans_le hm_le⟩
      p.Monic ∧ 0 < p.natDegree ∧ p.natDegree ≤ n ∧
      (∀ k, (p.coeff k).natAbs ≤ 2 ^ psiWidthPoly.eval L) ∧
      q.natDegree ≤ n ∧ (∀ k, (q.coeff k).natAbs ≤ 2 ^ psiWidthPoly.eval L) ∧
      p * q = Φ_F ∧ Irreducible (p.map (algebraMap ℤ ℚ)) ∧
      Polynomial.aeval (r_sort idx) p = 0 := by
    intro idx
    have hj := hj_rep_spec idx
    have hsp := hE_spec (j_rep idx) hj.1
    have hpm : (p_raw (j_rep idx)).Monic := hsp.2.2.2.1
    have hp_dvd : p_raw (j_rep idx) ∣ Φ_F := hsp.2.2.2.2.2.1
    have hmul_q : p_raw (j_rep idx) * (Φ_F /ₘ p_raw (j_rep idx)) = Φ_F := by
      have hdiv := Polynomial.modByMonic_add_div Φ_F (p_raw (j_rep idx))
      have hmod : Φ_F %ₘ p_raw (j_rep idx) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hpm).mpr hp_dvd
      rwa [hmod, zero_add] at hdiv
    have hv_p := vieta_monic_factor_bound hΦF_ne hΦF_deg hΦF_coeff hpm
      (Polynomial.map_dvd (algebraMap ℤ ℚ) hp_dvd)
    have hqm : (Φ_F /ₘ p_raw (j_rep idx)).Monic := by
      have hlc : (p_raw (j_rep idx)).leadingCoeff * (Φ_F /ₘ p_raw (j_rep idx)).leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, hmul_q, hΦF_m.leadingCoeff]
      rwa [hpm.leadingCoeff, one_mul] at hlc
    have hv_q := vieta_monic_factor_bound hΦF_ne hΦF_deg hΦF_coeff hqm
      (Polynomial.map_dvd (algebraMap ℤ ℚ) ⟨p_raw (j_rep idx), by rw [mul_comm, hmul_q]⟩)
    have h_psi_mono : n * (C_W + 2) + n ≤ psiWidthPoly.eval L := by
      dsimp only [psiWidthPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change n * (C_W + 2) + n ≤ L * (C_W + 2) + L
      have := Nat.mul_le_mul_right (C_W + 2) hn_L
      omega
    have h_idx_lt : idx.val < m_roots := idx.isLt
    have hp_eq : roots_p ⟨idx.val, idx.isLt.trans_le hm_le⟩ = p_raw (j_rep idx) := by
      dsimp only [roots_p]; rw [dif_pos h_idx_lt]
    have hq_eq : roots_q ⟨idx.val, idx.isLt.trans_le hm_le⟩ = Φ_F /ₘ p_raw (j_rep idx) := by
      dsimp only [roots_q]; rw [dif_pos h_idx_lt]
    rw [hp_eq, hq_eq]
    refine ⟨hpm, hsp.2.2.2.2.1, hv_p.1,
      fun k => (hv_p.2 k).trans (Nat.pow_le_pow_right (by decide) h_psi_mono),
      hv_q.1,
      fun k => (hv_q.2 k).trans (Nat.pow_le_pow_right (by decide) h_psi_mono),
      hmul_q, hsp.2.2.2.2.2.2.1, ?_⟩
    rw [← hj.2]; exact hsp.2.2.2.2.2.2.2.1
  let B_chain := chainCoeffWidthPoly.eval L
  have ⟨hchain_bd, hGchain_bd⟩ := certChainMat_and_guard_bd P M_mat C_bas d_A hM_bd hCbas_bd
  let fℂ := SLC.Spectral.realMatEnd (M_mat.map Int.cast)
  let vℂ := SLC.Spectral.realVec (fun i => (v₀ i : ℝ))
  let K_sz_u := 3 * L + 2
  let B_chain_u := chainCoeffWidthPoly.eval L + 3 * L
  let B_tight_u := SLC.Uniform.rowBits K_sz_u L B_chain_u + K_sz_u + 1
  have h_sys : ∀ idx : Fin m_roots,
      ∃ (w_poly : Fin n → ℤ[X]) (d_poly : ℤ[X]),
        0 < Polynomial.aeval (r_sort idx) d_poly ∧
        d_poly.natDegree ≤ sysSolDegPoly.eval L ∧
        d_poly.natDegree ≤ L + K_sz_u * L ∧
        (∀ k, (d_poly.coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval L) ∧
        (∀ k, (d_poly.coeff k).natAbs ≤ 2 ^ B_tight_u) ∧
        (∀ l, (w_poly l).natDegree ≤ sysSolDegPoly.eval L) ∧
        (∀ l, (w_poly l).natDegree ≤ L + K_sz_u * L) ∧
        (∀ l k, ((w_poly l).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval L) ∧
        (∀ l k, ((w_poly l).coeff k).natAbs ≤ 2 * 2 ^ B_tight_u) ∧
        (∀ i : Fin n, Polynomial.aeval (r_sort idx)
          (∑ l : Fin n, if l.val < d_V then certChainMat M_mat C_bas d_A n i l * w_poly l else 0) = 0) ∧
        (∀ j : Fin r, σ_isE j = true → r_raw j = r_sort idx →
          (2 : ℝ) * Polynomial.aeval (r_sort idx) d_poly ≤
            Polynomial.aeval (r_sort idx) (∑ l : Fin n, if l.val < d_V then
              (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                certChainMat M_mat C_bas d_A (k_raw j) i l) * w_poly l else 0)) := by
    intro idx
    let ρ := r_sort idx
    let E_idx : Finset (Fin r) := Finset.univ.filter fun j => σ_isE j = true ∧ r_raw j = ρ
    let e_in : Fin E_idx.card ≃ E_idx := (Fintype.equivFinOfCardEq (by simp)).symm
    have hre_conj := real_primaryPart_conj M_mat v₀ (r := ρ)
    obtain ⟨Q_poly, hQ_repr⟩ := primaryPart_real_poly_repr M_mat v₀ ρ
    let p_real : Fin n → ℝ := fun i => (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ i).re
    have hp_real_V : ∃ c_vec : Fin d_V → ℝ, ∀ i : Fin n,
        p_real i = ∑ l : Fin d_V, c_vec l *
          (if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℝ) else 0) := by
      have h_T_inv : ∀ w : QVec n,
          w ∈ Submodule.span ℚ (Set.range fun l : Fin d_V => fun i =>
            if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0) →
          T_Q M_mat w ∈ Submodule.span ℚ (Set.range fun l : Fin d_V => fun i =>
            if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0) := by
        let V_sub : Submodule ℚ (QVec n) := Submodule.span ℚ (Set.range fun l : Fin d_V => fun i =>
          if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0)
        have hgen : ∀ l : Fin d_V, T_Q M_mat (fun i =>
            if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0) ∈ V_sub := by
          intro l
          let j_idx : Fin n := ⟨d_A + l.val, by omega⟩
          have hmul_col : (c_C : ℤ) • (M_mat *ᵥ fun r0 => C_bas r0 j_idx) =
              C_bas *ᵥ (C_inv *ᵥ (M_mat *ᵥ fun r0 => C_bas r0 j_idx)) := by
            rw [Matrix.mulVec_mulVec, hC_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          have hcoeff_col : ∀ i : Fin n, (C_inv *ᵥ (M_mat *ᵥ fun r0 => C_bas r0 j_idx)) i =
              (C_inv * M_mat * C_bas) i j_idx := fun i => by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          let g_gen : Fin d_V → QVec n := fun m i =>
            if hk : d_A + m.val < n then (C_bas i ⟨d_A + m.val, hk⟩ : ℚ) else 0
          have hsum_V : (c_C : ℚ) • T_Q M_mat (g_gen l) =
              ∑ m : Fin d_V, ((C_inv * M_mat * C_bas) ⟨d_A + m.val, by omega⟩ j_idx : ℚ) • g_gen m := by
            ext r0
            have hr0 : ((c_C : ℤ) * (M_mat *ᵥ fun r1 => C_bas r1 j_idx) r0 : ℚ) =
                ∑ i : Fin n, (C_bas r0 i : ℚ) * ((C_inv *ᵥ (M_mat *ᵥ fun r1 => C_bas r1 j_idx)) i : ℚ) := by
              have hc0 := congrArg (Int.cast : ℤ → ℚ) (congrFun hmul_col r0)
              simpa [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using hc0
            have hlhs : ((c_C : ℚ) • T_Q M_mat (g_gen l)) r0 =
                ((c_C : ℤ) * (M_mat *ᵥ fun r1 => C_bas r1 j_idx) r0 : ℚ) := by
              have hgl : g_gen l = fun a => (C_bas a j_idx : ℚ) := by
                ext a; simp [g_gen, j_idx, show d_A + l.val < n by omega]
              rw [hgl]; simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
            rw [hlhs, hr0]
            have hsplit1 : ∑ i : Fin n, (C_bas r0 i : ℚ) * ((C_inv *ᵥ (M_mat *ᵥ fun r1 => C_bas r1 j_idx)) i : ℚ) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => d_A ≤ i.val ∧ i.val < d_A + d_V),
                  (C_bas r0 i : ℚ) * ((C_inv * M_mat * C_bas) i j_idx : ℚ) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => d_A ≤ i.val ∧ i.val < d_A + d_V)]
              have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (d_A ≤ i.val ∧ i.val < d_A + d_V)),
                  (C_bas r0 i : ℚ) * ((C_inv *ᵥ (M_mat *ᵥ fun r1 => C_bas r1 j_idx)) i : ℚ) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hi' := (Finset.mem_filter.mp hi).2
                rw [hcoeff_col i, hV_inv i j_idx (by simp [j_idx]) (by simp [j_idx, l.isLt]) (by omega),
                  Int.cast_zero, mul_zero]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun i _ => by rw [hcoeff_col i]
            rw [hsplit1, Finset.sum_apply]
            refine Finset.sum_bij (fun i hi => ⟨i.val - d_A, by have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => Fin.ext (by
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                have hv := congrArg Fin.val h; dsimp at hv; omega))
              (fun m _ => ⟨⟨d_A + m.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right d_A m.val,
                  Nat.add_lt_add_left m.isLt d_A⟩, Fin.ext (by dsimp; omega)⟩)
              (fun i hi => by
                have hi' := (Finset.mem_filter.mp hi).2
                have hidx : d_A + (i.val - d_A) = i.val := by omega
                have hfin_eq : (⟨d_A + (i.val - d_A), by omega⟩ : Fin n) = i := Fin.ext hidx
                simp [g_gen, Pi.smul_apply, smul_eq_mul, hidx, hfin_eq, mul_comm])
          have hcC_ne : (c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
          rw [show T_Q M_mat (g_gen l) = (c_C : ℚ)⁻¹ • ((c_C : ℚ) • T_Q M_mat (g_gen l)) by
            rw [smul_smul, inv_mul_cancel₀ hcC_ne, one_smul], hsum_V]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
        intro w hw
        obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
        rw [Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun l _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hgen l)
      have h_pow_V : ∀ k : ℕ, (T_Q M_mat ^ k) v₀ ∈ Submodule.span ℚ (Set.range fun l : Fin d_V => fun i =>
          if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0) := by
        intro k
        induction k with
        | zero => simpa using hv₀_V
        | succ k ihk => rw [pow_succ', Module.End.mul_apply]; exact h_T_inv _ ihk
      let g_gen : Fin d_V → QVec n := fun l i =>
        if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0
      have h_pow_R : ∀ k : ℕ, ∃ c : Fin d_V → ℚ, (T_Q M_mat ^ k) v₀ = ∑ l : Fin d_V, c l • g_gen l := by
        intro k
        obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (h_pow_V k)
        refine ⟨fun l => f l, ?_⟩
        rw [← hf]; dsimp only [g_gen]; exact Finsupp.sum_fintype f _ (fun _ => zero_smul _ _)
      choose c_pow hc_pow using h_pow_R
      refine ⟨fun l => ∑ k ∈ Finset.range (Q_poly.natDegree + 1), Q_poly.coeff k * (c_pow k l : ℝ), fun i => ?_⟩
      change (fun i => (SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) (ρ : ℂ)
        (SLC.Spectral.realVec (fun i => (v₀ i : ℝ))) i).re) i = _
      rw [hQ_repr, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
        LinearMap.sum_apply, Finset.sum_apply]
      have hup_eq : ∀ (k : ℕ) (i : Fin n), ((realUpdate fun a => M_mat a) ^ k) (SLC.Transfer.up v₀) i =
          (((T_Q M_mat ^ k) v₀ i : ℚ) : ℝ) := by
        intro k
        induction k with
        | zero => intro i; simp [SLC.Transfer.up]
        | succ k ihk =>
          intro i
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          have h1 : realUpdate (fun a => M_mat a) ((realUpdate (fun a => M_mat a) ^ k) (SLC.Transfer.up v₀)) i =
              ∑ b : Fin n, (M_mat i b : ℝ) * ((realUpdate (fun a => M_mat a) ^ k) (SLC.Transfer.up v₀) b) := by
            simp [realUpdate, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
          have h2 : T_Q M_mat ((T_Q M_mat ^ k) v₀) i = ∑ b : Fin n, (M_mat i b : ℚ) * ((T_Q M_mat ^ k) v₀ b) := by
            simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
          rw [h1, h2, Rat.cast_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Rat.cast_mul, Rat.cast_intCast, ihk b]
      simp only [LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ k ∈ Finset.range (Q_poly.natDegree + 1),
              Q_poly.coeff k * ((realUpdate fun a => M_mat a) ^ k) (SLC.Transfer.up v₀) i
          = ∑ k ∈ Finset.range (Q_poly.natDegree + 1),
              Q_poly.coeff k * (∑ l : Fin d_V, (c_pow k l : ℝ) * (g_gen l i : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hup_eq k i, hc_pow k, Finset.sum_apply, Rat.cast_sum]
            congr 1
        _ = ∑ l : Fin d_V, (∑ k ∈ Finset.range (Q_poly.natDegree + 1),
              Q_poly.coeff k * (c_pow k l : ℝ)) * (g_gen l i : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ l : Fin d_V, (∑ k ∈ Finset.range (Q_poly.natDegree + 1),
              Q_poly.coeff k * (c_pow k l : ℝ)) *
              (if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            congr 1; dsimp [g_gen]; split_ifs <;> simp
    obtain ⟨c_vec, hc_vec⟩ := hp_real_V
    have hp_nil : (SLC.Spectral.shift fℂ (ρ : ℂ) ^ n) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) = 0 := by
      have h1 := SLC.Spectral.primaryPart_shift_pow fℂ (ρ : ℂ) vℂ
      simpa [Module.finrank_fin_fun] using h1
    have hM_eq_poly : ∀ (k : ℕ) (i : Fin n) (l : Fin d_V),
        Polynomial.aeval ρ (certChainMat M_mat C_bas d_A k i ⟨l.val, by omega⟩) =
          ∑ s ∈ Finset.range (k + 1), (-ρ) ^ (k - s) * (k.choose s : ℝ) *
            ∑ b : Fin n, ((M_mat ^ s) i b : ℝ) *
              (if hk : d_A + l.val < n then (C_bas b ⟨d_A + l.val, hk⟩ : ℝ) else 0) := by
      intro k i l
      dsimp only [certChainMat]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      split_ifs with hd
      · simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
          Matrix.mulVec, dotProduct, Int.cast_sum]
        rw [neg_pow ρ (k - s)]
        ring_nf
      · simp
    let M_eq : Matrix (Fin n) (Fin d_V) ℤ[X] := fun i l => certChainMat M_mat C_bas d_A n i ⟨l.val, by omega⟩
    let M_in : Matrix (Fin E_idx.card) (Fin d_V) ℤ[X] := fun idx_j l =>
      let j := (e_in idx_j).1
      ∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) * certChainMat M_mat C_bas d_A (k_raw j) i ⟨l.val, by omega⟩
    have hMeq_deg : ∀ i l, (M_eq i l).natDegree ≤ n := fun i l =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega)
    have hMin_deg : ∀ i l, (M_in i l).natDegree ≤ n := fun i l =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i0 _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
          have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hk_lt : k_raw (e_in i).1 < n := (hE_spec (e_in i).1 (Finset.mem_filter.mp (e_in i).2).2.1).2.1
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
    have hMeq_coeff : ∀ i l k, ((M_eq i l).coeff k).natAbs ≤ 2 ^ B_chain :=
      fun i l k => hchain_bd n le_rfl i ⟨l.val, by omega⟩ k
    have hMin_coeff : ∀ i l k, ((M_in i l).coeff k).natAbs ≤ 2 ^ B_chain := fun i l k =>
      hGchain_bd (e_in i).1 (k_raw (e_in i).1)
        ((hE_spec (e_in i).1 (Finset.mem_filter.mp (e_in i).2).2.1).2.1.le) ⟨l.val, by omega⟩ k
    have hshift_re : ∀ (k : ℕ) (i : Fin n),
        ((SLC.Spectral.shift fℂ (ρ : ℂ) ^ k) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i).re =
          ∑ l : Fin d_V, Polynomial.aeval ρ (certChainMat M_mat C_bas d_A k i ⟨l.val, by omega⟩) * c_vec l := by
      intro k i
      have hbin : (SLC.Spectral.shift fℂ (ρ : ℂ) ^ k) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i =
          ∑ s ∈ Finset.range (k + 1), ((-ρ : ℂ) ^ (k - s)) * (k.choose s : ℂ) *
            ((fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i) := by
        let negρ : Module.End ℂ (Fin n → ℂ) := (-(ρ : ℂ)) • (1 : Module.End ℂ (Fin n → ℂ))
        have hcomm : Commute fℂ negρ := by
          rw [Commute, SemiconjBy]; ext w a
          simp [negρ, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, mul_comm]
        have hneg_pow : ∀ m : ℕ, negρ ^ m = ((-(ρ : ℂ)) ^ m) • (1 : Module.End ℂ (Fin n → ℂ)) := by
          intro m; induction m with
          | zero => exact LinearMap.ext fun w => funext fun a => by simp
          | succ m ihm =>
            rw [pow_succ', ihm]
            refine LinearMap.ext fun w => funext fun a => ?_
            simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply,
              smul_eq_mul, negρ, pow_succ']
            ring
        have hsh : SLC.Spectral.shift fℂ (ρ : ℂ) = fℂ + negρ := by
          ext w a; simp [SLC.Spectral.shift, negρ, sub_eq_add_neg]
        rw [hsh, hcomm.add_pow, LinearMap.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hneg_pow (k - s)]
        simp only [LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
        have hns : ((-(ρ : ℂ)) ^ (k - s) • ((k.choose s : Module.End ℂ (Fin n → ℂ))
              (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ))) =
            ((-(ρ : ℂ)) ^ (k - s) * (k.choose s : ℂ)) • SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ := by
          ext a; simp [smul_eq_mul, mul_assoc]
        rw [hns, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hbin, Complex.re_sum]
      have hpow_re : ∀ (s : ℕ) (a : Fin n),
          ((fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) a).re =
            ∑ l : Fin d_V, c_vec l *
              (∑ b : Fin n, ((M_mat ^ s) a b : ℝ) *
                (if hk : d_A + l.val < n then (C_bas b ⟨d_A + l.val, hk⟩ : ℝ) else 0)) := by
        intro s
        induction s with
        | zero =>
          intro a
          simp only [pow_zero, Module.End.one_apply]
          change p_real a = _
          rw [hc_vec a]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1; simp [Matrix.one_apply]
        | succ s ihs =>
          intro a
          rw [pow_succ', Module.End.mul_apply]
          have hf_app : ∀ (u0 : Fin n → ℂ), fℂ u0 a = ∑ b, (M_mat a b : ℂ) * u0 b := fun u0 => by
            simp [fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
          rw [hf_app, Complex.re_sum]
          have hterm : ∀ b : Fin n, ((M_mat a b : ℂ) *
              (fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) b).re =
              (M_mat a b : ℝ) * ((fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) b).re := by
            intro b
            have hmc : (M_mat a b : ℂ) = ((M_mat a b : ℝ) : ℂ) := by simp
            rw [hmc, Complex.re_ofReal_mul]
          simp_rw [hterm, ihs, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          calc ∑ b : Fin n, ∑ c : Fin n, (M_mat a b : ℝ) * (c_vec l * (((M_mat ^ s) b c : ℝ) *
                (if hk : d_A + l.val < n then (C_bas c ⟨d_A + l.val, hk⟩ : ℝ) else 0)))
              = ∑ c : Fin n, ∑ b : Fin n, (M_mat a b : ℝ) * (c_vec l * (((M_mat ^ s) b c : ℝ) *
                (if hk : d_A + l.val < n then (C_bas c ⟨d_A + l.val, hk⟩ : ℝ) else 0))) :=
                Finset.sum_comm
            _ = ∑ c : Fin n, c_vec l * ((∑ b : Fin n, (M_mat a b : ℝ) * ((M_mat ^ s) b c : ℝ)) *
                (if hk : d_A + l.val < n then (C_bas c ⟨d_A + l.val, hk⟩ : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
            _ = ∑ c : Fin n, c_vec l * (((M_mat ^ (s + 1)) a c : ℝ) *
                (if hk : d_A + l.val < n then (C_bas c ⟨d_A + l.val, hk⟩ : ℝ) else 0)) := by
                have hmat_mul : ∀ c : Fin n, ((M_mat ^ (s + 1)) a c : ℝ) =
                    ∑ b : Fin n, (M_mat a b : ℝ) * ((M_mat ^ s) b c : ℝ) := fun c => by
                  rw [pow_succ', Matrix.mul_apply, Int.cast_sum]
                  refine Finset.sum_congr rfl fun b _ => by push_cast; rfl
                refine Finset.sum_congr rfl fun c _ => by rw [hmat_mul c]
      have hterm_re : ∀ s ∈ Finset.range (k + 1),
          ((-ρ : ℂ) ^ (k - s) * (k.choose s : ℂ) *
            (fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i).re =
          (-ρ) ^ (k - s) * (k.choose s : ℝ) *
            ((fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i).re := by
        intro s _
        have h1 : ((-ρ : ℂ) ^ (k - s) * (k.choose s : ℂ)) = ((((-ρ) ^ (k - s) * (k.choose s : ℝ)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h1, Complex.re_ofReal_mul]
      calc ∑ s ∈ Finset.range (k + 1), ((-ρ : ℂ) ^ (k - s) * (k.choose s : ℂ) *
              (fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i).re
          = ∑ s ∈ Finset.range (k + 1), (-ρ) ^ (k - s) * (k.choose s : ℝ) *
              ((fℂ ^ s) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i).re :=
            Finset.sum_congr rfl hterm_re
        _ = ∑ s ∈ Finset.range (k + 1), (-ρ) ^ (k - s) * (k.choose s : ℝ) *
              ∑ l : Fin d_V, c_vec l * ∑ b : Fin n, ((M_mat ^ s) i b : ℝ) *
                (if hk : d_A + l.val < n then (C_bas b ⟨d_A + l.val, hk⟩ : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun s _ => by rw [hpow_re s i]
        _ = ∑ l : Fin d_V, Polynomial.aeval ρ (certChainMat M_mat C_bas d_A k i ⟨l.val, by omega⟩) * c_vec l := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hM_eq_poly k i l, Finset.sum_mul]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
    have hc_eq : (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_eq, Pi.zero_apply]
      rw [← hshift_re n i, hp_nil, Pi.zero_apply, Complex.zero_re]
    have hc_in_pos : ∀ idx_j : Fin E_idx.card,
        0 < ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec) idx_j := by
      intro idx_j
      let j := (e_in idx_j).1
      have hjE : σ_isE j = true := (Finset.mem_filter.mp (e_in idx_j).2).2.1
      have hjr : r_raw j = ρ := (Finset.mem_filter.mp (e_in idx_j).2).2.2
      have hrc := (hE_spec j hjE).2.2.1
      rw [hjr] at hrc
      have hrc_eq : (SLC.Spectral.rowCoeff fℂ
          (SLC.Spectral.realRowLinear (fun i => (certGuardRow P M_mat j i : ℝ)))
          (fun z => SLC.Spectral.primaryPart fℂ z vℂ) ρ (k_raw j)).re =
          ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec) idx_j := by
        dsimp only [SLC.Spectral.rowCoeff, SLC.Spectral.realRowLinear, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVec, dotProduct, Matrix.map_apply, M_in]
        rw [Complex.re_sum]
        have heq_s : ∀ i : Fin n,
            ((certGuardRow P M_mat j i : ℝ) *
              ((SLC.Spectral.shift fℂ (ρ : ℂ) ^ k_raw j) (SLC.Spectral.primaryPart fℂ (ρ : ℂ) vℂ) i)).re =
            (certGuardRow P M_mat j i : ℝ) *
              ∑ l : Fin d_V, Polynomial.aeval ρ (certChainMat M_mat C_bas d_A (k_raw j) i ⟨l.val, by omega⟩) * c_vec l := by
          intro i
          rw [← hshift_re (k_raw j) i]
          exact Complex.re_ofReal_mul _ _
        simp_rw [heq_s]
        simp only [map_sum, map_mul, Polynomial.aeval_C, eq_intCast, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
          dsimp only [j]; simp only [map_intCast, eq_intCast, mul_assoc]
      rw [← hrc_eq]
      exact hrc
    let m_min : ℝ := if hE : 0 < E_idx.card then
        Finset.univ.inf' ⟨⟨0, hE⟩, Finset.mem_univ _⟩
          (fun idx_j => ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec) idx_j) else 1
    have hm_pos : 0 < m_min := by
      dsimp only [m_min]; split_ifs with hE
      · obtain ⟨idx0, _, h0⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hE⟩, Finset.mem_univ _⟩
          (fun idx_j => ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec) idx_j)
        rw [h0]; exact hc_in_pos idx0
      · exact one_pos
    let c_scaled : Fin d_V → ℝ := fun l => m_min⁻¹ * c_vec l
    have hcs_eq : (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_scaled = 0 := by
      ext i; have h0 := congrFun hc_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, c_scaled, Pi.zero_apply] at h0 ⊢
      calc ∑ l : Fin d_V, Polynomial.aeval ρ (M_eq i l) * (m_min⁻¹ * c_vec l)
          = m_min⁻¹ * ∑ l : Fin d_V, Polynomial.aeval ρ (M_eq i l) * c_vec l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by rw [h0, mul_zero]
    have hcs_in : ∀ idx_j : Fin E_idx.card,
        1 ≤ ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_scaled) idx_j := by
      intro idx_j
      have hE : 0 < E_idx.card := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ idx_j)
      have hle : m_min ≤ ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec) idx_j := by
        dsimp only [m_min]; rw [dif_pos hE]; exact Finset.inf'_le _ (Finset.mem_univ idx_j)
      have heq_s : ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_scaled) idx_j =
          m_min⁻¹ * ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c_vec) idx_j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, c_scaled, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [heq_s, inv_mul_eq_div, one_le_div hm_pos]; exact hle
    obtain ⟨w_poly_dV, d_poly, hd_pos, hw_eq, hw_in, hd_deg_tight, hd_deg, hd_bd_tight, hd_bd_raw,
      hw_deg_tight, hw_deg, hw_bd_tight, hw_bd_raw⟩ :=
      system_poly_sol_tight (C_rhs := 2) hMeq_deg hMeq_coeff hMin_deg hMin_coeff hcs_eq hcs_in
    have hE_le : E_idx.card ≤ r := (Finset.card_filter_le _ _).trans (by simp)
    have hL_sys_le : n + E_idx.card + d_V + n + B_chain ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.X + Polynomial.X + chainCoeffWidthPoly).eval L := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [B_chain]
      omega
    have hdeg_le : ∀ deg, deg ≤ sysDegPoly.eval (n + E_idx.card + d_V + n + B_chain) →
        deg ≤ sysSolDegPoly.eval L := fun deg hdeg => by
      dsimp only [sysSolDegPoly]; rw [Polynomial.eval_comp]
      exact hdeg.trans (poly_nat_mono sysDegPoly hL_sys_le)
    have hbits_le : sysBitsPoly.eval (n + E_idx.card + d_V + n + B_chain) + 1 ≤ sysSolBitsPoly.eval L := by
      dsimp only [sysSolBitsPoly]
      rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C]
      exact Nat.add_le_add_right (poly_nat_mono sysBitsPoly hL_sys_le) 1
    have hd_V_le : d_V ≤ L := by omega
    have hE_card_le : E_idx.card ≤ L := hE_le.trans hr_L
    have hKsz_le : 2 * d_V + E_idx.card + 2 ≤ K_sz_u := by dsimp only [K_sz_u]; omega
    have h_deg_u : n + (2 * d_V + E_idx.card + 2) * n ≤ L + K_sz_u * L :=
      Nat.add_le_add hn_L (Nat.mul_le_mul hKsz_le hn_L)
    have h_btight_le : SLC.Uniform.rowBits (2 * d_V + E_idx.card + 2) n B_chain +
        (2 * d_V + E_idx.card + 2) + 1 ≤ B_tight_u := by
      dsimp only [B_tight_u, SLC.Uniform.rowBits, SLC.Uniform.detBits, K_sz_u, B_chain_u, B_chain]
      gcongr <;> omega
    let w_poly : Fin n → ℤ[X] := fun l => if hl : l.val < d_V then w_poly_dV ⟨l.val, hl⟩ else 0
    refine ⟨w_poly, d_poly, hd_pos, hdeg_le _ hd_deg, hd_deg_tight.trans h_deg_u,
      fun k => (hd_bd_raw k).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      fun k => (hd_bd_tight k).trans (Nat.pow_le_pow_right (by decide) h_btight_le),
      fun l => by dsimp only [w_poly]; split_ifs with hl; exacts [hdeg_le _ (hw_deg ⟨l.val, hl⟩), by simp],
      fun l => by dsimp only [w_poly]; split_ifs with hl; exacts [(hw_deg_tight ⟨l.val, hl⟩).trans h_deg_u, by simp],
      fun l k => by
        dsimp only [w_poly]; split_ifs with hl
        · have h0 := hw_bd_raw ⟨l.val, hl⟩ k
          have h2 : (2 : ℕ) * 2 ^ sysBitsPoly.eval (n + E_idx.card + d_V + n + B_chain) =
              2 ^ (sysBitsPoly.eval (n + E_idx.card + d_V + n + B_chain) + 1) := (pow_succ' 2 _).symm
          change ((w_poly_dV ⟨l.val, hl⟩).coeff k).natAbs ≤ _
          rw [h2] at h0; exact h0.trans (Nat.pow_le_pow_right (by decide) hbits_le)
        · simp,
      fun l k => by
        dsimp only [w_poly]; split_ifs with hl
        · exact (hw_bd_tight ⟨l.val, hl⟩ k).trans
            (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) h_btight_le))
        · simp, ?_, ?_⟩
    · intro i
      have h0 := congrFun hw_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_eq, Pi.zero_apply] at h0
      rw [← h0, map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => l.val < d_V)]
      have h_out : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ l.val < d_V),
          Polynomial.aeval ρ (if l.val < d_V then certChainMat M_mat C_bas d_A n i l * w_poly l else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => by rw [if_neg (Finset.mem_filter.mp hl).2, map_zero]
      rw [h_out, add_zero]
      refine Finset.sum_bij (fun (l : Fin n) (hl : _) => (⟨l.val, (Finset.mem_filter.mp hl).2⟩ : Fin d_V))
        (fun _ _ => Finset.mem_univ _)
        (fun (a : Fin n) _ (b : Fin n) _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun (l : Fin d_V) _ => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
        (fun (l : Fin n) hl => by
          have hl' := (Finset.mem_filter.mp hl).2
          rw [if_pos hl', map_mul]; dsimp only [ρ]; simp [w_poly, hl'])
    · intro j hjE hjr
      have hmem : j ∈ E_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjE, hjr⟩
      let idx_j : Fin E_idx.card := e_in.symm ⟨j, hmem⟩
      have h0 := hw_in idx_j
      have hj_eq : (e_in idx_j).1 = j := congrArg Subtype.val (e_in.apply_symm_apply ⟨j, hmem⟩)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_in, hj_eq] at h0
      refine h0.trans_eq ?_
      rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => l.val < d_V)]
      have h_out : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ l.val < d_V),
          Polynomial.aeval ρ (if l.val < d_V then (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
            certChainMat M_mat C_bas d_A (k_raw j) i l) * w_poly l else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => by rw [if_neg (Finset.mem_filter.mp hl).2, map_zero]
      rw [h_out, add_zero]
      refine Finset.sum_bij (fun (l : Fin d_V) _ => (⟨l.val, by omega⟩ : Fin n))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun (l : Fin n) hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun (l : Fin d_V) _ => by rw [if_pos l.isLt, map_mul]; dsimp only [ρ]; simp [w_poly, l.isLt])
  -- Now construct `S_bad` and isolate all `r_sort idx`!
  let roots_w_poly : Fin n → Fin n → ℤ[X] := fun idx =>
    if h : idx.val < m_roots then Classical.choose (h_sys ⟨idx.val, h⟩) else 0
  let roots_d_poly : Fin n → ℤ[X] := fun idx =>
    if h : idx.val < m_roots then Classical.choose (Classical.choose_spec (h_sys ⟨idx.val, h⟩)) else 1
  have hsys_spec : ∀ (idx : Fin m_roots),
      0 < Polynomial.aeval (r_sort idx) (roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩) ∧
      (roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).natDegree ≤ sysSolDegPoly.eval L ∧
      (roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).natDegree ≤ L + K_sz_u * L ∧
      (∀ k, ((roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval L) ∧
      (∀ k, ((roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs ≤ 2 ^ B_tight_u) ∧
      (∀ l, (roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).natDegree ≤ sysSolDegPoly.eval L) ∧
      (∀ l, (roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).natDegree ≤ L + K_sz_u * L) ∧
      (∀ l k, ((roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).coeff k).natAbs ≤ 2 ^ sysSolBitsPoly.eval L) ∧
      (∀ l k, ((roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).coeff k).natAbs ≤ 2 * 2 ^ B_tight_u) ∧
      (∀ i : Fin n, Polynomial.aeval (r_sort idx)
        (∑ l : Fin n, if l.val < d_V then
          certChainMat M_mat C_bas d_A n i l * roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l else 0) = 0) ∧
      (∀ j : Fin r, σ_isE j = true → r_raw j = r_sort idx →
        (2 : ℝ) * Polynomial.aeval (r_sort idx) (roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩) ≤
          Polynomial.aeval (r_sort idx) (∑ l : Fin n, if l.val < d_V then
            (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
              certChainMat M_mat C_bas d_A (k_raw j) i l) * roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l else 0)) := by
    intro idx
    simpa only [roots_w_poly, roots_d_poly, dif_pos idx.isLt] using
      Classical.choose_spec (Classical.choose_spec (h_sys idx))
  let inPoly_fn : Fin r → Fin n → ℤ[X] := fun j idx =>
    ∑ l : Fin n, if l.val < d_V then
      (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
        certChainMat M_mat C_bas d_A (k_raw j) i l) * roots_w_poly idx l
    else 0
  let σ_rootIdx : Fin r → Fin n := fun j =>
    if hj : σ_isE j = true then
      let idx_m : Fin m_roots := (R_fin.orderIsoOfFin rfl).symm
        ⟨r_raw j, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
      ⟨idx_m.val, idx_m.isLt.trans_le hm_le⟩
    else ⟨0, by omega⟩
  have hσ_root_spec : ∀ (j : Fin r) (hj : σ_isE j = true),
      (σ_rootIdx j).val < m_roots ∧
      r_sort ⟨(σ_rootIdx j).val, by
        dsimp only [σ_rootIdx]; rw [dif_pos hj]; exact ((R_fin.orderIsoOfFin rfl).symm _).isLt⟩ = r_raw j := by
    intro j hj
    let idx_m : Fin m_roots := (R_fin.orderIsoOfFin rfl).symm
      ⟨r_raw j, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    have hidx_eq : σ_rootIdx j = ⟨idx_m.val, idx_m.isLt.trans_le hm_le⟩ := dif_pos hj
    refine ⟨by rw [hidx_eq]; exact idx_m.isLt, ?_⟩
    have hval : (⟨(σ_rootIdx j).val, by
        dsimp only [σ_rootIdx]; rw [dif_pos hj]; exact ((R_fin.orderIsoOfFin rfl).symm _).isLt⟩ : Fin m_roots) = idx_m :=
      Fin.ext (by simp [hidx_eq])
    rw [hval]
    exact congrArg Subtype.val ((R_fin.orderIsoOfFin rfl).apply_symm_apply
      ⟨r_raw j, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩)
  let σ_order : Fin r → Fin n := fun j =>
    if hj : σ_isE j = true then ⟨k_raw j, (hE_spec j hj).2.1⟩ else ⟨0, by omega⟩
  let K_PhiF : ℤ[X] := (monicKronMat Φ_F).charpoly
  have hK_PhiF_bd := monicKronMat_charpoly_bound hΦF_deg hΦF_coeff
  let S_bad : Finset ℤ[X] :=
    {Polynomial.X - 1, Φ_F, K_PhiF.comp (Polynomial.X ^ 2)} ∪
    (Finset.univ.image fun idx : Fin m_roots => roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩) ∪
    ((Finset.univ.filter fun j : Fin r => σ_isE j = true).image fun j =>
      inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j))
  have hS_bad_bd : ∀ f ∈ S_bad,
      f ≠ 0 ∧ f.natDegree ≤ 3 * L ^ 2 + 4 * L ∧
      ∀ k, (f.coeff k).natAbs ≤ 2 ^ kronCharpolyWidthPoly.eval (L + C_W) := by
    have hw_sep := cert_width_le_rootSep' hL_pos
    dsimp only at hw_sep
    intro f hf
    rcases Finset.mem_union.mp hf with hf1 | hf3
    · rcases Finset.mem_union.mp hf1 with hf0 | hf2
      · rcases Finset.mem_insert.mp hf0 with rfl | hf0'
        · refine ⟨Polynomial.X_sub_C_ne_zero 1, ?_, fun k => ?_⟩
          · rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]; nlinarith
          · have h1 : ((Polynomial.X - (1 : ℤ[X])).coeff k).natAbs ≤ 1 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]; split_ifs <;> simp
            exact h1.trans (Nat.one_le_pow _ _ (by decide))
        · rcases Finset.mem_insert.mp hf0' with rfl | hf0''
          · refine ⟨hΦF_ne, hΦF_deg.trans (by nlinarith), fun k =>
              (hΦF_coeff k).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
            unfold kronCharpolyWidthPoly charpolyWidthPoly
            simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; nlinarith
          · rw [Finset.mem_singleton] at hf0''
            subst hf0''
            have hcoeff_eq : ∀ (q : ℤ[X]) m, (q.comp (Polynomial.X ^ 2)).coeff m =
                if m % 2 = 0 then q.coeff (m / 2) else 0 := by
              intro q
              induction q using Polynomial.induction_on' with
              | add f g hf hg =>
                intro m; rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg]
                split_ifs <;> simp
              | monomial d a =>
                intro m
                rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
                  Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
                  Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
                by_cases hm : m % 2 = 0
                · rw [if_pos hm]
                  by_cases hmd : m = 2 * d
                  · rw [if_pos hmd, if_pos (by omega)]
                  · rw [if_neg hmd, if_neg (by omega)]
                · rw [if_neg hm, if_neg (by omega)]
            refine ⟨?_, ?_, fun k => ?_⟩
            · intro hcz
              have h1 := congrArg (fun p : ℤ[X] => p.coeff (2 * K_PhiF.natDegree)) hcz
              rw [hcoeff_eq K_PhiF (2 * K_PhiF.natDegree), if_pos (by omega),
                Nat.mul_div_cancel_left _ (by decide), Polynomial.coeff_zero] at h1
              change K_PhiF.leadingCoeff = 0 at h1
              rw [hK_PhiF_bd.1.leadingCoeff] at h1; exact one_ne_zero h1
            · have hdeg1 : (K_PhiF.comp (Polynomial.X ^ 2)).natDegree ≤ 2 * (n * n) := by
                dsimp only [K_PhiF]
                exact Polynomial.natDegree_comp_le.trans (by
                  rw [Polynomial.natDegree_X_pow]
                  exact (Nat.mul_le_mul_right 2 hK_PhiF_bd.2.1).trans (by rw [mul_comm]))
              have := Nat.mul_le_mul hn_L hn_L; exact hdeg1.trans (by nlinarith)
            · rw [hcoeff_eq K_PhiF k]; split_ifs
              · exact (hK_PhiF_bd.2.2 _).trans (Nat.pow_le_pow_right (by decide)
                  (poly_nat_mono _ (by omega)))
              · simp
      · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hf2
        have hsw := hsys_spec idx
        have hd_pos := hsw.1
        let d_p := roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩
        have hd_ne : d_p ≠ 0 := fun h0 => by
          change Polynomial.aeval (r_sort idx) d_p > 0 at hd_pos
          rw [h0, map_zero] at hd_pos; exact lt_irrefl 0 hd_pos
        refine ⟨hd_ne, hsw.2.2.1.trans (by dsimp only [K_sz_u]; exact hw_sep.1.trans' (by omega)),
          fun k => (hsw.2.2.2.2.1 k).trans (Nat.pow_le_pow_right (by decide)
            (by dsimp only [B_tight_u, B_chain_u, K_sz_u] at *; exact hw_sep.2.1.trans' (by omega)))⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf3
      have hjE : σ_isE j = true := (Finset.mem_filter.mp hj).2
      have hσ := hσ_root_spec j hjE
      let idx : Fin m_roots := ⟨(σ_rootIdx j).val, hσ.1⟩
      have hsw := hsys_spec idx
      have h_idx_eq : (⟨idx.val, idx.isLt.trans_le hm_le⟩ : Fin n) = σ_rootIdx j := Fin.ext rfl
      have h_in_gt := hsw.2.2.2.2.2.2.2.2.2.2 j hjE hσ.2.symm
      have hd_pos := hsw.1
      have hdiff_ne : inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j) ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.aeval (r_sort idx)) h0
        rw [map_sub, map_zero, ← h_idx_eq] at hev
        dsimp only [inPoly_fn] at hev
        linarith
      have hk_le : k_raw j ≤ n := (hE_spec j hjE).2.1.le
      have hdeg_diff : (inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j)).natDegree ≤
          L + (L + K_sz_u * L) := by
        rw [← h_idx_eq]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hsw.2.2.1.trans (by omega)))
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
        split_ifs
        · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hsw.2.2.2.2.2.2.1 l))
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          dsimp only [certChainMat]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (by have := Finset.mem_range.mp hs; omega)
        · simp
      have hbd_diff : ∀ k, ((inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j)).coeff k).natAbs ≤
          2 ^ (L + B_chain_u + B_tight_u + L + 4) := by
        intro k
        rw [← h_idx_eq, Polynomial.coeff_sub]
        refine (Int.natAbs_sub_le _ _).trans ?_
        have h_in_bd : ((inPoly_fn j ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs ≤
            n * ((L + 1) * (2 ^ B_chain * (2 * 2 ^ B_tight_u))) := by
          dsimp only [inPoly_fn]
          rw [sum_coeff]
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ l : Fin n, ((if l.val < d_V then (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                  certChainMat M_mat C_bas d_A (k_raw j) i l) *
                  roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l else 0).coeff k).natAbs
              ≤ ∑ _l : Fin n, (L + 1) * (2 ^ B_chain * (2 * 2 ^ B_tight_u)) := by
                refine Finset.sum_le_sum fun l _ => ?_
                split_ifs
                · rw [Polynomial.coeff_mul]
                  refine (Int.natAbs_sum_le _ _).trans ?_
                  have hfilt : ∀ a, (k_raw j < a) →
                      (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                        certChainMat M_mat C_bas d_A (k_raw j) i l).coeff a = 0 := fun a ha =>
                    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
                      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
                        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
                          fun s hs => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
                            (by have := Finset.mem_range.mp hs; omega))) ha)
                  calc ∑ xy ∈ Finset.antidiagonal k, (((∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                          certChainMat M_mat C_bas d_A (k_raw j) i l).coeff xy.1) *
                          ((roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).coeff xy.2)).natAbs
                      = ∑ xy ∈ (Finset.antidiagonal k).filter (fun xy => xy.1 ≤ L),
                          (((∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                            certChainMat M_mat C_bas d_A (k_raw j) i l).coeff xy.1) *
                            ((roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).coeff xy.2)).natAbs := by
                          rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k) (fun xy => xy.1 ≤ L)]
                          have h0 : ∑ xy ∈ (Finset.antidiagonal k).filter (fun xy => ¬ xy.1 ≤ L),
                              (((∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
                                certChainMat M_mat C_bas d_A (k_raw j) i l).coeff xy.1) *
                                ((roots_w_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩ l).coeff xy.2)).natAbs = 0 :=
                            Finset.sum_eq_zero fun xy hxy => by
                              simp only [hfilt xy.1 (by have := (Finset.mem_filter.mp hxy).2; omega),
                                zero_mul, Int.natAbs_zero]
                          rw [h0, add_zero]
                    _ ≤ ∑ _xy ∈ (Finset.antidiagonal k).filter (fun xy => xy.1 ≤ L),
                          2 ^ B_chain * (2 * 2 ^ B_tight_u) := by
                          refine Finset.sum_le_sum fun xy _ => ?_
                          rw [Int.natAbs_mul]
                          exact Nat.mul_le_mul (hGchain_bd j (k_raw j) hk_le l xy.1)
                            (hsw.2.2.2.2.2.2.2.2.1 l xy.2)
                    _ ≤ (L + 1) * (2 ^ B_chain * (2 * 2 ^ B_tight_u)) := by
                          rw [Finset.sum_const, smul_eq_mul]
                          refine Nat.mul_le_mul_right _ ?_
                          have hmap : ((Finset.antidiagonal k).filter (fun xy => xy.1 ≤ L)).image Prod.fst ⊆
                              Finset.range (L + 1) := by
                            intro a ha; obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp ha
                            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hxy).2)
                          have hinj : Set.InjOn Prod.fst
                              (((Finset.antidiagonal k).filter (fun xy => xy.1 ≤ L) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
                            intro x hx y hy hxy
                            have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
                            have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
                            ext <;> [exact hxy; omega]
                          rw [← Finset.card_image_of_injOn hinj]
                          exact (Finset.card_le_card hmap).trans (by simp)
                · simp
            _ = n * ((L + 1) * (2 ^ B_chain * (2 * 2 ^ B_tight_u))) := by simp
        have hn_2L : n ≤ 2 ^ L := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L)
        have hL1_2L : L + 1 ≤ 2 ^ L := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L))
        have hB_le : B_chain ≤ B_chain_u := by dsimp only [B_chain, B_chain_u]; omega
        have h_in2 : n * ((L + 1) * (2 ^ B_chain * (2 * 2 ^ B_tight_u))) ≤
            2 ^ (2 * L + B_chain_u + B_tight_u + 1) := by
          calc n * ((L + 1) * (2 ^ B_chain * (2 * 2 ^ B_tight_u)))
              ≤ 2 ^ L * (2 ^ L * (2 ^ B_chain_u * (2 * 2 ^ B_tight_u))) :=
                Nat.mul_le_mul hn_2L (Nat.mul_le_mul hL1_2L
                  (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hB_le) le_rfl))
            _ = 2 ^ (2 * L + B_chain_u + B_tight_u + 1) := by
                rw [show (2 : ℕ) * 2 ^ B_tight_u = 2 ^ (B_tight_u + 1) from (pow_succ' 2 _).symm,
                  ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hd_bd2 : ((roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs ≤
            2 ^ (2 * L + B_chain_u + B_tight_u + 1) :=
          (hsw.2.2.2.2.1 k).trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h_sum_2 : ((inPoly_fn j ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs +
            ((roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs ≤
            2 ^ (L + B_chain_u + B_tight_u + L + 4) := by
          have h1 : (2 * L + B_chain_u + B_tight_u + 1) + 1 = 2 * L + B_chain_u + B_tight_u + 2 := by omega
          have h2 : ((inPoly_fn j ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs +
              ((roots_d_poly ⟨idx.val, idx.isLt.trans_le hm_le⟩).coeff k).natAbs ≤
              2 ^ (2 * L + B_chain_u + B_tight_u + 2) := by
            rw [← h1, pow_succ', two_mul]
            exact Nat.add_le_add (h_in_bd.trans h_in2) hd_bd2
          exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
        exact h_sum_2
      exact ⟨hdiff_ne, hdeg_diff.trans (by dsimp only [K_sz_u]; exact hw_sep.1),
        fun k => (hbd_diff k).trans (Nat.pow_le_pow_right (by decide)
          (by dsimp only [B_tight_u, B_chain_u, K_sz_u] at *; exact hw_sep.2.1))⟩
  let E_sep := rootSepExpCertPoly.eval L
  let S_roots : Finset ℝ := S_bad.biUnion fun f => (f.map (algebraMap ℤ ℝ)).roots.toFinset
  have hS_sep : ∀ x y : ℝ, x ∈ S_roots → y ∈ S_roots → x ≠ y →
      (2 : ℝ) ^ (-(E_sep : ℤ)) ≤ |x - y| := by
    intro x y hx hy hne
    obtain ⟨f₁, hf₁, hrx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨f₂, hf₂, hry⟩ := Finset.mem_biUnion.mp hy
    have hb₁ := hS_bad_bd f₁ hf₁
    have hb₂ := hS_bad_bd f₂ hf₂
    have hf₁R : f₁.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
      hb₁.1 (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
    have hf₂R : f₂.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
      hb₂.1 (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf₁R, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hrx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf₂R, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hry
    have hsep := SLC.Routes.ShortA5Bounds.int_poly_root_separation hb₁.1 hb₂.1 hb₁.2.1 hb₂.2.1
      hb₁.2.2 hb₂.2.2 hne hrx hry
    have hw_sep := (cert_width_le_rootSep' hL_pos).2.2
    rw [← Polynomial.eval_add] at hw_sep
    have hE_le : SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
        ((3 * L ^ 2 + 4 * L) + kronCharpolyWidthPoly.eval (L + C_W)) ≤ E_sep := by
      dsimp only [E_sep, rootSepExpCertPoly, C_W]; rw [Polynomial.eval_comp]
      exact poly_nat_mono _ hw_sep
    have hpow_le : (2 : ℝ) ^ (-(E_sep : ℤ)) ≤
        ((2 : ℝ) ^ (SLC.Routes.ShortA5Bounds.rootSepExpPoly.eval
          ((3 * L ^ 2 + 4 * L) + kronCharpolyWidthPoly.eval (L + C_W))))⁻¹ := by
      rw [_root_.zpow_neg, zpow_natCast, inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast Nat.pow_le_pow_right (by decide) hE_le
    exact hpow_le.trans hsep
  have h1_mem : (1 : ℝ) ∈ S_roots := by
    refine Finset.mem_biUnion.mpr ⟨Polynomial.X - 1,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), ?_⟩
    have hne : ((Polynomial.X - (1 : ℤ[X])).map (algebraMap ℤ ℝ)) ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
      exact Polynomial.X_sub_C_ne_zero 1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, map_sub, Polynomial.aeval_X, map_one, sub_self]
  have hr_mem : ∀ idx : Fin m_roots, r_sort idx ∈ S_roots := by
    intro idx
    refine Finset.mem_biUnion.mpr ⟨Φ_F,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hΦF_R_ne, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    have hp := hp_spec idx
    have hev := congrArg (Polynomial.aeval (r_sort idx)) hp.2.2.2.2.2.2.1
    rw [map_mul, hp.2.2.2.2.2.2.2.2, zero_mul] at hev
    exact hev.symm
  have hr_gt1 : ∀ idx : Fin m_roots, 1 < r_sort idx := fun idx => by
    rw [← (hj_rep_spec idx).2]
    exact (hE_spec (j_rep idx) (hj_rep_spec idx).1).1
  have hr_lt_2 : ∀ idx : Fin m_roots, r_sort idx < (2 : ℝ) ^ (C_W + 1) := fun idx =>
    have hCW_pos : 1 ≤ C_W := by
      dsimp only [C_W]; unfold cycFactorWidthPoly charpolyWidthPoly
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; nlinarith
    monic_cauchy_strict_lt hΦF_m hCW_pos hΦF_coeff (by
      have hp := hp_spec idx
      have hev := congrArg (Polynomial.aeval (r_sort idx)) hp.2.2.2.2.2.2.1
      rw [map_mul, hp.2.2.2.2.2.2.2.2, zero_mul] at hev
      exact hev.symm)
  let E_int := if m_roots ≤ 1 then E_sep else E_sep + 1
  have h_pick : ∀ idx : Fin m_roots,
      ∃ (a b : ℚ),
        (1 : ℚ) ≤ a ∧ a < b ∧
        (a : ℝ) < r_sort idx ∧ r_sort idx < (b : ℝ) ∧
        (Decision.encodeRat a).length ≤ rootIntervalWidthPoly.eval L ∧
        (Decision.encodeRat b).length ≤ rootIntervalWidthPoly.eval L ∧
        (∀ x ∈ S_roots, (a : ℝ) ≤ x → x ≤ (b : ℝ) → x = r_sort idx) ∧
        (∀ idx' : Fin m_roots, idx < idx' → (b : ℝ) < (r_sort idx + r_sort idx') / 2) ∧
        (∀ idx0 : Fin m_roots, idx0 < idx → (r_sort idx0 + r_sort idx) / 2 < (a : ℝ)) := by
    intro idx
    let r0 := r_sort idx
    let S_lt := S_roots.filter fun x => x < r0
    have hS_lt_ne : S_lt.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1_mem, hr_gt1 idx⟩⟩
    let α0 := S_lt.max' hS_lt_ne
    have hα0_mem : α0 ∈ S_roots := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_lt_ne)).1
    have hα0_lt : α0 < r0 := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_lt_ne)).2
    have h1_le_α0 : (1 : ℝ) ≤ α0 := Finset.le_max' S_lt 1 (Finset.mem_filter.mpr ⟨h1_mem, hr_gt1 idx⟩)
    let S_gt := S_roots.filter fun x => r0 < x
    let β0 := if hgt : S_gt.Nonempty then min (S_gt.min' hgt) (r0 + 1) else r0 + 1
    have hβ0_gt : r0 < β0 := by
      dsimp only [β0]; split_ifs with hgt
      · exact lt_min (Finset.mem_filter.mp (Finset.min'_mem S_gt hgt)).2 (by linarith)
      · linarith
    let α_use := if m_roots ≤ 1 then α0 else (α0 + r0) / 2
    let β_use := if m_roots ≤ 1 then β0 else (r0 + β0) / 2
    have hgap_a : (2 : ℝ) ^ (-(E_int : ℤ)) ≤ r0 - α_use := by
      have hsep0 : (2 : ℝ) ^ (-(E_sep : ℤ)) ≤ r0 - α0 := by
        have := hS_sep r0 α0 (hr_mem idx) hα0_mem hα0_lt.ne'
        rwa [abs_of_pos (sub_pos.mpr hα0_lt)] at this
      dsimp only [E_int, α_use]; split_ifs
      · exact hsep0
      · rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), _root_.zpow_neg_one]
        linarith
    have hgap_b : (2 : ℝ) ^ (-(E_int : ℤ)) ≤ β_use - r0 := by
      have hsep0 : (2 : ℝ) ^ (-(E_sep : ℤ)) ≤ β0 - r0 := by
        have h_one : (2 : ℝ) ^ (-(E_sep : ℤ)) ≤ 1 := by
          rw [_root_.zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        dsimp only [β0]; split_ifs with hgt
        · have hmin := Finset.min'_mem S_gt hgt
          have hsep_min := hS_sep (S_gt.min' hgt) r0 (Finset.mem_filter.mp hmin).1 (hr_mem idx)
            (Finset.mem_filter.mp hmin).2.ne'
          rw [abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hmin).2)] at hsep_min
          rcases min_cases (S_gt.min' hgt) (r0 + 1) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; linarith
          · rw [hm]; linarith
        · linarith
      dsimp only [E_int, β_use]; split_ifs
      · exact hsep0
      · rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), _root_.zpow_neg_one]
        linarith
    have hα_use_nn : 0 ≤ α_use := by dsimp only [α_use]; split_ifs <;> linarith [hr_gt1 idx]
    have hα_use_lt : α_use < r0 := by dsimp only [α_use]; split_ifs <;> linarith
    have hα_use_bd : α_use < (2 : ℝ) ^ (C_W + 1) := hα_use_lt.trans (hr_lt_2 idx)
    have qa := SLC.Routes.ShortA5Bounds.exists_short_dyadics_in_interval 1 E_int (C_W + 1)
      hα_use_nn hα_use_lt hgap_a hα_use_bd
    have qb := SLC.Routes.ShortA5Bounds.exists_short_dyadics_in_interval 1 E_int (C_W + 1)
      (by linarith [hr_gt1 idx] : 0 ≤ r0) (by dsimp [β_use]; split_ifs <;> linarith)
      hgap_b (hr_lt_2 idx)
    let a := Classical.choose qa ⟨0, Nat.zero_lt_one⟩
    let b := Classical.choose qb ⟨0, Nat.zero_lt_one⟩
    have ha_sp := (Classical.choose_spec qa).2.1 ⟨0, Nat.zero_lt_one⟩
    have hb_sp := (Classical.choose_spec qb).2.1 ⟨0, Nat.zero_lt_one⟩
    have ha_len := (Classical.choose_spec qa).2.2 ⟨0, Nat.zero_lt_one⟩
    have hb_len := (Classical.choose_spec qb).2.2 ⟨0, Nat.zero_lt_one⟩
    have h_E_bd : C_W + 1 + E_int + 1 ≤ C_W + 1 + E_sep + L := by
      dsimp only [E_int]; split_ifs with hm1
      · omega
      · have : 2 ≤ m_roots := Nat.lt_of_not_le hm1
        have : m_roots ≤ L := hm_le.trans hn_L
        omega
    have h_rw_mono : SLC.Routes.ShortA5Bounds.dyadicWitnessPoly.eval (C_W + 1 + E_int + 1) ≤
        rootIntervalWidthPoly.eval L := by
      dsimp only [rootIntervalWidthPoly]; rw [Polynomial.eval_comp]
      exact poly_nat_mono _ (by simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; exact h_E_bd)
    have h1_a : (1 : ℚ) ≤ a := by
      have h1R : (1 : ℝ) < (a : ℝ) := by
        have : (1 : ℝ) ≤ α_use := by dsimp only [α_use]; split_ifs <;> linarith
        exact lt_of_le_of_lt this ha_sp.1
      exact_mod_cast h1R.le
    have hab_q : a < b := by exact_mod_cast (ha_sp.2.trans hb_sp.1)
    have h_no_other : ∀ x ∈ S_roots, (a : ℝ) ≤ x → x ≤ (b : ℝ) → x = r0 := by
      intro x hx hax hxb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_α0 : x ≤ α0 := Finset.le_max' S_lt x (Finset.mem_filter.mpr ⟨hx, hlt⟩)
        have hα0_le_u : α0 ≤ α_use := by dsimp only [α_use]; split_ifs <;> linarith
        linarith [ha_sp.1]
      · have hgt_ne : S_gt.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩⟩
        have hmin_le : S_gt.min' hgt_ne ≤ x := Finset.min'_le S_gt x (Finset.mem_filter.mpr ⟨hx, hgt⟩)
        have hβ0_eq : β0 ≤ S_gt.min' hgt_ne := by
          dsimp only [β0]; rw [dif_pos hgt_ne]; exact min_le_left _ _
        have hβ_le : β_use ≤ β0 := by dsimp only [β_use]; split_ifs <;> linarith
        linarith [hb_sp.2]
    refine ⟨a, b, h1_a, hab_q, ha_sp.2, hb_sp.1, ha_len.trans h_rw_mono, hb_len.trans h_rw_mono,
      h_no_other, ?_, ?_⟩
    · intro idx' hlt'
      have hm_gt : ¬ m_roots ≤ 1 := by omega
      have hgt_ne : S_gt.Nonempty := ⟨r_sort idx', Finset.mem_filter.mpr ⟨hr_mem idx', r_sort.lt_iff_lt.mpr hlt'⟩⟩
      have hmin_le : S_gt.min' hgt_ne ≤ r_sort idx' :=
        Finset.min'_le S_gt (r_sort idx') (Finset.mem_filter.mpr ⟨hr_mem idx', r_sort.lt_iff_lt.mpr hlt'⟩)
      have hβ0_le : β0 ≤ r_sort idx' := by
        dsimp only [β0]; rw [dif_pos hgt_ne]; exact (min_le_left _ _).trans hmin_le
      have hβ_eq : β_use = (r0 + β0) / 2 := if_neg hm_gt
      linarith [hb_sp.2]
    · intro idx0 hlt0
      have hm_gt : ¬ m_roots ≤ 1 := by omega
      have hle_α0 : r_sort idx0 ≤ α0 :=
        Finset.le_max' S_lt (r_sort idx0) (Finset.mem_filter.mpr ⟨hr_mem idx0, r_sort.lt_iff_lt.mpr hlt0⟩)
      have hα_eq : α_use = (α0 + r0) / 2 := if_neg hm_gt
      linarith [ha_sp.1]
  let roots_a : Fin n → ℚ := fun idx =>
    if h : idx.val < m_roots then Classical.choose (h_pick ⟨idx.val, h⟩) else 1
  let roots_b : Fin n → ℚ := fun idx =>
    if h : idx.val < m_roots then Classical.choose (Classical.choose_spec (h_pick ⟨idx.val, h⟩)) else 2
  have hpick_spec : ∀ idx : Fin m_roots,
      let a := roots_a ⟨idx.val, idx.isLt.trans_le hm_le⟩
      let b := roots_b ⟨idx.val, idx.isLt.trans_le hm_le⟩
      (1 : ℚ) ≤ a ∧ a < b ∧ (a : ℝ) < r_sort idx ∧ r_sort idx < (b : ℝ) ∧
      (Decision.encodeRat a).length ≤ rootIntervalWidthPoly.eval L ∧
      (Decision.encodeRat b).length ≤ rootIntervalWidthPoly.eval L ∧
      (∀ x ∈ S_roots, (a : ℝ) ≤ x → x ≤ (b : ℝ) → x = r_sort idx) ∧
      (∀ idx' : Fin m_roots, idx < idx' → (b : ℝ) < (r_sort idx + r_sort idx') / 2) ∧
      (∀ idx0 : Fin m_roots, idx0 < idx → (r_sort idx0 + r_sort idx) / 2 < (a : ℝ)) := by
    intro idx
    simpa only [roots_a, roots_b, dif_pos idx.isLt] using Classical.choose_spec (Classical.choose_spec (h_pick idx))
  let r_sort_ext : Fin n → ℝ := fun idx =>
    if h : idx.val < m_roots then r_sort ⟨idx.val, h⟩ else 2
  refine ⟨m_roots, r_sort_ext, roots_p, roots_q, roots_a, roots_b, roots_w_poly, roots_d_poly,
    σ_rootIdx, σ_order, hm_le, ?_, ?_⟩
  · intro idx hidx
    let idx_m : Fin m_roots := ⟨idx.val, hidx⟩
    have hp := hp_spec idx_m
    have hpk := hpick_spec idx_m
    have hsw := hsys_spec idx_m
    have hr_eq : r_sort_ext idx = r_sort idx_m := dif_pos hidx
    have hidx_eq : (⟨idx_m.val, idx_m.isLt.trans_le hm_le⟩ : Fin n) = idx := Fin.ext rfl
    rw [hidx_eq] at hpk
    have h_no_p : ∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
        Polynomial.aeval x (roots_p idx) = 0 → x = r_sort_ext idx := by
      intro x hax hxb hx0
      rw [hr_eq]; refine hpk.2.2.2.2.2.2.1 x ?_ hax hxb
      refine Finset.mem_biUnion.mpr ⟨Φ_F,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hΦF_R_ne, Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      have hev := congrArg (Polynomial.aeval x) hp.2.2.2.2.2.2.1
      rw [map_mul, hx0, zero_mul] at hev; exact hev.symm
    have hd_no0 : ∀ z : ℝ, (roots_a idx : ℝ) ≤ z → z ≤ (roots_b idx : ℝ) →
        Polynomial.aeval z (roots_d_poly idx) ≠ 0 := by
      intro z haz hzb hz0
      have hz_mem : z ∈ S_roots := by
        refine Finset.mem_biUnion.mpr ⟨roots_d_poly idx,
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx_m))), ?_⟩
        have hd_ne : roots_d_poly idx ≠ 0 := fun h0 => by
          have := hsw.1; change Polynomial.aeval (r_sort idx_m) (roots_d_poly idx) > 0 at this
          rw [h0, map_zero] at this; exact lt_irrefl 0 this
        have hdR_ne : (roots_d_poly idx).map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
          hd_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdR_ne, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hz0
      have hzr := hpk.2.2.2.2.2.2.1 z hz_mem haz hzb
      rw [hzr] at hz0; have := hsw.1; change Polynomial.aeval (r_sort idx_m) (roots_d_poly idx) > 0 at this; linarith
    have h_kron_no : ∀ y : ℝ, (roots_a idx : ℝ) ^ 2 ≤ y → y ≤ (roots_b idx : ℝ) ^ 2 →
        y ≠ r_sort_ext idx ^ 2 → Polynomial.aeval y ((monicKronMat Φ_F).charpoly) ≠ 0 := by
      intro y hay hyb hne hy0
      have hy_pos : 0 ≤ y := le_trans (sq_nonneg _) hay
      let sq_y := Real.sqrt y
      have hsq_sq : sq_y ^ 2 = y := Real.sq_sqrt hy_pos
      have ha_nn : (0 : ℝ) ≤ (roots_a idx : ℝ) := by
        have h1R : (1 : ℝ) ≤ (roots_a idx : ℝ) := by exact_mod_cast hpk.1
        linarith
      have hsq_a : (roots_a idx : ℝ) ≤ sq_y := Real.le_sqrt_of_sq_le hay
      have hsq_b : sq_y ≤ (roots_b idx : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨le_trans ha_nn (by exact_mod_cast hpk.2.1.le), hyb⟩
      have hsq_mem : sq_y ∈ S_roots := by
        refine Finset.mem_biUnion.mpr ⟨K_PhiF.comp (Polynomial.X ^ 2),
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), ?_⟩
        have hc_ne : (K_PhiF.comp (Polynomial.X ^ 2)).map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
          (hS_bad_bd _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))).1
            (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hc_ne, Polynomial.IsRoot, Polynomial.eval_map,
          ← Polynomial.aeval_def, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hsq_sq]
        exact hy0
      have hzr := hpk.2.2.2.2.2.2.1 sq_y hsq_mem hsq_a hsq_b
      rw [← hsq_sq, hzr, hr_eq] at hne; exact hne rfl
    refine ⟨?_, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, ?_, ?_, hpk.1, hpk.2.1, hr_eq ▸ hpk.2.2.1, hr_eq ▸ hpk.2.2.2.1,
      hpk.2.2.2.2.1, hpk.2.2.2.2.2.1, h_no_p, hsw.2.1, hsw.2.2.2.1, by rw [hr_eq]; exact hsw.1, hd_no0,
      fun l => ⟨hsw.2.2.2.2.2.1 l, hsw.2.2.2.2.2.2.2.1 l⟩,
      fun i => by rw [hr_eq]; exact hsw.2.2.2.2.2.2.2.2.2.1 i, h_kron_no⟩
    · intro hnxt hnxt_m
      let nxt_m : Fin m_roots := ⟨idx.val + 1, hnxt_m⟩
      have h1 := hpk.2.2.2.2.2.2.2.1 nxt_m (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have h2 := (hpick_spec nxt_m).2.2.2.2.2.2.2.2 idx_m (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      rw [show (⟨nxt_m.val, nxt_m.isLt.trans_le hm_le⟩ : Fin n) = ⟨idx.val + 1, hnxt⟩ from Fin.ext rfl] at h2
      exact_mod_cast (by linarith : (roots_b idx : ℝ) < (roots_a ⟨idx.val + 1, hnxt⟩ : ℝ))
    · rw [hr_eq]; exact (hj_rep_spec idx_m).2 ▸ (hE_spec (j_rep idx_m) (hj_rep_spec idx_m).1).1
    · rw [hr_eq]; exact hp.2.2.2.2.2.2.2.2
  · intro j hjE
    have hσ := hσ_root_spec j hjE
    let idx := σ_rootIdx j
    let idx_m : Fin m_roots := ⟨idx.val, hσ.1⟩
    have hsw := hsys_spec idx_m
    have hpk := hpick_spec idx_m
    have hidx_eq : (⟨idx_m.val, idx_m.isLt.trans_le hm_le⟩ : Fin n) = idx := Fin.ext rfl
    rw [hidx_eq] at hpk
    have hord_eq : (σ_order j).val = k_raw j := by dsimp only [σ_order]; rw [dif_pos hjE]
    have hr_eq : r_raw j = r_sort_ext idx := by dsimp only [r_sort_ext, idx]; rw [dif_pos hσ.1]; exact hσ.2.symm
    have h_diff_eq : (∑ l : Fin n, if l.val < d_V then (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) *
            certChainMat M_mat C_bas d_A (σ_order j).val i l) * roots_w_poly idx l else 0) - roots_d_poly idx =
        inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j) := by rw [hord_eq]
    have hpos_r : 0 < Polynomial.aeval (r_sort_ext idx) (inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j)) := by
      have hgt := hsw.2.2.2.2.2.2.2.2.2.2 j hjE hσ.2.symm
      dsimp only [r_sort_ext]; rw [dif_pos hσ.1, map_sub]
      change 0 < Polynomial.aeval (r_sort idx_m) (inPoly_fn j idx) - Polynomial.aeval (r_sort idx_m) (roots_d_poly idx)
      rw [← hidx_eq]; dsimp only [inPoly_fn]; linarith [hsw.1]
    have hno0 : ∀ x : ℝ, (roots_a idx : ℝ) ≤ x → x ≤ (roots_b idx : ℝ) →
        Polynomial.aeval x (inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j)) ≠ 0 := by
      intro x hax hxb hx0
      have hmem_bad : inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j) ∈ S_bad :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjE⟩))
      have hne_diff : (inPoly_fn j (σ_rootIdx j) - roots_d_poly (σ_rootIdx j)).map (algebraMap ℤ ℝ) ≠ 0 :=
        fun h0 => (hS_bad_bd _ hmem_bad).1
          (Polynomial.map_injective (algebraMap ℤ ℝ) Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
      have hx_mem : x ∈ S_roots := Finset.mem_biUnion.mpr ⟨_, hmem_bad, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_diff, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hx0⟩
      have hxr := hpk.2.2.2.2.2.2.1 x hx_mem hax hxb
      have hr_m : r_sort_ext idx = r_sort idx_m := dif_pos hσ.1
      rw [hxr, ← hr_m] at hx0; linarith
    refine ⟨hn_pos, hσ.1, hord_eq, hr_eq, ?_, ?_⟩
    · rw [h_diff_eq]; exact hpos_r
    · intro x hax hxb; rw [h_diff_eq]; exact hno0 x hax hxb

end Prop68Completeness3
end SLC.Unconditional.VerifiersB
end

