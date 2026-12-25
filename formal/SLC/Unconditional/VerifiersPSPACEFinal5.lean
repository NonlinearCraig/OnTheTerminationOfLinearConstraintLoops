import SLC.Unconditional.VerifiersPSPACEFinal4d

/-! # Unconditional `PSPACE` Verifiers: CRT, Polynomial/Matrix Ops, and Sturm Checkers (`VerifiersPSPACEFinal5`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels

/-! ## Section 1: Elementary CRT Zero-Test (`lcm(1..2m+1) ≥ 4^m`) -/

section CRTZeroTest

private def altBinomSum (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k * (n.choose k : ℚ)) / ((m + k + 1 : ℕ) : ℚ)

private lemma altBinomSum_succ (m n : ℕ) :
    altBinomSum m (n + 1) = altBinomSum m n - altBinomSum (m + 1) n := by
  unfold altBinomSum
  rw [Finset.sum_range_succ', Nat.choose_zero_right]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ)) / ((m + (k + 1) + 1 : ℕ) : ℚ) =
      ((-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ)) / ((m + (k + 1) + 1 : ℕ) : ℚ) -
      ((-1 : ℚ) ^ k * (n.choose k : ℚ)) / (((m + 1) + k + 1 : ℕ) : ℚ) := by
    intro k _
    rw [Nat.choose_succ_succ n k, Nat.cast_add, pow_succ']
    have hden : ((m + (k + 1) + 1 : ℕ) : ℚ) = (((m + 1) + k + 1 : ℕ) : ℚ) := by
      congr 1; omega
    rw [hden]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ)) / ((m + (k + 1) + 1 : ℕ) : ℚ) +
      ((-1 : ℚ) ^ 0 * (1 : ℚ)) / ((m + 0 + 1 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k * (n.choose k : ℚ)) / ((m + k + 1 : ℕ) : ℚ) := by
    have h0 : ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ)) / ((m + (k + 1) + 1 : ℕ) : ℚ) =
        ∑ k ∈ Finset.range n,
          ((-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ)) / ((m + (k + 1) + 1 : ℕ) : ℚ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [h0]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (n.choose k : ℚ)) / ((m + k + 1 : ℕ) : ℚ) =
        (∑ k ∈ Finset.range n,
          ((-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ)) / ((m + (k + 1) + 1 : ℕ) : ℚ)) +
        ((-1 : ℚ) ^ 0 * (1 : ℚ)) / ((m + 0 + 1 : ℕ) : ℚ) := by
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_right]
    linarith [hsum]
  linarith

private lemma altBinomSum_eq (m n : ℕ) :
    altBinomSum m n = ((m.factorial * n.factorial : ℕ) : ℚ) / (((m + n + 1).factorial : ℕ) : ℚ) := by
  induction n generalizing m with
  | zero =>
    unfold altBinomSum
    simp [Nat.factorial_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  | succ n ih =>
    rw [altBinomSum_succ, ih m, ih (m + 1)]
    have hden1 : (0 : ℚ) < ((m + n + 1).factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hden2 : (0 : ℚ) < ((m + (n + 1) + 1).factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac1 : ((m + 1 + n + 1).factorial : ℕ) = (m + (n + 1) + 1).factorial := by
      congr 1; omega
    have hfac2 : (m + (n + 1) + 1).factorial = (m + n + 2) * (m + n + 1).factorial := by
      rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, Nat.factorial_succ,
        show m + n + 1 + 1 = m + n + 2 by omega]
    have hm1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have hn1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    rw [hfac1, hfac2, hm1, hn1]
    push_cast
    field_simp [hden1.ne', hden2.ne']
    ring

lemma four_pow_le_lcm_Icc (n : ℕ) :
    4 ^ n ≤ (Finset.Icc 1 (2 * n + 1)).lcm id := by
  let L : ℕ := (Finset.Icc 1 (2 * n + 1)).lcm id
  have hL_pos : 0 < L := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hlcm := Finset.lcm_eq_zero_iff.mp h0
    rcases hlcm with ⟨k, hk, hk0⟩
    rw [Finset.mem_Icc] at hk
    change k = 0 at hk0
    omega
  let S_int : ℤ := ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((L / (n + k + 1) : ℕ) : ℤ)
  have hS_eq : (S_int : ℚ) = (L : ℚ) * altBinomSum n n := by
    dsimp only [S_int, altBinomSum]
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_mem : n + k + 1 ∈ Finset.Icc 1 (2 * n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdvd : (n + k + 1) ∣ L := Finset.dvd_lcm hk_mem
    have hmul : (n + k + 1) * (L / (n + k + 1)) = L := Nat.mul_div_cancel' hdvd
    have hden_ne : ((n + k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hmul_q : ((n + k + 1 : ℕ) : ℚ) * ((L / (n + k + 1) : ℕ) : ℚ) = (L : ℚ) := by exact_mod_cast hmul
    have hcancel : (L : ℚ) / ((n + k + 1 : ℕ) : ℚ) = ((L / (n + k + 1) : ℕ) : ℚ) := by
      rw [div_eq_iff hden_ne, mul_comm, hmul_q]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_natCast, ← hcancel, mul_div_assoc']
    ring
  have hS_pos : (0 : ℚ) < (S_int : ℚ) := by
    rw [hS_eq, altBinomSum_eq]
    have h1 : (0 : ℚ) < L := Nat.cast_pos.mpr hL_pos
    have h2 : (0 : ℚ) < ((n.factorial * n.factorial : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n)
    have h3 : (0 : ℚ) < (((n + n + 1).factorial : ℕ) : ℚ) := by
      exact_mod_cast Nat.factorial_pos (n + n + 1)
    positivity
  have hS_ge1 : (1 : ℤ) ≤ S_int := Int.lt_iff_add_one_le.mp (by exact_mod_cast hS_pos)
  have hS_ge1_q : (1 : ℚ) ≤ (L : ℚ) * altBinomSum n n := by
    rw [← hS_eq]; exact_mod_cast hS_ge1
  have h_prod : ((2 * n + 1) * (2 * n).choose n : ℕ) * (n.factorial * n.factorial) = (n + n + 1).factorial := by
    have hc' := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc'
    have hc : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
      simpa [mul_assoc] using hc'
    rw [show n + n + 1 = 2 * n + 1 by omega, Nat.factorial_succ, mul_assoc, hc]
  have hL_ge : (2 * n + 1) * (2 * n).choose n ≤ L := by
    have hq : (1 : ℚ) ≤ (L : ℚ) / (((2 * n + 1) * (2 * n).choose n : ℕ) : ℚ) := by
      refine hS_ge1_q.trans_eq ?_
      rw [altBinomSum_eq]
      have hden1 : (0 : ℚ) < (((n + n + 1).factorial : ℕ) : ℚ) := by
        exact_mod_cast Nat.factorial_pos _
      have hden2 : (0 : ℚ) < (((2 * n + 1) * (2 * n).choose n : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
      have hp_q : (((2 * n + 1) * (2 * n).choose n : ℕ) : ℚ) * ((n.factorial * n.factorial : ℕ) : ℚ) =
          (((n + n + 1).factorial : ℕ) : ℚ) := by exact_mod_cast h_prod
      rw [← hp_q]
      field_simp [hden2.ne']
    have hpos_d : (0 : ℚ) < (((2 * n + 1) * (2 * n).choose n : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    exact_mod_cast (one_le_div hpos_d).mp hq
  have h4_le : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
    have hsum : 4 ^ n = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := by
      rw [Nat.sum_range_choose (2 * n), show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 n]
    rw [hsum]
    calc ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k
        ≤ ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
          refine Finset.sum_le_sum fun k _ => ?_
          simpa [Nat.mul_div_cancel_left n (by decide : 0 < 2)] using Nat.choose_le_middle k (2 * n)
      _ = (2 * n + 1) * (2 * n).choose n := by simp
  exact h4_le.trans hL_ge

lemma int_eq_zero_iff_dvd_lt {z : ℤ} {m : ℕ} (hz : z.natAbs < 4 ^ m) :
    z = 0 ↔ ∀ d : ℕ, d < 2 * m + 1 → ((d + 1 : ℕ) : ℤ) ∣ z := by
  constructor
  · rintro rfl _ _; exact dvd_zero _
  · intro hdvd
    by_contra hnz
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hnz
    have hlcm_dvd : (Finset.Icc 1 (2 * m + 1)).lcm id ∣ z.natAbs := by
      refine Finset.lcm_dvd fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hd := hdvd (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at hd
      exact Int.ofNat_dvd_left.mp hd
    have hle := Nat.le_of_dvd hpos hlcm_dvd
    have h4 := four_pow_le_lcm_Icc m
    omega

end CRTZeroTest

/-! ## Section 2: Integer Sums, `encodeIntPoly` Ops, and Matrix Helpers -/

section PolyAndMatrixOps

lemma natAbs_lt_two_pow_length_encodeInt (z : ℤ) :
    z.natAbs < 2 ^ (encodeInt z).length :=
  Decision.natAbs_lt_two_pow_encodeInt z

lemma natAbs_le_two_pow_length_encodeInt (z : ℤ) :
    z.natAbs ≤ 2 ^ (encodeInt z).length :=
  (natAbs_lt_two_pow_length_encodeInt z).le

private lemma length_encodeInt_of_mem_encodeList {z : ℤ} {xs : List ℤ} (hz : z ∈ xs) :
    (encodeInt z).length ≤ (encodeList encodeInt xs).length := by
  induction xs with
  | nil => cases hz
  | cons y ys ih =>
    simp only [List.mem_cons] at hz
    simp only [encodeList_cons, length_pair]
    rcases hz with rfl | hmem
    · omega
    · have := ih hmem; omega

private lemma length_le_encodeList_int (xs : List ℤ) :
    xs.length ≤ (encodeList encodeInt xs).length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, encodeList_cons, length_pair]
    omega

/-- Sum of an encoded list of integers `encodeList encodeInt xs`. -/
def intListSumWord (wxs : Word) : Word :=
  listFoldlGuarded isValidIntWord (fun _ => encodeInt 0)
    (fun p => intAddWord (fst p) (sndWord p)) id wxs

theorem intListSumWord_encodeList (xs : List ℤ) :
    intListSumWord (encodeList encodeInt xs) = encodeInt xs.sum := by
  unfold intListSumWord
  rw [encodeList_eq_encodeList_id, listFoldlGuarded_encodeList _ _ _ _ _ _ rfl
    (fun e he => by
      simp only [List.mem_map] at he
      rcases he with ⟨z, _, rfl⟩
      exact (isValidIntWord_eq_true_iff _).mpr (by simp))]
  rw [List.foldl_map]
  suffices h : ∀ (zs : List ℤ) (acc : ℤ),
      zs.foldl (fun a z => intAddWord a (encodeInt z)) (encodeInt acc) =
        encodeInt (acc + zs.sum) by
    simpa using h xs 0
  intro zs
  induction zs with
  | nil => intro acc; simp
  | cons z zs ih =>
    intro acc
    simp only [List.foldl_cons, intAddWord_encodeInt, List.sum_cons]
    rw [ih (acc + z), add_assoc]

theorem polyTime_intListSum (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => intListSumWord (f x)) := by
  obtain ⟨cF, kF, hbF⟩ := tmpoly_length_bound hf
  let Bacc : ℕ → ℕ := fun m => 4 * _root_.Complexity.powerBound cF kF m + 20
  have hB : TMPolyBound Bacc :=
    polyBound_addConst (polyBound_constMul 4 (polyBound_power cF kF)) 20
  have hlen : ∀ x (ws : List Word), f x = encodeList id ws →
      (∀ e ∈ ws, (!(isValidIntWord e).isEmpty) = true) →
      ∀ k ≤ ws.length,
        ((ws.take k).foldl (fun a e => intAddWord (fst (pair a e)) (sndWord (pair a e))) (encodeInt 0)).length ≤ Bacc x.length := by
    intro x ws hfx hmem k hk
    simp only [fst_pair, sndWord_pair]
    have hdec : ∀ u ∈ ws, ∃ z : ℤ, u = encodeInt z := fun u hu => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff u).mp (hmem u hu))
      exact ⟨z, (decodeInt_eq_some_iff u z).mp hz⟩
    choose fn hfn using fun (i : Fin ws.length) => hdec ws[i.val] (List.getElem_mem _)
    let zs : List ℤ := List.ofFn fn
    have hws_eq : ws = zs.map encodeInt := by
      apply List.ext_getElem
      · simp [zs]
      · intro i hi1 hi2
        simp only [zs, List.getElem_map, List.getElem_ofFn]
        exact hfn ⟨i, hi1⟩
    rw [hws_eq] at hfx
    rw [← encodeList_eq_encodeList_id] at hfx
    have hfx_len : (encodeList encodeInt zs).length ≤ _root_.Complexity.powerBound cF kF x.length := by
      rw [← hfx]; exact hbF x
    have htake : (ws.take k).foldl (fun a e => intAddWord a e) (encodeInt 0) =
        encodeInt (zs.take k).sum := by
      rw [hws_eq, ← List.map_take, List.foldl_map]
      suffices hs : ∀ (ts : List ℤ) (acc : ℤ),
          ts.foldl (fun a z => intAddWord a (encodeInt z)) (encodeInt acc) =
            encodeInt (acc + ts.sum) by
        simpa using hs (zs.take k) 0
      intro ts
      induction ts with
      | nil => intro acc; simp
      | cons z ts ih => intro acc; simp only [List.foldl_cons, intAddWord_encodeInt, List.sum_cons]; rw [ih, add_assoc]
    rw [htake]
    let M := (encodeList encodeInt zs).length
    have hsum_bd : (zs.take k).sum.natAbs ≤ M * 2 ^ M := by
      have hz_bd : ∀ z ∈ zs.take k, z.natAbs ≤ 2 ^ M := fun z hz => by
        have hz_in : z ∈ zs := List.mem_of_mem_take hz
        have hl := length_encodeInt_of_mem_encodeList hz_in
        exact (natAbs_le_two_pow_length_encodeInt z).trans (Nat.pow_le_pow_right (by decide) hl)
      suffices hind : ∀ ts : List ℤ, (∀ z ∈ ts, z.natAbs ≤ 2 ^ M) → ts.sum.natAbs ≤ ts.length * 2 ^ M by
        refine (hind (zs.take k) hz_bd).trans (Nat.mul_le_mul_right _ ?_)
        have hlt : (zs.take k).length ≤ zs.length := by simp
        exact hlt.trans (length_le_encodeList_int zs)
      intro ts hts
      induction ts with
      | nil => simp
      | cons z ts iht =>
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := Int.natAbs_add_le z ts.sum
        have h2 := hts z (by simp)
        have h3 := iht (fun u hu => hts u (by simp [hu]))
        omega
    have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
    have hsum_lt : (zs.take k).sum.natAbs < 2 ^ (2 * M) := by
      refine hsum_bd.trans_lt ?_
      have hmul := Nat.mul_lt_mul_of_pos_right hM_lt (by positivity : 0 < 2 ^ M)
      simpa [← pow_add, show M + M = 2 * M by omega] using hmul
    have hlen_enc : (encodeInt (zs.take k).sum).length ≤ 2 * M + 2 :=
      Decision.length_encodeInt_le_of_lt hsum_lt
    dsimp only [Bacc, M] at hfx_len ⊢
    omega
  exact polyTime_listFoldlGuarded kit (polyTime_isValidInt kit kit.id) (kit.const (encodeInt 0))
    (polyTime_intAdd kit kit.fst kit.snd) hf hB hlen

/-- Integer power `z ^ e` where `wu = unary e` and `wz = encodeInt z`. -/
def intPowWord (wu wz : Word) : Word :=
  fst (ratPowWord wu (pair wz [true]))

theorem intPowWord_encodeInt (e : ℕ) (z : ℤ) :
    intPowWord (unary e) (encodeInt z) = encodeInt (z ^ e) := by
  unfold intPowWord
  have hq : pair (encodeInt z) [true] = encodeRat (z : ℚ) := by
    simp [encodeRat, encodeNat, natToBits]
  rw [hq, ratPowWord_encodeRat e (z : ℚ)]
  have hp : ((z : ℚ) ^ e) = ((z ^ e : ℤ) : ℚ) := by push_cast; rfl
  rw [hp]
  simp [encodeRat, encodeNat, natToBits, fst_pair]

theorem polyTime_intPow (kit : PolyTimeKit) {fu fz : Word → Word}
    (hu : TMPolyTime fu) (hz : TMPolyTime fz) :
    TMPolyTime (fun x => intPowWord (fu x) (fz x)) :=
  kit.comp kit.fst (polyTime_ratPow kit hu (kit.pair_fun hz (kit.const [true])))

/-- Check `p = 0` on `wp = encodeIntPoly D p` (`p.natDegree ≤ D`). -/
def intPolyIsZeroWord (wp : Word) : Word :=
  if wp == ofFnUnaryWord (fun _ => encodeInt 0) (listLengthUnaryWord wp) then [true] else []

theorem intPolyIsZeroWord_encodeIntPoly {D : ℕ} (p : ℤ[X]) (hp : p.natDegree ≤ D) :
    (!(intPolyIsZeroWord (Decision.encodeIntPoly D p)).isEmpty) = true ↔ p = 0 := by
  unfold intPolyIsZeroWord Decision.encodeIntPoly
  rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn,
    ofFnUnaryWord, ofFnUnaryWithWord_eq]
  have hz : encodeList id ((List.finRange (D + 1)).map fun _ : Fin (D + 1) => encodeInt 0) =
      encodeList id (List.ofFn fun _ : Fin (D + 1) => encodeInt 0) := by
    rw [List.ofFn_eq_map]
  rw [hz, not_isEmpty_ite_bool, beq_iff_eq]
  constructor
  · intro heq
    have hinj' := congrArg (decodeList some) heq
    rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
      decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj'
    have hinj := Option.some.inj hinj'
    ext k
    by_cases hk : k < D + 1
    · have hk1 : k < (List.map encodeInt (List.ofFn fun j : Fin (D + 1) => p.coeff j.val)).length := by
        rw [List.length_map, List.length_ofFn]; exact hk
      have hk2 : k < (List.ofFn fun _ : Fin (D + 1) => encodeInt 0).length := by
        rw [List.length_ofFn]; exact hk
      have hg := congrArg (fun l : List Word => l[k]?) hinj
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
        List.getElem_map, List.getElem_ofFn, List.getElem_ofFn, Option.some.injEq] at hg
      exact encodeInt_injective hg
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro rfl
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp

theorem polyTime_intPolyIsZero (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyIsZeroWord (fp x)) := by
  have hz := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) (polyTime_listLengthUnary kit hp)
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq hp hz) (kit.const [true]) (kit.const []))
  unfold intPolyIsZeroWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private def intPolyDegStepWord (s : Word) : Word :=
  let acc := fst s
  let c := sndWord s
  let cur := fst acc
  let best := sndWord acc
  if c == encodeInt 0 then pair (true :: cur) best else pair (true :: cur) cur

/-- Compute `unary p.natDegree` from `wp = encodeIntPoly D p` (`p.natDegree ≤ D`). -/
def intPolyDegUnaryWord (wp : Word) : Word :=
  sndWord (listFoldlGuarded isValidIntWord (fun _ => pair [] []) intPolyDegStepWord id wp)

theorem intPolyDegUnaryWord_encodeIntPoly {D : ℕ} (p : ℤ[X]) (hp : p.natDegree ≤ D) :
    intPolyDegUnaryWord (Decision.encodeIntPoly D p) = unary p.natDegree := by
  unfold intPolyDegUnaryWord Decision.encodeIntPoly
  rw [encodeList_eq_encodeList_id, listFoldlGuarded_encodeList _ _ _ _ _ _ rfl
    (fun e he => by
      simp only [List.mem_map] at he
      rcases he with ⟨z, _, rfl⟩
      exact (isValidIntWord_eq_true_iff _).mpr (by simp))]
  rw [List.foldl_map]
  let stepF : Word → ℤ → Word := fun acc c =>
    let cur := fst acc
    let best := sndWord acc
    if encodeInt c == encodeInt 0 then pair (true :: cur) best else pair (true :: cur) cur
  have hfold : ∀ (m : ℕ) (f : ℕ → ℤ) (i b : ℕ),
      (List.ofFn fun k : Fin m => f k.val).foldl stepF (pair (unary i) (unary b)) =
        pair (unary (i + m)) (unary (if ∃ k < m, f k ≠ 0 then
          i + (Finset.sup ((Finset.range m).filter fun k => f k ≠ 0) id) else b)) := by
    intro m
    induction m with
    | zero =>
      intro f i b
      simp
    | succ m ih =>
      intro f i b
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfn : (List.ofFn fun i : Fin m => f i.castSucc.val) = List.ofFn fun k : Fin m => f k.val := rfl
      have ih1 := ih f i b
      rw [hfn, ih1]
      dsimp only [stepF]
      rw [Fin.val_last, fst_pair, sndWord_pair]
      have hbeq : (encodeInt (f m) == encodeInt 0) = decide (f m = 0) := by
        by_cases h0 : f m = 0
        · simp [h0]
        · rw [decide_eq_false h0, beq_eq_false_iff_ne]
          intro heq
          exact h0 (encodeInt_injective heq)
      rw [hbeq]
      by_cases hm0 : f m = 0
      · simp only [hm0, decide_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
        have hlt_eq : (∃ k < m + 1, f k ≠ 0) ↔ (∃ k < m, f k ≠ 0) := by
          constructor
          · rintro ⟨k, hk, hne⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
            · exact ⟨k, h1, hne⟩
            · exact absurd hm0 hne
          · rintro ⟨k, hk, hne⟩; exact ⟨k, by omega, hne⟩
        have hfilt : (Finset.range (m + 1)).filter (fun k => f k ≠ 0) =
            (Finset.range m).filter (fun k => f k ≠ 0) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro ⟨hk, hne⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl; exact ⟨h1, hne⟩; exact absurd hm0 hne
          · exact ⟨by omega, hne⟩
        simp only [hlt_eq, hfilt]
        have hu1 : true :: unary (i + m) = unary (i + (m + 1)) := rfl
        rw [hu1]
      · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hex : ∃ k < m + 1, f k ≠ 0 := ⟨m, Nat.lt_succ_self m, hm0⟩
        rw [if_pos hex]
        have hsup : Finset.sup ((Finset.range (m + 1)).filter fun k => f k ≠ 0) id = m := by
          apply le_antisymm
          · refine Finset.sup_le fun k hk => ?_
            have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            change k ≤ m; omega
          · exact Finset.le_sup (f := id)
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), hm0⟩)
        rw [hsup]
        have hu1 : true :: unary (i + m) = unary (i + (m + 1)) := rfl
        rw [hu1]
  have hstep_eq : (fun a c => intPolyDegStepWord (pair a (encodeInt c))) = stepF := by
    ext a c; simp only [intPolyDegStepWord, stepF, fst_pair, sndWord_pair]
  have h0 : pair ([] : Word) ([] : Word) = pair (unary 0) (unary 0) := rfl
  rw [hstep_eq, h0, hfold (D + 1) p.coeff 0 0, sndWord_pair, zero_add]
  by_cases hp0 : p = 0
  · subst hp0
    have hnex : ¬ ∃ k < D + 1, (0 : ℤ[X]).coeff k ≠ 0 := by
      rintro ⟨k, _, hk⟩; exact hk (Polynomial.coeff_zero k)
    rw [if_neg hnex, Polynomial.natDegree_zero]
  · have hex : ∃ k < D + 1, p.coeff k ≠ 0 :=
      ⟨p.natDegree, Nat.lt_succ_of_le hp, Polynomial.leadingCoeff_ne_zero.mpr hp0⟩
    rw [if_pos hex]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      exact Polynomial.le_natDegree_of_ne_zero (Finset.mem_filter.mp hk).2
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp), Polynomial.leadingCoeff_ne_zero.mpr hp0⟩)

theorem polyTime_intPolyDegUnary (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyDegUnaryWord (fp x)) := by
  obtain ⟨cF, kF, hbF⟩ := tmpoly_length_bound hp
  let Bacc : ℕ → ℕ := fun m => 4 * _root_.Complexity.powerBound cF kF m + 20
  have hB : TMPolyBound Bacc :=
    polyBound_addConst (polyBound_constMul 4 (polyBound_power cF kF)) 20
  have hstep : TMPolyTime intPolyDegStepWord := by
    have hacc := kit.fst
    have hc := kit.snd
    have hcur := kit.comp kit.fst hacc
    have hbest := kit.comp kit.snd hacc
    have hcur1 := kit.comp (kit.cons true) hcur
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.wordEq hc (kit.const (encodeInt 0)))
      (kit.pair_fun hcur1 hbest) (kit.pair_fun hcur1 hcur))
    unfold intPolyDegStepWord
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hlen : ∀ x (ws : List Word), fp x = encodeList id ws →
      (∀ e ∈ ws, (!(isValidIntWord e).isEmpty) = true) →
      ∀ k ≤ ws.length,
        ((ws.take k).foldl (fun a e => intPolyDegStepWord (pair a e)) (pair [] [])).length ≤
          Bacc x.length := by
    intro x ws hfx hmem k hk
    let stepW : Word → Word → Word := fun acc c =>
      let cur := fst acc
      let best := sndWord acc
      if c == encodeInt 0 then pair (true :: cur) best else pair (true :: cur) cur
    have hfold_len : ∀ (ts : List Word) (cur best : Word),
        best.length ≤ cur.length →
        ∃ cur' best', ts.foldl stepW (pair cur best) = pair cur' best' ∧
          cur'.length = cur.length + ts.length ∧ best'.length ≤ cur'.length := by
      intro ts
      induction ts with
      | nil => intro cur best hle; exact ⟨cur, best, rfl, by simp, hle⟩
      | cons y ys ih =>
        intro cur best hle
        simp only [List.foldl_cons]
        dsimp only [stepW]
        rw [fst_pair, sndWord_pair]
        split_ifs
        · obtain ⟨c', b', heq, hcl, hbl⟩ := ih (true :: cur) best (by simp; omega)
          exact ⟨c', b', heq, by simp [hcl]; omega, hbl⟩
        · obtain ⟨c', b', heq, hcl, hbl⟩ := ih (true :: cur) cur (by simp)
          exact ⟨c', b', heq, by simp [hcl]; omega, hbl⟩
    have hsw : (fun a e => intPolyDegStepWord (pair a e)) = stepW := by
      ext a e; simp only [intPolyDegStepWord, stepW, fst_pair, sndWord_pair]
    obtain ⟨c', b', heq, hcl, hbl⟩ := hfold_len (ws.take k) [] [] (by simp)
    simp only [List.length_nil, zero_add] at hcl hbl
    rw [hsw, heq, length_pair, hcl]
    have hws_len : ws.length ≤ (fp x).length := by
      rw [hfx]
      clear * -
      induction ws with
      | nil => simp
      | cons y ys ih => simp only [List.length_cons, encodeList_cons, id_eq, length_pair]; omega
    have hkl : (ws.take k).length ≤ _root_.Complexity.powerBound cF kF x.length :=
      (by simp : (ws.take k).length ≤ ws.length).trans (hws_len.trans (hbF x))
    dsimp only [Bacc]
    omega
  refine tmpoly_congr (fun x => by unfold intPolyDegUnaryWord; rfl) (kit.comp kit.snd (polyTime_listFoldlGuarded kit
    (polyTime_isValidInt kit kit.id) (kit.const (pair [] [])) hstep hp hB hlen))

private lemma unary_add_unary (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

def unaryLeWord (wa wb : Word) : Word := unaryLtWord wa (true :: wb)

theorem unaryLeWord_eq (a b : Word) :
    unaryLeWord a b = boolWord (decide (a.length ≤ b.length)) := by
  unfold unaryLeWord
  rw [unaryLtWord_eq, List.length_cons]
  simp only [Nat.lt_succ_iff]

theorem polyTime_unaryLe (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => unaryLeWord (fa x) (fb x)) :=
  polyTime_unaryLt kit ha (kit.comp (kit.cons true) hb)

/-- Check `p.natDegree ≤ d` where `wd = unary d` and `wp = encodeIntPoly D p` (`p.natDegree ≤ D`). -/
def intPolyDegLeWord (wd wp : Word) : Word :=
  unaryLeWord (intPolyDegUnaryWord wp) wd

theorem intPolyDegLeWord_encodeIntPoly {D d : ℕ} (p : ℤ[X]) (hp : p.natDegree ≤ D) :
    (!(intPolyDegLeWord (unary d) (Decision.encodeIntPoly D p)).isEmpty) = true ↔ p.natDegree ≤ d := by
  unfold intPolyDegLeWord
  rw [intPolyDegUnaryWord_encodeIntPoly p hp, unaryLeWord_eq, length_unary, length_unary,
    not_isEmpty_boolWord, decide_eq_true_eq]

theorem polyTime_intPolyDegLe (kit : PolyTimeKit) {fd fp : Word → Word}
    (hd : TMPolyTime fd) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyDegLeWord (fd x) (fp x)) :=
  polyTime_unaryLe kit (polyTime_intPolyDegUnary kit hp) hd

/-- Check pointwise identity `A * B + C * D = E * F` over `Fin (2 * D_p + 1)` via `ratPolyEvalFromIntWord`. -/
def intPolyId2ProdEqWord (wDp wA wB wC wD wE wF : Word) : Word :=
  let w2Dp1 := true :: (wDp ++ wDp)
  let errs := ofFnUnaryWithWord (fun s =>
    let wk := sndWord s
    let ps := fst s
    let A := fst ps
    let B := fst (sndWord ps)
    let C := fst (sndWord (sndWord ps))
    let D := fst (sndWord (sndWord (sndWord ps)))
    let E := fst (sndWord (sndWord (sndWord (sndWord ps))))
    let F := sndWord (sndWord (sndWord (sndWord (sndWord ps))))
    let wx := pair (intOfNatWord (unaryToNatWord wk)) [true]
    let lhs := ratAddWord (ratMulWord (ratPolyEvalFromIntWord A wx) (ratPolyEvalFromIntWord B wx))
      (ratMulWord (ratPolyEvalFromIntWord C wx) (ratPolyEvalFromIntWord D wx))
    let rhs := ratMulWord (ratPolyEvalFromIntWord E wx) (ratPolyEvalFromIntWord F wx)
    if !(ratEqWord lhs rhs).isEmpty then [] else [true])
    w2Dp1 (pair wA (pair wB (pair wC (pair wD (pair wE wF)))))
  if errs == ofFnUnaryWord (fun _ => []) w2Dp1 then [true] else []

theorem intPolyId2ProdEqWord_encodeIntPoly {D_p : ℕ} {A B C D E F : ℤ[X]}
    (hA : A.natDegree ≤ D_p) (hB : B.natDegree ≤ D_p) (hC : C.natDegree ≤ D_p)
    (hD : D.natDegree ≤ D_p) (hE : E.natDegree ≤ D_p) (hF : F.natDegree ≤ D_p) :
    (!(intPolyId2ProdEqWord (unary D_p) (Decision.encodeIntPoly D_p A) (Decision.encodeIntPoly D_p B)
      (Decision.encodeIntPoly D_p C) (Decision.encodeIntPoly D_p D)
      (Decision.encodeIntPoly D_p E) (Decision.encodeIntPoly D_p F)).isEmpty) = true ↔
      A * B + C * D = E * F := by
  classical
  unfold intPolyId2ProdEqWord
  dsimp only
  have hw2 : (true :: (unary D_p ++ unary D_p)) = unary (2 * D_p + 1) := by
    rw [unary_add_unary, show D_p + D_p = 2 * D_p by omega]; rfl
  rw [hw2, ofFnUnaryWithWord_eq]
  let lhsP : ℤ[X] := A * B + C * D
  let rhsP : ℤ[X] := E * F
  have hlhs_deg : lhsP.natDegree ≤ 2 * D_p := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by omega)
    · exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hrhs_deg : rhsP.natDegree ≤ 2 * D_p := (Polynomial.natDegree_mul_le).trans (by omega)
  have herr : encodeList id ((List.finRange (2 * D_p + 1)).map (fun k : Fin (2 * D_p + 1) =>
      (fun s =>
        let wk := sndWord s
        let ps := fst s
        let A' := fst ps
        let B' := fst (sndWord ps)
        let C' := fst (sndWord (sndWord ps))
        let D' := fst (sndWord (sndWord (sndWord ps)))
        let E' := fst (sndWord (sndWord (sndWord (sndWord ps))))
        let F' := sndWord (sndWord (sndWord (sndWord (sndWord ps))))
        let wx := pair (intOfNatWord (unaryToNatWord wk)) [true]
        let lhs := ratAddWord (ratMulWord (ratPolyEvalFromIntWord A' wx) (ratPolyEvalFromIntWord B' wx))
          (ratMulWord (ratPolyEvalFromIntWord C' wx) (ratPolyEvalFromIntWord D' wx))
        let rhs := ratMulWord (ratPolyEvalFromIntWord E' wx) (ratPolyEvalFromIntWord F' wx)
        if !(ratEqWord lhs rhs).isEmpty then ([] : Word) else [true])
        (pair (pair (Decision.encodeIntPoly D_p A) (pair (Decision.encodeIntPoly D_p B)
          (pair (Decision.encodeIntPoly D_p C) (pair (Decision.encodeIntPoly D_p D)
            (pair (Decision.encodeIntPoly D_p E) (Decision.encodeIntPoly D_p F))))))
          (unary k.val)))) =
      encodeList id ((List.finRange (2 * D_p + 1)).map fun k : Fin (2 * D_p + 1) =>
        if ((lhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) =
            (rhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ)) then ([] : Word) else [true]) := by
    apply congrArg (encodeList id); apply List.map_congr_left; intro k _
    dsimp only
    simp only [fst_pair, sndWord_pair, unaryToNatWord_unary, intOfNatWord_encodeNat]
    have hwx : pair (encodeInt (k.val : ℤ)) [true] = encodeRat (k.val : ℚ) := by
      simp [encodeRat, encodeNat, natToBits]
    rw [hwx, ratPolyEvalFromIntWord_encodeIntPoly A hA, ratPolyEvalFromIntWord_encodeIntPoly B hB,
      ratPolyEvalFromIntWord_encodeIntPoly C hC, ratPolyEvalFromIntWord_encodeIntPoly D hD,
      ratPolyEvalFromIntWord_encodeIntPoly E hE, ratPolyEvalFromIntWord_encodeIntPoly F hF,
      ratMulWord_encodeRat, ratMulWord_encodeRat, ratMulWord_encodeRat, ratAddWord_encodeRat,
      ratEqWord_encodeRat, not_isEmpty_boolWord]
    have hl : (lhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) =
        (A.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) * (B.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) +
        (C.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) * (D.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) := by
      simp [lhsP]
    have hr : (rhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) =
        (E.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) * (F.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) := by
      simp [rhsP]
    rw [hl, hr]
    split_ifs <;> simp_all
  have hzeros : ofFnUnaryWord (fun _ => []) (unary (2 * D_p + 1)) =
      encodeList id ((List.finRange (2 * D_p + 1)).map fun _ : Fin (2 * D_p + 1) => ([] : Word)) := by
    unfold ofFnUnaryWord; rw [ofFnUnaryWithWord_eq]
  rw [herr, hzeros]
  by_cases heq : lhsP = rhsP
  · have hmap : ((List.finRange (2 * D_p + 1)).map fun k : Fin (2 * D_p + 1) =>
        if (lhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) =
            (rhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) then ([] : Word) else [true]) =
        (List.finRange (2 * D_p + 1)).map fun _ => ([] : Word) := by
      apply List.map_congr_left; intro k _; rw [if_pos (by rw [heq])]
    rw [hmap, beq_self_eq_true, if_pos rfl]
    exact iff_of_true (by simp) heq
  · have hneq : (encodeList id ((List.finRange (2 * D_p + 1)).map fun k : Fin (2 * D_p + 1) =>
        if (lhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) =
            (rhsP.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) then ([] : Word) else [true]) ==
        encodeList id ((List.finRange (2 * D_p + 1)).map fun _ : Fin (2 * D_p + 1) => ([] : Word))) = false := by
      rw [beq_eq_false_iff_ne, ne_eq]
      intro hweq
      have hinj := congrArg (decodeList some) hweq
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj
      have hmap := Option.some.inj hinj
      apply heq
      apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f := fun k : Fin (2 * D_p + 1) => (k.val : ℚ))
      · intro i j hij; exact Fin.ext (Nat.cast_injective hij)
      · intro k
        have hg := congrArg (fun l : List Word => l[k.val]?) hmap
        rw [List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [k.isLt]), List.getElem_finRange] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        split_ifs at hg with hkv
        exact hkv
      · rw [Fintype.card_fin]
        exact max_lt ((Polynomial.natDegree_map_le.trans hlhs_deg).trans_lt (Nat.lt_succ_self _))
          ((Polynomial.natDegree_map_le.trans hrhs_deg).trans_lt (Nat.lt_succ_self _))
    rw [hneq, if_neg Bool.false_ne_true]
    exact iff_of_false (by simp) heq

theorem polyTime_intPolyId2ProdEq (kit : PolyTimeKit) {fDp fA fB fC fD fE fF : Word → Word}
    (hDp : TMPolyTime fDp) (hA : TMPolyTime fA) (hB : TMPolyTime fB)
    (hC : TMPolyTime fC) (hD : TMPolyTime fD) (hE : TMPolyTime fE) (hF : TMPolyTime fF) :
    TMPolyTime (fun x => intPolyId2ProdEqWord (fDp x) (fA x) (fB x) (fC x) (fD x) (fE x) (fF x)) := by
  let fw2 := kit.comp (kit.cons true) (kit.append hDp hDp)
  have hElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let ps := fst s
      let A := fst ps
      let B := fst (sndWord ps)
      let C := fst (sndWord (sndWord ps))
      let D := fst (sndWord (sndWord (sndWord ps)))
      let E := fst (sndWord (sndWord (sndWord (sndWord ps))))
      let F := sndWord (sndWord (sndWord (sndWord (sndWord ps))))
      let wx := pair (intOfNatWord (unaryToNatWord wk)) [true]
      let lhs := ratAddWord (ratMulWord (ratPolyEvalFromIntWord A wx) (ratPolyEvalFromIntWord B wx))
        (ratMulWord (ratPolyEvalFromIntWord C wx) (ratPolyEvalFromIntWord D wx))
      let rhs := ratMulWord (ratPolyEvalFromIntWord E wx) (ratPolyEvalFromIntWord F wx)
      if !(ratEqWord lhs rhs).isEmpty then [] else [true]) := by
    have hps := kit.fst
    have hA' := kit.comp kit.fst hps
    have hB' := kit.comp kit.fst (kit.comp kit.snd hps)
    have hC' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd hps))
    have hD' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hps)))
    have hE' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hps))))
    have hF' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hps))))
    have hwx := kit.pair_fun (polyTime_intOfNat kit (polyTime_unaryToNat kit kit.snd)) (kit.const [true])
    have hlhs := polyTime_ratAdd kit
      (polyTime_ratMul kit (polyTime_ratPolyEvalFromInt kit hA' hwx) (polyTime_ratPolyEvalFromInt kit hB' hwx))
      (polyTime_ratMul kit (polyTime_ratPolyEvalFromInt kit hC' hwx) (polyTime_ratPolyEvalFromInt kit hD' hwx))
    have hrhs := polyTime_ratMul kit
      (polyTime_ratPolyEvalFromInt kit hE' hwx) (polyTime_ratPolyEvalFromInt kit hF' hwx)
    refine tmpoly_congr (fun s => ?_) (kit.ite (polyTime_ratEq kit hlhs hrhs) (kit.const []) (kit.const [true]))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have herrs := polyTime_ofFnUnaryWith2 kit hElem fw2
    (kit.pair_fun hA (kit.pair_fun hB (kit.pair_fun hC (kit.pair_fun hD (kit.pair_fun hE hF)))))
  have hzeros := polyTime_ofFnUnary kit (kit.const []) fw2
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq herrs hzeros) (kit.const [true]) (kit.const []))
  unfold intPolyId2ProdEqWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-- Constant integer polynomial `encodeIntPoly D_p (Polynomial.C c)`. -/
def intPolyConstWord (wDp wc : Word) : Word :=
  ofFnUnaryWithWord (fun s => if (sndWord s).isEmpty then fst s else encodeInt 0) (true :: wDp) wc

theorem intPolyConstWord_encodeInt (D_p : ℕ) (c : ℤ) :
    intPolyConstWord (unary D_p) (encodeInt c) = Decision.encodeIntPoly D_p (Polynomial.C c) := by
  unfold intPolyConstWord Decision.encodeIntPoly
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  cases hk : k.val with
  | zero => simp [unary]
  | succ m =>
    have hne : (unary (m + 1)).isEmpty = false := rfl
    rw [if_neg (by simp [hne]), Polynomial.coeff_C, if_neg (by omega)]

theorem polyTime_intPolyConst (kit : PolyTimeKit) {fDp fc : Word → Word}
    (hDp : TMPolyTime fDp) (hc : TMPolyTime fc) :
    TMPolyTime (fun x => intPolyConstWord (fDp x) (fc x)) := by
  have hElem : TMPolyTime (fun s => if (sndWord s).isEmpty then fst s else encodeInt 0) := by
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty kit.snd) kit.fst (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hDp) hc

/-- Polynomial subtraction `wp - wq` on `encodeIntPoly D_p`. -/
def intPolySubWord (wDp wp wq : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    intSubWord (listGetWord (sndWord s) (fst (fst s))) (listGetWord (sndWord s) (sndWord (fst s))))
    (true :: wDp) (pair wp wq)

theorem intPolySubWord_encodeIntPoly (D_p : ℕ) (p q : ℤ[X]) :
    intPolySubWord (unary D_p) (Decision.encodeIntPoly D_p p) (Decision.encodeIntPoly D_p q) =
      Decision.encodeIntPoly D_p (p - q) := by
  unfold intPolySubWord Decision.encodeIntPoly
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro k _
  have hp_enc : encodeList encodeInt (List.ofFn fun i : Fin (D_p + 1) => p.coeff i.val) =
      encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => p.coeff i.val)) :=
    encodeList_eq_encodeList_id _ _
  have hq_enc : encodeList encodeInt (List.ofFn fun i : Fin (D_p + 1) => q.coeff i.val) =
      encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => q.coeff i.val)) :=
    encodeList_eq_encodeList_id _ _
  simp only [fst_pair, sndWord_pair]
  rw [hp_enc, hq_enc,
    listGetWord_encodeList k.val (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => p.coeff i.val)) (by simp [k.isLt]),
    listGetWord_encodeList k.val (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => q.coeff i.val)) (by simp [k.isLt]),
    List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn,
    intSubWord_encodeInt, Function.comp_apply, Polynomial.coeff_sub]

theorem polyTime_intPolySub (kit : PolyTimeKit) {fDp fp fq : Word → Word}
    (hDp : TMPolyTime fDp) (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => intPolySubWord (fDp x) (fp x) (fq x)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_intSub kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    (kit.comp (kit.cons true) hDp) (kit.pair_fun hp hq)

/-- Polynomial derivative `p.derivative` on `encodeIntPoly D_p` (`p.natDegree ≤ D_p`). -/
def intPolyDerivWord (wDp wp : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    let wk := sndWord s
    let wp' := fst (fst s)
    let wDp' := sndWord (fst s)
    if !(unaryLtWord wk wDp').isEmpty then
      intMulWord (intOfNatWord (natAddWord (unaryToNatWord wk) (encodeNat 1))) (listGetWord (true :: wk) wp')
    else encodeInt 0)
    (true :: wDp) (pair wp wDp)

theorem intPolyDerivWord_encodeIntPoly {D_p : ℕ} (p : ℤ[X]) (hp : p.natDegree ≤ D_p) :
    intPolyDerivWord (unary D_p) (Decision.encodeIntPoly D_p p) =
      Decision.encodeIntPoly D_p p.derivative := by
  unfold intPolyDerivWord Decision.encodeIntPoly
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro k _
  simp only [fst_pair, sndWord_pair, unaryLtWord_eq, length_unary, not_isEmpty_boolWord,
    decide_eq_true_eq, unaryToNatWord_unary, natAddWord_encodeNat, intOfNatWord_encodeNat,
    Function.comp_apply]
  rw [Polynomial.coeff_derivative]
  by_cases hk : k.val < D_p
  · rw [if_pos hk, show (true :: unary k.val) = unary (k.val + 1) from rfl,
      encodeList_eq_encodeList_id, listGetWord_encodeList (k.val + 1) _ (by simp; omega),
      List.getElem_map, List.getElem_ofFn, intMulWord_encodeInt]
    congr 1; push_cast; ring
  · rw [if_neg hk]
    have hkd : D_p < k.val + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem polyTime_intPolyDeriv (kit : PolyTimeKit) {fDp fp : Word → Word}
    (hDp : TMPolyTime fDp) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyDerivWord (fDp x) (fp x)) := by
  have hElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let wp' := fst (fst s)
      let wDp' := sndWord (fst s)
      if !(unaryLtWord wk wDp').isEmpty then
        intMulWord (intOfNatWord (natAddWord (unaryToNatWord wk) (encodeNat 1))) (listGetWord (true :: wk) wp')
      else encodeInt 0) := by
    have hlt := polyTime_unaryLt kit kit.snd (kit.comp kit.snd kit.fst)
    have hmul := polyTime_intMul kit
      (polyTime_intOfNat kit (polyTime_natAdd kit (polyTime_unaryToNat kit kit.snd) (kit.const (encodeNat 1))))
      (polyTime_listGet kit (kit.comp (kit.cons true) kit.snd) (kit.comp kit.fst kit.fst))
    refine tmpoly_congr (fun s => ?_) (kit.ite hlt hmul (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hDp) (kit.pair_fun hp hDp)

private def intPolyMulTermWord (t : Word) : Word :=
  let wa := sndWord t
  let wk' := fst (fst t)
  let wp'' := fst (sndWord (fst t))
  let wq'' := sndWord (sndWord (fst t))
  intMulWord (listGetWord wa wp'') (listGetWord (unarySubWord wk' wa) wq'')

private def intPolyMulRowWord (s : Word) : Word :=
  let wk := sndWord s
  intListSumWord (ofFnUnaryWithWord intPolyMulTermWord (true :: wk) (pair wk (fst s)))

/-- Polynomial multiplication `p * q` on `encodeIntPoly D_p` (exact when `p.natDegree + q.natDegree ≤ D_p` or zero). -/
def intPolyMulWord (wDp wp wq : Word) : Word :=
  ofFnUnaryWithWord intPolyMulRowWord (true :: wDp) (pair wp wq)

theorem intPolyMulWord_encodeIntPoly {D_p : ℕ} {p q : ℤ[X]}
    (_hdeg : (p * q).natDegree ≤ D_p) (_hp : p.natDegree ≤ D_p) (_hq : q.natDegree ≤ D_p) :
    intPolyMulWord (unary D_p) (Decision.encodeIntPoly D_p p) (Decision.encodeIntPoly D_p q) =
      Decision.encodeIntPoly D_p (p * q) := by
  unfold intPolyMulWord
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro k _
  unfold intPolyMulRowWord
  simp only [fst_pair, sndWord_pair, show ∀ m : ℕ, true :: unary m = unary (m + 1) from fun _ => rfl,
    ofFnUnaryWithWord_eq, Function.comp_apply]
  have hterms : encodeList id ((List.finRange (k.val + 1)).map (fun a : Fin (k.val + 1) =>
      intPolyMulTermWord (pair (pair (unary k.val) (pair (Decision.encodeIntPoly D_p p)
        (Decision.encodeIntPoly D_p q))) (unary a.val)))) =
      encodeList encodeInt (List.ofFn fun a : Fin (k.val + 1) => p.coeff a.val * q.coeff (k.val - a.val)) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    change encodeList id (List.map (fun a : Fin (k.val + 1) =>
      intPolyMulTermWord (pair (pair (unary k.val) (pair (Decision.encodeIntPoly D_p p)
        (Decision.encodeIntPoly D_p q))) (unary a.val))) (List.finRange (k.val + 1))) = _
    apply congrArg (encodeList id); apply List.map_congr_left; intro a _
    unfold intPolyMulTermWord Decision.encodeIntPoly
    have ha_lt : a.val < D_p + 1 := by omega
    have hka_lt : k.val - a.val < D_p + 1 := by omega
    simp only [fst_pair, sndWord_pair, unarySubWord_unary, Function.comp_apply]
    have hp_enc : encodeList encodeInt (List.ofFn fun i : Fin (D_p + 1) => p.coeff i.val) =
        encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => p.coeff i.val)) :=
      encodeList_eq_encodeList_id _ _
    have hq_enc : encodeList encodeInt (List.ofFn fun i : Fin (D_p + 1) => q.coeff i.val) =
        encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => q.coeff i.val)) :=
      encodeList_eq_encodeList_id _ _
    rw [hp_enc, hq_enc,
      listGetWord_encodeList a.val (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => p.coeff i.val)) (by simp [ha_lt]),
      listGetWord_encodeList (k.val - a.val) (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => q.coeff i.val)) (by simp [hka_lt]),
      List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn, intMulWord_encodeInt]
  rw [hterms, intListSumWord_encodeList]
  congr 1
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b),
    List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun a => p.coeff a * q.coeff (k.val - a)) (k.val + 1)]

theorem polyTime_intPolyMul (kit : PolyTimeKit) {fDp fp fq : Word → Word}
    (hDp : TMPolyTime fDp) (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => intPolyMulWord (fDp x) (fp x) (fq x)) := by
  have hTerm : TMPolyTime intPolyMulTermWord :=
    polyTime_intMul kit
      (polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
      (polyTime_listGet kit (polyTime_unarySub kit (kit.comp kit.fst kit.fst) kit.snd)
        (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
  have hRow : TMPolyTime intPolyMulRowWord :=
    polyTime_intListSum kit (polyTime_ofFnUnaryWith2 kit hTerm (kit.comp (kit.cons true) kit.snd)
      (kit.pair_fun kit.snd kit.fst))
  exact polyTime_ofFnUnaryWith2 kit hRow (kit.comp (kit.cons true) hDp) (kit.pair_fun hp hq)

private lemma coeff_comp_neg_X (f : ℤ[X]) (m : ℕ) :
    (f.comp (-Polynomial.X)).coeff m = (-1 : ℤ) ^ m * f.coeff m := by
  have hsub : -Polynomial.X = Polynomial.C (-1 : ℤ) * Polynomial.X := by simp
  rw [hsub]
  clear hsub
  induction f using Polynomial.induction_on' with
  | add g h hg hh => simp only [Polynomial.add_comp, Polynomial.coeff_add, hg, hh]; ring
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← mul_assoc, mul_comm (Polynomial.X ^ k), ← map_pow, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

private def evenSquareTermWord (t : Word) : Word :=
  let wa := sndWord t
  let w2k' := fst (fst t)
  let wDp'' := fst (sndWord (fst t))
  let wQ'' := sndWord (sndWord (fst t))
  let wb := unarySubWord w2k' wa
  if !(unaryLeWord wa wDp'').isEmpty && !(unaryLeWord wb wDp'').isEmpty then
    let c1 := listGetWord wa wQ''
    let c2 := listGetWord wb wQ''
    let prod := intMulWord c1 c2
    if sndWord (natDivModWord (unaryToNatWord wb) (encodeNat 2)) == encodeNat 0 then
      prod
    else intSubWord (encodeInt 0) prod
  else encodeInt 0

private def evenSquareRowWord (s : Word) : Word :=
  let wk := sndWord s
  let w2k := wk ++ wk
  intListSumWord (ofFnUnaryWithWord evenSquareTermWord (true :: w2k) (pair w2k (fst s)))

/-- `evenSquarePoly Q` on `encodeIntPoly D_p` (`Q.natDegree ≤ D_p`). -/
def evenSquarePolyWord (wDp wQ : Word) : Word :=
  ofFnUnaryWithWord evenSquareRowWord (true :: wDp) (pair wDp wQ)

theorem evenSquarePolyWord_encodeIntPoly {D_p : ℕ} (Q : ℤ[X]) (hQ : Q.natDegree ≤ D_p) :
    evenSquarePolyWord (unary D_p) (Decision.encodeIntPoly D_p Q) =
      Decision.encodeIntPoly D_p (evenSquarePoly Q) := by
  unfold evenSquarePolyWord
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro k _
  unfold evenSquareRowWord
  simp only [fst_pair, sndWord_pair, unary_add_unary, show k.val + k.val = 2 * k.val by omega,
    show true :: unary (2 * k.val) = unary (2 * k.val + 1) from rfl, ofFnUnaryWithWord_eq,
    Function.comp_apply]
  have hterms : encodeList id ((List.finRange (2 * k.val + 1)).map fun a : Fin (2 * k.val + 1) =>
      evenSquareTermWord (pair (pair (unary (2 * k.val)) (pair (unary D_p)
        (Decision.encodeIntPoly D_p Q))) (unary a.val))) =
      encodeList encodeInt (List.ofFn fun a : Fin (2 * k.val + 1) =>
        Q.coeff a.val * (Q.comp (-Polynomial.X)).coeff (2 * k.val - a.val)) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    change encodeList id (List.map (fun a : Fin (2 * k.val + 1) =>
      evenSquareTermWord (pair (pair (unary (2 * k.val)) (pair (unary D_p)
        (Decision.encodeIntPoly D_p Q))) (unary a.val))) (List.finRange (2 * k.val + 1))) = _
    apply congrArg (encodeList id); apply List.map_congr_left; intro a _
    unfold evenSquareTermWord Decision.encodeIntPoly
    simp only [fst_pair, sndWord_pair, unarySubWord_unary, unaryLeWord_eq, length_unary,
      not_isEmpty_boolWord, decide_eq_true_eq, unaryToNatWord_unary, natDivModWord_encodeNat,
      coeff_comp_neg_X, Function.comp_apply]
    have hQ_enc : encodeList encodeInt (List.ofFn fun i : Fin (D_p + 1) => Q.coeff i.val) =
        encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D_p + 1) => Q.coeff i.val)) :=
      encodeList_eq_encodeList_id _ _
    by_cases hbd : a.val ≤ D_p ∧ 2 * k.val - a.val ≤ D_p
    · rw [if_pos (by simp [hbd]), hQ_enc,
        listGetWord_encodeList a.val _ (by simp; omega),
        listGetWord_encodeList (2 * k.val - a.val) _ (by simp; omega),
        List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn, intMulWord_encodeInt]
      have hmod : ((encodeNat ((2 * k.val - a.val) % 2) == encodeNat 0)) =
          decide ((2 * k.val - a.val) % 2 = 0) := by
        by_cases h0 : (2 * k.val - a.val) % 2 = 0
        · simp [h0]
        · rw [decide_eq_false h0, beq_eq_false_iff_ne]; intro he; exact h0 (encodeNat_injective he)
      rw [hmod]
      by_cases hev : (2 * k.val - a.val) % 2 = 0
      · rw [if_pos (by simp [hev])]
        have hpow : (-1 : ℤ) ^ (2 * k.val - a.val) = 1 :=
          Even.neg_one_pow (Nat.even_iff.mpr hev)
        rw [hpow, one_mul]
      · rw [if_neg (by simp [hev]), intSubWord_encodeInt]
        have hpow : (-1 : ℤ) ^ (2 * k.val - a.val) = -1 :=
          Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [hpow]
        congr 1; push_cast; ring
    · have hfalse : (decide (a.val ≤ D_p) && decide (2 * k.val - a.val ≤ D_p)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact not_and_or.mp hbd
      rw [hfalse, if_neg Bool.false_ne_true]
      have h0 : Q.coeff a.val * ((-1) ^ (2 * k.val - a.val) * Q.coeff (2 * k.val - a.val)) = 0 := by
        rcases not_and_or.mp hbd with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < a.val by omega), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 2 * k.val - a.val by omega), mul_zero, mul_zero]
      rw [h0]
  rw [hterms, intListSumWord_encodeList]
  congr 1
  unfold evenSquarePoly
  dsimp only
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k.val < Q.natDegree + 1
  · rw [Finset.sum_eq_single k.val]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * (Q.comp (-Polynomial.X)).coeff b),
        List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun a => Q.coeff a * (Q.comp (-Polynomial.X)).coeff (2 * k.val - a)) (2 * k.val + 1)]
    · intro b _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [Finset.sum_eq_zero (fun b hb => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hb; omega)])]
    have hz0 : (List.ofFn fun a : Fin (2 * k.val + 1) => Q.coeff a.val * (Q.comp (-Polynomial.X)).coeff (2 * k.val - a.val)).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      simp only [List.mem_ofFn] at hz
      rcases hz with ⟨a, rfl⟩
      rw [coeff_comp_neg_X]
      by_cases ha : a.val ≤ Q.natDegree
      · have h2k : Q.natDegree < 2 * k.val - a.val := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2k, mul_zero, mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact hz0

theorem polyTime_evenSquarePoly (kit : PolyTimeKit) {fDp fQ : Word → Word}
    (hDp : TMPolyTime fDp) (hQ : TMPolyTime fQ) :
    TMPolyTime (fun x => evenSquarePolyWord (fDp x) (fQ x)) := by
  have hInner : TMPolyTime evenSquareTermWord := by
    have hwb := polyTime_unarySub kit (kit.comp kit.fst kit.fst) kit.snd
    have hwDp := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwQ := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have hcond := polyTime_and kit (polyTime_unaryLe kit kit.snd hwDp) (polyTime_unaryLe kit hwb hwDp)
    have hprod := polyTime_intMul kit (polyTime_listGet kit kit.snd hwQ) (polyTime_listGet kit hwb hwQ)
    have hev := kit.wordEq
      (kit.comp kit.snd (polyTime_natDivMod kit (polyTime_unaryToNat kit hwb) (kit.const (encodeNat 2))))
      (kit.const (encodeNat 0))
    have hbody := kit.ite hev hprod (polyTime_intSub kit (kit.const (encodeInt 0)) hprod)
    refine tmpoly_congr (fun t => ?_) (kit.ite hcond hbody (kit.const (encodeInt 0)))
    unfold evenSquareTermWord
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  have hRow : TMPolyTime evenSquareRowWord :=
    polyTime_intListSum kit (polyTime_ofFnUnaryWith2 kit hInner
      (kit.comp (kit.cons true) (kit.append kit.snd kit.snd))
      (kit.pair_fun (kit.append kit.snd kit.snd) kit.fst))
  exact polyTime_ofFnUnaryWith2 kit hRow (kit.comp (kit.cons true) hDp) (kit.pair_fun hDp hQ)

/-- `invRayPoly f.natDegree f r` on `encodeIntPoly D_p` (`f.natDegree ≤ D_p`, `r : ℚ`). -/
def invRayPolyWord (wDp wf wr : Word) : Word :=
  let wDeg := intPolyDegUnaryWord wf
  ofFnUnaryWithWord (fun s =>
    let wj := sndWord s
    let wDeg' := fst (fst s)
    let wf' := fst (sndWord (fst s))
    let wr' := sndWord (sndWord (fst s))
    if !(unaryLeWord wj wDeg').isEmpty then
      let wk := unarySubWord wDeg' wj
      intMulWord (intMulWord (listGetWord wk wf') (intPowWord wk (fst wr')))
        (intPowWord wj (intOfNatWord (sndWord wr')))
    else encodeInt 0)
    (true :: wDp) (pair wDeg (pair wf wr))

theorem invRayPolyWord_encodeIntPoly {D_p : ℕ} (f : ℤ[X]) (hf : f.natDegree ≤ D_p) (r : ℚ) :
    invRayPolyWord (unary D_p) (Decision.encodeIntPoly D_p f) (encodeRat r) =
      Decision.encodeIntPoly D_p (invRayPoly f.natDegree f r) := by
  unfold invRayPolyWord
  dsimp only
  rw [intPolyDegUnaryWord_encodeIntPoly f hf, show true :: unary D_p = unary (D_p + 1) from rfl,
    ofFnUnaryWithWord_eq]
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro j _
  simp only [fst_pair, sndWord_pair, unaryLeWord_eq, length_unary, not_isEmpty_boolWord,
    decide_eq_true_eq, unarySubWord_unary, Function.comp_apply]
  unfold invRayPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j.val ≤ f.natDegree
  · unfold Decision.encodeIntPoly
    rw [if_pos hj, encodeList_eq_encodeList_id,
      listGetWord_encodeList (f.natDegree - j.val) _ (by simp; omega),
      List.getElem_map, List.getElem_ofFn]
    have hr_enc : encodeRat r = pair (encodeInt r.num) (encodeNat r.den) := rfl
    rw [hr_enc, fst_pair, sndWord_pair, intOfNatWord_encodeNat, intPowWord_encodeInt,
      intPowWord_encodeInt, intMulWord_encodeInt, intMulWord_encodeInt]
    congr 1
    rw [Finset.sum_eq_single (f.natDegree - j.val)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega), show f.natDegree - (f.natDegree - j.val) = j.val by omega]
    · intro k hk hne
      have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [if_neg hj]
    congr 1
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

theorem polyTime_invRayPoly (kit : PolyTimeKit) {fDp ff fr : Word → Word}
    (hDp : TMPolyTime fDp) (hf : TMPolyTime ff) (hr : TMPolyTime fr) :
    TMPolyTime (fun x => invRayPolyWord (fDp x) (ff x) (fr x)) := by
  have hElem : TMPolyTime (fun s =>
      let wj := sndWord s
      let wDeg' := fst (fst s)
      let wf' := fst (sndWord (fst s))
      let wr' := sndWord (sndWord (fst s))
      if !(unaryLeWord wj wDeg').isEmpty then
        let wk := unarySubWord wDeg' wj
        intMulWord (intMulWord (listGetWord wk wf') (intPowWord wk (fst wr')))
          (intPowWord wj (intOfNatWord (sndWord wr')))
      else encodeInt 0) := by
    have wDeg' := kit.comp kit.fst kit.fst
    have wf' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have wr' := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have hle := polyTime_unaryLe kit kit.snd wDeg'
    have wk := polyTime_unarySub kit wDeg' kit.snd
    have hval := polyTime_intMul kit
      (polyTime_intMul kit (polyTime_listGet kit wk wf') (polyTime_intPow kit wk (kit.comp kit.fst wr')))
      (polyTime_intPow kit kit.snd (polyTime_intOfNat kit (kit.comp kit.snd wr')))
    refine tmpoly_congr (fun s => ?_) (kit.ite hle hval (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hDp)
    (kit.pair_fun (polyTime_intPolyDegUnary kit hf) (kit.pair_fun hf hr))

/-- Build `c • 1 - M` for `wm = unary m`, `wc = encodeInt c`, `wM = encodeFinMatrix encodeInt M`. -/
def intMatScaleOneSubWord (wm wc wM : Word) : Word :=
  ofFnUnaryWithWord (fun si =>
    let wi := sndWord si
    let wm' := fst (fst si)
    let wc' := fst (sndWord (fst si))
    let wM' := sndWord (sndWord (fst si))
    let rowM := listGetWord wi wM'
    ofFnUnaryWithWord (fun sj =>
      let wj := sndWord sj
      let wi' := fst (fst sj)
      let wc'' := fst (sndWord (fst sj))
      let rowM' := sndWord (sndWord (fst sj))
      let diag := if wi' == wj then wc'' else encodeInt 0
      intSubWord diag (listGetWord wj rowM'))
      wm' (pair wi (pair wc' rowM)))
    wm (pair wm (pair wc wM))

theorem intMatScaleOneSubWord_encodeFinMatrix {m : ℕ} (c : ℤ) (M : Matrix (Fin m) (Fin m) ℤ) :
    intMatScaleOneSubWord (unary m) (encodeInt c) (encodeFinMatrix encodeInt M) =
      encodeFinMatrix encodeInt (c • (1 : Matrix (Fin m) (Fin m) ℤ) - M) := by
  unfold intMatScaleOneSubWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_encodeList_id, List.ofFn_eq_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro i _
  simp only [fst_pair, sndWord_pair]
  have hrow : listGetWord (unary i.val) (encodeFinMatrix encodeInt M) =
      encodeList id (List.ofFn fun j => encodeInt (M i j)) := by
    rw [encodeFinMatrix_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
      List.getElem_ofFn]
  rw [hrow, ofFnUnaryWithWord_eq]
  conv_rhs => rw [List.ofFn_eq_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro j _
  simp only [fst_pair, sndWord_pair]
  rw [listGetWord_encodeList j.val (List.ofFn fun j => encodeInt (M i j)) (by simp [j.isLt]),
    List.getElem_ofFn]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Function.comp_apply]
  have hbeq : (unary i.val == unary j.val) = decide (i = j) := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [decide_eq_false hij, beq_eq_false_iff_ne]
      intro hu
      exact hij (Fin.ext (unary_injective hu))
  rw [hbeq]
  by_cases hij : i = j
  · simp [hij, intSubWord_encodeInt]
  · simp [hij, intSubWord_encodeInt]

theorem polyTime_intMatScaleOneSub (kit : PolyTimeKit) {fm fc fM : Word → Word}
    (hm : TMPolyTime fm) (hc : TMPolyTime fc) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intMatScaleOneSubWord (fm x) (fc x) (fM x)) := by
  have hCol : TMPolyTime (fun sj =>
      let wj := sndWord sj
      let wi' := fst (fst sj)
      let wc'' := fst (sndWord (fst sj))
      let rowM' := sndWord (sndWord (fst sj))
      let diag := if wi' == wj then wc'' else encodeInt 0
      intSubWord diag (listGetWord wj rowM')) := by
    have hdiag := kit.ite (kit.wordEq (kit.comp kit.fst kit.fst) kit.snd)
      (kit.comp kit.fst (kit.comp kit.snd kit.fst)) (kit.const (encodeInt 0))
    refine tmpoly_congr (fun sj => ?_) (polyTime_intSub kit hdiag
      (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hRow := polyTime_ofFnUnaryWith2 kit hCol (kit.comp kit.fst kit.fst)
    (kit.pair_fun kit.snd (kit.pair_fun (kit.comp kit.fst (kit.comp kit.snd kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))))
  exact polyTime_ofFnUnaryWith2 kit hRow hm (kit.pair_fun hm (kit.pair_fun hc hM))

/-- Check `f.natDegree ≤ m ∧ f = M.charpoly` for `wm = unary m`, `wf = encodeIntPoly D_p f`, `wM = encodeFinMatrix encodeInt M`. -/
def intMatCharpolyEqWord (wm wf wM : Word) : Word :=
  let wm1 := true :: wm
  let errs := ofFnUnaryWithWord (fun s =>
    let wk := sndWord s
    let wm' := fst (fst s)
    let wf' := fst (sndWord (fst s))
    let wM' := sndWord (sndWord (fst s))
    let ck := intOfNatWord (unaryToNatWord wk)
    let evF := ratPolyEvalFromIntWord wf' (pair ck [true])
    let detK := pair (intDetWord wm' (intMatScaleOneSubWord wm' ck wM')) [true]
    if !(ratEqWord evF detK).isEmpty then [] else [true])
    wm1 (pair wm (pair wf wM))
  if !(intPolyDegLeWord wm wf).isEmpty && (errs == ofFnUnaryWord (fun _ => []) wm1) then [true] else []

theorem intMatCharpolyEqWord_spec {D_p m : ℕ} (f : ℤ[X]) (hf : f.natDegree ≤ D_p)
    (M : Matrix (Fin m) (Fin m) ℤ) :
    (!(intMatCharpolyEqWord (unary m) (Decision.encodeIntPoly D_p f)
      (encodeFinMatrix encodeInt M)).isEmpty) = true ↔
      f = M.charpoly := by
  classical
  unfold intMatCharpolyEqWord
  dsimp only
  rw [show true :: unary m = unary (m + 1) from rfl, ofFnUnaryWithWord_eq]
  have herr : encodeList id ((List.finRange (m + 1)).map (fun k : Fin (m + 1) =>
      (fun s =>
        let wk := sndWord s
        let wm' := fst (fst s)
        let wf' := fst (sndWord (fst s))
        let wM' := sndWord (sndWord (fst s))
        let ck := intOfNatWord (unaryToNatWord wk)
        let evF := ratPolyEvalFromIntWord wf' (pair ck [true])
        let detK := pair (intDetWord wm' (intMatScaleOneSubWord wm' ck wM')) [true]
        if !(ratEqWord evF detK).isEmpty then ([] : Word) else [true])
        (pair (pair (unary m) (pair (Decision.encodeIntPoly D_p f) (encodeFinMatrix encodeInt M)))
          (unary k.val)))) =
      encodeList id ((List.finRange (m + 1)).map fun k : Fin (m + 1) =>
        if (f.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) =
            ((M.charpoly).map (algebraMap ℤ ℚ)).eval (k.val : ℚ) then ([] : Word) else [true]) := by
    apply congrArg (encodeList id); apply List.map_congr_left; intro k _
    dsimp only
    simp only [fst_pair, sndWord_pair, unaryToNatWord_unary, intOfNatWord_encodeNat]
    have hq : pair (encodeInt (k.val : ℤ)) [true] = encodeRat (k.val : ℚ) := by
      simp [encodeRat, encodeNat, natToBits]
    rw [hq, ratPolyEvalFromIntWord_encodeIntPoly f hf, intMatScaleOneSubWord_encodeFinMatrix,
      intDetWord_encodeFinMatrix]
    have hdet : pair (encodeInt ((k.val : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - M).det) [true] =
        encodeRat (((((k.val : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - M).det : ℤ) : ℚ)) := by
      simp [encodeRat, encodeNat, natToBits]
    rw [hdet, ratEqWord_encodeRat, not_isEmpty_boolWord]
    have hch : (((((k.val : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - M).det : ℤ) : ℚ)) =
        (M.charpoly.map (algebraMap ℤ ℚ)).eval (k.val : ℚ) := by
      have hsc : ((k.val : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - M).det =
          Polynomial.eval (k.val : ℤ) M.charpoly := by
        simp [Matrix.charpoly, Matrix.scalar_apply]
        exact (Matrix.eval_charpoly M (k.val : ℤ)).symm
      rw [hsc, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Int.cast_sum]
      simp [Int.cast_mul, Int.cast_pow]
    rw [hch]
    split_ifs <;> simp_all
  have hzeros : ofFnUnaryWord (fun _ => []) (unary (m + 1)) =
      encodeList id ((List.finRange (m + 1)).map fun _ : Fin (m + 1) => ([] : Word)) := by
    unfold ofFnUnaryWord; rw [ofFnUnaryWithWord_eq]
  rw [herr, hzeros, not_isEmpty_ite_bool, Bool.and_eq_true, intPolyDegLeWord_encodeIntPoly f hf, beq_iff_eq]
  have hcd : M.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim]
  constructor
  · rintro ⟨hdeg, hweq⟩
    have hinj := congrArg (decodeList some) hweq
    rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
      decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj
    have hmap := Option.some.inj hinj
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f := fun k : Fin (m + 1) => (k.val : ℚ))
    · intro i j hij; exact Fin.ext (Nat.cast_injective hij)
    · intro k
      have hg := congrArg (fun l : List Word => l[k.val]?) hmap
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [k.isLt]), List.getElem_finRange] at hg
      simp only [Option.map_some, Option.some.injEq] at hg
      split_ifs at hg with hkv
      exact hkv
    · rw [Fintype.card_fin]
      exact max_lt ((Polynomial.natDegree_map_le.trans hdeg).trans_lt (Nat.lt_succ_self _))
        ((Polynomial.natDegree_map_le.trans hcd.le).trans_lt (Nat.lt_succ_self _))
  · rintro rfl
    refine ⟨hcd.le, ?_⟩
    apply congrArg (encodeList id)
    apply List.map_congr_left; intro k _; simp

theorem polyTime_intMatCharpolyEq (kit : PolyTimeKit) {fm ff fM : Word → Word}
    (hm : TMPolyTime fm) (hf : TMPolyTime ff) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intMatCharpolyEqWord (fm x) (ff x) (fM x)) := by
  have hElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let wm' := fst (fst s)
      let wf' := fst (sndWord (fst s))
      let wM' := sndWord (sndWord (fst s))
      let ck := intOfNatWord (unaryToNatWord wk)
      let evF := ratPolyEvalFromIntWord wf' (pair ck [true])
      let detK := pair (intDetWord wm' (intMatScaleOneSubWord wm' ck wM')) [true]
      if !(ratEqWord evF detK).isEmpty then [] else [true]) := by
    have wm' := kit.comp kit.fst kit.fst
    have wf' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have wM' := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have ck := polyTime_intOfNat kit (polyTime_unaryToNat kit kit.snd)
    have evF := polyTime_ratPolyEvalFromInt kit wf' (kit.pair_fun ck (kit.const [true]))
    have detK := kit.pair_fun (polyTime_intDet kit wm' (polyTime_intMatScaleOneSub kit wm' ck wM'))
      (kit.const [true])
    refine tmpoly_congr (fun s => ?_) (kit.ite (polyTime_ratEq kit evF detK) (kit.const []) (kit.const [true]))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have wm1 := kit.comp (kit.cons true) hm
  have herrs := polyTime_ofFnUnaryWith2 kit hElem wm1 (kit.pair_fun hm (kit.pair_fun hf hM))
  have hzeros := polyTime_ofFnUnary kit (kit.const []) wm1
  have hcond := polyTime_and kit (polyTime_intPolyDegLe kit hm hf) (kit.wordEq herrs hzeros)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold intMatCharpolyEqWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Local integer companion matrix of a monic polynomial `f : ℤ[X]` of degree `d`. -/
def localCompanion (f : ℤ[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ :=
  fun i j =>
    if i.val + 1 < f.natDegree then if j.val = i.val + 1 then 1 else 0
    else -f.coeff j.val

/-- Local Kronecker-square companion matrix of a monic integer polynomial `f : ℤ[X]`. -/
def localKronMat (f : ℤ[X]) :
    Matrix (Fin (f.natDegree * f.natDegree)) (Fin (f.natDegree * f.natDegree)) ℤ :=
  fun p q =>
    localCompanion f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      localCompanion f (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

/-- Companion matrix entry `(localCompanion f) i j` for `wd = unary f.natDegree`, `wf = encodeIntPoly D_p f`. -/
private def localCompanionEntryWord (wd wf wiNat wjNat : Word) : Word :=
  let wdNat := unaryToNatWord wd
  if !(natLtWord (natAddWord wiNat (encodeNat 1)) wdNat).isEmpty then
    if natAddWord wiNat (encodeNat 1) == wjNat then encodeInt 1 else encodeInt 0
  else
    intSubWord (encodeInt 0) (listGetWord (natToUnaryBounded wd wjNat) wf)

private theorem localCompanionEntryWord_spec {D_p : ℕ} (f : ℤ[X]) (hf : f.natDegree ≤ D_p)
    (i j : Fin f.natDegree) :
    localCompanionEntryWord (unary f.natDegree) (Decision.encodeIntPoly D_p f)
      (encodeNat i.val) (encodeNat j.val) = encodeInt (localCompanion f i j) := by
  unfold localCompanionEntryWord localCompanion Decision.encodeIntPoly
  dsimp only
  rw [unaryToNatWord_unary, natAddWord_encodeNat, natLtWord_encodeNat, not_isEmpty_boolWord]
  by_cases hi : i.val + 1 < f.natDegree
  · rw [if_pos (decide_eq_true hi)]
    have hbeq : (encodeNat (i.val + 1) == encodeNat j.val) = decide (j.val = i.val + 1) := by
      by_cases hij : j.val = i.val + 1
      · simp [hij]
      · rw [decide_eq_false hij, beq_eq_false_iff_ne]
        intro heq; exact hij (encodeNat_injective heq).symm
    rw [hbeq]
    by_cases hij : j.val = i.val + 1
    · rw [if_pos (decide_eq_true hij), if_pos hi, if_pos hij]
    · rw [if_neg (by simp [hij]), if_pos hi, if_neg hij]
  · rw [if_neg (by simp [hi]), natToUnaryBounded_encodeNat j.isLt.le, encodeList_eq_encodeList_id,
      listGetWord_encodeList j.val _ (by simp; omega), List.getElem_map, List.getElem_ofFn,
      intSubWord_encodeInt]
    simp [hi]

private def localKronColWord (sq : Word) : Word :=
  let wq := unaryToNatWord (sndWord sq)
  let wd'' := fst (fst sq)
  let wdNat'' := fst (sndWord (fst sq))
  let p1' := fst (sndWord (sndWord (fst sq)))
  let p2' := fst (sndWord (sndWord (sndWord (fst sq))))
  let wf'' := sndWord (sndWord (sndWord (sndWord (fst sq))))
  let dmq := natDivModWord wq wdNat''
  let q1 := fst dmq
  let q2 := sndWord dmq
  intMulWord (localCompanionEntryWord wd'' wf'' p1' q1)
    (localCompanionEntryWord wd'' wf'' p2' q2)

/-- Build `encodeFinMatrix encodeInt (localKronMat f)` from `wf = encodeIntPoly D_p f` (`0 < f.natDegree`). -/
def localKronMatWord (wf : Word) : Word :=
  let wd := intPolyDegUnaryWord wf
  let wdNat := unaryToNatWord wd
  let wd2 := unaryMulWord wd wd
  ofFnUnaryWithWord (fun sp =>
    let wp := unaryToNatWord (sndWord sp)
    let wd' := fst (fst sp)
    let wdNat' := fst (sndWord (fst sp))
    let wd2' := fst (sndWord (sndWord (fst sp)))
    let wf' := sndWord (sndWord (sndWord (fst sp)))
    let dmp := natDivModWord wp wdNat'
    let p1 := fst dmp
    let p2 := sndWord dmp
    ofFnUnaryWithWord localKronColWord
      wd2' (pair wd' (pair wdNat' (pair p1 (pair p2 wf')))))
    wd2 (pair wd (pair wdNat (pair wd2 wf)))

theorem localKronMatWord_encodeIntPoly {D_p : ℕ} (f : ℤ[X]) (hf : f.natDegree ≤ D_p)
    (hf0 : 0 < f.natDegree) :
    localKronMatWord (Decision.encodeIntPoly D_p f) =
      encodeFinMatrix encodeInt (localKronMat f) := by
  unfold localKronMatWord
  dsimp only
  rw [intPolyDegUnaryWord_encodeIntPoly f hf, unaryToNatWord_unary, unaryMulWord_unary,
    ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_encodeList_id, List.ofFn_eq_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro p _
  simp only [fst_pair, sndWord_pair, unaryToNatWord_unary, natDivModWord_encodeNat,
    ofFnUnaryWithWord_eq]
  conv_rhs => rw [List.ofFn_eq_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro q _
  unfold localKronColWord
  simp only [fst_pair, sndWord_pair, unaryToNatWord_unary, natDivModWord_encodeNat,
    localKronMat, Function.comp_apply]
  have hp1 : p.val / f.natDegree < f.natDegree := Nat.div_lt_of_lt_mul p.isLt
  have hp2 : p.val % f.natDegree < f.natDegree := Nat.mod_lt _ hf0
  have hq1 : q.val / f.natDegree < f.natDegree := Nat.div_lt_of_lt_mul q.isLt
  have hq2 : q.val % f.natDegree < f.natDegree := Nat.mod_lt _ hf0
  have hsym_p : finProdFinEquiv.symm p = (⟨p.val / f.natDegree, hp1⟩, ⟨p.val % f.natDegree, hp2⟩) := rfl
  have hsym_q : finProdFinEquiv.symm q = (⟨q.val / f.natDegree, hq1⟩, ⟨q.val % f.natDegree, hq2⟩) := rfl
  rw [hsym_p, hsym_q,
    localCompanionEntryWord_spec f hf ⟨p.val / f.natDegree, hp1⟩ ⟨q.val / f.natDegree, hq1⟩,
    localCompanionEntryWord_spec f hf ⟨p.val % f.natDegree, hp2⟩ ⟨q.val % f.natDegree, hq2⟩,
    intMulWord_encodeInt]

theorem polyTime_localKronMat (kit : PolyTimeKit) {ff : Word → Word} (hf : TMPolyTime ff) :
    TMPolyTime (fun x => localKronMatWord (ff x)) := by
  have hEntry : PolyTimeKit → ∀ {fd ff_ fn1 fn2 : Word → Word},
      TMPolyTime fd → TMPolyTime ff_ → TMPolyTime fn1 → TMPolyTime fn2 →
      TMPolyTime (fun s => localCompanionEntryWord (fd s) (ff_ s) (fn1 s) (fn2 s)) := by
    intro kit' fd ff_ fn1 fn2 hd hff hn1 hn2
    have hlt := polyTime_natLt kit' (polyTime_natAdd kit' hn1 (kit'.const (encodeNat 1)))
      (polyTime_unaryToNat kit' hd)
    have h1 := kit'.ite (kit'.wordEq (polyTime_natAdd kit' hn1 (kit'.const (encodeNat 1))) hn2)
      (kit'.const (encodeInt 1)) (kit'.const (encodeInt 0))
    have h2 := polyTime_intSub kit' (kit'.const (encodeInt 0))
      (polyTime_listGet kit' (polyTime_natToUnaryBounded kit' hd hn2) hff)
    refine tmpoly_congr (fun s => ?_) (kit'.ite hlt h1 h2)
    unfold localCompanionEntryWord
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hCol : TMPolyTime localKronColWord := by
    have wq := polyTime_unaryToNat kit kit.snd
    have wd'' := kit.comp kit.fst kit.fst
    have wdNat'' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have p1' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have p2' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
    have wf'' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
    have dmq := polyTime_natDivMod kit wq wdNat''
    exact polyTime_intMul kit (hEntry kit wd'' wf'' p1' (kit.comp kit.fst dmq))
      (hEntry kit wd'' wf'' p2' (kit.comp kit.snd dmq))
  have hRow : TMPolyTime (fun sp =>
      let wp := unaryToNatWord (sndWord sp)
      let wd' := fst (fst sp)
      let wdNat' := fst (sndWord (fst sp))
      let wd2' := fst (sndWord (sndWord (fst sp)))
      let wf' := sndWord (sndWord (sndWord (fst sp)))
      let dmp := natDivModWord wp wdNat'
      let p1 := fst dmp
      let p2 := sndWord dmp
      ofFnUnaryWithWord localKronColWord wd2' (pair wd' (pair wdNat' (pair p1 (pair p2 wf'))))) := by
    have wp := polyTime_unaryToNat kit kit.snd
    have wd' := kit.comp kit.fst kit.fst
    have wdNat' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have wd2' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have wf' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have dmp := polyTime_natDivMod kit wp wdNat'
    exact polyTime_ofFnUnaryWith2 kit hCol wd2'
      (kit.pair_fun wd' (kit.pair_fun wdNat' (kit.pair_fun (kit.comp kit.fst dmp) (kit.pair_fun (kit.comp kit.snd dmp) wf'))))
  have wd := polyTime_intPolyDegUnary kit hf
  have wdNat := polyTime_unaryToNat kit wd
  have wd2 := polyTime_unaryMul kit wd wd
  exact polyTime_ofFnUnaryWith2 kit hRow wd2 (kit.pair_fun wd (kit.pair_fun wdNat (kit.pair_fun wd2 hf)))

end PolyAndMatrixOps

end SLC.Unconditional.VerifiersB
end
