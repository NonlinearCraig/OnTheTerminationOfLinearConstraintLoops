import SLC.Concise.GuardChecked
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Appendix C cyclotomic order bound and parameter-free orbit checker

For any complex root of unity `ζ` whose minimal polynomial over `ℚ` has degree
at most `n`, its multiplicative order `m` satisfies `Nat.totient m ≤ n` and
`m ≤ 2 * (Nat.totient m) ^ 2 ≤ 2 * n ^ 2`, so `m` divides
`universalPeriod n = lcm(1, ..., max 1 (2 * n ^ 2))`.
Consequently, whenever all characteristic roots of the recovered integral
matrix are zero or roots of unity, `GuardOrbit.Poly M (universalPeriod n) n`
holds automatically and `autoChecked P` decides termination without external
period or multiplicity parameters.
-/

namespace SLC.Concise.GuardOrbit

open Labels Polynomial Matrix

/-- Odd natural numbers satisfy `m ≤ φ(m)^2`. -/
theorem odd_totient_sq_bound {m : ℕ} (hm : Odd m) : m ≤ (Nat.totient m) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hm
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hdvd : p ∣ m := Nat.minFac_dvd m
    let k := m / p
    have hk_mul : p * k = m := Nat.mul_div_cancel' hdvd
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd' with h2 | hodd
      · exfalso
        rw [h2] at hdvd
        exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hm
      · exact hodd
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      have hne2 : p ≠ 2 := by
        intro h2'
        rw [h2'] at hp_odd
        exact (by decide : ¬ Odd 2) hp_odd
      omega
    have hk_lt : k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
    have hk_odd : Odd k := by
      rw [← hk_mul] at hm
      exact (Nat.odd_mul.mp hm).2
    have hih : k ≤ (Nat.totient k) ^ 2 := ih k hk_lt hk_odd
    rw [← hk_mul]
    by_cases hpk : p ∣ k
    · rw [Nat.totient_mul_of_prime_of_dvd hpk, mul_pow]
      have hp_sq : p ≤ p ^ 2 := by nlinarith
      exact Nat.mul_le_mul hp_sq hih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk, mul_pow]
      have hp_sq : p ≤ (p - 1) ^ 2 := by
        have hsub : p - 1 + 1 = p := by omega
        nlinarith
      exact Nat.mul_le_mul hp_sq hih

/-- Every natural number `m` satisfies `m ≤ 2 * φ(m)^2`. -/
theorem totient_sq_bound (m : ℕ) : m ≤ 2 * (Nat.totient m) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp
    · rcases Nat.even_or_odd (m + 1) with heven | hodd
      · obtain ⟨k, hk⟩ := heven
        have hk2 : 2 * k = m + 1 := by omega
        have hk_lt : k < m + 1 := by omega
        rw [← hk2]
        rcases Nat.even_or_odd k with hk_even | hk_odd
        · rw [Nat.totient_two_mul_of_even hk_even]
          have hih := ih k hk_lt
          calc
            2 * k ≤ 2 * (2 * (Nat.totient k) ^ 2) := Nat.mul_le_mul_left 2 hih
            _ ≤ 2 * (2 * Nat.totient k) ^ 2 := by ring_nf; omega
        · rw [Nat.totient_two_mul_of_odd hk_odd]
          exact Nat.mul_le_mul_left 2 (odd_totient_sq_bound hk_odd)
      · exact (odd_totient_sq_bound hodd).trans (by omega)

/-- Universal cyclotomic period `lcm(1, ..., max 1 (2 * n ^ 2))`. -/
def universalPeriod (n : ℕ) : ℕ :=
  (Finset.Icc 1 (max 1 (2 * n ^ 2))).lcm id

theorem universalPeriod_pos (n : ℕ) : 0 < universalPeriod n := by
  rw [universalPeriod, Nat.pos_iff_ne_zero]
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨x, hx, hx0⟩ := h0
  rw [Finset.mem_Icc] at hx
  change x = 0 at hx0
  omega

theorem dvd_universalPeriod {m n : ℕ} (hm : 0 < m) (hphi : Nat.totient m ≤ n) :
    m ∣ universalPeriod n := by
  have hm_le : m ≤ max 1 (2 * n ^ 2) := by
    have hsq := totient_sq_bound m
    have hnsq : (Nat.totient m) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hphi 2
    exact (hsq.trans (Nat.mul_le_mul_left 2 hnsq)).trans (le_max_right 1 (2 * n ^ 2))
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm, hm_le⟩)

theorem universalPeriod_le_pow (n : ℕ) :
    universalPeriod n ≤ (max 1 (2 * n ^ 2)) ^ (max 1 (2 * n ^ 2)) := by
  set N := max 1 (2 * n ^ 2)
  have hprod_pos : 0 < ∏ x ∈ Finset.Icc 1 N, x :=
    Finset.prod_pos fun x hx => (Finset.mem_Icc.mp hx).1
  have hdvd : universalPeriod n ∣ ∏ x ∈ Finset.Icc 1 N, x :=
    Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem id hx
  refine (Nat.le_of_dvd hprod_pos hdvd).trans ?_
  calc
    ∏ x ∈ Finset.Icc 1 N, x ≤ ∏ _x ∈ Finset.Icc 1 N, N :=
      Finset.prod_le_prod' fun x hx => (Finset.mem_Icc.mp hx).2
    _ = N ^ (Finset.Icc 1 N).card := by rw [Finset.prod_const]
    _ = N ^ N := by rw [Nat.card_Icc]; simp

theorem universalPeriod_le_two_pow (n : ℕ) :
    universalPeriod n ≤ 2 ^ ((2 * n ^ 2 + 1) ^ 2) := by
  set N := max 1 (2 * n ^ 2)
  have hN1 : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hN2 : N ≤ 2 * n ^ 2 + 1 := max_le (by omega) (by omega)
  have hpow : N ^ N ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left hN1 N
  rw [← pow_mul] at hpow
  have hexp : N * N ≤ (2 * n ^ 2 + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hN2 hN2
  exact (universalPeriod_le_pow n).trans
    (hpow.trans (Nat.pow_le_pow_right (by decide) hexp))

/-- The integral matrix representing an additive endomorphism `M : Vec n →+ Vec n`. -/
def mat {n : ℕ} (M : Vec n →+ Vec n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => M (Rows.unitVec j) i

private theorem mulVecLin_mat {n : ℕ} (M : Vec n →+ Vec n) :
    Matrix.mulVecLin (mat M) = T M := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j, mat M i j * x j) = M x i
  rw [Labels.entry M x i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mat, mul_comm]

private theorem mulVecLin_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix.mulVecLin (A * B) = Matrix.mulVecLin A * Matrix.mulVecLin B := by
  apply LinearMap.ext
  intro v
  change (A * B) *ᵥ v = A *ᵥ (B *ᵥ v)
  rw [Matrix.mulVec_mulVec]

private theorem mulVecLin_one {n : ℕ} :
    Matrix.mulVecLin (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  apply LinearMap.ext
  intro v
  change (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ v = v
  rw [Matrix.one_mulVec]

private theorem mulVecLin_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix.mulVecLin (A - B) = Matrix.mulVecLin A - Matrix.mulVecLin B := by
  apply LinearMap.ext
  intro v
  change (A - B) *ᵥ v = A *ᵥ v - B *ᵥ v
  rw [Matrix.sub_mulVec]

private theorem mulVecLin_zero {n : ℕ} :
    Matrix.mulVecLin (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := by
  apply LinearMap.ext
  intro v
  change (0 : Matrix (Fin n) (Fin n) ℤ) *ᵥ v = 0
  rw [Matrix.zero_mulVec]

private theorem mulVecLin_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Matrix.mulVecLin (A ^ k) = (Matrix.mulVecLin A) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mulVecLin_one]
  | succ k ih => rw [pow_succ, pow_succ, mulVecLin_mul, ih]

private theorem matrix_map_one {n : ℕ} (f : ℤ →+* ℂ) :
    (1 : Matrix (Fin n) (Fin n) ℤ).map f = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem matrix_map_sub {n : ℕ} (f : ℤ →+* ℂ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A - B).map f = A.map f - B.map f := by
  ext i j
  simp

private theorem matrix_map_mul {n : ℕ} (f : ℤ →+* ℂ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrix_map_pow {n : ℕ} (f : ℤ →+* ℂ) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    (A ^ k).map f = (A.map f) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, matrix_map_one]
  | succ k ih => rw [pow_succ, pow_succ, matrix_map_mul, ih]

private theorem prod_X_sub_C_dvd_mul_pow {R : Type*} [CommRing R]
    (f g : R[X]) (r : Multiset R) (h : ∀ z ∈ r, X - C z ∣ f ∨ X - C z ∣ g) :
    (r.map (fun z => X - C z)).prod ∣ f ^ r.card * g ^ r.card := by
  induction r using Multiset.induction_on with
  | empty => simp
  | @cons z r ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', pow_succ']
    have hfg : f * f ^ r.card * (g * g ^ r.card) = (f * g) * (f ^ r.card * g ^ r.card) := by ring
    rw [hfg]
    refine mul_dvd_mul ?_ (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rcases h z (Multiset.mem_cons_self z r) with hf | hg
    · exact dvd_mul_of_dvd_left hf g
    · exact dvd_mul_of_dvd_right hg f

/-- Spectral criterion for `GuardOrbit.Poly M (universalPeriod n) n`: if every
complex characteristic root of `M` is `0` or a root of unity, then
`(T M ^ universalPeriod n - 1) ^ n * T M ^ n = 0`. -/
theorem poly_of_cyclotomic_roots {n : ℕ} (M : Vec n →+ Vec n)
    (hroots : ∀ z ∈ ((mat M).map (Int.castRingHom ℂ)).charpoly.roots,
      z = 0 ∨ ∃ m : ℕ, 0 < m ∧ z ^ m = 1) :
    Poly M (universalPeriod n) n := by
  let A : Matrix (Fin n) (Fin n) ℤ := mat M
  let Aℚ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map (Int.castRingHom ℂ)
  have hmap_char : Aℂ.charpoly = Aℚ.charpoly.map (algebraMap ℚ ℂ) := by
    have hA : Aℂ = Aℚ.map (algebraMap ℚ ℂ) := by
      ext i j
      simp [Aℂ, Aℚ]
    rw [hA, Matrix.charpoly_map]
  let p := universalPeriod n
  have hroot_pow : ∀ z ∈ Aℂ.charpoly.roots, z = 0 ∨ z ^ p = 1 := by
    intro z hz
    rcases hroots z hz with rfl | ⟨m, hm_pos, hzm⟩
    · exact Or.inl rfl
    · right
      have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, hzm⟩
      let m₀ := orderOf z
      have hm₀_pos : 0 < m₀ := orderOf_pos_iff.mpr hfin
      have hprim : IsPrimitiveRoot z m₀ := IsPrimitiveRoot.orderOf z
      have hmin : Polynomial.cyclotomic m₀ ℚ = minpoly ℚ z :=
        Polynomial.cyclotomic_eq_minpoly_rat hprim hm₀_pos
      have haeval : Polynomial.aeval z Aℚ.charpoly = 0 := by
        have hmem := (Polynomial.mem_roots Aℂ.charpoly_monic.ne_zero).mp hz
        rw [Polynomial.IsRoot.def, hmap_char] at hmem
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hmem
      have hdvd_char : Polynomial.cyclotomic m₀ ℚ ∣ Aℚ.charpoly := by
        rw [hmin]
        exact minpoly.dvd ℚ z haeval
      have hdeg : (Polynomial.cyclotomic m₀ ℚ).natDegree ≤ Aℚ.charpoly.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_char Aℚ.charpoly_monic.ne_zero
      rw [Polynomial.natDegree_cyclotomic m₀ ℚ, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin] at hdeg
      obtain ⟨k, hk⟩ := dvd_universalPeriod hm₀_pos hdeg
      rw [show p = m₀ * k from hk, pow_mul, pow_orderOf_eq_one, one_pow]
  have hdvd_poly : Aℂ.charpoly ∣ (X ^ p - 1) ^ n * X ^ n := by
    have hsplit := IsAlgClosed.splits Aℂ.charpoly
    have hprod : Aℂ.charpoly = (Aℂ.charpoly.roots.map (fun z => X - C z)).prod :=
      hsplit.eq_prod_roots_of_monic Aℂ.charpoly_monic
    have hcard : Aℂ.charpoly.roots.card = n := by
      rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdvd_roots := prod_X_sub_C_dvd_mul_pow (X ^ p - 1) X Aℂ.charpoly.roots fun z hz => by
      rcases hroot_pow z hz with rfl | hzp
      · right
        simp
      · left
        exact Polynomial.dvd_iff_isRoot.mpr (by simp [hzp])
    rw [hcard] at hdvd_roots
    rwa [hprod]
  have hmatℂ : (Aℂ ^ p - 1) ^ n * Aℂ ^ n = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd_poly
    have hzero := congrArg (Polynomial.aeval Aℂ) hQ
    rw [map_mul, map_mul, Matrix.aeval_self_charpoly, zero_mul] at hzero
    simpa [map_pow, map_sub, map_one, Polynomial.aeval_X] using hzero
  have hmatℤ : (A ^ p - 1) ^ n * A ^ n = 0 := by
    ext i j
    have hmap : ((A ^ p - 1) ^ n * A ^ n).map (Int.castRingHom ℂ) =
        (Aℂ ^ p - 1) ^ n * Aℂ ^ n := by
      rw [matrix_map_mul, matrix_map_pow, matrix_map_pow, matrix_map_sub,
        matrix_map_pow, matrix_map_one]
    have hcast : (((((A ^ p - 1) ^ n * A ^ n) i j) : ℤ) : ℂ) = 0 := by
      change (((A ^ p - 1) ^ n * A ^ n).map (Int.castRingHom ℂ)) i j = 0
      rw [hmap, hmatℂ]
      rfl
    exact Int.cast_eq_zero.mp hcast
  unfold Poly
  have hlin := congrArg Matrix.mulVecLin hmatℤ
  rw [mulVecLin_mul, mulVecLin_pow, mulVecLin_pow, mulVecLin_sub, mulVecLin_pow,
    mulVecLin_one, mulVecLin_zero] at hlin
  dsimp only [A, p] at hlin
  simpa [mulVecLin_mat] using hlin

/-- Parameter-free verified termination checker using `universalPeriod n` and `n`. -/
def autoChecked {n r : ℕ} (P : Rows n r) : Option Bool :=
  checked P (universalPeriod n) n

theorem autoChecked_reports {n r : ℕ} (P : Rows n r) {answer : Bool}
    (ok : autoChecked P = some answer) :
    answer = true ↔ ¬Nontermination P.Step :=
  reports P ok

theorem autoChecked_total_of_roots {n r : ℕ} (P : Rows n r)
    (hf : Functional P) (bd : ∃ M, RealDeviation P M)
    (hroots : ∀ z ∈ ((mat (chosen P)).map (Int.castRingHom ℂ)).charpoly.roots,
      z = 0 ∨ ∃ m : ℕ, 0 < m ∧ z ^ m = 1) :
    ∃ answer, autoChecked P = some answer ∧ (answer = true ↔ ¬Nontermination P.Step) :=
  total P hf bd (universalPeriod_pos n) (poly_of_cyclotomic_roots (chosen P) hroots)

end SLC.Concise.GuardOrbit
