import SLC.Paper.IntegerLift

/-! Explicit size bounds for the finite-lifting modulus in terms of the
degree-one basis rows supplied by Lemma 34. -/

namespace SLC.IntegerLift
open Polynomial Finset

private theorem line (q : ℤ[X]) (h : q.natDegree ≤ 1) :
    q = C (q.coeff 0) + C (q.coeff 1)*X := by
  ext k
  match k with
  | 0 => simp
  | 1 => rw [coeff_add,coeff_mul_X,coeff_C,coeff_C]; simp
  | k+2 =>
    rw [coeff_add,coeff_mul_X,coeff_C,coeff_C,coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem times_line {p q : ℤ[X]} {m n : ℤ}
    (hp : ∀ k, |p.coeff k| ≤ m) (hq : ∀ k, |q.coeff k| ≤ n) (hd : q.natDegree ≤ 1)
    (k : ℕ) : |(p*q).coeff k| ≤ m * (2*n) := by
  have est (i j : ℕ) : |p.coeff i * q.coeff j| ≤ m*n := by
    rw [abs_mul]
    exact mul_le_mul (hp i) (hq j) (abs_nonneg _) ((abs_nonneg _).trans (hp i))
  conv_lhs => rw [line q hd,mul_add,← mul_assoc,coeff_add,coeff_mul_C]
  cases k with
  | zero =>
    rw [coeff_mul_X_zero,add_zero]
    have h := est 0 0
    have := abs_nonneg (p.coeff 0 * q.coeff 0)
    rw [two_mul,mul_add]
    omega
  | succ k =>
    rw [coeff_mul_X,coeff_mul_C,two_mul,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (est _ _) (est _ _))

variable {R N : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] in
private theorem prod_lines (s : Finset R) (f : R → ℤ[X]) {H : ℤ}
    (h : ∀ i k, |(f i).coeff k| ≤ H) (d : ∀ i, (f i).natDegree ≤ 1) :
    ∀ k, |(∏ i ∈ s, f i).coeff k| ≤ (2*H)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [prod_empty,coeff_one,card_empty,pow_zero]
    split <;> norm_num
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ,mul_comm (f i)]
    exact times_line ih (h i) (d i)

theorem det_height (A : Matrix R R ℤ[X]) {H : ℤ}
    (h : ∀ i j k, |(A i j).coeff k| ≤ H) (d : ∀ i j, (A i j).natDegree ≤ 1) (k : ℕ) :
    |A.det.coeff k| ≤ (Fintype.card R).factorial * (2*H)^(Fintype.card R) := by
  rw [Matrix.det_apply,finset_sum_coeff]
  apply (abs_sum_le_sum_abs _ _).trans
  have e : ∑ _σ : Equiv.Perm R, (2*H)^(Fintype.card R) =
      (Fintype.card R).factorial * (2*H)^(Fintype.card R) := by
    simp [Fintype.card_perm]
  rw [← e]
  apply sum_le_sum
  intro σ _
  have u := prod_lines univ (fun i => A (σ i) i) (fun i => h (σ i) i) (fun i => d (σ i) i) k
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simpa [hs,Units.smul_def] using u

variable (E : Matrix R N ℤ[X]) (I : R → N)

theorem modulus_height {H : ℕ} (nz : (E.submatrix id I).det ≠ 0)
    (h : ∀ i j k, |(E i j).coeff k| ≤ (H : ℤ)) (d : ∀ i j, (E i j).natDegree ≤ 1) :
    modulus E I ≤ (Fintype.card R).factorial * (2*H)^(Fintype.card R) := by
  let G := E.submatrix id I
  have hd : (modulus E I : ℤ) ∣ |G.det.leadingCoeff| := by
    rw [← Int.natCast_natAbs,Int.dvd_natAbs,modulus_eq]
    exact content_dvd_coeff G.det.natDegree
  have ht := det_height G (fun i j => h i (I j)) (fun i j => d i (I j)) G.det.natDegree
  rw [coeff_natDegree] at ht
  have hh := (Int.le_of_dvd (abs_pos.mpr (leadingCoeff_ne_zero.mpr nz)) hd).trans ht
  exact_mod_cast hh

theorem minor_injective (nz : (E.submatrix id I).det ≠ 0) : Function.Injective I := by
  intro i j e
  by_contra h
  apply nz
  apply Matrix.det_zero_of_column_eq h
  intro k
  simp [e]

theorem modulus_bits [Fintype N] {L : ℕ} (nz : (E.submatrix id I).det ≠ 0)
    (h : ∀ i j k, |(E i j).coeff k| ≤ (2 : ℤ)^L) (d : ∀ i j, (E i j).natDegree ≤ 1) :
    (modulus E I).log2 + 1 ≤ (Fintype.card N + (L+1))*Fintype.card N + 1 := by
  let r := Fintype.card R
  let n := Fintype.card N
  have rn : r ≤ n := Fintype.card_le_of_injective _ (minor_injective E I nz)
  have hm : modulus E I ≤ 2^((n+(L+1))*n) := by
    calc
      modulus E I ≤ r.factorial * (2*2^L)^r :=
        modulus_height E I (H := 2^L) nz (by simpa using h) d
      _ ≤ (2^n)^r * (2^(L+1))^r := by
        rw [pow_succ' 2 L]
        exact Nat.mul_le_mul_right _
          ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (rn.trans Nat.lt_two_pow_self.le) r))
      _ = 2^((n+(L+1))*r) := by rw [← mul_pow,← pow_add,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ rn)
  have lt := hm.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  exact (Nat.log2_lt (modulus_pos E I nz).ne').mpr lt

end SLC.IntegerLift
