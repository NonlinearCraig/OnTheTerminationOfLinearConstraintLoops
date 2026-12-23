import SLC.Paper.PeriodicSize
import Mathlib.Data.Nat.Choose.Sum

/-!
# An elementary quadratic upper bound for the indexed primes

Every positive common multiple of the first n+1 integers is at least
2^n. If all primes up to N come from a list of s primes, taking the
largest power at most N for each prime gives a common multiple bounded
by N^s. Together these estimates give the polynomial dimension bound
needed by the SAT construction.
-/

namespace SLC.Periodic
open Finset

namespace PrimeBound

/-- The denominator of a finite difference of reciprocal integers. -/
private def denom (u k : ℕ) := u * (u+k).choose k

private theorem difference {u k M : ℕ} (left : denom u k ∣ M)
    (right : denom (u+1) k ∣ M) : denom u (k+1) ∣ M := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  have e1 : (k+1) * denom u (k+1) = (u+k+1) * denom u k := by
    unfold denom
    rw [← Nat.add_assoc]
    calc
      _ = u * ((u+k+1).choose (k+1) * (k+1)) := by ring
      _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
  have e2 : (k+1) * denom u (k+1) = u * denom (u+1) k := by
    unfold denom
    rw [← Nat.add_assoc,show u+1+k = u+k+1 by omega]
    calc
      _ = u * ((u+k+1).choose (k+1) * (k+1)) := by ring
      _ = _ := by
        rw [Nat.choose_succ_right_eq,show u+k+1-k = u+1 by omega]
        ring
  have step : denom u (k+1)*a = denom u (k+1)*b + M := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,e1]
    calc
      _ = (u+k+1) * M := by rw [ha,Nat.mul_assoc]
      _ = u*M + (k+1)*M := by ring
      _ = _ := by
        congr 1
        rw [← e1,e2,hb,Nat.mul_assoc]
  have sub := Nat.dvd_sub (dvd_mul_right (denom u (k+1)) a) (dvd_mul_right _ b)
  rwa [step,Nat.add_sub_cancel_left] at sub

private theorem denoms {n M : ℕ} (h : ∀ u, 0 < u → u ≤ n → u ∣ M)
    (u k : ℕ) (hu : 0 < u) (le : u+k ≤ n) : denom u k ∣ M := by
  induction k generalizing u with
  | zero => simpa only [denom,Nat.choose_zero_right,mul_one] using h u hu le
  | succ k ih => exact difference (ih u hu (by omega)) (ih (u+1) (by omega) (by omega))

theorem common_lower {n M : ℕ} (pos : 0 < M)
    (h : ∀ u, 0 < u → u ≤ n+1 → u ∣ M) : 2^n ≤ M := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [← Nat.sum_range_choose,Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ range (n+1), M := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have d := denoms h (n+1-i) i (by omega) (by omega)
      unfold denom at d
      rw [show n+1-i+i = n+1 by omega] at d
      rw [mul_comm,Nat.choose_mul_succ_eq,mul_comm]
      exact Nat.le_of_dvd pos d
    _ = _ := by simp

private theorem exponent {p N : ℕ} (hp : 2 ≤ p) (hn : 0 < N) :
    ∃ e, p^e ≤ N ∧ ∀ j, p^j ≤ N → j ≤ e := by
  have ge (j : ℕ) : j+1 ≤ p^j := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul ih hp
      omega
  let S := (range N).filter fun j => p^j ≤ N
  have nonempty : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hn,by simpa using hn⟩⟩
  obtain ⟨e,he,maximal⟩ := exists_max_image S id nonempty
  exact ⟨e,(mem_filter.mp he).2,fun j hj =>
    maximal j (mem_filter.mpr ⟨mem_range.mpr ((ge j).trans hj),hj⟩)⟩

private theorem extract {p : ℕ} (hp : 2 ≤ p) (t : ℕ) (ht : 0 < t) :
    ∃ a d, 0 < d ∧ t = p^a * d ∧ ¬ p ∣ d := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : p ∣ t
    · obtain ⟨d,rfl⟩ := h
      have pd : 0 < d := Nat.pos_of_mul_pos_left ht
      have lt : d < p*d := by have := Nat.mul_le_mul_right d hp; omega
      obtain ⟨a,b,pb,eq,no⟩ := ih d lt pd
      exact ⟨a+1,b,pb,by rw [eq,pow_succ',mul_assoc],no⟩
    · exact ⟨0,t,ht,by simp,h⟩

theorem common_upper {N : ℕ} (hn : 0 < N) {s : ℕ} (p : Moduli s) (S : Finset (Fin s)) :
    ∃ M, 0 < M ∧ M ≤ N^S.card ∧ ∀ t, 0 < t → t ≤ N →
      (∀ q, Nat.Prime q → q ∣ t → ∃ i ∈ S, p.p i = q) → t ∣ M := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,by decide,by simp,?_⟩
    intro t ht _ factors
    by_cases h : t = 1
    · subst t; exact dvd_refl _
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨i,hi,_⟩ := factors q hq d
    exact (notMem_empty i hi).elim
  | @insert i S ni ih =>
    obtain ⟨M,pm,bound,universal⟩ := ih
    obtain ⟨e,small,big⟩ := exponent (p.big i) hn
    refine ⟨p.p i ^ e * M,Nat.mul_pos (Nat.pow_pos (p.pos _)) pm,?_,?_⟩
    · rw [card_insert_of_notMem ni,pow_succ']
      exact Nat.mul_le_mul small bound
    intro t pos le factors
    obtain ⟨a,d,pd,eq,no⟩ := extract (p.big i) t pos
    have dd : d ∣ t := eq ▸ dvd_mul_left _ _
    have ad : p.p i ^ a ∣ t := eq ▸ dvd_mul_right _ _
    have low := big a ((Nat.le_of_dvd pos ad).trans le)
    rw [eq]
    refine mul_dvd_mul (pow_dvd_pow _ low) (universal d pd ((Nat.le_of_dvd pos dd).trans le) ?_)
    intro q hq qd
    obtain ⟨j,hj,pj⟩ := factors q hq (dvd_trans qd dd)
    rcases mem_insert.mp hj with rfl|hj
    · exact (no (pj.symm ▸ qd)).elim
    · exact ⟨j,hj,pj⟩

theorem covered {q s : ℕ} (hq : q.Prime) (lt : q < primeAt s) :
    ∃ i : Fin s, primeAt i.val = q := by
  induction s with
  | zero =>
    rw [primeAt] at lt
    exact (Nat.find_min (Nat.exists_infinite_primes 2) lt ⟨hq.two_le,hq⟩).elim
  | succ i ih =>
    rcases lt_trichotomy q (primeAt i) with h|h|h
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j.castSucc,hj⟩
    · exact ⟨Fin.last i,h.symm⟩
    · rw [primeAt] at lt
      exact (Nat.find_min (Nat.exists_infinite_primes (primeAt i+1)) lt ⟨h,hq⟩).elim

end PrimeBound

theorem primeAt_le (s : ℕ) : primeAt s ≤ 8*(s+1)^2+1 := by
  by_contra! bad
  let n := 8*(s+1)^2
  obtain ⟨M,pm,lim,all⟩ := PrimeBound.common_upper (Nat.succ_pos n) (firstPrimes s) univ
  simp only [card_univ,Fintype.card_fin] at lim
  have lower : 2^n ≤ M := by
    apply PrimeBound.common_lower pm
    intro t pt le
    apply all t pt le
    intro q hq d
    obtain ⟨i,eq⟩ := PrimeBound.covered hq (((Nat.le_of_dvd pt d).trans le).trans_lt bad)
    exact ⟨i,mem_univ _,eq⟩
  have two (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have hi : n+1 ≤ 2^(4+s*2) := by
    rw [pow_add,pow_mul]
    have h := Nat.pow_le_pow_left (two s) 2
    unfold n
    have l : 0 < (s+1)^2 := by positivity
    omega
  have exp : (4+s*2)*s < n := by unfold n; nlinarith
  apply (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) exp).not_ge
  rw [pow_mul 2 (4+s*2) s]
  exact lower.trans (lim.trans (Nat.pow_le_pow_left hi _))

theorem Formula.polynomial_size {s c : ℕ} (F : Formula s c) :
    let p := firstPrimes s
    let S := F.schedule p
    let H := 8*(s+1)^2+1
    Fintype.card S.Cell ≤ (s+c)*H^3 ∧
    Fintype.card S.Vars ≤ (s+c)*H^3+1 ∧
    Fintype.card S.Row ≤ 3+(s+c)*H^3*4 ∧ p.total-1 < 2^(H*s) := by
  have h (i : Fin s) : (firstPrimes s).p i ≤ 8*(s+1)^2+1 :=
    (primeAt_strict i.isLt).le.trans (primeAt_le s)
  obtain ⟨a,b,d⟩ := F.count (firstPrimes s) (Nat.succ_pos _) h
  exact ⟨a,b,d,(firstPrimes s).clock_bound h⟩

end SLC.Periodic
