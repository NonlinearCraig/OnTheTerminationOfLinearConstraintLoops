import SLC.Paper.AffineThresholdScale
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Sigma

/-!
# Periodic marking of a 3-CNF formula

There is one block per variable and one per clause. A clause block has
period the product over its distinct variables, so repeated literals
require no extra factors. The residues zero and one encode false and true.
-/

namespace SLC.Periodic
open Finset

variable {s c : ℕ}

/-- The next prime is selected by its least possible value. -/
noncomputable def nextPrime (a : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes a)

noncomputable def primeAt : ℕ → ℕ
  | 0 => nextPrime 2
  | j+1 => nextPrime (primeAt j + 1)

theorem nextPrime_spec (a : ℕ) : a ≤ nextPrime a ∧ Nat.Prime (nextPrime a) :=
  Nat.find_spec (Nat.exists_infinite_primes a)

theorem primeAt_prime (i : ℕ) : Nat.Prime (primeAt i) := by
  cases i <;> rw [primeAt] <;> exact (nextPrime_spec _).2

theorem primeAt_strict : StrictMono primeAt := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [primeAt]
  exact (nextPrime_spec _).1

structure Moduli (s : ℕ) where
  p : Fin s → ℕ
  big : ∀ i, 2 ≤ p i
  cop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)

noncomputable def firstPrimes (s : ℕ) : Moduli s where
  p i := primeAt i.val
  big i := (primeAt_prime _).two_le
  cop i j ne := by
    rw [(primeAt_prime i.val).coprime_iff_not_dvd,
      Nat.prime_dvd_prime_iff_eq (primeAt_prime _) (primeAt_prime _)]
    exact fun eq => ne (Fin.ext (primeAt_strict.injective eq))

namespace Moduli

variable (p : Moduli s)

def total : ℕ := ∏ i, p.p i

theorem pos (i) : 0 < p.p i := Nat.lt_of_succ_lt (p.big i)

theorem total_pos : 0 < p.total := prod_pos fun i _ => p.pos i

theorem total_ge (hs : 1 ≤ s) : 2 ≤ p.total := by
  let i : Fin s := ⟨0,hs⟩
  exact (p.big i).trans (Nat.le_of_dvd p.total_pos (dvd_prod_of_mem _ (mem_univ i)))

private theorem cop_prod (i : Fin s) (S : Finset (Fin s)) (h : i ∉ S) :
    Nat.Coprime (p.p i) (∏ j ∈ S, p.p j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S nj ih =>
    rw [prod_insert nj,Nat.coprime_mul_iff_right]
    simp only [mem_insert,not_or] at h
    exact ⟨p.cop i j h.1,ih h.2⟩

private theorem combine (x : Fin s → Bool) (S : Finset (Fin s)) :
    ∃ t < ∏ i ∈ S, p.p i, ∀ i ∈ S, t ≡ (x i).toNat [MOD p.p i] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i S ni ih =>
    obtain ⟨t,ht,g⟩ := ih
    let d := p.cop_prod i S ni
    let r := Nat.chineseRemainder d (x i).toNat t
    rw [prod_insert ni]
    refine ⟨r.val,Nat.chineseRemainder_lt_mul d _ _ (p.pos i).ne'
      (Nat.zero_lt_of_lt ht).ne',?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact r.property.1
    · exact (r.property.2.of_dvd (dvd_prod_of_mem _ hj)).trans (g j hj)

theorem realizes (x : Fin s → Bool) :
    ∃ t < p.total, ∀ i, t % p.p i = (x i).toNat := by
  obtain ⟨t,ht,h⟩ := p.combine x univ
  refine ⟨t,ht,fun i => ?_⟩
  have small : (x i).toNat < p.p i := by
    have b := p.big i
    cases x i <;> simp <;> omega
  exact Eq.trans (h i (mem_univ _)) (Nat.mod_eq_of_lt small)

end Moduli

structure Formula (s c : ℕ) where
  var : Fin c → Fin 3 → Fin s
  goal : Fin c → Fin 3 → Bool

namespace Formula

variable (F : Formula s c) (p : Moduli s)

def Satisfiable : Prop :=
  ∃ x : Fin s → Bool, ∀ j, ∃ l, x (F.var j l) = F.goal j l

abbrev Block (s c : ℕ) := Fin s ⊕ Fin c

def support (j : Fin c) : Finset (Fin s) := univ.image (F.var j)

theorem support_card (j : Fin c) : (F.support j).card ≤ 3 :=
  card_image_le.trans (by simp)

def period : Block s c → ℕ
  | .inl i => p.p i
  | .inr j => ∏ i ∈ F.support j, p.p i

theorem period_pos (b : Block s c) : 0 < F.period p b := by
  cases b with
  | inl i => exact p.pos i
  | inr j => exact prod_pos fun i _ => p.pos i

theorem divides (j : Fin c) (l : Fin 3) : p.p (F.var j l) ∣ F.period p (.inr j) :=
  dvd_prod_of_mem _ (mem_image_of_mem (F.var j) (mem_univ l))

def flag : Block s c → ℕ → Bool
  | .inl i,t => decide (1 < t % p.p i)
  | .inr j,t => decide (∀ l, t % p.p (F.var j l) ≤ 1 ∧
      t % p.p (F.var j l) ≠ (F.goal j l).toNat)

theorem flag_period (b : Block s c) (t : ℕ) :
    F.flag p b (t % F.period p b) = F.flag p b t := by
  cases b with
  | inl i => simp only [flag,period,Nat.mod_mod]
  | inr j =>
    have same (l : Fin 3) :
        (t % F.period p (.inr j)) % p.p (F.var j l) = t % p.p (F.var j l) :=
      (Nat.mod_modEq _ _).of_dvd (F.divides p j l)
    simp only [flag,same]

theorem unmarked_iff :
    (∃ t < p.total, ∀ b, F.flag p b t = false) ↔ F.Satisfiable := by
  constructor
  · rintro ⟨t,_,no⟩
    have valid (i : Fin s) : t % p.p i ≤ 1 := by
      simpa [flag] using no (.inl i)
    let x := fun i => decide (t % p.p i = 1)
    have read (i) : (x i).toNat = t % p.p i := by
      have := valid i
      by_cases h : t % p.p i = 1
      · simp [x,h]
      · simp [x,show t % p.p i = 0 by omega]
    refine ⟨x,fun j => ?_⟩
    by_contra! bad
    have all (l) : t % p.p (F.var j l) ≤ 1 ∧
        t % p.p (F.var j l) ≠ (F.goal j l).toNat := by
      refine ⟨valid _,?_⟩
      rw [← read]
      intro eq
      apply bad l
      cases hx : x (F.var j l) <;> cases hg : F.goal j l <;> simp_all only [Bool.toNat_false,
        Bool.toNat_true,Nat.zero_ne_one,Nat.one_ne_zero]
    have yes : F.flag p (.inr j) t = true := decide_eq_true all
    exact Bool.noConfusion (yes.symm.trans (no _))
  · rintro ⟨x,sat⟩
    obtain ⟨t,ht,h⟩ := p.realizes x
    refine ⟨t,ht,?_⟩
    rintro (i|j)
    · simp only [flag,h]
      cases x i <;> decide
    · obtain ⟨l,val⟩ := sat j
      apply decide_eq_false
      intro bad
      exact (bad l).2 ((h _).trans (congrArg Bool.toNat val))

end Formula
end SLC.Periodic
