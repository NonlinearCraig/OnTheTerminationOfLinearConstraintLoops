import SLC.Paper.IntegerHullTimeDual
import SLC.Paper.BoundedGraphLP

/-! The binomial-coefficient LP has integer rows of height at most
twice the input height, on n(|J|+1) scalar coordinates. -/

namespace SLC.IntegerHull.Runtime

open Finset
variable {I : Type} [Fintype I] {n H : ℕ}

def rows (A : I → Vec n) (i : I) : QVec n →ₗ[ℚ] ℚ :=
  Chain.row (fun j => (A i j:ℚ))

def polarity (p : Test I) : ℤ := if p.2.2 then 1 else if p.1.val = 0 then 1 else -1

abbrev Col (I : Type) [Fintype I] (n : ℕ) := Level I × Fin n

def entries (A B : I → Vec n) (p : Test I) (j : Col I n) : ℤ :=
  polarity p * ((if j.1.val = p.1.val then A p.2.1 j.2 + B p.2.1 j.2 else 0)
    + if j.1.val = p.1.val+1 then B p.2.1 j.2 else 0)

def target (c : I → ℤ) (p : Test I) : ℤ :=
  if p.1.val = 0 then c p.2.1 else 0

theorem target_eq (c : I → ℤ) (p : Test I) :
    (target c p:ℚ) = rhs (fun i => (c i:ℚ)) p := by
  simp [target,rhs,apply_ite (fun z : ℤ => (z:ℚ))]

theorem entry_bound (A B : I → Vec n)
    (ha : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i j, (B i j).natAbs ≤ H)
    (p : Test I) (j : Col I n) : (entries A B p j).natAbs ≤ 2*H := by
  have pm : (polarity p).natAbs = 1 := by unfold polarity; split_ifs <;> rfl
  rw [entries,Int.natAbs_mul,pm,one_mul]
  have := ha p.2.1 j.2
  have := hb p.2.1 j.2
  split_ifs <;> omega

theorem entry_eval (A B : I → Vec n) (p : Test I) (x : ℕ → QVec n) :
    ∑ j : Col I n, (entries A B p j:ℚ) * x j.1.val j.2 = system (rows A) (rows B) p x := by
  let i := p.2.1
  let k := p.1.val
  let s := Fintype.card I
  have pm : (polarity p:ℚ) = sign p.1.val p.2.2 := by
    unfold polarity sign
    split_ifs <;> simp
  have inner (j : Level I) :
      (∑ l, (entries A B p (j,l):ℚ) * x j.val l) =
      sign k p.2.2 * ((if j.val = k then (rows A + rows B) i (x j.val) else 0)
        + if j.val = k+1 then rows B i (x j.val) else 0) := by
    simp only [entries,pm,Int.cast_mul,Int.cast_add,apply_ite (fun z : ℤ => (z:ℚ)),
      Int.cast_zero,mul_assoc,← mul_sum,add_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_ite_irrel,sum_const_zero,Pi.add_apply,LinearMap.add_apply,rows,Chain.row_apply]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [inner,← mul_sum,sum_add_distrib]
  have select (f : ℕ → ℚ) (t : ℕ) :
      (∑ j : Level I, if j.val = t then f j.val else 0) = if t ≤ s then f t else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = t then f j else 0)]
    simp [s]
  rw [select (fun j => (rows A + rows B) i (x j)) k,
    select (fun j => rows B i (x j)) (k+1),if_pos (show k ≤ s from Nat.le_of_lt_succ p.1.isLt)]
  rfl

def columns (n s : ℕ) := 2*((s+1)*n)+1

theorem integer_program (A B : I → Vec n) (c : I → ℤ) (pos : 1 ≤ H)
    (ha : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i j, (B i j).natAbs ≤ H)
    (hc : ∀ i, (c i).natAbs ≤ H) {U : ℚ}
    (long : Long (rows A) (rows B) (fun i => (c i:ℚ)) U) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Box.radius (columns n (Fintype.card I)) (2*H) ∧
      ∃ z : ℕ → Vec n, ∀ p, (q:ℚ) * rhs (fun i => (c i:ℚ)) p ≤
        system (rows A) (rows B) p (fun j => castVec (z j)) := by
  obtain ⟨x,hx⟩ := program _ _ _ long
  have h (p : Test I) : (target c p).natAbs ≤ 2*H := by
    have := hc p.2.1
    unfold target
    split <;> omega
  obtain ⟨q,hq,small,u,hu⟩ := Box.small_feasible (entries A B) (target c) (2*H)
    (by omega) (entry_bound A B ha hb) h
    ⟨fun j => x j.1.val j.2,fun p => by rw [entry_eval,target_eq]; exact hx p⟩
  let z (t : ℕ) : Vec n := if ht : t < Fintype.card I + 1 then fun j => u (⟨t,ht⟩,j) else 0
  have eq (j : Col I n) : castVec (z j.1.val) j.2 = (u j:ℚ) := by
    simp only [castVec,z,dif_pos j.1.isLt]
  refine ⟨q,hq,?_,z,fun p => ?_⟩
  · simpa only [Col,Level,Fintype.card_prod,Fintype.card_fin,columns] using small
  · rw [← entry_eval,← target_eq]
    simp only [eq]
    exact hu p

end SLC.IntegerHull.Runtime
