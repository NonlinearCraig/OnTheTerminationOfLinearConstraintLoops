import SLC.Concise.LabelsFinite
import SLC.Concise.Bit

/-!
# Testing the integer branching promises, Section 14.1

A violation for k-1 successors is witnessed by one common source
and k pairwise different targets. Preserve a signed unit separation
for each pair while applying Lemma 66 in (k+1)n variables. The final
finite test does not have to enumerate the signed separations.
-/
namespace SLC.Branching.Successors
open Finset IntegerHull.Box

variable {n r k b : ℕ}
abbrev Col (k n : ℕ) := Option (Fin k) × Fin n
abbrev dim (k n : ℕ) := Fintype.card (Col k n)

theorem dimension (k n : ℕ) : dim k n = (k+1)*n := by simp [dim,Col]

def collision (P : Rows n r) (k : ℕ) : Prop :=
  ∃ (x : Vec n) (y : Fin k → Vec n), (∀ i, P.Step x (y i)) ∧ Function.Injective y

def unpack (x : Col k n → ℤ) (a : Option (Fin k)) : Vec n := fun j => x (a,j)

def pack (x : Vec n) (y : Fin k → Vec n) : Col k n → ℤ
  | (none,j) => x j
  | (some i,j) => y i j

private def system (P : Rows n r) (i : Fin k) (u : Fin r) : Col k n → ℤ
  | (none,j) => P.A u j
  | (some l,j) => if l = i then P.B u j else 0

private theorem row (P : Rows n r) (i : Fin k) (u : Fin r) (x : Col k n → ℤ) :
    ∑ j, system P i u j * x j = P.lhs u (unpack x none, unpack x (some i)) := by
  rw [P.lhs_eq,Fintype.sum_prod_type,Fintype.sum_option]
  simp [system,unpack,ite_mul,sum_ite_irrel]

private def sep (i j : Fin k) (l : Fin n) (c : Col k n) : ℤ :=
  (if c = (some i,l) then 1 else 0) - (if c = (some j,l) then 1 else 0)

private theorem sep_eval (i j : Fin k) (l : Fin n) (x : Col k n → ℤ) :
    ∑ c, sep i j l c * x c = x (some i,l) - x (some j,l) := by
  simp [sep,sub_mul,ite_mul,sum_sub_distrib]

private theorem witness (x : Col k n → ℤ)
    (inj : Function.Injective (fun i => unpack x (some i))) (i j : Fin k) :
    ∃ c : Col k n → ℤ, (∀ l, (c l).natAbs ≤ 1) ∧
      (if i = j then 0 else 1) ≤ ∑ l, c l * x l ∧
      ∀ z : Col k n → ℤ, (if i = j then 0 else 1) ≤ ∑ l, c l * z l →
        unpack z (some i) = unpack z (some j) → i = j := by
  by_cases eq : i = j
  · exact ⟨0,by simp,by simp [eq],fun _ _ _ => eq⟩
  have ne : unpack x (some i) ≠ unpack x (some j) := fun e => eq (inj e)
  obtain ⟨l,lt⟩ := Function.ne_iff.mp ne
  have pick (a b : Fin k) (h : x (some b,l) < x (some a,l))
      (e : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) :
      (∀ u, (sep a b l u).natAbs ≤ 1) ∧
      (if i = j then 0 else 1) ≤ ∑ u, sep a b l u * x u ∧
      ∀ z : Col k n → ℤ, (if i = j then 0 else 1) ≤ ∑ u, sep a b l u * z u →
        unpack z (some i) = unpack z (some j) → i = j := by
    simp only [if_neg eq,sep_eval]
    refine ⟨fun u => ?_,by omega,fun z h' hz => ?_⟩
    · unfold sep
      split_ifs <;> decide
    · have hh : z (some i,l) = z (some j,l) := congrFun hz l
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rcases lt_or_gt_of_ne lt with h|h
  · exact ⟨_,pick j i h (Or.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨_,pick i j h (Or.inl ⟨rfl,rfl⟩)⟩

def width (k n b : ℕ) := Short.bits (dim k n) b

theorem compress (P : Rows n r) (hp : Height P (2^b)) (h : collision P k) :
    ∃ x : Col k n → ℤ, (∀ i, P.Step (unpack x none) (unpack x (some i))) ∧
      Function.Injective (fun i => unpack x (some i)) ∧
      ∀ j, (x j).natAbs < 2 ^ width k n b := by
  classical
  obtain ⟨x,y,ok,inj⟩ := h
  let z := pack x y
  choose c small good keep using witness z (show Function.Injective
    (fun i => unpack z (some i)) from inj)
  let I := (Fin k × Fin r) ⊕ (Fin k × Fin k)
  let A : I → Col k n → ℤ := Sum.elim (fun p => system P p.1 p.2) (fun p => c p.1 p.2)
  let B : I → ℤ := Sum.elim (fun p => P.rhs p.2) (fun p => if p.1 = p.2 then 0 else 1)
  let e := Fintype.equivFin (Col k n)
  let U (i : I) (j : Fin (dim k n)) := A i (e.symm j)
  have one : 1 ≤ (2:ℕ)^b := Nat.pow_pos (by decide)
  have ha (i : I) (j) : (U i j).natAbs ≤ 2^b := by
    unfold U
    rcases i with ⟨a,u⟩|⟨a,l⟩
    · rcases e.symm j with ⟨_|s,t⟩
      · exact (hp u).2.1 t
      · change (if s = a then P.B u t else 0).natAbs ≤ _
        split
        · exact (hp u).2.2 t
        · simp
    · exact (small a l _).trans one
  have hb (i : I) : (B i).natAbs ≤ 2^b := by
    rcases i with ⟨a,u⟩|⟨a,l⟩
    · exact (hp u).1
    · change (if a = l then (0:ℤ) else 1).natAbs ≤ _
      split <;> simp [one]
  have sat : Short.Good U B (fun j => z (e.symm j)) := by
    intro i
    unfold U
    rw [Equiv.sum_comp e.symm (fun l => A i l * z l)]
    rcases i with ⟨a,u⟩|⟨a,l⟩
    · change P.rhs u ≤ ∑ l, system P a u l * z l
      rw [row]
      exact ok a u
    · exact good a l
  obtain ⟨w,feas,fit⟩ := Short.integer U B ha hb ⟨_,sat⟩
  let f (l) := w (e l)
  have valid (i : I) : B i ≤ ∑ l, A i l * f l := by
    have hw := feas i
    rw [← Equiv.sum_comp e.symm (fun l => A i l * f l)]
    simpa only [f,e.apply_symm_apply] using hw
  refine ⟨f,fun i u => ?_,fun {i j} eq => keep i j f (valid (.inr (i,j))) eq,fun l => fit _⟩
  rw [← row]
  exact valid (.inl (i,u))

end SLC.Branching.Successors
