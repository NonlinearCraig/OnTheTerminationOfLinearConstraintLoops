import SLC.Paper.LocalInteger
import SLC.FinitePath
import Mathlib.Data.Fintype.Sum

/-!
# Testing the last edge of an integer path

An initial polyhedron S is read on the diagonal (x,x). No box of allowed
states is supplied. An additional family T is read on the last edge only.
-/

namespace SLC.Reachable.Integral
variable {n r s q : ℕ} (P : Rows n r) (S : Rows n s) (T : Rows n q)

def start : Set (Vec n) := {x | S.Step x x}

def reach := edges P.Step (start S)

abbrev Block (n t : ℕ) := Fin (t+2) × Fin n → ℤ

def pair (t : ℕ) (j k : Fin (t+2)) : Block n t →+ Vec n × Vec n where
  toFun u := (fun i => u (j,i),fun i => u (k,i))
  map_zero' := rfl
  map_add' _ _ := rfl

def unroll (t : ℕ) : Fin s ⊕ Fin (t+1) × Fin r ⊕ Fin q → (Block n t →+ ℤ) :=
  Sum.elim (fun i => (S.lhs i).comp (pair t 0 0))
    (Sum.elim (fun j => (P.lhs j.2).comp (pair t j.1.castSucc j.1.succ))
      fun i => (T.lhs i).comp (pair t ⟨t,by omega⟩ (Fin.last _)))

def right (t : ℕ) : Fin s ⊕ Fin (t+1) × Fin r ⊕ Fin q → ℤ :=
  Sum.elim S.rhs (Sum.elim (fun j => P.rhs j.2) T.rhs)

def check (t : ℕ) : Bool := Feasibility.check (unroll P S T t) (right P S T t)

def read (t : ℕ) (u : Block n t) (j : ℕ) : Vec n :=
  if h : j < t+2 then fun i => u (⟨j,h⟩,i) else 0

theorem check_iff (t : ℕ) :
    check P S T t = true ↔ ∃ u : ℕ → Vec n, u 0 ∈ start S ∧
      (∀ j < t+1, P.Step (u j) (u (j+1))) ∧ T.Step (u t) (u (t+1)) := by
  rw [check,Feasibility.check_iff]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨read t u,?_,?_,?_⟩
    · intro i
      simp only [read,dif_pos (show 0 < t+2 by omega)]
      exact h (.inl i)
    · intro j hj i
      simp only [read,dif_pos (show j < t+2 by omega),dif_pos (show j+1 < t+2 by omega)]
      exact h (.inr (.inl (⟨j,hj⟩,i)))
    · intro i
      simp only [read,dif_pos (show t < t+2 by omega),dif_pos (show t+1 < t+2 by omega)]
      exact h (.inr (.inr i))
  · rintro ⟨u,h0,edges,last⟩
    refine ⟨fun p => u p.1.val p.2,?_⟩
    rintro (i|⟨j,i⟩|i)
    · exact h0 i
    · exact edges j.val j.isLt i
    · exact last i

theorem cap_iff (N : ℕ) : check P S P N = false ↔
    ∀ t x, x ∈ layer P.Step (start S) t → t ≤ N := by
  rw [← Bool.not_eq_true,check_iff]
  constructor
  · intro no t x hx
    by_contra! lt
    obtain ⟨u,init,run,_⟩ := (layer_iff _ _ _ _).mp hx
    exact no ⟨u,init,fun j hj => run j (hj.trans_le lt),run N lt⟩
  · rintro h ⟨u,init,run,_⟩
    exact Nat.not_succ_le_self _ (h (N+1) _ ((layer_iff _ _ _ _).mpr ⟨u,init,run,rfl⟩))

def avoids (N : ℕ) : Bool := decide (∀ t : Fin N, check P S T t.val = false)

theorem avoids_iff {N : ℕ} (cap : check P S P N = false) :
    avoids P S T N = true ↔ ∀ x y, reach P S x y → ¬ T.Step x y := by
  unfold avoids
  rw [decide_eq_true_eq]
  simp_rw [← Bool.not_eq_true,check_iff]
  constructor
  · rintro h x y ⟨⟨t,hx⟩,edge⟩ bad
    have lt : t < N := (cap_iff P S N).mp cap (t+1) y ⟨x,hx,edge⟩
    obtain ⟨u,init,run,rfl⟩ := (layer_iff _ _ _ _).mp hx
    let v := fun i => if i ≤ t then u i else y
    apply h ⟨t,lt⟩
    refine ⟨v,by simpa [v] using init,?_,by simpa [v] using bad⟩
    intro j hj
    change j < t+1 at hj
    by_cases l : j < t
    · simpa [v,l.le,show j+1 ≤ t by omega] using run j l
    · have : j = t := by omega
      subst j
      simpa [v] using edge
  · rintro h t ⟨u,init,run,bad⟩
    exact h _ _ ⟨⟨t.val,(layer_iff _ _ _ _).mpr
      ⟨u,init,fun j hj => run j (by omega),rfl⟩⟩,run t.val (by omega)⟩ bad

end SLC.Reachable.Integral

