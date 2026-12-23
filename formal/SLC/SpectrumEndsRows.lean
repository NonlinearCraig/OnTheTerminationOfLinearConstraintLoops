import SLC.SpectrumEndsCore

/-!
# Integer inequalities for the endpoint examples

The number of rows is fixed. Only a right-hand side depends on a
finite runtime parameter. Two opposite weak inequalities impose each
equation. There is no upper bound on the target of the last edge.
-/

namespace SLC.SpectrumEnds

open SLC.Ranking

private def src {d : ℕ} (i : Fin d) : Vec d × Vec d →+ ℤ :=
  AddMonoidHom.mk' (fun x => x.1 i) (fun _ _ => rfl)

private def tgt {d : ℕ} (i : Fin d) : Vec d × Vec d →+ ℤ :=
  AddMonoidHom.mk' (fun x => x.2 i) (fun _ _ => rfl)

def boxRows (t : ℕ) : Rows 2 8 where
  lhs := ![src 0,-src 0,src 1,-src 1,
    tgt 0-src 0-src 1-src 1,src 0+src 1+src 1-tgt 0,tgt 1-src 1,src 1-tgt 1]
  rhs := ![0,1-(t : ℤ),0,-1,-1,1,0,0]

def downRows (cap : Option ℕ) : Rows 1 4 where
  lhs := ![src 0,if cap.isSome then -src 0 else 0,tgt 0-src 0,src 0-tgt 0]
  rhs := ![1,-((cap.getD 0 : ℕ) : ℤ),-1,1]

def identityRows : Rows 1 2 where
  lhs := ![tgt 0-src 0,src 0-tgt 0]
  rhs := ![0,0]

theorem boxRows_eq (t : ℕ) : (boxRows t).Step = box t := by
  funext x y
  apply propext
  simp [Rows.Step,boxRows,box,Fin.forall_fin_succ,src,tgt]
  omega

theorem downRows_eq (cap : Option ℕ) : (downRows cap).Step = down cap := by
  funext x y
  apply propext
  cases cap <;> simp [Rows.Step,downRows,down,upper,Fin.forall_fin_succ,src,tgt] <;> omega

theorem identityRows_eq : identityRows.Step = identity := by
  funext x y
  apply propext
  simp [Rows.Step,identityRows,identity,Fin.forall_fin_succ,src,tgt]
  omega

/-- Infinite depth and finite runtime, including t = 1. -/
theorem box_realizes {t : ℕ} (ht : 1 ≤ t) :
    HasEdge (boxRows t).Step ∧ Deterministic (boxRows t).Step ∧
    ¬ HasDepth (boxRows t).Step ∧ Runtime (boxRows t).Step t ∧
    ¬ Nontermination (boxRows t).Step := by
  rw [boxRows_eq]
  exact ⟨⟨_,_,(box_edges ht).1⟩,box_det t,box_depth ht,box_runtime t,(box_runtime t).terminates⟩

/-- Depth one and finite runtime. -/
theorem down_realizes {t : ℕ} (ht : 1 ≤ t) :
    HasEdge (downRows (some t)).Step ∧ Deterministic (downRows (some t)).Step ∧
    DepthOne (downRows (some t)).Step ∧ Runtime (downRows (some t)).Step t ∧
    ¬ Nontermination (downRows (some t)).Step := by
  rw [downRows_eq]
  exact ⟨down_edge (by unfold upper; omega),down_det _,down_depth _,down_runtime _,down_terminates _⟩

/-- Depth one and arbitrarily long finite paths, with no infinite run. -/
theorem down_unbounded_realizes :
    HasEdge (downRows none).Step ∧ Deterministic (downRows none).Step ∧
    DepthOne (downRows none).Step ∧ Unbounded (downRows none).Step ∧
    ¬ Nontermination (downRows none).Step := by
  rw [downRows_eq]
  exact ⟨down_edge trivial,down_det _,down_depth _,down_unbounded,down_terminates _⟩

/-- Infinite depth and infinite runtime. -/
theorem identity_realizes :
    HasEdge identityRows.Step ∧ Deterministic identityRows.Step ∧
    ¬ HasDepth identityRows.Step ∧ Unbounded identityRows.Step ∧
    Nontermination identityRows.Step := by
  rw [identityRows_eq]
  exact ⟨⟨0,0,rfl⟩,identity_det,identity_depth,identity_unbounded,0,identity_forever⟩

end SLC.SpectrumEnds
