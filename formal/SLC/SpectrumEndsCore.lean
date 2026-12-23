import SLC.Covers
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The endpoint cases of the joint spectrum

Depth one uses the decrement with an optional upper guard. For infinite
depth the bounded two-dimensional system has paths of precisely the
lengths 0 through t. The identity supports all lengths at a single start.
All guards are source guards, so the last target may lie outside the box.
-/

namespace SLC.SpectrumEnds

open SLC.Ranking

variable {n t d : ℕ}

def Deterministic {X : Type} (R : X → X → Prop) :=
  ∀ x y z, R x y → R x z → y = z

def HasEdge {X : Type} (R : X → X → Prop) := ∃ x y, R x y

def DepthOne (R : Vec d → Vec d → Prop) :=
  ∃ f : Affine d, Multiphase (k := 0) R (fun _ => f.eval)

theorem DepthOne.finite {R : Vec d → Vec d → Prop} (h : DepthOne R) : HasDepth R := by
  obtain ⟨f,hf⟩ := h
  exact ⟨0,fun _ => f,hf⟩

def Runtime {X : Type} (R : X → X → Prop) (t : ℕ) : Prop :=
  ∀ n, (∃ x, PathFrom R x n) ↔ n ≤ t

def Unbounded {X : Type} (R : X → X → Prop) : Prop :=
  ∀ n, ∃ x, PathFrom R x n

theorem Runtime.terminates {X : Type} {R : X → X → Prop} (h : Runtime R t) :
    ¬ Nontermination R := by
  rintro ⟨x,run⟩
  exact (Nat.not_succ_le_self t) ((h (t+1)).mp ⟨x,run_deep R run (t+1)⟩)

/-! ## D = 1 -/

def upper : Option ℕ → ℤ → Prop
  | none, _ => True
  | some t, z => z ≤ (t : ℤ)

def down (cap : Option ℕ) (x y : Vec 1) : Prop :=
  1 ≤ x 0 ∧ upper cap (x 0) ∧ y 0 = x 0 - 1

theorem down_det (cap : Option ℕ) : Deterministic (down cap) := by
  intro x y z e f
  funext i
  fin_cases i
  exact e.2.2.trans f.2.2.symm

theorem down_edge {cap : Option ℕ} (h : upper cap 1) : HasEdge (down cap) :=
  ⟨fun _ => 1,fun _ => 0,le_rfl,h,rfl⟩

theorem down_depth (cap : Option ℕ) : DepthOne (down cap) := by
  refine ⟨⟨fun _ => 1,0⟩,fun x y e => ⟨0,?_,?_,?_⟩⟩
  · simp [Affine.eval,show 0 ≤ x 0 by have := e.1; omega]
  · intro i h
    exact (not_lt_of_ge (Fin.zero_le i) h).elim
  · intro i _
    simp [Affine.eval,e.2.2]

private theorem down_bound {cap : Option ℕ} {z : Vec 1} (h : PathFrom (down cap) z (n+1)) :
    (n : ℤ) + 1 ≤ z 0 ∧ upper cap (z 0) := by
  obtain ⟨x,rfl,run⟩ := h
  have pos (j : ℕ) (hj : j ≤ n) : x j 0 = x 0 0 - (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [(run j (by omega)).2.2,ih (by omega)]
      omega
  have last := (run n (by omega)).1
  rw [pos n le_rfl] at last
  exact ⟨by omega,(run 0 (by omega)).2.1⟩

theorem down_terminates (cap : Option ℕ) : ¬ Nontermination (down cap) := by
  rintro ⟨x,h⟩
  have := (down_bound (run_deep _ h ((x 0).toNat+1))).1
  omega

private theorem down_path {cap : Option ℕ} (h : upper cap n) :
    ∃ x, PathFrom (down cap) x n := by
  refine ⟨_,fun i _ => (n : ℤ) - i,rfl,fun i hi => ?_⟩
  dsimp only [down]
  refine ⟨by omega,?_,by omega⟩
  cases cap with
  | none => trivial
  | some t => unfold upper at h ⊢; omega

theorem down_runtime (t : ℕ) : Runtime (down (some t)) t := by
  intro n
  constructor
  · rintro ⟨z,h⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨lo,hi⟩ := down_bound h
      unfold upper at hi
      omega
  · intro le
    exact down_path (cap := some t) (by unfold upper; omega)

theorem down_unbounded : Unbounded (down none) :=
  fun _ => down_path (cap := none) trivial

/-! ## D = ∞ and T finite -/

def box (t : ℕ) (x y : Vec 2) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ (t : ℤ) - 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
  y 0 = x 0 + 2 * x 1 - 1 ∧ y 1 = x 1

theorem box_det (t : ℕ) : Deterministic (box t) := by
  rintro x y z ⟨_,_,_,_,u,v⟩ ⟨_,_,_,_,m,n⟩
  funext i
  fin_cases i
  · exact u.trans m.symm
  · exact v.trans n.symm

theorem box_edges (ht : 1 ≤ t) :
    box t ![0,0] ![-1,0] ∧ box t ![0,1] ![1,1] := by
  simp [box]
  omega

theorem box_depth (ht : 1 ≤ t) : ¬ HasDepth (box t) := by
  apply opposite (box_edges ht).1 (box_edges ht).2
  funext i
  fin_cases i <;> rfl

private theorem box_bound {z : Vec 2} (h : PathFrom (box t) z (n+1)) : n+1 ≤ t := by
  obtain ⟨x,rfl,run⟩ := h
  have v (j : ℕ) (hj : j ≤ n) : x j 1 = x 0 1 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (run j (by omega)).2.2.2.2.2.trans (ih (by omega))
  have pos (j : ℕ) (hj : j ≤ n) :
      x j 0 = if x 0 1 = 0 then x 0 0 - (j : ℤ) else x 0 0 + (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lo := (run 0 (by omega)).2.2.1
      have hi := (run 0 (by omega)).2.2.2.1
      rw [(run j (by omega)).2.2.2.2.1,v j (by omega),ih (by omega)]
      split <;> omega
  have first := run 0 (by omega)
  have last := run n (by omega)
  unfold box at first last
  rw [pos n le_rfl] at last
  split at last <;> omega

theorem box_runtime (t : ℕ) : Runtime (box t) t := by
  intro n
  constructor
  · rintro ⟨x,h⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact box_bound h
  · intro le
    refine ⟨_,fun j => ![(j : ℤ),1],rfl,fun j hj => ?_⟩
    simp [box]
    omega

/-! ## D = T = ∞ -/

def identity (x y : Vec 1) : Prop := y 0 = x 0

theorem identity_det : Deterministic identity := by
  intro x y z e f
  funext i
  fin_cases i
  exact e.trans f.symm

theorem identity_depth : ¬ HasDepth identity :=
  opposite (x := 0) (y := 0) (z := 0) (w := 0) rfl rfl (by simp)

theorem identity_forever : RunFrom identity 0 := ⟨fun _ => 0,rfl,fun _ => rfl⟩

theorem identity_unbounded : Unbounded identity := fun n => ⟨0,run_deep _ identity_forever n⟩

end SLC.SpectrumEnds
