import SLC.Paper.ChainLattice
import SLC.Paper.Transfer

/-!
# Paths in a cone (Lemma 28)

For every positive depth d we prove equivalence to the absence of a
rational path of length d+1. This gives the finite and infinite cases at
once for a nonempty slice. The height may be any rational linear form.
-/

namespace SLC.Chain.Cone

open SLC.Transfer SLC.Ranking

variable {n : ℕ} {I : Type}
  (A B : I → Fin n → ℚ) (h : Fin n → ℚ)

/-- A rational polyhedral cone, in homogeneous rows. -/
def Homogeneous (x y : Fin n → ℚ) : Prop :=
  ∀ i, 0 ≤ ratRows A i x + ratRows B i y

def Slice (x y : Fin n → ℚ) : Prop :=
  1 ≤ row h x ∧ Homogeneous A B x y

/-- Only monotonicity on the positive slice is needed. -/
def Increases : Prop :=
  ∀ x y, Slice A B h x y → row h x ≤ row h y

/-- Left and right matrices for the displacement loop. Its extra
inequality imposes the lower bound 1 on the source height. -/
def left : Option I → Fin n → ℚ
  | none => h
  | some i => A i - B i

def right : Option I → Fin n → ℚ
  | none => 0
  | some i => B i

def rhs : Option I → ℚ
  | none => 1
  | some _ => 0

private theorem at_height (x y : Fin n → ℚ) :
    ratRows (left A B h) none x + ratRows (right B) none x + ratRows (right B) none y =
      row h x := by
  simp [ratRows,left,right,row_apply]

private theorem at_cone (i : I) (x y : Fin n → ℚ) :
    ratRows (left A B h) (some i) x + ratRows (right B) (some i) x +
      ratRows (right B) (some i) y = ratRows A i x + ratRows B i y := by
  simp [ratRows,left,right,row_apply,sub_mul,Finset.sum_sub_distrib]

/-- Matrix presentation of the loop (X,X') with (X,X'−X) in R. -/
theorem edge_iff (x z : Fin n → ℚ) :
    Edge (ratRows (left A B h)) (ratRows (right B)) rhs x z ↔ Slice A B h x (z-x) := by
  have eq (i : Option I) :
      ratRows (left A B h) i x + ratRows (right B) i z =
      ratRows (left A B h) i x + ratRows (right B) i x + ratRows (right B) i (z-x) := by
    rw [map_sub]
    linarith
  constructor
  · intro p
    have first := p none
    rw [eq,at_height] at first
    refine ⟨first,fun i => ?_⟩
    have q := p (some i)
    rw [eq,at_cone] at q
    exact q
  · rintro ⟨hg,hc⟩ (_|i)
    · rw [eq,at_height]
      exact hg
    · rw [eq,at_cone]
      exact hc i

theorem displacement_iff_path (mon : Increases A B h) (d : ℕ) :
    Displacements (ratRows (left A B h)) (ratRows (right B)) rhs d ↔
      ∃ x, PathFrom (Slice A B h) x (d+1) := by
  constructor
  · rintro ⟨x,y,first,later⟩
    let z (t : ℕ) : Fin n → ℚ := Nat.casesOn t x y
    refine ⟨x,z,rfl,?_⟩
    intro t ht
    induction t with
    | zero =>
      have hg := first none
      rw [at_height] at hg
      refine ⟨hg,fun i => ?_⟩
      have hc := first (some i)
      rw [at_cone] at hc
      exact hc
    | succ t ih =>
      have prev := ih (by omega)
      refine ⟨prev.1.trans (mon _ _ prev),fun i => ?_⟩
      have hc := later t (by omega) (some i)
      rw [at_cone] at hc
      exact hc
  · rintro ⟨_,z,_,path⟩
    refine ⟨z 0,fun t => z (t+1),?_,?_⟩
    · rintro (_|i)
      · rw [at_height]
        exact (path 0 (Nat.succ_pos _)).1
      · rw [at_cone]
        exact (path 0 (Nat.succ_pos _)).2 i
    · intro j hj
      have v := path (j+1) (Nat.succ_lt_succ hj)
      rintro (_|i)
      · rw [at_height]
        exact zero_le_one.trans v.1
      · rw [at_cone]
        exact v.2 i

def IntegerSlice (x y : Vec n) : Prop := Slice A B h (castVec x) (castVec y)

theorem closed : ClosedAdd (IntegerSlice A B h) := by
  intro x y u v p q
  unfold IntegerSlice
  rw [castVec_add,castVec_add]
  constructor
  · rw [map_add]
    linarith only [p.1,q.1]
  · intro i
    rw [map_add,map_add]
    linarith only [p.2 i,q.2 i]

/-- Clear all denominators at once. Scaling up by a positive integer
preserves the lower height threshold. -/
theorem integer_path {d : ℕ} {x : Fin n → ℚ} (p : PathFrom (Slice A B h) x d) :
    ∃ z, PathFrom (IntegerSlice A B h) z d := by
  obtain ⟨u,_,e⟩ := p
  obtain ⟨m,z,hm,hz⟩ := clear_path u d
  have big : (1 : ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨z 0,z,rfl,?_⟩
  intro j hj
  unfold IntegerSlice
  rw [hz _ hj.le,hz _ hj]
  obtain ⟨hh,hc⟩ := e j hj
  constructor
  · rw [map_smul,smul_eq_mul]
    exact one_le_mul_of_one_le_of_one_le big hh
  · intro i
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add]
    exact mul_nonneg (Nat.cast_nonneg _) (hc i)

/-- The depth predicates are compared at the same positive value k+1. -/
def IntegerDepth (k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → Affine n,
    Multiphase (fun x z => IntegerSlice A B h x (z-x)) (fun i => (f i).eval)

def RationalDepth (k : ℕ) : Prop :=
  ∃ a b, Rank (K := ℚ) (Edge (ratRows (left A B h)) (ratRows (right B)) rhs) (k+1) a b

def RealDepth (k : ℕ) : Prop :=
  ∃ a b, Rank (K := ℝ) (Edge (realRows (left A B h)) (realRows (right B)) (realRhs rhs))
    (k+1) a b

def BoundedBy (k : ℕ) : Prop :=
  ∀ x, ¬ PathFrom (Slice A B h) x (k+1+1)

theorem integer_to_bound {k : ℕ} (p : IntegerDepth A B h k) : BoundedBy A B h k := by
  obtain ⟨f,rank⟩ := p
  intro x path
  obtain ⟨z,pz⟩ := integer_path A B h path
  exact integer_bound (closed A B h) rank z pz

/-- The single forbidden length is equivalent to the bound on every
finite path, since every longer path has such a prefix. -/
theorem boundedBy_iff (k : ℕ) :
    BoundedBy A B h k ↔ ∀ x l, PathFrom (Slice A B h) x l → l ≤ k+1 := by
  constructor
  · rintro bound x l ⟨z,hz,path⟩
    by_contra! long
    exact bound x ⟨z,hz,fun i hi => path i (hi.trans_le long)⟩
  · intro bound x p
    exact Nat.not_succ_le_self (k+1) (bound x _ p)

variable [Fintype I]

theorem rational_to_integer {k : ℕ} (p : RationalDepth A B h k) : IntegerDepth A B h k := by
  obtain ⟨u,hu⟩ := (Dual.rank_iff _ _ _ (Nat.succ_pos k)).mp p
  obtain ⟨a,b,hq,_⟩ := rational_witness _ _ _ (Nat.succ_pos k) hu
  let f (i : Fin (k+1)) : Affine n := ⟨a i.val,b i.val⟩
  have eq (i : Fin (k+1)) (v : Vec n) :
      (f i).eval v = ratRows a i.val (castVec v) + b i.val := by
    simp only [f,Affine.eval,ratRows,row_apply,castVec,add_comm]
  refine ⟨f,?_⟩
  intro x z e
  have edge := (edge_iff A B h (castVec x) (castVec z)).mpr (by
    rw [← castVec_sub]
    exact e)
  have hm := rank_iff_multiphase.mp hq
  simpa only [eq] using hm _ _ edge

/-- Lemma 28, threshold formulation. The three depth tests at k+1 are
equivalent to the same bound on all rational path lengths, for every k.
For a nonempty slice the runtime is positive, so the tests also identify
the exact values and the infinite case. -/
theorem lemma28 (mon : Increases A B h) (k : ℕ) :
    (RationalDepth A B h k ↔ BoundedBy A B h k) ∧
    (RealDepth A B h k ↔ BoundedBy A B h k) ∧
    (IntegerDepth A B h k ↔ BoundedBy A B h k) := by
  have rat : RationalDepth A B h k ↔ BoundedBy A B h k := by
    rw [RationalDepth,Dual.rank_iff_no_chain _ _ _ (Nat.succ_pos k),
      displacement_iff_path A B h mon]
    exact not_exists
  exact ⟨rat, (Transfer.rank_iff _ _ _ (Nat.succ_pos k)).symm.trans rat,
    ⟨integer_to_bound A B h, fun e => rational_to_integer A B h (rat.mpr e)⟩⟩

/-- Simultaneous finiteness tests, including the empty slice. -/
theorem finite_iff (mon : Increases A B h) :
    let bounded := ∃ d, ∀ x l, PathFrom (Slice A B h) x l → l ≤ d
    ((∃ k, RationalDepth A B h k) ↔ bounded) ∧
    ((∃ k, RealDepth A B h k) ↔ bounded) ∧
    ((∃ k, IntegerDepth A B h k) ↔ bounded) := by
  have cert : (∃ k, BoundedBy A B h k) ↔
      ∃ d, ∀ x l, PathFrom (Slice A B h) x l → l ≤ d := by
    constructor
    · rintro ⟨k,w⟩
      exact ⟨k+1,(boundedBy_iff _ _ _ _).mp w⟩
    · rintro ⟨d,w⟩
      exact ⟨d,(boundedBy_iff _ _ _ _).mpr fun x l p => Nat.le_succ_of_le (w x l p)⟩
  have eq := lemma28 A B h mon
  exact ⟨(exists_congr fun k => (eq k).1).trans cert,
    (exists_congr fun k => (eq k).2.1).trans cert,
    (exists_congr fun k => (eq k).2.2).trans cert⟩

end SLC.Chain.Cone
