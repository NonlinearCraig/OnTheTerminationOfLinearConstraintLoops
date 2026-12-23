import SLC.Paper.IntegerHullGenerators
import SLC.Paper.IntegerHullRank
import SLC.Paper.DualBridge

/-!
# The auxiliary loop of Theorem 31

The auxiliary coordinates are convex weights. They sum to one on an
ordinary edge, to zero on a homogeneous edge, and are always frozen.
The whole construction uses 3|I|+r+2 rows on n+|I| coordinates.
-/

namespace SLC.IntegerHull
open Finset

variable {n r : ℕ} {I X : Type} [Fintype I] [AddCommGroup X] [Module ℚ X]

theorem fixed_weights (v : I → X) (x : X) :
    Conv (fun _ => True) v x ↔
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · rintro ⟨J,inst,u,a,_,ha,mass,rfl⟩
    let w (i : I) := ∑ j, if u j = i then a j else 0
    refine ⟨w,fun i => sum_nonneg fun j _ => ?_,?_,?_⟩
    · split
      · exact ha _
      · exact le_rfl
    · unfold w
      rw [sum_comm]
      simp [mass]
    · simp only [w,sum_smul,ite_smul,zero_smul]
      rw [sum_comm]
      simp
  · rintro ⟨w,hw,mass,e⟩
    exact ⟨I,inferInstance,id,w,fun _ => trivial,hw,mass,e⟩

namespace Aux

abbrev State (n : ℕ) (I : Type) := QVec n × (I → ℚ)
abbrev Index (r : ℕ) (I : Type) := I ⊕ Unit ⊕ Unit ⊕ I ⊕ I ⊕ Fin r

theorem size (n r : ℕ) (I : Type) [Fintype I] :
    Fintype.card (Fin n ⊕ I) = n + Fintype.card I ∧
    Fintype.card (Index r I) = 3 * Fintype.card I + r + 2 := by
  simp [Index]
  omega

omit [Fintype I] in
def coord (i : I) : State n I →ₗ[ℚ] ℚ where
  toFun x := x.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mass : State n I →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x.2 i
  map_add' x y := by simp only [Prod.snd_add,Pi.add_apply,sum_add_distrib]
  map_smul' t x := by simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]

def offset (v : I → QEdge n) : State n I →ₗ[ℚ] QEdge n where
  toFun x := ∑ i, x.2 i • v i
  map_add' x y := by simp only [Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' t x := by
    simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,mul_smul]

def left (v : I → QEdge n) : State n I →ₗ[ℚ] QEdge n where
  toFun x := (x.1,0) - offset v x
  map_add' x y := by
    rw [map_add,Prod.fst_add,show (x.1+y.1,(0:QVec n)) = (x.1,0) + (y.1,0) by simp]
    exact add_sub_add_comm _ _ _ _
  map_smul' t x := by
    simp only [Prod.smul_fst,map_smul,RingHom.id_apply,smul_sub,Prod.smul_mk,smul_zero]

omit [Fintype I] in
def right : State n I →ₗ[ℚ] QEdge n where
  toFun y := (0,y.1)
  map_add' x y := by simp
  map_smul' t y := by simp

variable (P : Rows n r) (v : I → QEdge n)

/-- β ≥ 0, sum β = 1, β = β', and the original homogeneous rows. -/
def A : Index r I → State n I →ₗ[ℚ] ℚ :=
  Sum.elim coord (Sum.elim (fun _ => mass) (Sum.elim (fun _ => -mass)
    (Sum.elim coord (Sum.elim (fun i => -coord i) (fun i => (form P i).comp (left v))))))

def B : Index r I → State n I →ₗ[ℚ] ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (fun i => -coord i) (Sum.elim coord (fun i => (form P i).comp right)))))

def rhs (s : ℚ) : Index r I → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => s) (Sum.elim (fun _ => -s)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 0)))))

def edge (s : ℚ) := Chain.Edge (A P v) (B P) (rhs s)

theorem edge_iff (s : ℚ) (x y : State n I) :
    edge P v s x y ↔
      (∀ i, 0 ≤ x.2 i) ∧ (∑ i, x.2 i) = s ∧ y.2 = x.2 ∧
      Ray P ((x.1,y.1) - ∑ i, x.2 i • v i) := by
  have eq (i : Fin r) :
      form P i (left v x) + form P i (right y) =
      form P i ((x.1,y.1) - ∑ j, x.2 j • v j) := by
    rw [← map_add]
    congr 1
    change (x.1,0) - offset v x + (0,y.1) = (x.1,y.1) - offset v x
    rw [sub_add_eq_add_sub]
    simp
  have unit (R : Prop) : (∀ _ : Unit, R) ↔ R := ⟨fun t => t (),fun t _ => t⟩
  simp only [edge,Chain.Edge,Sum.forall,unit,A,B,rhs,
    Sum.elim_inl,Sum.elim_inr,LinearMap.zero_apply,add_zero,LinearMap.neg_apply,
    LinearMap.comp_apply,eq,Ray]
  change (∀ i, 0 ≤ x.2 i) ∧ s ≤ ∑ i, x.2 i ∧ -s ≤ -(∑ i, x.2 i) ∧
    (∀ i, 0 ≤ x.2 i + -y.2 i) ∧ (∀ i, 0 ≤ -x.2 i + y.2 i) ∧ _ ↔ _
  constructor
  · rintro ⟨ok,lo,hi,one,two,cone⟩
    exact ⟨ok,le_antisymm (neg_le_neg_iff.mp hi) lo,
      funext fun i => by linarith only [one i,two i],cone⟩
  · rintro ⟨ok,eq,stay,cone⟩
    rw [stay]
    exact ⟨ok,eq.ge,neg_le_neg eq.le,fun i => by simp,fun i => by simp,cone⟩

theorem homogeneous (x y : State n I) :
    edge P v 0 x y ↔ x.2 = 0 ∧ y.2 = 0 ∧ Ray P (x.1,y.1) := by
  rw [edge_iff]
  constructor
  · rintro ⟨nn,z,stay,cone⟩
    have zero : x.2 = 0 := funext fun i =>
      le_antisymm ((single_le_sum (f := x.2) (fun j _ => nn j) (mem_univ i)).trans z.le) (nn i)
    exact ⟨zero,stay.trans zero,by simpa [zero] using cone⟩
  · rintro ⟨a,b,h⟩
    simp [a,b,h]

theorem ordinary (x y : QVec n) :
    Generated P v (x,y) ↔ ∃ w, edge P v 1 (x,w) (y,w) := by
  constructor
  · rintro ⟨z,h,ray⟩
    obtain ⟨w,hw,mass,rfl⟩ := (fixed_weights v z).mp h
    exact ⟨w,(edge_iff _ _ _ _ _).mpr ⟨hw,mass,rfl,ray⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨hw,mass,_,ray⟩ := (edge_iff _ _ _ _ _).mp h
    exact ⟨_,(fixed_weights v _).mpr ⟨w,hw,mass,rfl⟩,ray⟩

end Aux

end SLC.IntegerHull
