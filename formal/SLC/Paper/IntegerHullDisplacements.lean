import SLC.Paper.IntegerHullAux

/-!
# Depth and the auxiliary loop

Freeze a convex witness on each edge. In a ranking of the lifted loop,
replace its contribution to every affine constant by a uniform upper
bound on the simplex. This preserves the available depth. In a
displacement chain all auxiliary displacements vanish.
-/

namespace SLC.IntegerHull
open Finset

variable {n r d : ℕ} {I : Type} [Fintype I]

def Obstruction (P : Rows n r) (R : QEdge n → Prop) (d : ℕ) :=
  ∃ x : QVec n, ∃ y : ℕ → QVec n, R (x,x+y 0) ∧
    ∀ j < d, Ray P (y j,y j + y (j+1))

def Ranked (R : QEdge n → Prop) (d : ℕ) := Depth (fun x y => R (x,y)) d

namespace Aux

private def base (x : QVec n) : State n I := (x,0)

omit [Fintype I] in
private def proj (a : State n I →ₗ[ℚ] ℚ) : QVec n →ₗ[ℚ] ℚ where
  toFun x := a (base x)
  map_add' x y := by rw [← map_add]; simp [base]
  map_smul' t x := by rw [RingHom.id_apply,← map_smul]; simp [base]

private def unit [DecidableEq I] (j : I) : State n I :=
  (0,fun i => if j = i then 1 else 0)

private def ceiling [DecidableEq I] (a : State n I →ₗ[ℚ] ℚ) := ∑ j, |a (unit j)|

private theorem upper [DecidableEq I] (a : State n I →ₗ[ℚ] ℚ)
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) :
    a (0,w) ≤ ceiling a := by
  have eq : ∑ i, w i • (unit i : State n I) = (0,w) := by
    ext j
    · simp [Prod.fst_sum,unit]
    · simp [Prod.snd_sum,unit,sum_apply,mul_ite]
  rw [← eq,map_sum]
  calc
    _ ≤ ∑ i, w i * ceiling a := by
      apply sum_le_sum
      intro i _
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (single_le_sum (f := fun j => |a (unit j)|) (fun _ _ => abs_nonneg _) (mem_univ i))) (hw i)
    _ = _ := by rw [← sum_mul,mass,one_mul]

omit [Fintype I] in
private theorem split (a : State n I →ₗ[ℚ] ℚ) (x : QVec n) (w : I → ℚ) :
    a (x,w) = proj a x + a (0,w) := by
  change _ = a (x,0) + _
  rw [← map_add]
  simp

variable (P : Rows n r) (v : I → QEdge n)

theorem rank_iff (d : ℕ) : Ranked (Generated P v) d ↔
    ∃ a b, Chain.Rank (K := ℚ) (edge P v 1) d a b := by
  classical
  constructor
  · rintro ⟨a,b,rank⟩
    let g (i : ℕ) : State n I →ₗ[ℚ] ℚ :=
      { toFun := fun x => a i x.1
        map_add' := by intro x y; simp
        map_smul' := by intro t x; simp }
    refine ⟨g,b,?_⟩
    rintro ⟨x,u⟩ ⟨y,w⟩ e
    have eq : w = u := ((edge_iff _ _ _ _ _).mp e).2.2.1
    subst w
    exact rank x y ((ordinary P v x y).mpr ⟨u,e⟩)
  · rintro ⟨a,b,rank⟩
    let g (i : ℕ) := proj (a i)
    let c (i : ℕ) := b i + ceiling (a i)
    refine ⟨g,c,fun x y h => ?_⟩
    obtain ⟨w,e⟩ := (ordinary P v x y).mp h
    obtain ⟨ok,sum,_⟩ := (edge_iff _ _ _ _ _).mp e
    obtain ⟨i,hi,on,_,drop⟩ := rank _ _ e
    have top : 0 ≤ g i x + c i := by
      rw [split] at on
      unfold g c
      linarith only [on,upper (a i) w ok sum]
    have some : ∃ j, 0 ≤ g j x + c j := ⟨i,top⟩
    have le := Nat.find_min' some top
    refine ⟨Nat.find some,le.trans_lt hi,Nat.find_spec some,
      fun j hj => (lt_of_not_ge (Nat.find_min some hj)).le,fun j hj => ?_⟩
    have dec := drop j (hj.trans le)
    rw [split (a j) x w,split (a j) y w,add_sub_add_right_eq_sub] at dec
    exact dec

omit [Fintype I] in
private theorem zero_rhs : (rhs 0 : Index r I → ℚ) = 0 := by
  funext i
  rcases i with _|_|_|_|_|_ <;> simp [rhs]

private theorem lift_dir (x z : QVec n) (h : Ray P (x,x+z)) (i : Index r I) :
    0 ≤ A P v i (x,0) + B P i (x,0) + B P i (z,0) := by
  have e : edge P v 0 (x,0) ((x,0) + (z,0)) :=
    (homogeneous P v _ _).mpr ⟨rfl,by simp,h⟩
  have eq := e i
  rw [zero_rhs,map_add,← add_assoc] at eq
  exact eq

theorem displacement_iff (d : ℕ) :
    Chain.Displacements (A P v) (B P) (rhs 1) d ↔ Obstruction P (Generated P v) d := by
  constructor
  · rintro ⟨x,y,start,later⟩
    have edge₀ : edge P v 1 x (x+y 0) := by
      intro i
      rw [map_add,← add_assoc]
      exact start i
    refine ⟨x.1,fun j => (y j).1,?_,fun j hj => ?_⟩
    · obtain ⟨nn,sum,_,cone⟩ := (edge_iff _ _ _ _ _).mp edge₀
      exact ⟨_,(fixed_weights v _).mpr ⟨x.2,nn,sum,rfl⟩,cone⟩
    · have e : edge P v 0 (y j) (y j + y (j+1)) := by
        intro i
        rw [zero_rhs,map_add,← add_assoc]
        exact later j hj i
      exact ((homogeneous _ _ _ _).mp e).2.2
  · rintro ⟨x,y,start,later⟩
    obtain ⟨w,e⟩ := (ordinary _ _ _ _).mp start
    refine ⟨(x,w),fun j => (y j,0),?_,?_⟩
    · intro i
      have ini := e i
      rw [show (x+y 0,w) = (x,w) + ((y 0,0) : State n I) by simp,
        map_add,← add_assoc] at ini
      exact ini
    · exact fun j hj => lift_dir P v _ _ (later j hj)

theorem ranked_iff {d : ℕ} (hd : 1 ≤ d) :
    Ranked (Generated P v) d ↔ ¬ Obstruction P (Generated P v) d := by
  rw [rank_iff,← displacement_iff]
  exact Dual.rank_iff_no_chain (A P v) (B P) (rhs 1) hd

end Aux

/-- Theorem 31, depth-preserving reduction to frozen convex weights. -/
theorem integer_augmentation (P : Rows n r) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n), (∀ i, valid P (v i)) ∧
      ∀ k : ℕ, IntegerRank P.Step k ↔
        ∃ a b, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  obtain ⟨I,inst,v,ok,h⟩ := integer_generators P
  refine ⟨I,inst,v,ok,fun k => ?_⟩
  rw [rank_iff_hull,← Aux.rank_iff]
  unfold Ranked
  exact congrArg (fun R => Depth R (k+1)) (funext fun x => funext fun y =>
    propext (h (x,y))) |>.to_iff

end SLC.IntegerHull
