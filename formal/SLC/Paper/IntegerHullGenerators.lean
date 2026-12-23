import SLC.Paper.IntegerHullTests
import SLC.Paper.Separations
import Mathlib.Data.Fintype.Prod

/-!
# Point generators and recession directions

The rational polyhedron and the rational hull of its integer points
both have finite sets of point generators modulo the same homogeneous
rows. For the integer hull choose representatives of minimal slack
vectors. An integer edge plus any rational recession direction lies in
the hull by interpolation on a single ray.
-/

namespace SLC.IntegerHull

open Finset Separations

variable {n r : ℕ} {P : Rows n r} {I : Type} {v : I → QEdge n}

def form (P : Rows n r) (i : Fin r) : QEdge n →ₗ[ℚ] ℚ where
  toFun z := Chain.row (fun j => (P.A i j:ℚ)) z.1 + Chain.row (fun j => (P.B i j:ℚ)) z.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add]

theorem form_lift (P : Rows n r) (i : Fin r) (z : ZEdge n) :
    form P i (liftPair z) = (P.lhs i z : ℚ) := by
  rcases z with ⟨x,y⟩
  rw [Rows.lhs_eq]
  push_cast
  rfl

def Ray (P : Rows n r) (z : QEdge n) := ∀ i, 0 ≤ form P i z

/-- An explicit rational convex combination plus a recession direction. -/
def Generated (P : Rows n r) (v : I → QEdge n) (z : QEdge n) :=
  ∃ y, Conv (fun _ => True) v y ∧ Ray P (z-y)

theorem Generated.feasible (ok : ∀ i, Over ℚ P (v i).1 (v i).2)
    {z : QEdge n} (h : Generated P v z) : Over ℚ P z.1 z.2 := by
  obtain ⟨y,⟨J,inst,u,w,_,hw,mass,rfl⟩,ray⟩ := h
  intro i
  change (P.rhs i:ℚ) ≤ form P i z
  have hr := ray i
  rw [map_sub] at hr
  apply le_trans _ (sub_nonneg.mp hr)
  rw [map_sum]
  calc
    _ = ∑ j, w j * P.rhs i := by rw [← sum_mul,mass,one_mul]
    _ ≤ _ := sum_le_sum fun j _ => by
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (ok (u j) i) (hw j)

theorem rational_generators (P : Rows n r) :
    ∃ (I : Type) (_ : Fintype I) (v : I → QEdge n),
      (∀ i, Over ℚ P (v i).1 (v i).2) ∧
      ∀ z : QEdge n, Over ℚ P z.1 z.2 ↔ Generated P v z := by
  obtain ⟨I,inst,v,ok,all⟩ := polyhedron_points (form P) (fun i => (P.rhs i:ℚ))
  exact ⟨I,inst,v,ok,fun z => ⟨all z,Generated.feasible ok⟩⟩

/-- A single scale sends all point generators into the lattice. -/
def Clears (q : ℕ) (v : I → QEdge n) :=
  ∀ i, ∃ w : ZEdge n, liftPair w = (q:ℚ) • v i

theorem clear_points [Fintype I] (v : I → QEdge n) : ∃ q : ℕ, 0 < q ∧ Clears q v := by
  let a (t : I × Bool × Fin n) :=
    if t.2.1 then (v t.1).1 t.2.2 else (v t.1).2 t.2.2
  obtain ⟨q,hq,h⟩ := commonDen a
  choose u hu using h
  refine ⟨q,hq,fun i => ⟨(fun j => u (i,true,j),fun j => u (i,false,j)),?_⟩⟩
  exact Prod.ext (funext fun j => hu (i,true,j)) (funext fun j => hu (i,false,j))

/-- Interpolation works even if the ray itself has large denominators. -/
theorem add_ray {z d : QEdge n} (h : Conv (valid P) liftPair z) (hd : Ray P d) :
    Conv (valid P) liftPair (z+d) := by
  obtain ⟨q,hq,clear⟩ := clear_points (fun _ : Unit => d)
  obtain ⟨u,hu⟩ := clear ()
  have one : (1:ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have pos : (0:ℚ) < q := zero_lt_one.trans_le one
  have homogeneous (i : Fin r) : 0 ≤ P.lhs i u := by
    have p : (0:ℚ) ≤ (P.lhs i u:ℚ) := by
      rw [← form_lift,hu,map_smul,smul_eq_mul]
      exact mul_nonneg pos.le (hd i)
    exact_mod_cast p
  have endpt : Conv (valid P) liftPair (z + liftPair u) := by
    obtain ⟨J,inst,w,a,hw,ha,mass,rfl⟩ := h
    refine ⟨J,inst,fun i => w i + u,a,?_,ha,mass,?_⟩
    · intro j i
      change P.rhs i ≤ P.lhs i (w j + u)
      rw [map_add]
      exact (hw j i).trans (le_add_of_nonneg_right (homogeneous i))
    · simp only [map_add,smul_add,sum_add_distrib,← sum_smul,mass,one_smul]
  let t := (q:ℚ)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr pos.le
  have bound : t ≤ 1 := inv_le_one_of_one_le₀ one
  have res := Conv.mix h endpt (sub_nonneg.mpr bound) ht (sub_add_cancel 1 t)
  rw [hu,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_smul,
    show t * (q:ℚ) = 1 from inv_mul_cancel₀ pos.ne',one_smul] at res
  exact res

/-- Any list of integer edges generates a subrelation of the hull. -/
theorem generated_in_hull {z : QEdge n} (ok : ∀ i, Conv (valid P) liftPair (v i))
    (h : Generated P v z) : Conv (valid P) liftPair z := by
  obtain ⟨y,⟨J,inst,u,w,_,hw,mass,rfl⟩,ray⟩ := h
  have base := Conv.combine (fun j => v (u j)) w (fun j => ok (u j)) hw mass
  simpa only [add_sub_cancel] using add_ray base ray

/-- Qualitative finite generation of the integer hull in Lemma 30.
The statement includes empty relations and arbitrary lineality. -/
theorem integer_generators (P : Rows n r) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n), (∀ i, valid P (v i)) ∧
      ∀ z : QEdge n, hull P z.1 z.2 ↔ Generated P (fun i => liftPair (v i)) z := by
  let slack (z : ZEdge n) (i : Fin r) := (P.lhs i z - P.rhs i).toNat
  obtain ⟨I,inst,v,ok,cover⟩ := finiteBasis {z | valid P z} slack
  refine ⟨I,inst,v,ok,fun z => ⟨?_,generated_in_hull
    (fun i => Conv.single (s := valid P) (ok i))⟩⟩
  change Conv (valid P) liftPair z → _
  rintro ⟨J,f,u,w,hu,hw,mass,rfl⟩
  choose t ht using fun j => cover (u j) (hu j)
  refine ⟨∑ j, w j • liftPair (v (t j)),⟨J,f,t,w,fun _ => trivial,hw,mass,rfl⟩,?_⟩
  intro i
  rw [map_sub,map_sum,map_sum,sub_nonneg]
  apply sum_le_sum
  intro j _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,form_lift,form_lift]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have h₁ := ht j i
  have h₂ : P.rhs i ≤ P.lhs i (u j) := hu j i
  change (P.lhs i (v (t j)) - P.rhs i).toNat ≤ (P.lhs i (u j) - P.rhs i).toNat at h₁
  exact_mod_cast (show P.lhs i (v (t j)) ≤ P.lhs i (u j) by omega)

end SLC.IntegerHull
