import SLC.Paths
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing linear equations at prescribed times (Lemma 53)

A guard is tested at sources only. The three clock registers ensure that
a path of length k+1 starts at phase zero. A length k path is always
possible by starting at a half-integer phase. No row is duplicated in
the clock construction as the binary horizon grows.
-/

namespace SLC.PinTime
open Finset

structure State (K X : Type) where
  h : K
  p : K
  q : K
  data : X

structure Plan (K X I : Type) where
  next : X → X
  atTime : I → ℕ
  test : I → X → K

namespace Plan

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (P : Plan K X I) (k : ℕ)

def advance (s : State K X) : State K X :=
  ⟨s.h,s.p+s.h,s.q+2*s.p+s.h,P.next s.data⟩

structure Edge (s t : State K X) : Prop where
  scale : 1 ≤ s.h
  phase : 0 ≤ s.p ∧ s.p ≤ k*s.h
  square : 0 ≤ s.q ∧ s.q ≤ k*s.p
  tests : ∀ i, P.test i s.data ≤ s.q - 2*(P.atTime i : K)*s.p + (P.atTime i : K)^2*s.h
  update : t = P.advance s

omit [IsStrictOrderedRing K] in
theorem deterministic {s t u : State K X} (a : P.Edge k s t) (b : P.Edge k s u) :
    t = u := a.update.trans b.update.symm

def Feasible : Prop := ∃ x, ∀ i, P.test i ((P.next)^[P.atTime i] x) ≤ 0

def Length (l : ℕ) : Prop := ∃ x, PathFrom (P.Edge k) x l

omit [IsStrictOrderedRing K] in
private theorem trajectory {l : ℕ} {z : ℕ → State K X}
    (path : ∀ j < l, P.Edge k (z j) (z (j+1))) (j : ℕ) (hj : j ≤ l) :
    (z j).h = (z 0).h ∧ (z j).p = (z 0).p + j*(z 0).h ∧
    (z j).q = (z 0).q + 2*j*(z 0).p + (j : K)^2*(z 0).h ∧
    (z j).data = (P.next)^[j] (z 0).data := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h,p,q,x⟩ := ih (by omega)
    rw [(path j hj).update]
    simp only [advance,h,p,q,x,Nat.cast_succ,Function.iterate_succ_apply']
    exact ⟨trivial,by ring,by ring,trivial⟩

theorem upper {l : ℕ} (h : P.Length k l) : l ≤ k+1 := by
  obtain ⟨_,z,_,path⟩ := h
  by_contra! ht
  have a := path 0 (by omega)
  have b := (path (k+1) ht).phase.2
  obtain ⟨h,p,_⟩ := P.trajectory k path (k+1) ht.le
  rw [h,p,Nat.cast_add,Nat.cast_one] at b
  linarith only [a.scale,a.phase.1,b]

theorem recover (dates : ∀ i, P.atTime i ≤ k) (h : P.Length k (k+1)) :
    P.Feasible := by
  obtain ⟨_,z,_,path⟩ := h
  have a := path 0 (Nat.succ_pos _)
  have b := (path k (Nat.lt_succ_self _)).phase.2
  obtain ⟨h,p,_⟩ := P.trajectory k path k (by omega)
  rw [h,p] at b
  have p0 : (z 0).p = 0 := by linarith only [a.phase.1,b]
  have q0 : (z 0).q = 0 := by
    have u := a.square.2
    rw [p0,mul_zero] at u
    exact le_antisymm u a.square.1
  refine ⟨(z 0).data,fun i => ?_⟩
  have j := Nat.lt_succ_of_le (dates i)
  obtain ⟨hs,ps,qs,xs⟩ := P.trajectory k path (P.atTime i) j.le
  have t := (path _ j).tests i
  rw [hs,ps,qs,xs,p0,q0] at t
  linarith only [t]

variable [Fintype I]

private theorem scale_for {l : ℕ} (f g : Fin l × I → K)
    (pos : ∀ i, 0 ≤ g i) (ok : ∀ i, g i = 0 → f i ≤ 0) :
    ∃ h : K, 1 ≤ h ∧ ∀ i, f i ≤ g i * h := by
  classical
  let b (i) := max 0 (f i / g i)
  have nn (i) : 0 ≤ b i := le_max_left _ _
  have n : 0 ≤ ∑ i, b i := sum_nonneg (fun i _ => nn i)
  refine ⟨1 + ∑ i, b i,le_add_of_nonneg_right n,fun i => ?_⟩
  rcases (pos i).eq_or_lt with zero|gt
  · rw [← zero,zero_mul]
    exact ok i zero.symm
  rw [mul_comm]
  apply (div_le_iff₀ gt).mp
  exact (le_max_right _ _).trans
    ((single_le_sum (fun j _ => nn j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

/-- Data evolution is independent of the height. This proof chooses a
single scale simultaneously for all rows and all the constrained states. -/
theorem build {l : ℕ} (x : X) (offset : K)
    (range_ok : ∀ j < l, 0 ≤ (j : K) + offset ∧ (j : K) + offset ≤ k)
    (exact_rows : ∀ j < l, ∀ i, (j : K) + offset = P.atTime i →
      P.test i ((P.next)^[j] x) ≤ 0) : P.Length k l := by
  let phase (j : ℕ) := (j : K) + offset
  let f (u : Fin l × I) := P.test u.2 ((P.next)^[u.1.val] x)
  let g (u : Fin l × I) := (phase u.1.val - P.atTime u.2)^2
  have nz (u : Fin l × I) (eq : g u = 0) : f u ≤ 0 :=
    exact_rows u.1.val u.1.isLt u.2 (sub_eq_zero.mp (sq_eq_zero_iff.mp eq))
  obtain ⟨h,hi,hh⟩ := scale_for f g (fun _ => sq_nonneg _) nz
  have nh := zero_le_one.trans hi
  let z (j : ℕ) : State K X := ⟨h,phase j*h,(phase j)^2*h,(P.next)^[j] x⟩
  refine ⟨z 0,z,rfl,fun j hj => ?_⟩
  obtain ⟨a,b⟩ := range_ok j hj
  refine ⟨hi,⟨mul_nonneg a nh,mul_le_mul_of_nonneg_right b nh⟩,
    ⟨mul_nonneg (sq_nonneg _) nh,?_⟩,?_,?_⟩
  · change phase j ^ 2 * h ≤ k * (phase j * h)
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right b (mul_nonneg a nh)
  · intro i
    refine (hh (⟨j,hj⟩,i)).trans_eq ?_
    simp only [z,g]
    ring
  · simp only [z,advance,phase,Nat.cast_add,Nat.cast_one,Function.iterate_succ_apply']
    congr 1 <;> ring

theorem full_iff (dates : ∀ i, P.atTime i ≤ k) :
    P.Length k (k+1) ↔ P.Feasible := by
  refine ⟨P.recover k dates,?_⟩
  rintro ⟨x,h⟩
  refine P.build k x 0 (fun j hj => ?_) (fun j _ i eq => ?_)
  · rw [add_zero]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ hj⟩
  · rw [add_zero] at eq
    rw [Nat.cast_injective eq]
    exact h i

theorem short (x : X) : P.Length k k := by
  refine P.build k x (1/2) (fun j hj => ?_) (fun j _ i eq => ?_)
  · have l : (j : K) + 1 ≤ k := by exact_mod_cast hj
    constructor <;> linarith [Nat.cast_nonneg (α := K) j]
  · rcases lt_or_ge j (P.atTime i) with lt|ge
    · have l : (j : K) + 1 ≤ P.atTime i := by exact_mod_cast lt
      linarith
    · have l : (P.atTime i : K) ≤ j := by exact_mod_cast ge
      linarith

/-- A greatest length is attained in both alternatives. -/
theorem exact_length (x : X) (dates : ∀ i, P.atTime i ≤ k) :
    P.Length k k ∧ (P.Length k (k+1) ↔ P.Feasible) ∧
      ∀ l, P.Length k l → l ≤ k+1 :=
  ⟨P.short k x,P.full_iff k dates,fun _ => P.upper k⟩

end Plan

open Matrix

/-- Each occurrence may have its own dimension, matrix and exponent.
A missing variable index denotes the constant one. The final system
is a family of weak inequalities in the occurrence values. Equality
can be imposed by two opposite inequalities. -/
structure Input (K : Type) (n m r : ℕ) where
  dim : Fin m → ℕ
  M : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) K
  a : ∀ i, Fin (dim i) → K
  b : ∀ i, Fin (dim i) → K
  exponent : Fin m → ℕ
  index : Fin m → Option (Fin n)
  weights : Fin r → Fin m → K
  rhs : Fin r → K

namespace Input
variable {K : Type} {n m r : ℕ} (D : Input K n m r)

structure Registers where
  x : Fin n → K
  v : Fin m → K
  y : ∀ i, Fin (D.dim i) → K

abbrev Test := Fin r ⊕ ((Σ i, Fin (D.dim i)) ⊕ Fin m)

variable [Field K]

def factor (x : Fin n → K) (i : Fin m) : K :=
  match D.index i with
  | none => 1
  | some j => x j

def value (x : Fin n → K) (i : Fin m) : K :=
  (D.a i ⬝ᵥ ((D.M i ^ D.exponent i) *ᵥ D.b i)) * D.factor x i

def Feasible [LinearOrder K] : Prop :=
  ∃ x : Fin n → K, ∀ j, D.weights j ⬝ᵥ D.value x ≤ D.rhs j

def initial (x : Fin n → K) : D.Registers :=
  ⟨x,D.value x,fun i => D.factor x i • D.b i⟩

/-- The matrix powers are never computed by the update or the guard. -/
def next (s : D.Registers) : D.Registers :=
  ⟨s.x,s.v,fun i => D.M i *ᵥ s.y i⟩

def date : D.Test → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr i) => D.exponent i

theorem orbit (s : D.Registers) (t : ℕ) :
    (D.next^[t] s).x = s.x ∧ (D.next^[t] s).v = s.v ∧
      ∀ i, (D.next^[t] s).y i = (D.M i ^ t) *ᵥ s.y i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1,ih.2.1,fun i => ?_⟩
    change D.M i *ᵥ (D.next^[t] s).y i = _
    rw [ih.2.2 i,pow_succ',mulVec_mulVec]

theorem readout (s : D.Registers) (i : Fin m) (init : s.y i = D.factor s.x i • D.b i) :
    D.a i ⬝ᵥ (D.next^[D.exponent i] s).y i = D.value s.x i := by
  rw [(D.orbit _ _).2.2 i,init,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Each absolute-value test abbreviates two linear inequalities. -/
def rows : D.Test → D.Registers → K
  | .inl j, s => D.weights j ⬝ᵥ s.v - D.rhs j
  | .inr (.inl ⟨i,l⟩), s => |s.y i l - D.factor s.x i * D.b i l|
  | .inr (.inr i), s => |s.v i - D.a i ⬝ᵥ s.y i|

def plan : Plan K D.Registers D.Test := ⟨D.next,D.date,D.rows⟩

private theorem exact_value {a b : K} : |a-b| ≤ 0 ↔ a = b := by
  rw [abs_nonpos_iff,sub_eq_zero]

theorem feasible_iff : D.plan.Feasible ↔ D.Feasible := by
  change (∃ s, ∀ i, D.rows i (D.next^[D.date i] s) ≤ 0) ↔ _
  constructor
  · rintro ⟨s,h⟩
    have init (i : Fin m) : s.y i = D.factor s.x i • D.b i := by
      funext l
      exact exact_value.mp (h (.inr (.inl ⟨i,l⟩)))
    have eq : s.v = D.value s.x := by
      funext i
      have t : |(D.next^[D.exponent i] s).v i - D.a i ⬝ᵥ
          (D.next^[D.exponent i] s).y i| ≤ 0 := h (.inr (.inr i))
      rw [exact_value,(D.orbit s _).2.1,D.readout s i (init i)] at t
      exact t
    refine ⟨s.x,fun j => ?_⟩
    rw [← eq]
    exact sub_nonpos.mp (h (.inl j))
  · rintro ⟨x,h⟩
    refine ⟨D.initial x,?_⟩
    rintro (j|⟨i,l⟩|i)
    · exact sub_nonpos.mpr (h j)
    · exact exact_value.mpr rfl
    · change |(D.next^[D.exponent i] (D.initial x)).v i -
        D.a i ⬝ᵥ (D.next^[D.exponent i] (D.initial x)).y i| ≤ 0
      rw [exact_value,(D.orbit _ _).2.1,D.readout _ i rfl]
      rfl

def horizon : ℕ := max 1 (univ.sup D.exponent)

omit [IsStrictOrderedRing K] in
theorem dates (i : D.Test) : D.plan.atTime i ≤ D.horizon := by
  rcases i with j|⟨i,l⟩|i
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (le_sup (f := D.exponent) (mem_univ i)).trans (le_max_right _ _)

/-- The semantic part of Lemma 53 over either ordered field. No bound
on the running time of a compiler for binary strings is asserted. -/
theorem lemma53 :
    1 ≤ D.horizon ∧
    (∀ x y z, D.plan.Edge D.horizon x y → D.plan.Edge D.horizon x z → y = z) ∧
    D.plan.Length D.horizon D.horizon ∧
    (D.plan.Length D.horizon (D.horizon+1) ↔ D.Feasible) ∧
    ∀ l, D.plan.Length D.horizon l → l ≤ D.horizon+1 := by
  obtain ⟨short,full,upper⟩ := D.plan.exact_length D.horizon (D.initial 0) D.dates
  exact ⟨le_max_left _ _,fun _ _ _ => D.plan.deterministic _,short,
    full.trans D.feasible_iff,upper⟩


/-! The concrete loop really has finitely many affine guards and a
single linear update. Products retain the distinct block dimensions. -/

abbrev Space := K × K × K × (Fin n → K) × (Fin m → K) × (∀ i, Fin (D.dim i) → K)

def coordinates : State K D.Registers ≃ D.Space where
  toFun x := (x.h,x.p,x.q,x.data.x,x.data.v,x.data.y)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,⟨x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def update : D.Space →ₗ[K] D.Space where
  toFun x := (x.1, x.2.1+x.1, x.2.2.1+2*x.2.1+x.1, x.2.2.2.1,
    x.2.2.2.2.1,fun i => D.M i *ᵥ x.2.2.2.2.2 i)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Matrix.mulVec_add,Prod.mk_add_mk]
    congr 1
    congr 1
    · ring
    congr 1
    ring
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Matrix.mulVec_smul,Prod.smul_mk,
      RingHom.id_apply,smul_eq_mul]
    congr 1
    congr 1
    · ring
    congr 1
    ring

abbrev Guard := Option (Bool × Bool) ⊕ (D.Test × Bool)

private def signed (b : Bool) (z : K) : K := if b then z else -z

private def unpack : D.Test → Bool → D.Registers → K
  | .inl j, _, s => D.weights j ⬝ᵥ s.v - D.rhs j
  | .inr (.inl ⟨i,l⟩), b, s => signed b (s.y i l - D.factor s.x i * D.b i l)
  | .inr (.inr i), b, s => signed b (s.v i - D.a i ⬝ᵥ s.y i)

private def guard (k : ℕ) (g : D.Guard) (x : D.Space) : K :=
  let s := D.coordinates.symm x
  match g with
  | .inl none => 1 - s.h
  | .inl (some (false,false)) => -s.p
  | .inl (some (false,true)) => s.p - (k:K)*s.h
  | .inl (some (true,false)) => -s.q
  | .inl (some (true,true)) => s.q - (k:K)*s.p
  | .inr (i,b) => D.unpack i b s.data -
      (s.q - 2*(D.date i : K)*s.p + (D.date i : K)^2*s.h)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem guard_mix (k : ℕ) (g : D.Guard) (x y : D.Space) (t : K) :
    D.guard k g (x + t • y) = D.guard k g x + t*(D.guard k g y - D.guard k g 0) := by
  rcases g with (_|⟨_|_,_|_⟩)|⟨j|⟨i,l⟩|i,b⟩
  all_goals simp [guard,coordinates,unpack,dotProduct_add,dotProduct_smul,signed]
  all_goals try ring1
  all_goals split
  all_goals try ring1
  all_goals cases hi : D.index i <;> simp [factor,hi] <;> ring

def linearGuard (k : ℕ) (g : D.Guard) : D.Space →ₗ[K] K where
  toFun x := D.guard k g x - D.guard k g 0
  map_add' x y := by
    have e := D.guard_mix k g x y 1
    rw [one_smul,one_mul] at e
    rw [e]
    ring
  map_smul' t x := by
    have e := D.guard_mix k g 0 x t
    rw [zero_add] at e
    simp only [RingHom.id_apply,smul_eq_mul,e]
    ring

def bound (k : ℕ) (g : D.Guard) := - D.guard k g 0

private theorem unpack_iff (i : D.Test) (s : D.Registers) (u : K) :
    D.rows i s ≤ u ↔ ∀ b, D.unpack i b s ≤ u := by
  rcases i with j|⟨i,l⟩|i
  · simp [rows,unpack]
  all_goals
    simp only [rows,unpack,Bool.forall_bool,signed,Bool.false_eq_true,↓reduceIte,abs_le]
    exact and_congr neg_le Iff.rfl

theorem affine_iff (k : ℕ) (x y : State K D.Registers) :
    D.plan.Edge k x y ↔
      (∀ g, D.linearGuard k g (D.coordinates x) ≤ D.bound k g) ∧
      D.coordinates y = D.update (D.coordinates x) := by
  have eq (g) : D.linearGuard k g (D.coordinates x) ≤ D.bound k g ↔
      D.guard k g (D.coordinates x) ≤ 0 := by
    change D.guard k g (D.coordinates x) - D.guard k g 0 ≤ -D.guard k g 0 ↔ _
    rw [sub_le_iff_le_add,neg_add_cancel]
  simp only [eq]
  constructor
  · intro h
    refine ⟨?_,congrArg D.coordinates h.update⟩
    rintro ((_|⟨_|_,_|_⟩)|⟨i,b⟩)
    · exact sub_nonpos.mpr h.scale
    · exact neg_nonpos.mpr h.phase.1
    · exact sub_nonpos.mpr h.phase.2
    · exact neg_nonpos.mpr h.square.1
    · exact sub_nonpos.mpr h.square.2
    · exact sub_nonpos.mpr ((D.unpack_iff i x.data _).mp (h.tests i) b)
  · rintro ⟨h,u⟩
    refine ⟨sub_nonpos.mp (h (.inl none)),⟨neg_nonpos.mp (h (.inl (some (false,false)))),
      sub_nonpos.mp (h (.inl (some (false,true))))⟩,⟨neg_nonpos.mp (h (.inl (some (true,false)))),
      sub_nonpos.mp (h (.inl (some (true,true))))⟩,?_,D.coordinates.injective u⟩
    exact fun i => (D.unpack_iff i _ _).mpr fun b => sub_nonpos.mp (h (.inr (i,b)))


omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- The two copies of each initial weak inequality are harmless.
The number of rows is independent of the numerical horizon. -/
theorem guard_count :
    Fintype.card (D.Guard) = 5 + (r + ((∑ i, D.dim i) + m))*2 := by
  simp [Guard,Test,Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option]

def Loop (x y : D.Space) : Prop :=
  (∀ g, D.linearGuard D.horizon g x ≤ D.bound D.horizon g) ∧ y = D.update x

theorem length_iff (l : ℕ) :
    (∃ x, PathFrom D.Loop x l) ↔ D.plan.Length D.horizon l := by
  constructor
  · rintro ⟨_,z,_,p⟩
    refine ⟨D.coordinates.symm (z 0),D.coordinates.symm ∘ z,rfl,fun j hj => ?_⟩
    exact (D.affine_iff _ _ _).mpr (p j hj)
  · rintro ⟨_,z,_,p⟩
    exact ⟨D.coordinates (z 0),D.coordinates ∘ z,rfl,
      fun j hj => (D.affine_iff _ _ _).mp (p j hj)⟩

/-- Direct statement on the finite product of field coordinates. -/
theorem lemma53_explicit :
    1 ≤ D.horizon ∧
    (∀ x y z, D.Loop x y → D.Loop x z → y = z) ∧
    (∃ x, PathFrom D.Loop x D.horizon) ∧
    ((∃ x, PathFrom D.Loop x (D.horizon+1)) ↔ D.Feasible) ∧
    ∀ l x, PathFrom D.Loop x l → l ≤ D.horizon+1 := by
  obtain ⟨pos,_,short,full,upper⟩ := D.lemma53
  exact ⟨pos,fun _ _ _ a b => a.2.trans b.2.symm,(D.length_iff _).mpr short,
    (D.length_iff _).trans full,fun l x h => upper l ((D.length_iff _).mp ⟨x,h⟩)⟩

end Input
end SLC.PinTime
