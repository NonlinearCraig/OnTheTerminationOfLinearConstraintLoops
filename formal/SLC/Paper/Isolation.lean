import SLC.Covers
import SLC.Parametric

/-!
# Isolation of the integer grid (Proposition 43, 54-page version)

The first four coordinates are t, v, w, u. Each input inequality keeps
its linear part and moves its constant to the t column. The remaining
rows are independent of the input. The flag `bounded` imposes u = 0
at the source only. All grid calculations use integer numerators.
-/

namespace SLC.Isolation

open Grid

variable {d r : ℕ}

abbrev State (d : ℕ) := ℤ × ℤ × ℤ × ℤ × Vec d

def pack (x : State d) : Vec (d+4) :=
  Fin.cons x.1 (Fin.cons x.2.1 (Fin.cons x.2.2.1 (Fin.cons x.2.2.2.1 x.2.2.2.2)))

def read (x : Vec (d+4)) : State d :=
  (x 0, Fin.tail x 0, Fin.tail (Fin.tail x) 0, Fin.tail (Fin.tail (Fin.tail x)) 0,
    Fin.tail (Fin.tail (Fin.tail (Fin.tail x))))

@[simp] theorem read_pack (x : State d) : read (pack x) = x := by simp [read,pack]
@[simp] theorem pack_read (x : Vec (d+4)) : pack (read x) = x := by simp [read,pack]

abbrev Form (n : ℕ) := Vec n × Vec n →+ ℤ

private def prepend (P : Rows d r) (l : Form d) (a : ℤ) : Rows d (r+1) :=
  ⟨Fin.cons l P.lhs, Fin.cons a P.rhs⟩

private def impose (P : Rows d r) (l : Form d) (a : ℤ) : Rows d (r+2) :=
  prepend (prepend P (-l) (-a)) l a

private theorem prepend_iff (P : Rows d r) (l : Form d) (a : ℤ) (q : ℕ) (x y : Vec d) :
    OnGrid (prepend P l a) q x y ↔ (q : ℤ)*a ≤ l (x,y) ∧ OnGrid P q x y := by
  unfold OnGrid
  rw [Fin.forall_fin_succ]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ]

private theorem impose_iff (P : Rows d r) (l : Form d) (a : ℤ) (q : ℕ) (x y : Vec d) :
    OnGrid (impose P l a) q x y ↔ l (x,y) = (q : ℤ)*a ∧ OnGrid P q x y := by
  rw [impose,prepend_iff,prepend_iff]
  simp only [AddMonoidHom.neg_apply,mul_neg,neg_le_neg_iff]
  exact ⟨fun ⟨h,g,e⟩ => ⟨le_antisymm g h,e⟩, fun ⟨h,e⟩ => ⟨h.ge,h.le,e⟩⟩

private def tag (d : ℕ) : Form (d+4) :=
  AddMonoidHom.mk' (fun z => (read z.1).1) (by intro x y; rfl)

private def one (d : ℕ) : Form (d+4) :=
  AddMonoidHom.mk' (fun z => (read z.1).2.1) (by intro x y; rfl)

private def two (d : ℕ) : Form (d+4) :=
  AddMonoidHom.mk' (fun z => (read z.1).2.2.1) (by intro x y; rfl)

private def aux (d : ℕ) : Form (d+4) :=
  AddMonoidHom.mk' (fun z => (read z.1).2.2.2.1) (by intro x y; rfl)

private def flipped (l : Form d) := l.comp (AddMonoidHom.mk' Prod.swap Prod.swap_add)

private def restrictPair (d : ℕ) :
    Vec (d+4) × Vec (d+4) →+ Vec d × Vec d :=
  AddMonoidHom.mk' (fun z => ((read z.1).2.2.2.2,(read z.2).2.2.2.2)) (by intro x y; rfl)

variable (P : Rows d r) (bounded : Bool)

private def original : Rows (d+4) r :=
  ⟨fun i => (P.lhs i).comp (restrictPair d) - P.rhs i • tag d, fun _ => 0⟩

/-- Four additional coordinates, four inequalities, five pairs of
opposite rows. At flag false the last equality is a tautology. -/
def transform : Rows (d+4) (r+14) :=
  let R := impose (original P) (if bounded then aux d else 0) 0
  let R := impose R ((4 : ℤ) • flipped (aux d) - aux d +
    (4 : ℤ) • (tag d + (2 : ℤ) • one d + (3 : ℤ) • two d)) 4
  let R := impose R (two d - flipped (two d)) 0
  let R := impose R (one d - flipped (one d)) 0
  let R := impose R (tag d - flipped (tag d)) 0
  let R := prepend R (-(tag d + one d + two d)) (-1)
  let R := prepend R (two d) 0
  let R := prepend R (one d) 0
  prepend R (tag d) 0

/-- The inequalities expressed directly on the integer numerators. -/
structure Edge (q : ℕ) (x y : State d) : Prop where
  t : 0 ≤ x.1
  v : 0 ≤ x.2.1
  w : 0 ≤ x.2.2.1
  total : x.1 + x.2.1 + x.2.2.1 ≤ q
  ft : x.1 = y.1
  fv : x.2.1 = y.2.1
  fw : x.2.2.1 = y.2.2.1
  update : 4 * y.2.2.2.1 = x.2.2.2.1 + 4 * ((q : ℤ) - x.1 - 2*x.2.1 - 3*x.2.2.1)
  bound : bounded = true → x.2.2.2.1 = 0
  rows : ∀ i, x.1 * P.rhs i ≤ P.lhs i (x.2.2.2.2,y.2.2.2.2)

private theorem original_iff (q : ℕ) (x y : Vec (d+4)) :
    OnGrid (original P) q x y ↔
      ∀ i, (read x).1 * P.rhs i ≤ P.lhs i ((read x).2.2.2.2,(read y).2.2.2.2) := by
  apply forall_congr'
  intro i
  change (q : ℤ) * 0 ≤ P.lhs i ((read x).2.2.2.2,(read y).2.2.2.2) -
    P.rhs i • (read x).1 ↔ _
  rw [mul_zero,sub_nonneg,zsmul_eq_mul,Int.cast_id,mul_comm]

theorem transform_iff (q : ℕ) (x y : Vec (d+4)) :
    OnGrid (transform P bounded) q x y ↔ Edge P bounded q (read x) (read y) := by
  simp only [transform, prepend_iff, impose_iff, original_iff, mul_zero, mul_neg, mul_one,
    AddMonoidHom.neg_apply, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply, zsmul_eq_mul, Int.cast_id, neg_le_neg_iff, sub_eq_zero]
  have eq : (if bounded then aux d else 0) (x,y) = 0 ↔
      (bounded = true → (read x).2.2.2.1 = 0) := by
    cases bounded <;> simp [aux]
  rw [eq]
  change (0 ≤ (read x).1 ∧ 0 ≤ (read x).2.1 ∧ 0 ≤ (read x).2.2.1 ∧
    (read x).1 + (read x).2.1 + (read x).2.2.1 ≤ q ∧
    (read x).1 = (read y).1 ∧ (read x).2.1 = (read y).2.1 ∧
    (read x).2.2.1 = (read y).2.2.1 ∧
    4 * (read y).2.2.2.1 - (read x).2.2.2.1 +
      4*((read x).1 + 2*(read x).2.1 + 3*(read x).2.2.1) = (q : ℤ)*4 ∧ _) ↔ _
  constructor
  · rintro ⟨a,b,c,e,f,g,h,k,m,n⟩
    exact ⟨a,b,c,e,f,g,h,by omega,m,n⟩
  · rintro ⟨a,b,c,e,f,g,h,k,m,n⟩
    exact ⟨a,b,c,e,f,g,h,by omega,m,n⟩

theorem integer_iff (x y : Vec (d+4)) :
    (transform P bounded).Step x y ↔ Edge P bounded 1 (read x) (read y) := by
  simpa only [OnGrid, Nat.cast_one, one_mul, Rows.Step] using transform_iff P bounded 1 x y

theorem packed_iff (x y : State d) :
    (transform P bounded).Step (pack x) (pack y) ↔ Edge P bounded 1 x y := by
  rw [integer_iff,read_pack,read_pack]

private def residue (x : State d) : ℤ :=
  3*x.2.2.2.1 - 4*(1 - 2*x.2.1 - 3*x.2.2.1)

/-- On the t = 0 branch the integer residue cannot vanish, and its
absolute value contracts by a factor of four. -/
private theorem contracts {x y : State d} (e : Edge P bounded 1 x y) (hz : x.1 = 0) :
    (residue y).natAbs < (residue x).natAbs := by
  obtain ⟨_,hv,hw,ht,_,ev,ew,upd,_⟩ := e
  unfold residue
  have hv' : x.2.1 = 0 ∨ x.2.1 = 1 := by omega
  have hw' : x.2.2.1 = 0 ∨ x.2.2.1 = 1 := by omega
  rw [← ev,← ew]
  rcases hv' with hv'|hv' <;> rcases hw' with hw'|hw' <;>
    rw [hv',hw'] at upd ⊢ <;> omega

theorem must_land {x : ℕ → State d} (h : ∀ i, Edge P bounded 1 (x i) (x (i+1))) :
    ∀ i, (x i).1 = 1 := by
  have tags (i : ℕ) : (x i).1 = (x 0).1 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (h i).ft.symm.trans ih
  intro i
  rw [tags]
  by_contra bad
  have hz : (x 0).1 = 0 := by
    obtain ⟨ht,hv,hw,hs,_⟩ := h 0
    omega
  have decay (n : ℕ) : (residue (x n)).natAbs + n ≤ (residue (x 0)).natAbs := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := contracts P bounded (h n) ((tags n).trans hz)
      omega
  have := decay ((residue (x 0)).natAbs + 1)
  omega

def embed (x : Vec d) : Vec (d+4) := pack (1,0,0,0,x)

theorem embed_iff (x y : Vec d) :
    (transform P bounded).Step (embed x) (embed y) ↔ P.Step x y := by
  rw [embed,embed,packed_iff]
  constructor
  · intro h
    simpa only [Rows.Step,one_mul] using h.rows
  · intro h
    exact ⟨by norm_num,le_rfl,le_rfl,by norm_num,rfl,rfl,rfl,by norm_num,fun _ => rfl,
      fun i => by simpa only [one_mul] using h i⟩

/-- No condition on the initial vector, including its extra coordinates. -/
theorem nontermination_iff :
    Nontermination (transform P bounded).Step ↔ Nontermination P.Step := by
  constructor
  · rintro ⟨_,x,_,hx⟩
    let z : ℕ → State d := fun i => read (x i)
    have h (i : ℕ) : Edge P bounded 1 (z i) (z (i+1)) :=
      (integer_iff P bounded _ _).mp (hx i)
    refine ⟨_,fun i => (z i).2.2.2.2,rfl,fun i j => ?_⟩
    have e := (h i).rows j
    rw [must_land P bounded h i,one_mul] at e
    exact e
  · rintro ⟨_,x,_,hx⟩
    exact ⟨_,embed ∘ x,rfl,fun i => (embed_iff P bounded _ _).mpr (hx i)⟩

private def blank (d : ℕ) (v w u : ℤ) : State d := (0,v,w,u,0)

private theorem idle_rows (a b c e : ℤ) :
    ∀ i, (blank d a b c).1 * P.rhs i ≤
      P.lhs i ((blank d a b c).2.2.2.2,(blank d a b e).2.2.2.2) := by
  intro i
  change 0 * _ ≤ P.lhs i 0
  rw [zero_mul,map_zero]

/-- The two opposite edges work also with the extra source restriction. -/
theorem opposite :
    ∃ x y z w, (transform P bounded).Step x y ∧ (transform P bounded).Step z w ∧
      y - x = -(w - z) ∧ y ≠ x := by
  refine ⟨pack (blank d 0 0 0),pack (blank d 0 0 1),pack (blank d 1 0 0),
    pack (blank d 1 0 (-1)),?_,?_,?_,?_⟩
  · rw [packed_iff]
    exact ⟨le_rfl,le_rfl,le_rfl,by norm_num [blank],rfl,rfl,rfl,by norm_num [blank],fun _ => rfl,
      idle_rows P _ _ _ _⟩
  · rw [packed_iff]
    exact ⟨le_rfl,by norm_num [blank],le_rfl,by norm_num [blank],rfl,rfl,rfl,by norm_num [blank],fun _ => rfl,
      idle_rows P _ _ _ _⟩
  · rw [neg_sub]
    apply Function.LeftInverse.injective (@pack_read d)
    have sub (x y : Vec (d+4)) : read (x-y) = read x - read y := rfl
    simp [sub,blank]
  · intro eq
    have h := congrArg read eq
    simp [blank] at h

theorem no_depth : ¬ Ranking.HasDepth (transform P bounded).Step := by
  obtain ⟨_,_,_,_,a,b,e,_⟩ := opposite P bounded
  exact Ranking.opposite a b e

private def back : ℕ → ℤ
  | 0 => 0
  | k+1 => 4 * back k - 4

theorem lengths (n : ℕ) :
    ∃ x, PathFrom (transform P false).Step x n := by
  refine ⟨_,fun i => pack (blank d 0 0 (back (n-i))),rfl,?_⟩
  intro i hi
  rw [packed_iff]
  refine ⟨le_rfl,le_rfl,le_rfl,by norm_num [blank],rfl,rfl,rfl,?_,by simp,idle_rows P _ _ _ _⟩
  simp only [blank, Nat.cast_one]
  rw [show n-i = (n-(i+1))+1 by omega, back]
  omega

theorem fixed_grid (q : ℕ) (hq : 2 ≤ q) :
    ∃ x, OnGrid (transform P bounded) q x x := by
  obtain ⟨v,w,eq⟩ := decompose q hq
  refine ⟨pack (blank d v w 0),?_⟩
  rw [transform_iff,read_pack]
  exact ⟨le_rfl,Int.natCast_nonneg _,Int.natCast_nonneg _,by simp only [blank]; omega,
    rfl,rfl,rfl,by simp only [blank]; omega,fun _ => rfl,idle_rows P _ _ _ _⟩

/-- In matrix coordinates, clearing the same denominator in every row. -/
theorem rational_fixed (q : ℕ) (hq : 2 ≤ q) :
    let Q := transform P bounded
    ∃ x : Vec (d+4), ∀ i, (Q.rhs i : ℚ) ≤
      (∑ j, (Q.A i j : ℚ) * (x j / (q : ℚ))) +
        ∑ j, (Q.B i j : ℚ) * (x j / (q : ℚ)) := by
  obtain ⟨x,h⟩ := fixed_grid P bounded q hq
  exact ⟨x,(grid_iff _ (by omega : 0 < q) x x).mp h⟩

/-! ## The bounded variant, interpreted over either field -/

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Point (K : Type) (n : ℕ) := Fin n → K

open Rows Finset

/-- Linear extension of a form by its values on the integer basis vectors. -/
def evaluate (x y : Point K d) : Form d →+ K :=
  AddMonoidHom.mk' (fun l =>
    (∑ i, (l (unitVec i,0) : K) * x i) + ∑ i, (l (0,unitVec i) : K) * y i)
    (by
      intro g h
      simp only [AddMonoidHom.add_apply, Int.cast_add,add_mul,sum_add_distrib]
      exact add_add_add_comm _ _ _ _)

def FE (Q : Rows d r) (x y : Point K d) : Prop :=
  ∀ i, (Q.rhs i : K) ≤ evaluate x y (Q.lhs i)

omit [IsStrictOrderedRing K] in
theorem matrix_iff (x y : Point K d) :
    FE P x y ↔ ∀ i, (P.rhs i : K) ≤
      (∑ j, (P.A i j : K)*x j) + ∑ j, (P.B i j : K)*y j := Iff.rfl

omit [IsStrictOrderedRing K] in
private theorem fprepend (l : Form d) (a : ℤ) (x y : Point K d) :
    FE (prepend P l a) x y ↔ (a : K) ≤ evaluate x y l ∧ FE P x y := by
  unfold FE
  rw [Fin.forall_fin_succ]
  simp only [prepend, Fin.cons_zero,Fin.cons_succ]

private theorem fimpose (l : Form d) (a : ℤ) (x y : Point K d) :
    FE (impose P l a) x y ↔ evaluate x y l = a ∧ FE P x y := by
  rw [impose,fprepend,fprepend]
  simp only [map_neg,Int.cast_neg,neg_le_neg_iff]
  exact ⟨fun ⟨h,g,e⟩ => ⟨le_antisymm g h,e⟩,fun ⟨h,e⟩ => ⟨h.ge,h.le,e⟩⟩

private def project (j : Fin d) : Form d :=
  AddMonoidHom.mk' (fun z => z.1 j) (by intro x y; rfl)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_project (x y : Point K d) (j : Fin d) :
    evaluate x y (project j) = x j := by
  change (∑ i, ((unitVec i j : ℤ) : K) * x i) +
    (∑ i : Fin d, ((0 : ℤ) : K) * y i) = x j
  simp [unitVec,ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_flip (x y : Point K d) (l : Form d) :
    evaluate x y (flipped l) = evaluate y x l := add_comm _ _

private def weaken (l : Form d) : Form (d+1) :=
  l.comp (AddMonoidHom.mk' (fun z => (Fin.tail z.1, Fin.tail z.2)) (by intro x y; rfl))

private theorem unit_first : Fin.tail (unitVec (0 : Fin (d+1))) = 0 := by
  funext j
  simp [Fin.tail, unitVec, Ne.symm (Fin.succ_ne_zero j)]

private theorem unit_tail (j : Fin d) : Fin.tail (unitVec j.succ) = unitVec j := by
  funext i
  simp [Fin.tail,unitVec]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_weaken (x y : Point K (d+1)) (l : Form d) :
    evaluate x y (weaken l) = evaluate (Fin.tail x) (Fin.tail y) l := by
  have h0 : Fin.tail (0 : Vec (d+1)) = 0 := rfl
  have z : ((0 : Vec d),(0 : Vec d)) = 0 := rfl
  simp only [evaluate,AddMonoidHom.mk'_apply,Fin.sum_univ_succ,weaken,
    AddMonoidHom.comp_apply,unit_first,unit_tail,h0,z,map_zero,Int.cast_zero,zero_mul,zero_add]
  rfl

def old (x : Point K (d+4)) : Point K d := Fin.tail (Fin.tail (Fin.tail (Fin.tail x)))

private theorem eval_original (x y : Point K (d+4)) :
    FE (original P) x y ↔ ∀ i, x 0 * (P.rhs i : K) ≤
      evaluate (old x) (old y) (P.lhs i) := by
  apply forall_congr'
  intro i
  change ((0 : ℤ) : K) ≤ evaluate x y
    (weaken (weaken (weaken (weaken (P.lhs i)))) - P.rhs i • project 0) ↔ _
  rw [Int.cast_zero,map_sub,map_zsmul,zsmul_eq_mul,eval_project,sub_nonneg,
    eval_weaken,eval_weaken,eval_weaken,eval_weaken,mul_comm]
  rfl

def ν (x : Point K (d+4)) := x (Fin.succ 0)
def ω (x : Point K (d+4)) := x (Fin.succ (Fin.succ 0))
def υ (x : Point K (d+4)) := x (Fin.succ (Fin.succ (Fin.succ 0)))

theorem bounded_iff (x y : Point K (d+4)) :
    FE (transform P true) x y ↔
    0 ≤ x 0 ∧ 0 ≤ ν x ∧ 0 ≤ ω x ∧ x 0 + ν x + ω x ≤ 1 ∧
    x 0 = y 0 ∧ ν x = ν y ∧ ω x = ω y ∧
    4 * υ y - υ x + 4*(x 0 + 2*ν x + 3*ω x) = 4 ∧ υ x = 0 ∧
    ∀ i, x 0 * (P.rhs i : K) ≤ evaluate (old x) (old y) (P.lhs i) := by
  have t : tag d = project 0 := rfl
  have v : one d = project (Fin.succ 0) := rfl
  have w : two d = project (Fin.succ (Fin.succ 0)) := rfl
  have u : aux d = project (Fin.succ (Fin.succ (Fin.succ 0))) := rfl
  simp only [transform,fprepend,fimpose,eval_original,if_true,t,v,w,u,
    map_neg,map_add,map_sub,map_zsmul,eval_flip,zsmul_eq_mul,eval_project,
    Int.cast_zero,Int.cast_neg,Int.cast_one,Int.cast_ofNat,neg_le_neg_iff,sub_eq_zero]
  rfl

/-- Coordinatewise boundedness for both endpoints of the relation. -/
def Bounded (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q : Rows d r) : Prop :=
  ∃ M : K, 0 ≤ M ∧ ∀ x y : Point K d, FE Q x y →
    ∀ i, |x i| ≤ M ∧ |y i| ≤ M

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_shift (x y a b : Point K d) (k : K) (l : Form d) :
    evaluate (x + k • a) (y + k • b) l =
      evaluate x y l + k * evaluate a b l := by
  simp only [evaluate, AddMonoidHom.mk'_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, mul_left_comm _ k, mul_sum, sum_add_distrib]
  ring

/-- Adding (1-t) times any one feasible edge brings the original
coordinates back inside the given bounded polyhedron. This also works
when the source scale is zero. -/
private theorem shift_bound {M t : K}
    (box : ∀ x y : Point K d, FE P x y → ∀ i, |x i| ≤ M ∧ |y i| ≤ M)
    {a b x y : Point K d} (ok : FE P a b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ i, t * (P.rhs i : K) ≤ evaluate x y (P.lhs i)) :
    ∀ i, |x i| ≤ 2*M ∧ |y i| ≤ 2*M := by
  have moved : FE P (x + (1-t) • a) (y + (1-t) • b) := by
    intro i
    rw [eval_shift]
    have e := mul_le_mul_of_nonneg_left (ok i) (sub_nonneg.mpr ht')
    linarith only [e,h i]
  have shrink (u v : K) (hu : |u| ≤ M) (hv : |v + (1-t)*u| ≤ M) : |v| ≤ 2*M := by
    have z : |(1-t)*u| ≤ M := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
      exact (mul_le_of_le_one_left (abs_nonneg u) (by linarith)).trans hu
    rw [abs_le] at hv z ⊢
    constructor <;> linarith
  intro i
  have c := box a b ok i
  have e := box _ _ moved i
  exact ⟨shrink _ _ c.1 e.1,shrink _ _ c.2 e.2⟩

private theorem extra_bound (M : K) (pos : 0 ≤ M) (x y : Point K (d+4))
    (h : FE (transform P true) x y)
    (hx : ∀ i, |old x i| ≤ 2*M ∧ |old y i| ≤ 2*M) :
    ∀ i, |x i| ≤ 2*M+2 ∧ |y i| ≤ 2*M+2 := by
  obtain ⟨ht,hv,hw,hs,ft,fv,fw,hu,hu',_⟩ := (bounded_iff P x y).mp h
  have first : |x 0| ≤ 2*M+2 ∧ |y 0| ≤ 2*M+2 := by
    rw [← ft,abs_of_nonneg ht]
    constructor <;> linarith
  have second : |ν x| ≤ 2*M+2 ∧ |ν y| ≤ 2*M+2 := by
    rw [← fv,abs_of_nonneg hv]
    constructor <;> linarith
  have third : |ω x| ≤ 2*M+2 ∧ |ω y| ≤ 2*M+2 := by
    rw [← fw,abs_of_nonneg hw]
    constructor <;> linarith
  have fourth : |υ x| ≤ 2*M+2 ∧ |υ y| ≤ 2*M+2 := by
    rw [hu',abs_zero,abs_le]
    constructor
    · linarith
    · constructor <;> linarith
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]
  refine ⟨first,second,third,fourth,fun i => ?_⟩
  have extra : 2*M ≤ 2*M+2 := by linarith
  exact ⟨(hx i).1.trans extra,(hx i).2.trans extra⟩

/-- For any ordered field, nonempty bounded input gives bounded output.
The extra coordinates have absolute value at most two. -/
theorem preserves_bounded {a b : Point K d} (ok : FE P a b) (finite : Bounded K P) :
    Bounded K (transform P true) := by
  obtain ⟨M,pos,box⟩ := finite
  refine ⟨2*M+2,by linarith,?_⟩
  intro x y h
  obtain ⟨ht,hv,hw,hs,ft,fv,fw,hu,hu',orig⟩ := (bounded_iff P x y).mp h
  have top : x 0 ≤ 1 := by linarith
  have hx := shift_bound P box ok ht top orig
  exact extra_bound P M pos x y h hx

/-- A nonzero feasible homogeneous edge would allow arbitrary rescaling. -/
theorem no_recession {a b : Point K d} (ok : FE P a b) (finite : Bounded K P)
    {x y : Point K d} (hom : ∀ i, 0 ≤ evaluate x y (P.lhs i)) : x = 0 ∧ y = 0 := by
  obtain ⟨M,pos,box⟩ := finite
  have all (k : K) (hk : 0 ≤ k) (i : Fin d) :
      |k * x i| ≤ 2*M ∧ |k * y i| ≤ 2*M := by
    apply shift_bound P box ok (t := 0) le_rfl zero_le_one
      (x := k • x) (y := k • y) _ i
    intro j
    have h := eval_shift (0 : Point K d) 0 x y k (P.lhs j)
    have zero : evaluate (0 : Point K d) 0 (P.lhs j) = 0 := by simp [evaluate]
    rw [zero,zero_add,zero_add,zero_add] at h
    rw [zero_mul,h]
    exact mul_nonneg hk (hom j)
  have vanishes (u : K) (h : ∀ k : K, 0 ≤ k → |k*u| ≤ 2*M) : u = 0 := by
    by_contra bad
    have posu := abs_pos.mpr bad
    have hpos : 0 ≤ (2*M+1) / |u| := div_nonneg (by linarith) posu.le
    have eq := h _ hpos
    rw [abs_mul,abs_of_nonneg hpos,div_mul_cancel₀ _ posu.ne'] at eq
    linarith
  exact ⟨funext fun i => vanishes _ (fun k hk => (all k hk i).1),
    funext fun i => vanishes _ (fun k hk => (all k hk i).2)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cast_lhs (x y : Vec d) (i : Fin r) :
    evaluate (fun j => (x j : K)) (fun j => (y j : K)) (P.lhs i) =
      (P.lhs i (x,y) : K) := by
  rw [P.lhs_eq]
  simp only [evaluate,AddMonoidHom.mk'_apply,Int.cast_add,Int.cast_sum,Int.cast_mul,A,B]

theorem integer_recession {a b : Point K d} (ok : FE P a b) (finite : Bounded K P)
    (x y : Vec d) (hom : ∀ i, 0 ≤ P.lhs i (x,y)) : x = 0 ∧ y = 0 := by
  have hz (i : Fin r) :
      (0 : K) ≤ evaluate (fun j => (x j : K)) (fun j => (y j : K)) (P.lhs i) := by
    rw [cast_lhs]
    exact_mod_cast hom i
  obtain ⟨hx,hy⟩ := no_recession P ok finite hz
  exact ⟨funext fun i => Int.cast_eq_zero.mp (congrFun hx i),
    funext fun i => Int.cast_eq_zero.mp (congrFun hy i)⟩

end Field

def Deterministic (P : Rows d r) : Prop :=
  ∀ x y z, P.Step x y → P.Step x z → y = z

theorem deterministic_of_recession
    (hom : ∀ x y, (∀ i, 0 ≤ P.lhs i (x,y)) → x = 0 ∧ y = 0)
    (det : Deterministic P) : Deterministic (transform P bounded) := by
  intro x y z h k
  rw [integer_iff] at h k
  apply Function.LeftInverse.injective (@pack_read d)
  obtain ⟨ht,hv,hw,hs,t,v,w,u,_,a⟩ := h
  obtain ⟨_,_,_,_,t',v',w',u',_,b⟩ := k
  refine Prod.ext (t.symm.trans t')
    (Prod.ext (v.symm.trans v') (Prod.ext (w.symm.trans w') (Prod.ext (by omega) ?_)))
  by_cases e : (read x).1 = 0
  · simp only [e,zero_mul] at a b
    exact (hom _ _ a).2.trans (hom _ _ b).2.symm
  · have eq : (read x).1 = 1 := by omega
    simp only [eq,one_mul] at a b
    exact det _ _ _ a b

theorem preserves_deterministic {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : Point K d} (ok : FE P a b) (finite : Bounded K P) (det : Deterministic P) :
    Deterministic (transform P bounded) :=
  deterministic_of_recession P bounded (integer_recession P ok finite) det

/-! ## Coefficient control -/

open Rows

private def Small (C : ℤ) (l : Form d) : Prop :=
  ∀ j, |l (unitVec j,0)| ≤ C ∧ |l (0,unitVec j)| ≤ C

/-- A single absolute bound on both matrices and the right-hand side. -/
def Height (P : Rows d r) (C : ℤ) : Prop :=
  ∀ i, |P.rhs i| ≤ C ∧ ∀ j, |P.A i j| ≤ C ∧ |P.B i j| ≤ C

variable {C : ℤ}

private theorem prepend_height (l : Form d) (a : ℤ) :
    Height (prepend P l a) C ↔ (|a| ≤ C ∧ Small C l) ∧ Height P C := by
  change (∀ i, |(prepend P l a).rhs i| ≤ C ∧ Small C ((prepend P l a).lhs i)) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ]
  rfl

private theorem impose_height (l : Form d) (a : ℤ) :
    Height (impose P l a) C ↔ (|a| ≤ C ∧ Small C l) ∧ Height P C := by
  rw [impose,prepend_height,prepend_height]
  simp only [Small,AddMonoidHom.neg_apply,abs_neg,and_self_left]

private theorem small_weaken {l : Form d} (hC : 0 ≤ C) (h : Small C l) :
    Small C (weaken l) := by
  unfold Small
  rw [Fin.forall_fin_succ]
  have h0 : Fin.tail (0 : Vec (d+1)) = 0 := rfl
  have z : ((0 : Vec d),(0 : Vec d)) = 0 := rfl
  simpa only [Small,weaken,AddMonoidHom.comp_apply,AddMonoidHom.mk'_apply,
    unit_first,unit_tail,h0,z,map_zero,abs_zero,hC,true_and] using h

private theorem small_aug {l : Form d} {c : ℤ} (hC : 0 ≤ C)
    (hc : |c| ≤ C) (h : Small C l) :
    Small C (weaken l - c • project 0) := by
  unfold Small
  rw [Fin.forall_fin_succ]
  have h0 : Fin.tail (0 : Vec (d+1)) = 0 := rfl
  have z : ((0 : Vec d),(0 : Vec d)) = 0 := rfl
  have a : unitVec (0 : Fin (d+1)) 0 = 1 := if_pos rfl
  have b (j : Fin d) : unitVec j.succ 0 = 0 := if_neg (Fin.succ_ne_zero j)
  simpa only [Small,weaken,project,AddMonoidHom.comp_apply,AddMonoidHom.mk'_apply,
    AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,unit_first,unit_tail,h0,z,map_zero,
    Pi.zero_apply,a,b,zsmul_eq_mul,Int.cast_id,mul_zero,mul_one,sub_zero,zero_sub,
    abs_neg,abs_zero,hC,hc,true_and] using h

private theorem height_original (hC : 0 ≤ C) (h : Height P C) : Height (original P) C := by
  intro i
  refine ⟨by simpa only [original,abs_zero] using hC,?_⟩
  change Small C (weaken (weaken (weaken (weaken (P.lhs i)))) - P.rhs i • project 0)
  exact small_aug hC (h i).1 (small_weaken hC (small_weaken hC (small_weaken hC (h i).2)))

private theorem small_update :
    Small 12 ((4 : ℤ) • flipped (aux d) - aux d +
      (4 : ℤ) • (tag d + (2 : ℤ) • one d + (3 : ℤ) • two d)) := by
  unfold Small
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]
  simp only [flipped,aux,tag,one,two,read,Fin.tail,unitVec,AddMonoidHom.comp_apply,
    AddMonoidHom.mk'_apply,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    AddMonoidHom.sub_apply,Prod.fst_swap,Pi.zero_apply,Fin.succ_inj,
    Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),if_pos,ite_false,zsmul_eq_mul]
  norm_num

private theorem small_project (j : Fin d) (hC : 1 ≤ C) : Small C (project j) := by
  intro i
  change |unitVec i j| ≤ C ∧ |(0 : ℤ)| ≤ C
  unfold unitVec
  split <;> norm_num <;> omega

private theorem small_freeze (j : Fin d) (hC : 1 ≤ C) :
    Small C (project j - flipped (project j)) := by
  intro i
  change |unitVec i j - 0| ≤ C ∧ |(0 : ℤ) - unitVec i j| ≤ C
  unfold unitVec
  split <;> norm_num <;> omega

private theorem small_mass (hC : 12 ≤ C) :
    Small C (-(tag d + one d + two d)) := by
  intro i
  have a := (small_project (d := d+4) 0 (le_refl 1) i).1
  have b := (small_project (d := d+4) (Fin.succ 0) (le_refl 1) i).1
  have c := (small_project (d := d+4) (Fin.succ (Fin.succ 0)) (le_refl 1) i).1
  change |unitVec i 0| ≤ 1 at a
  change |unitVec i (Fin.succ 0)| ≤ 1 at b
  change |unitVec i (Fin.succ (Fin.succ 0))| ≤ 1 at c
  change |-(unitVec i 0 + unitVec i (Fin.succ 0) +
    unitVec i (Fin.succ (Fin.succ 0)))| ≤ C ∧ |-(0+0+0 : ℤ)| ≤ C
  simp only [abs_le] at a b c ⊢
  omega

theorem height (hC : 12 ≤ C) (h : Height P C) : Height (transform P bounded) C := by
  have h₀ : |(0 : ℤ)| ≤ C := by rw [abs_zero]; omega
  have h₁ : 1 ≤ C := by omega
  have s : Small C (if bounded then aux d else 0) := by
    cases bounded
    · exact fun _ => ⟨h₀,h₀⟩
    · exact small_project (Fin.succ (Fin.succ (Fin.succ 0))) h₁
  simp only [transform,prepend_height,impose_height]
  exact ⟨⟨h₀,small_project 0 h₁⟩,⟨h₀,small_project (Fin.succ 0) h₁⟩,
    ⟨h₀,small_project (Fin.succ (Fin.succ 0)) h₁⟩,⟨by norm_num; omega,small_mass hC⟩,
    ⟨h₀,small_freeze 0 h₁⟩,⟨h₀,small_freeze (Fin.succ 0) h₁⟩,
    ⟨h₀,small_freeze (Fin.succ (Fin.succ 0)) h₁⟩,
    ⟨by norm_num; omega,fun j => ⟨(small_update j).1.trans hC,(small_update j).2.trans hC⟩⟩,
    ⟨h₀,s⟩,height_original P (by omega) h⟩

/-! ## Both constructions, including empty input -/

/-- Retaining zero old coordinates in the empty-input case prevents
spurious recession rays. The one old row is 0 ≥ 1. -/
def emptyRows : Rows 0 1 := ⟨fun _ => 0, fun _ => 1⟩

private theorem empty_terminates : ¬ Nontermination emptyRows.Step := by
  rintro ⟨_,x,_,h⟩
  have e : (1 : ℤ) ≤ 0 := h 0 0
  omega

private theorem empty_small {C : ℤ} (hc : 12 ≤ C) : Height emptyRows C := by
  intro i
  refine ⟨?_,fun j => Fin.elim0 j⟩
  change |(1 : ℤ)| ≤ C
  norm_num
  omega

private theorem empty_deterministic : Deterministic (transform emptyRows true) := by
  apply deterministic_of_recession
  · exact fun x y _ => ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  · exact fun x y z _ _ => Subsingleton.elim _ _

/-- Semantic isolation and a bound on every coefficient. -/
structure Isolates {n m : ℕ} (Q : Rows n m) : Prop where
  same : Nontermination Q.Step ↔ Nontermination P.Step
  unrankable : ¬ Ranking.HasDepth Q.Step
  grids : ∀ q : ℕ, 2 ≤ q → ∃ x, OnGrid Q q x x
  size : ∀ H : ℤ, 12 ≤ H → Height P H → Height Q H

theorem isolates : Isolates P (transform P bounded) :=
  ⟨nontermination_iff P bounded,no_depth P bounded,fixed_grid P bounded,
    fun _ => height P bounded⟩

theorem unbounded_version :
    Isolates P (transform P false) ∧ ∀ n, ∃ x, PathFrom (transform P false).Step x n :=
  ⟨isolates P false,lengths P⟩

section Empty

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem empty_bounded : Bounded K (transform emptyRows true) := by
  exact ⟨2*0+2,by norm_num,fun x y h =>
    extra_bound emptyRows 0 le_rfl x y h (fun i => Fin.elim0 i)⟩

private theorem empty_input (h : ¬∃ a b : Point K d, FE P a b) : ¬ Nontermination P.Step := by
  rintro ⟨_,x,_,hx⟩
  refine h ⟨fun i => (x 0 i : K),fun i => (x 1 i : K),?_⟩
  intro i
  rw [cast_lhs]
  exact_mod_cast hx 0 i

/-- This construction uses a feasibility split over K. For a nonempty
input it just adds the four control coordinates. For an empty input it
uses the fixed four-coordinate relation above. The size bound does not
assert a running time for the feasibility test. -/
theorem bounded_version :
    ∃ (n m : ℕ) (Q : Rows n m), n ≤ d+4 ∧ m ≤ r+14 ∧ Isolates P Q ∧
      (Bounded K P → Bounded K Q ∧ (Deterministic P → Deterministic Q)) := by
  by_cases h : ∃ a b : Point K d, FE P a b
  · obtain ⟨a,b,ok⟩ := h
    exact ⟨_,_,transform P true,le_rfl,le_rfl,isolates P true,fun fin =>
      ⟨preserves_bounded P ok fin,preserves_deterministic P true ok fin⟩⟩
  · have rows : 1 ≤ r := by
      by_contra e
      exact h ⟨0,0,fun i => absurd i.isLt (by omega)⟩
    refine ⟨_,_,transform emptyRows true,by omega,by omega,?_,fun _ =>
      ⟨empty_bounded K,fun _ => empty_deterministic⟩⟩
    exact ⟨(nontermination_iff emptyRows true).trans
      (iff_of_false empty_terminates (empty_input P K h)),
      no_depth emptyRows true,fixed_grid emptyRows true,
      fun _ c _ => height emptyRows true c (empty_small c)⟩

/-- Proposition 43, with explicit dimensions and entry bounds. -/
theorem proposition43 :
    (Isolates P (transform P false) ∧ ∀ n, ∃ x, PathFrom (transform P false).Step x n) ∧
    ∃ (n m : ℕ) (Q : Rows n m), n ≤ d+4 ∧ m ≤ r+14 ∧ Isolates P Q ∧
      (Bounded K P → Bounded K Q ∧ (Deterministic P → Deterministic Q)) :=
  ⟨unbounded_version P,bounded_version P K⟩

end Empty

end SLC.Isolation

