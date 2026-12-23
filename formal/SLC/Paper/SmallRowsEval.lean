import SLC.Paper.SmallRowsMatrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact evaluation on integer points, including all endpoint guards. -/

namespace RC3.SmallRows
open Axis Finset

variable {V : Type} [Fintype V]

def eval (l x : Form V) : ℤ := ∑ j, l j * x j

@[simp] theorem eval_zero (x : Form V) : eval 0 x = 0 := by simp [eval]
@[simp] theorem eval_null (l : Form V) : eval l 0 = 0 := by simp [eval]

@[simp] theorem eval_add (l m x : Form V) : eval (l+m) x = eval l x + eval m x := by
  simp [eval,add_mul,sum_add_distrib]

@[simp] theorem eval_sub (l m x : Form V) : eval (l-m) x = eval l x - eval m x := by
  simp [eval,sub_mul,sum_sub_distrib]

@[simp] theorem eval_neg (l x : Form V) : eval (-l) x = -eval l x := by
  simp [eval,sum_neg_distrib]

@[simp] theorem eval_smul (k : ℤ) (l x : Form V) : eval (k • l) x = k * eval l x := by
  simp only [eval,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,mul_sum,mul_assoc]

theorem eval_select (f : Pick V → ℤ) (x : Form V) :
    eval (select f) x = ∑ e, f e * sel x e := by
  simp [eval,Fintype.sum_sum_type,select,sel]

variable [DecidableEq V] (step : Table V) (P Q : V)

@[simp] theorem eval_unit (c : Col V) (x : Form V) : eval (unit c) x = x c := by
  simp [eval,unit,ite_mul]

@[simp] theorem eval_at (l : Form V) (c : Col V) : eval l (unit c) = l c := by
  simp [eval,unit,mul_ite]

@[simp] theorem eval_select_put (f : Pick V → ℤ) (e : Pick V) (x : Cash) :
    eval (select f) (put e x) = f e := by
  rw [eval_select]
  simp [sel,put,mul_ite]

@[simp] theorem eval_data (a : Axis) (x : Form V) : eval (data a) x = coord (read x).1 a := by
  rw [data,eval_unit,coords]

@[simp] theorem eval_mass (x : Form V) : eval sumMass x = mass (read x).1 := by
  simp only [sumMass,eval_add,eval_data]
  rfl

@[simp] theorem eval_shear (a : Axis) (x : Form V) :
    eval (rowShear a) x = shear (coord (read x).1) a := by
  cases a <;> simp only [rowShear,eval_zero,eval_smul,eval_data,shear]

def GuardOK (x : Form V) : Prop := ∀ c, 0 ≤ eval (guard c) x

theorem guard_iff (x : Form V) :
    GuardOK x ↔ (∀ e, 0 ≤ sel x e) ∧ valid (read x) := by
  constructor
  · intro h
    have hg (a : Axis) (ha : guarded a = true) : 0 ≤ coord (read x).1 a := by
      simpa [guard,ha] using h (.inr (.inl a))
    refine ⟨fun e => by simpa [sel,guard] using h (.inl e),?_,?_,?_⟩
    · exact ⟨⟨hg x0 rfl,hg y0 rfl⟩,⟨hg x1 rfl,hg y1 rfl⟩,
        ⟨hg x2 rfl,hg y2 rfl⟩,⟨hg c0 rfl,hg r0 rfl⟩,⟨hg c1 rfl,hg r1 rfl⟩⟩
    · simpa [read,guard] using h (.inr (.inr false))
    · simpa [read,guard] using h (.inr (.inr true))
  · rintro ⟨hs,okx,g,f⟩ (e|a|(_|_))
    · simpa [guard,sel] using hs e
    · simp only [ok,clOK,regOK] at okx
      cases a <;> simp [guard,guarded,coord] <;> omega
    · simpa [read,guard] using g
    · simpa [read,guard] using f

@[simp] theorem guard_put (e : Pick V) (x : Cash) : GuardOK (put e x) ↔ valid x := by
  rw [guard_iff,read_put]
  exact and_iff_right (fun f => by simp [sel,put]; split <;> omega)

theorem select_unique {x : Form V} (h : GuardOK x) (n : eval count x = 1) :
    ∃ e, x = put e (read x) := by
  have hpos := ((guard_iff x).mp h).1
  have hsum : ∑ i, sel x i = 1 := by simpa [count,eval_select] using n
  have hne : ∑ i, sel x i ≠ 0 := by omega
  obtain ⟨e,he,hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h1 : sel x e = 1 := by
    have hle : sel x e ≤ 1 := hsum ▸ single_le_sum (fun i _ => hpos i) he
    have h0 := hpos e
    omega
  have h0 : ∑ i ∈ univ.erase e, sel x i = 0 := by
    have hs := sum_erase_add univ (sel x) he
    rw [hsum,h1] at hs
    omega
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp h0
  refine ⟨e,?_⟩
  funext i
  rcases i with f|a|(_|_)
  · by_cases heq : f = e
    · simpa [heq,put,sel] using h1
    · simpa [heq,put,sel] using hz f (mem_erase.mpr ⟨heq,mem_univ f⟩)
  · exact (coords x a).symm
  · rfl
  · rfl

def MatrixStep (x y : Form V) : Prop :=
  ∀ i, rhs i ≤ eval (A step P Q i) x + eval (B i) y

def Equalities (x y : Form V) : Prop :=
  ∀ i, eval (left step P Q i) x + eval (right i) y = constant i

theorem ordered (x y : Form V) : MatrixStep step P Q x y ↔
    GuardOK x ∧ GuardOK y ∧ Equalities step P Q x y := by
  constructor
  · intro h
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
    · simpa [rhs,A,B] using h (.inl (false,j))
    · simpa [rhs,A,B] using h (.inl (true,j))
    · have a := h (.inr (false,j))
      have b := h (.inr (true,j))
      simp [rhs,A,B,sign] at a b
      omega
  · rintro ⟨hx,hy,h⟩ (⟨_|_,j⟩|⟨_|_,j⟩)
    · simpa [rhs,A,B] using hx j
    · simpa [rhs,A,B] using hy j
    · simpa [rhs,A,B,sign] using (h j).ge
    · have := h j
      simp [rhs,A,B,sign]
      omega


theorem on_selectors (e f : Pick V) (x y : Cash) :
    MatrixStep step P Q (put e x) (put f y) ↔
      target step e = f.1 ∧ Motion step P Q e x y := by
  rw [ordered,guard_put,guard_put]
  have flows (v : V) : eval (left step P Q (.inr (.inl v))) (put e x) +
      eval (right (.inr (.inl v))) (put f y) = constant (.inr (.inl v)) ↔
      (if target step e = v then (1 : ℤ) else 0) = (if f.1 = v then 1 else 0) := by
    simp [left,right,constant,flow]
    omega
  have updates (a : Axis) : eval (left step P Q (.inr (.inr (.inl a)))) (put e x) +
      eval (right (.inr (.inr (.inl a)))) (put f y) = constant (V := V) (.inr (.inr (.inl a))) ↔
      coord (adv x.1 (step e.1 e.2).2) a = coord y.1 a := by
    simp only [left,right,label,eval_neg,eval_add,eval_data,eval_shear,read_put,
      eval_select_put,constant,numerical]
    omega
  let val (z : Cash) (b : Bool) : ℤ := if b then z.2.2 else z.2.1
  have budgets (b : Bool) : eval (left step P Q (.inr (.inr (.inr b)))) (put e x) +
      eval (right (.inr (.inr (.inr b)))) (put f y) = constant (V := V) (.inr (.inr (.inr b))) ↔
      val y b - val x b + 3*mass x.1 + 3*mass y.1 = -1 + 3*hit (mark P Q b) e := by
    cases b <;> simp only [left,right,eval_sub,eval_smul,eval_mass,read_put,money,eval_unit,
      eval_add,constant,hit,put,val,Bool.false_eq_true,↓reduceIte,eq_comm (a := e)] <;> omega
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ⟨?_,hx,hy,?_,(budgets false).mp (h _),(budgets true).mp (h _)⟩
    · simpa using (flows f.1).mp (h _)
    · have eq := funext fun i => (updates i).mp (h _)
      simpa using congrArg decodeX eq
  · rintro ⟨ef,hx,hy,upd,deb,cre⟩
    refine ⟨hx,hy,?_⟩
    rintro ((_|_)|v|a|(_|_))
    · simp [left,right,count,constant]
    · simp [left,right,count,constant]
    · exact (flows v).mpr (by rw [ef])
    · exact (updates a).mpr (by rw [upd])
    · exact (budgets false).mpr deb
    · exact (budgets true).mpr cre

theorem exact_matrix : Encoding step P Q (MatrixStep step P Q) put where
  unique := put_unique
  iff x y := by
    constructor
    · intro h
      obtain ⟨hx,hy,k⟩ := (ordered step P Q x y).mp h
      have nx : eval count x = 1 := by simpa [left,right,constant] using k (.inl false)
      have ny : eval count y = 1 := by simpa [left,right,constant] using k (.inl true)
      obtain ⟨e,he⟩ := select_unique hx nx
      obtain ⟨f,hf⟩ := select_unique hy ny
      refine ⟨e,f,read x,read y,he,hf,(on_selectors step P Q _ _ _ _).mp ?_⟩
      rwa [← he,← hf]
    · rintro ⟨e,f,a,b,rfl,rfl,w⟩
      exact (on_selectors step P Q e f a b).mpr w

end RC3.SmallRows
