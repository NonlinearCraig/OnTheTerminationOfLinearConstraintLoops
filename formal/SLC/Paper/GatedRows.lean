import SLC.Paper.SignalBridge

/-!
# Linear inequalities for alternating freezes and signal transitions

On reachable phases p = 0 or p = s the rows below are equivalent to the
two implications in the active-phase semantics of Lemma 59. The data lie
in the scale-h boxes. The constants are rational and chosen before h and
s. A substochastic row needs multiplier 1. The mass tests use the sum of
absolute multiplier values because s is at least twice h.
-/

namespace SLC.GatedRows

open Bellman FlowRows Finset

variable {r : ℕ} (A : Model ℚ r) (T : Finset (Row A → ℚ))

abbrev Pair (r : ℕ) := V ℝ r × V ℝ r

def Within (h : ℝ) (u : Pair r) : Prop := CubeAt h u.1 ∧ MassAt h u.2

def Change (p : ℝ) (x y : V ℝ r) : Prop := ∀ i, -p ≤ y i - x i ∧ y i - x i ≤ p

def cost (w : Row A → ℚ) : ℚ := ∑ i, |w i|

/-- These constraints are a fixed conjunction. They contain neither a
disjunction nor a product of variables. -/
structure Rows (h s p : ℝ) (u v : Pair r) : Prop where
  src : Within h u
  dst : Within h v
  data : Change p u.1 v.1
  mass : Change p u.2 v.2
  lower : ∀ i a, dot (liftVec ℝ (A.row i a)) u.1 ≤ v.1 i + (s-p)
  tests : ∀ w ∈ T, (∑ j : Row A, (w j : ℝ) *
    (before (liftModel ℝ A) j u.2 + after (liftModel ℝ A) j v.2)) ≤ (cost A w : ℝ)*(s-p)

private theorem frozen {x y : V ℝ r} (h : Change 0 x y) : y = x := by
  funext i
  obtain ⟨l,u⟩ := h i
  linarith

private theorem free {x y : V ℝ r} {h s : ℝ} (a : CubeAt h x) (b : CubeAt h y)
    (hs : h ≤ s) : Change s x y := by
  intro i
  constructor <;> linarith only [(a i).1,(a i).2,(b i).1,(b i).2,hs]

private theorem dot_bound {h : ℝ} {x : V ℝ r} (hn : 0 ≤ h) (hx : CubeAt h x)
    (i : Fin r) (a : Fin (A.count i + 1)) : dot (liftVec ℝ (A.row i a)) x ≤ h := by
  have m := (liftModel ℝ A).valid i a
  calc
    _ ≤ ∑ j, (liftModel ℝ A).row i a j * h :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).2 (m.1 j)
    _ ≤ h := by rw [← sum_mul]; exact mul_le_of_le_one_left hn m.2

private theorem mass_bound {h : ℝ} {x y : V ℝ r} (hn : 0 ≤ h) (a : MassAt h x)
    (b : MassAt h y) (j : Row A) :
    |before (liftModel ℝ A) j x + after (liftModel ℝ A) j y| ≤ h := by
  have ax (i) := (abs_of_nonneg (a.1 i)).le.trans (a.le i)
  have by' (i) := (abs_of_nonneg (b.1 i)).le.trans (b.le i)
  match j with
  | .weight _ _ => simpa [before,after] using hn
  | .out i c => cases c <;> simpa [before,after,coord] using ax i
  | .into i c => cases c <;> simpa [before,after,coord] using by' i

private theorem tests_bound {h s : ℝ} {x y : V ℝ r} (hn : 0 ≤ h) (a : MassAt h x)
    (b : MassAt h y) (hs : h ≤ s) (w : Row A → ℚ) :
    (∑ j : Row A, (w j : ℝ) *
      (before (liftModel ℝ A) j x + after (liftModel ℝ A) j y)) ≤ (cost A w : ℝ)*s := by
  simp only [cost,Rat.cast_sum,Rat.cast_abs,sum_mul]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((mass_bound A hn a b j).trans hs) (abs_nonneg _)

theorem rows_iff {h s p : ℝ} {u v : Pair r} (hh : 0 ≤ h) (hs : 2*h ≤ s)
    (phase : p = 0 ∨ p = s) :
    Rows A T h s p u v ↔ Within h u ∧ Within h v ∧
      (p = 0 → v = u) ∧ (p = s → Signal.Edge A T h u.1 u.2 v.1 v.2) := by
  constructor
  · intro e
    refine ⟨e.src,e.dst,fun hp => ?_,fun hp => ?_⟩
    · exact Prod.ext (frozen (hp ▸ e.data)) (frozen (hp ▸ e.mass))
    · refine ⟨e.src,e.dst,fun i a => ?_,fun w hw => ?_⟩
      · simpa [hp] using e.lower i a
      · simpa [hp] using e.tests w hw
  · rintro ⟨a,b,f,g⟩
    have le : h ≤ s := by linarith only [hh,hs]
    rcases phase with rfl|rfl
    · obtain rfl := f rfl
      refine ⟨a,a,by simp [Change],by simp [Change],fun i j => ?_,fun w _ => ?_⟩
      · linarith only [dot_bound A hh a.1 i j,(a.1 i).1,le]
      · simpa only [sub_zero] using tests_bound A hh a.2 a.2 le w
    · have e := g rfl
      refine ⟨a,b,free a.1 b.1 le,free (fun i => ⟨a.2.1 i,a.2.le i⟩)
        (fun i => ⟨b.2.1 i,b.2.le i⟩) le,fun i j => ?_,fun w hw => ?_⟩
      · simpa using e.lower i j
      · simpa using e.tests w hw

open FirstComponent SignalBridge

variable (v μ : V ℚ r) (i : Fin r) (D : ℝ → Prop) (dom : ∀ n : ℕ, D n) (L : ℕ)

local notation "S" => system A T v μ i D dom

/-- A finite conjunction of the control, charge, box and relaxed data rows.
The state domain is imposed separately at each endpoint. -/
structure LinearStep (x z : State (Pair r)) : Prop where
  source : Box D x
  target : Box D z
  scale : z.h = x.h
  reserve : z.s = x.s
  flip : z.p = x.s - x.p
  shrink : (L : ℝ) * z.q = x.q
  src : Allowed D x.y
  dst : Allowed D z.y
  data : Rows A T x.h x.s x.p x.y z.y
  charge : 1 - Signal.ell (liftVec ℝ v) (liftVec ℝ μ) x.y.1 x.y.2 ≤ x.c - z.c
  safety : 1 + x.h - (x.s - x.p) ≤ x.c - z.c

inductive Accessible : State (Pair r) → Prop
  | start {x} : Box D x → x.p = 0 → x.q = x.h →
      x.y = (scale x.h (liftVec ℝ v),scale x.h (Signal.basis i)) →
      Allowed D x.y → Accessible x
  | step {x z} : Accessible x → LinearStep A T v μ D L x z → Accessible z

private theorem info (hv : Cube v) {x : State (Pair r)} (h : Reach S D L x) :
    Allowed D x.y ∧ Within x.h x.y := by
  induction h with
  | @start x b _ _ hy ok =>
    rw [hy]
    have init := cube_cast ℝ hv
    have mass := Signal.basis_prob (K := ℝ) i
    refine ⟨ok,fun k => ⟨mul_nonneg b.scale (init k).1,
      mul_le_of_le_one_right b.scale (init k).2⟩,
      fun k => mul_nonneg b.scale (mass.1 k),?_⟩
    change (∑ k, x.h * Signal.basis i k) ≤ x.h
    rw [← mul_sum,mass.2,mul_one]
  | @step x z h e ih =>
    rw [e.scale]
    obtain ⟨j,_,⟨hp,_⟩|⟨hp,_⟩⟩ := phases h
    · rw [e.freeze hp]
      exact ih
    · exact ⟨(e.advance hp).2.1,(e.advance hp).2.2.dst⟩

/-- The equivalence is used only at states reachable from a legal start. -/
theorem step_iff (hv : Cube v) {x z : State (Pair r)} (rx : Reach S D L x) :
    LinearStep A T v μ D L x z ↔ Edge S D L x z := by
  have phase : x.p = 0 ∨ x.p = x.s := by
    obtain ⟨_,_,p⟩ := phases rx
    exact p.imp And.left And.left
  constructor
  · intro e
    obtain ⟨_,_,f,g⟩ := (rows_iff A T e.source.scale e.source.reserve phase).mp e.data
    exact ⟨e.source,e.target,e.scale,e.reserve,e.flip,e.shrink,f,
      fun p => ⟨e.src,e.dst,g p⟩,e.charge,e.safety⟩
  · intro e
    obtain ⟨ok,w⟩ := info A T v μ i D dom L hv rx
    have next : Allowed D z.y ∧ Within x.h z.y := by
      rcases phase with p|p
      · rw [e.freeze p]
        exact ⟨ok,w⟩
      · exact ⟨(e.advance p).2.1,(e.advance p).2.2.dst⟩
    exact ⟨e.source,e.target,e.scale,e.reserve,e.flip,e.shrink,ok,next.1,
      (rows_iff A T e.source.scale e.source.reserve phase).mpr
        ⟨w,next.2,e.freeze,fun p => (e.advance p).2.2⟩,e.charge,e.safety⟩

theorem reach_iff (hv : Cube v) {x : State (Pair r)} :
    Accessible A T v μ i D L x ↔ Reach S D L x := by
  constructor
  · intro rx
    induction rx with
    | start b p q y ok => exact .start b p q y (by rw [y] at ok; exact ok)
    | step _ e ih => exact .step ih ((step_iff A T v μ i D dom L hv ih).mp e)
  · intro rx
    induction rx with
    | start b p q y ok => exact .start b p q y (by rw [y]; exact ok)
    | step h e ih => exact .step ih ((step_iff A T v μ i D dom L hv h).mpr e)

/-- In particular rankings quantify over exactly the same edges. -/
theorem all_eq (hv : Cube v) :
    (fun x z => Accessible A T v μ i D L x ∧ LinearStep A T v μ D L x z) =
      All S D L := by
  funext x z
  apply propext
  rw [reach_iff A T v μ i D dom L hv]
  exact and_congr_right (fun h => step_iff A T v μ i D dom L hv h)

end SLC.GatedRows
