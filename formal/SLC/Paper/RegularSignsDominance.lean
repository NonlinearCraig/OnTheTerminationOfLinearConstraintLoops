import SLC.Paper.RegularSignsSubset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Geometric domination of lifted blocks and assembly of rates -/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

variable {I J : Type} [Fintype J] {r R : ℝ} {t : Finset ℝ} {x : Seq}

private theorem small_step (hr : 0 < r) (lt : r < R)
    (sm : ∀ s, r < s → Minor s 0 (diff r x)) : Minor R 0 x := by
  obtain ⟨s,rs,sR⟩ := exists_between lt
  have sp := hr.trans rs
  obtain ⟨N,hN⟩ := sm s rs 1 zero_lt_one
  let C := max (|x N| / s^N) ((s-r)⁻¹)
  have base : |x N| ≤ C * s^N :=
    (div_le_iff₀ (pow_pos sp N)).mp (le_max_left _ _)
  have gap : 1 ≤ C * (s-r) := by
    have h : (s-r)⁻¹ ≤ C := le_max_right _ _
    simpa only [inv_mul_cancel₀ (sub_pos.mpr rs).ne'] using
      mul_le_mul_of_nonneg_right h (sub_pos.mpr rs).le
  apply Minor.of_bound sp (.inl sR : Earlier s 0 R 0) C N
  intro n hn
  simp only [monomial,pow_zero,mul_one]
  induction n,hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have bd : |diff r x n| ≤ s^n := by simpa only [monomial,pow_zero,mul_one,one_mul] using hN _ hn
    have eq : x (n+1) = diff r x n + r*x n := by rw [diff,sub_add_cancel]
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hr,pow_succ]
    linarith only [bd,mul_le_mul_of_nonneg_left ih hr.le,
      mul_le_mul_of_nonneg_right gap (pow_pos sp n).le]

/-- Block estimates do not require an explicit choice of coefficients. -/
theorem Block.minor (h : Block r x) (hr : 0 < r) (lt : r < R) : Minor R 0 x := by
  obtain ⟨m,hm⟩ := h
  induction m generalizing x R with
  | zero =>
    rw [pow_zero,act_one] at hm
    rw [hm]
    exact Minor.zero (hr.trans lt) _
  | succ m ih =>
    rw [pow_succ,act_mul,act_diff] at hm
    exact small_step hr lt fun _ h => ih h hm

omit [Fintype J] in
theorem Family.minor {y : J → Seq} (h : Family t y) (hr : 0 < R)
    (below : ∀ a ∈ t, 0 < a ∧ a < R) (j : J) : Minor R 0 (y j) := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [show (∑ a ∈ t, u a) j = fun n => ∑ a ∈ t, u a j n by funext n; simp only [Finset.sum_apply]]
  exact Minor.sum hr t (fun a => u a j)
    (fun a ha => (hu a ha j).minor (below a ha).1 (below a ha).2)

omit [Fintype J] in
theorem Family.insert {y z : J → Seq} (h : Family t y) (fresh : r ∉ t)
    (hz : ∀ j, Block r (z j)) : Family (insert r t) (z+y) := by
  classical
  obtain ⟨u,hu,rfl⟩ := h
  let v (a : ℝ) := if a = r then z else u a
  have agree (a : ℝ) (ha : a ∈ t) : v a = u a := if_neg (fun e : a = r => fresh (e ▸ ha))
  refine ⟨v,fun a ha j => ?_,?_⟩
  · rcases mem_insert.mp ha with rfl|ha
    · simp only [v,if_true]
      exact hz j
    rw [agree a ha]
    exact hu _ ha _
  rw [sum_insert fresh,show v r = z from if_pos rfl]
  exact congrArg (z + ·) (sum_congr rfl fun a ha => (agree a ha).symm)

theorem Kernel.add {T : I → J → ℝ[X]} {x y : J → Seq} (hx : Kernel T x) (hy : Kernel T y) :
    Kernel T (x+y) := by
  intro i
  have e : rows T (x+y) i = rows T x i + rows T y i := by
    simp only [rows,Pi.add_apply,map_add,sum_add_distrib]
  rw [e,hx,hy,add_zero]

/-- Regular solution with designated positive margins. The witness uses
at most as many rates as there are columns. -/
def Witness (T : I → J → ℝ[X]) (u : J → Seq) (t : Finset ℝ) : Prop :=
  t.card ≤ Fintype.card J ∧ (∀ a ∈ t, 0 < a) ∧
    ∃ y, Family t y ∧ Kernel T y ∧ ∀ j, ∃ a ∈ t, Margin a 0 (y j) ∧
      (¬ RegularSigns.Polynomial.BoundedSum (u j) → 1 ≤ a)

theorem combine {T : I → J → ℝ[X]} {u : J → Seq} {P : J → Prop} [DecidablePred P]
    {Q : I → Rest P → ℝ[X]} (ne : ∃ j, P j) (hr : 0 < r) (first : Piece T r P)
    (rate : ∀ j, ¬ RegularSigns.Polynomial.BoundedSum (u j) → 1 ≤ r)
    (lift : ∀ (t : Finset ℝ) (v : Rest P → Seq), Family t v → Kernel Q v →
      ∃ y, Family t y ∧ Kernel T y ∧ restrict P y = v)
    (lower : Witness Q (restrict P u) t) (below : ∀ a ∈ t, a < r) :
    Witness T u (insert r t) := by
  classical
  obtain ⟨p,hp,block,sel⟩ := first
  obtain ⟨card,pos,v,hv,eq,good⟩ := lower
  obtain ⟨y,hy,yok,agree⟩ := lift t v hv eq
  have fresh : r ∉ t := fun mem => (lt_irrefl _ (below r mem))
  refine ⟨?_,?_,p+y,hy.insert fresh block,hp.add yok,fun j => ?_⟩
  · obtain ⟨j,hj⟩ := ne
    have lt : Fintype.card (Rest P) < Fintype.card J :=
      Fintype.card_subtype_lt (p := fun j => ¬P j) (x := j) (not_not.mpr hj)
    rw [card_insert_of_notMem fresh]
    omega
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hr
    exact pos _ ha
  by_cases on : P j
  · have margin : Margin r 0 (p j) := by
      refine ⟨1,zero_lt_one,0,fun n _ => ?_⟩
      simpa only [monomial,pow_zero,mul_one,one_mul] using (sel j).1 on n
    exact ⟨r,mem_insert_self _ _,margin.add_minor
      (hy.minor hr (fun a ha => ⟨pos _ ha,below _ ha⟩) j),rate j⟩
  let i : Rest P := ⟨j,on⟩
  obtain ⟨a,ha,margin,bound⟩ := good i
  have visible : (p+y) j = v i := by
    rw [Pi.add_apply,(sel j).2 on,zero_add]
    exact congrFun agree i
  exact ⟨a,mem_insert_of_mem ha,visible.symm ▸ margin,bound⟩

end
end SLC.RegularSigns.Shift
