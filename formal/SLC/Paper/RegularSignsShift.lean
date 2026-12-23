import SLC.Paper.RegularSignsPolynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.BigOperators.Pi

/-!
# Polynomial shift operators on one rate block (Lemma 65)

Evaluation takes values in endomorphisms of real sequences. A block at
rate r is a generalized eigenspace of the forward shift. Each nonzero
polynomial operator maps this block onto itself, even at a resonant root.
-/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

abbrev Seq := ℕ → ℝ

def forward : Module.End ℝ Seq where
  toFun x n := x (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (p : ℝ[X]) : Module.End ℝ Seq := aeval forward p

theorem act_one (x : Seq) : act 1 x = x := by rw [act,map_one,Module.End.one_apply]

theorem act_const (c : ℝ) (x : Seq) : act (C c) x = c • x := by
  rw [act,aeval_C,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply]

theorem act_add (p q : ℝ[X]) (x : Seq) : act (p+q) x = act p x + act q x := by
  rw [act,map_add,LinearMap.add_apply]
  rfl

theorem act_sub (p q : ℝ[X]) (x : Seq) : act (p-q) x = act p x - act q x := by
  rw [act,map_sub,LinearMap.sub_apply]
  rfl

theorem act_mul (p q : ℝ[X]) (x : Seq) : act (p*q) x = act p (act q x) := by
  rw [act,map_mul,Module.End.mul_apply]
  rfl

theorem commute (p q : ℝ[X]) (x : Seq) : act p (act q x) = act q (act p x) := by
  rw [← act_mul,mul_comm,act_mul]

theorem act_sum {I : Type} (s : Finset I) (p : I → ℝ[X]) (x : Seq) :
    act (∑ i ∈ s, p i) x = ∑ i ∈ s, act (p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,act_add,ih]

theorem act_shift (x : Seq) (j n : ℕ) : act (X^j) x n = x (n+j) := by
  induction j generalizing n with
  | zero => rw [pow_zero,act_one,Nat.add_zero]
  | succ j ih =>
    rw [pow_succ',act_mul,show act X = forward by rw [act,aeval_X]]
    change act (X^j) x (n+1) = _
    rw [ih,show n+1+j=n+j.succ by omega]

theorem act_diff (r : ℝ) (x : Seq) : act (X - C r) x = diff r x := by
  rw [act_sub,act_const,show act X = forward by rw [act,aeval_X]]
  rfl

def Block (r : ℝ) (x : Seq) : Prop := ∃ m : ℕ, act ((X-C r)^m) x = 0

variable {r : ℝ} {x y : Seq} {p : ℝ[X]}

theorem Block.zero (r : ℝ) : Block r 0 := ⟨0,map_zero _⟩

theorem Block.image (h : Block r x) (p : ℝ[X]) : Block r (act p x) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [commute,hm,map_zero]⟩

theorem Block.add (hx : Block r x) (hy : Block r y) : Block r (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩
  rw [map_add,pow_add,act_mul,act_mul,hn,map_zero,commute,hm,map_zero,add_zero]

theorem Block.neg (hx : Block r x) : Block r (-x) := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m,by rw [map_neg,hm,neg_zero]⟩

theorem Block.sum {I : Type} (s : Finset I) (u : I → Seq)
    (h : ∀ i ∈ s, Block r (u i)) : Block r (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Block.zero r
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Block.split (hr : 0 < r) (h : Block r x) : Split x := by
  obtain ⟨m,hm⟩ := h
  induction m generalizing x with
  | zero =>
    rw [pow_zero,act_one] at hm
    rw [hm]
    exact .zero
  | succ m ih =>
    rw [pow_succ,act_mul,act_diff] at hm
    exact .step hr (ih hm)

private theorem inverse_regular (hp : p.eval r ≠ 0) (h : Block r x) :
    ∃ y : Seq, Block r y ∧ act p y = x := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (a := r) (p := p)
  obtain ⟨m,hm⟩ := h
  induction m generalizing x with
  | zero =>
    rw [pow_zero,act_one] at hm
    exact ⟨0,Block.zero _,by rw [map_zero,hm]⟩
  | succ m ih =>
    have hx : Block r x := ⟨_,hm⟩
    rw [pow_succ,act_mul] at hm
    obtain ⟨u,hu,solve⟩ := ih hm
    let a := p.eval r
    refine ⟨act (C a⁻¹) (x - act q u),?_,?_⟩
    · apply Block.image
      rw [sub_eq_add_neg]
      exact hx.add (hu.image q).neg
    have rem : act p x - a • x = act q (act (X-C r) x) := by
      rw [← act_const,← act_sub,show p - C a = (X-C r)*q from hq,act_mul,commute]
    rw [act_const,map_smul,map_sub,commute p q,solve,← rem,sub_sub_cancel]
    exact inv_smul_smul₀ hp x

private theorem integrate (r : ℝ) (h : Block r x) : ∃ y : Seq, Block r y ∧ act (X-C r) y = x := by
  let y (n : ℕ) : ℝ := Nat.rec 0 (fun j v => x j + r*v) n
  have eq : act (X-C r) y = x := by
    rw [act_diff]
    funext n
    change x n + r*y n - r*y n = x n
    rw [add_sub_cancel_right]
  obtain ⟨m,hm⟩ := h
  exact ⟨y,⟨m+1,by rw [pow_succ,act_mul,eq,hm]⟩,eq⟩

/-- Surjectivity of every nonzero scalar shift polynomial, with no new
rates. Factoring one resonant root adds at most one difference. -/
theorem Block.preimage (h : Block r x) (hp : p ≠ 0) :
    ∃ y : Seq, Block r y ∧ act p y = x := by
  induction p using WellFounded.induction (measure (fun q : ℝ[X] => q.natDegree)).wf
      generalizing x with
  | h p ih =>
    by_cases root : p.eval r = 0
    · obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot r from root)
      have nz : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; contradiction
      have lt : q.natDegree < p.natDegree := by
        rw [hq,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C]
        omega
      obtain ⟨v,hv,ev⟩ := integrate r h
      obtain ⟨u,hu,eu⟩ := ih q lt hv nz
      exact ⟨u,hu,by rw [hq,act_mul,eu,ev]⟩
    exact inverse_regular root h

end
end SLC.RegularSigns.Shift
