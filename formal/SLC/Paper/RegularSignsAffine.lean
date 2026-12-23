import SLC.Paper.RegularSignsField
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sign stabilization for affine systems admitting slow runs

Adjoin a unit coordinate, use the polynomial alternative, then divide by
the new constant scale. The original run need not have any eventual
signs, regularity or polynomial growth bound. Only subexponential
coordinate growth is used.
-/

namespace SLC.RegularSigns
open Finset Covers Chain
open Polynomial (Degree)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d m k : ℕ} {I : Type} {φ : K →+* ℝ}

namespace Homogeneous

def tail : Point K (d+1) →ₗ[K] Point K d where
  toFun x j := x j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack (x : Point K d) : Point K (d+1) := Fin.cons 1 x

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pack_zero (x : Point K d) : pack x 0 = 1 := by simp [pack]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem tail_pack (x : Point K d) : tail (pack x) = x := by
  funext i
  simp [tail,pack]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slow_pack {x : ℕ → Point K d} (h : Slow φ x) : Slow φ (fun n => pack (x n)) := by
  intro j r hr
  cases j using Fin.cases with
  | zero =>
    simpa only [pack_zero,map_one,monomial,pow_zero,mul_one,one_pow,one_mul] using
      Minor.coeff zero_lt_one (.inl hr : Earlier 1 0 r 0) 1
  | succ j => simpa only [pack,Fin.cons_succ] using h j r hr

def source (A : I → Point K d →ₗ[K] K) (c : I → K) :
    Unit ⊕ Bool ⊕ I → Point K (d+1) →ₗ[K] K :=
  Sum.elim (fun _ => coordinate 0) (Sum.elim
    (fun b => if b then coordinate 0 else -coordinate 0)
    (fun i => (A i).comp tail - c i • coordinate 0))

def target (B : I → Point K d →ₗ[K] K) :
    Unit ⊕ Bool ⊕ I → Point K (d+1) →ₗ[K] K :=
  Sum.elim (fun _ => 0) (Sum.elim
    (fun b => if b then -coordinate 0 else coordinate 0)
    (fun i => (B i).comp tail))

theorem valid (A B : I → Point K d →ₗ[K] K) (c : I → K)
    (x y : Point K (d+1)) :
    (∀ i, 0 ≤ source A c i x + target B i y) ↔
      0 ≤ x 0 ∧ y 0 = x 0 ∧ ∀ i, c i * x 0 ≤ A i (tail x) + B i (tail y) := by
  constructor
  · intro h
    have p : 0 ≤ x 0 + 0 := h (.inl ())
    have a : 0 ≤ x 0 + -y 0 := h (.inr (.inl true))
    have b : 0 ≤ -x 0 + y 0 := h (.inr (.inl false))
    refine ⟨by simpa using p,by linarith only [a,b],fun i => ?_⟩
    have z : 0 ≤ A i (tail x) - c i * x 0 + B i (tail y) := h (.inr (.inr i))
    linarith only [z]
  rintro ⟨nn,h,rows⟩ (i|b|i)
  · change 0 ≤ x 0 + 0
    simpa using nn
  · cases b
    · change 0 ≤ -x 0 + y 0
      rw [h,neg_add_cancel]
    change 0 ≤ x 0 + -y 0
    rw [h,add_neg_cancel]
  change 0 ≤ A i (tail x) - c i * x 0 + B i (tail y)
  linarith only [rows i]

end Homogeneous

open Homogeneous
variable [Fintype I] {A B : I → Point K d →ₗ[K] K} {c : I → K}

/-- A single slow run gives an actual polynomial run in the same field
and base dimension. The degree bound is the augmented dimension d+1. -/
theorem affine_witness (ord : Monotone φ) (x : ℕ → Point K d)
    (run : ∀ n, Edge A B c (x n) (x (n+1))) (slow : Slow φ x) :
    ∃ y : ℕ → Point K d, (∀ n, Edge A B c (y n) (y (n+1))) ∧
      ∀ a : Point K d →ₗ[K] K, Degree (d+1) (fun n => a (y n)) := by
  have lifted (n : ℕ) : ∀ i, 0 ≤ source A c i (pack (x n)) + target B i (pack (x (n+1))) := by
    rw [valid,pack_zero,pack_zero,tail_pack,tail_pack]
    exact ⟨zero_le_one,rfl,fun i => by rw [mul_one]; exact run n i⟩
  obtain ⟨z,edges,unit,degree⟩ := Polynomial.scale_witness
    (e := coordinate 0) ord ⟨.inl (),rfl,rfl⟩ (fun n => pack (x n)) lifted
    (fun n => pack_zero (x n)) (slow_pack slow)
  let s := z 0 0
  have pos : 0 < s := zero_lt_one.trans_le (unit 0)
  have scale (n : ℕ) : z n 0 = s := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((valid A B c _ _).mp (edges n)).2.1.trans ih
  let y (n : ℕ) := s⁻¹ • tail (z n)
  refine ⟨y,fun n i => ?_,fun a => ?_⟩
  · have row := ((valid A B c _ _).mp (edges n)).2.2 i
    rw [scale] at row
    simp only [y,map_smul,smul_eq_mul,← mul_add]
    rw [le_inv_mul_iff₀ pos,mul_comm s]
    exact row
  · simpa only [y,LinearMap.smul_apply,LinearMap.comp_apply,map_smul] using
      degree (s⁻¹ • (a.comp tail))

/-- Theorem 13 on systems admitting a slow witness whenever nonterminating. -/
theorem affine_stabilizes (ord : Monotone φ)
    (produce : Nontermination (Edge A B c) →
      ∃ x : ℕ → Point K d, (∀ n, Edge A B c (x n) (x (n+1))) ∧ Slow φ x)
    (F : Fin m → Test d) : Stabilizes (Edge A B c) F := by
  intro nt
  obtain ⟨x,hx,slow⟩ := produce nt
  obtain ⟨y,hy,deg⟩ := affine_witness ord x hx slow
  have reg : Tail y := ⟨0,fun j => (deg (coordinate j)).split⟩
  exact ⟨y,hy,fun i => reg.signs (F i)⟩

/-- Corollary 14 for the same class of affine relations. -/
theorem affine_terminating_cover (ord : Monotone φ)
    (produce : Nontermination (Edge A B c) →
      ∃ x : ℕ → Point K d, (∀ n, Edge A B c (x n) (x (n+1))) ∧ Slow φ x)
    (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, Edge A B c x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬Nontermination (member (K := K) F (U a))) :
    ¬Nontermination (Edge A B c) :=
  Covers.terminating_cover _ F U (affine_stabilizes ord produce F) cover terminates

end SLC.RegularSigns
