import SLC.Paper.DualBridge
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Rational coefficients and real inputs in Proposition 18

A separating combination obtained over ℚ annihilates every real vector:
test on the rational coordinate vectors, then use linearity. The normalized
multipliers construct rational affine functions valid on the real edges.
-/

namespace SLC.Transfer

open Finset Chain Dual

variable {n : ℕ} {I : Type}

def up (x : Fin n → ℚ) : Fin n → ℝ := fun j => x j

noncomputable def realRows (A : I → Fin n → ℚ) (i : I) := row (up (A i))
def ratRows (A : I → Fin n → ℚ) (i : I) := row (A i)

theorem row_up (a x : Fin n → ℚ) :
    row (up a) (up x) = (row a x : ℝ) := by
  simp [up,row_apply]

/-- A real linear form which vanishes on all rational vectors vanishes identically. -/
theorem vanish (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x, L (up x) = 0)
    (y : Fin n → ℝ) : L y = 0 := by
  let e (j : Fin n) : Fin n → ℚ := fun k => if j = k then 1 else 0
  have expand : y = ∑ j, y j • up (e j) := by
    funext k
    simp [sum_apply,up,e,apply_ite Rat.cast,mul_ite]
  rw [expand,map_sum]
  exact sum_eq_zero fun j _ => by rw [map_smul,h,smul_zero]

variable [Fintype I]

/-- The coefficient identities transfer without any positivity or density assumption. -/
private theorem kernel_up
    {C B : I → (Fin n → ℚ) →ₗ[ℚ] ℚ} {D E : I → (Fin n → ℝ) →ₗ[ℝ] ℝ}
    {d : ℕ} {v : ℕ → I → ℚ}
    (hC : ∀ i x, D i (up x) = (C i x : ℝ))
    (hB : ∀ i x, E i (up x) = (B i x : ℝ))
    (h : Kernel C B d v) :
    Kernel D E d (fun t i => (v t i : ℝ)) := by
  let w : ℕ → I → ℝ := fun t i => v t i
  refine ⟨fun t ht i => by exact Rat.cast_nonneg.mpr (h.1 t ht i), ?_, ?_, ?_⟩
  · intro y
    have z := vanish (-gradient D w 0) (by
      intro x
      simp only [LinearMap.neg_apply,gradient_apply,neg_neg,w,hC]
      exact_mod_cast h.2.1 x) y
    simp only [LinearMap.neg_apply,gradient_apply,neg_neg] at z
    exact z
  · intro t ht y
    have z := vanish (-gradient E w t + -gradient D w (t+1)) (by
      intro x
      simp only [LinearMap.add_apply,LinearMap.neg_apply,gradient_apply,neg_neg,w,hC,hB]
      exact_mod_cast h.2.2.1 t ht x) y
    simp only [LinearMap.add_apply,LinearMap.neg_apply,gradient_apply,neg_neg] at z
    exact z
  · intro y
    have z := vanish (-gradient E w d) (by
      intro x
      simp only [LinearMap.neg_apply,gradient_apply,neg_neg,w,hB]
      exact_mod_cast h.2.2.2 x) y
    simp only [LinearMap.neg_apply,gradient_apply,neg_neg] at z
    exact z

def realRhs (c : I → ℚ) : I → ℝ := fun i => c i

variable (A B : I → Fin n → ℚ) (c : I → ℚ)

/-- One normalized certificate supplies the very same list of rational
coefficients for both domains. -/
theorem rational_witness {d : ℕ} (hd : 1 ≤ d) {u : ℕ → I → ℚ}
    (h : RankCert (ratRows A) (ratRows B) c d u) :
    ∃ (a : ℕ → Fin n → ℚ) (b : ℕ → ℚ),
      Rank (Edge (ratRows A) (ratRows B) c) d (ratRows a) b ∧
      Rank (Edge (realRows A) (realRows B) (realRhs c)) d (realRows a) (realRhs b) := by
  obtain ⟨v,hv,h1⟩ := h.normalize
  let a (t : ℕ) (j : Fin n) := -(∑ i, v t i * B i j)
  have aq : ratRows a = gradient (ratRows B) v := by
    funext t
    apply LinearMap.ext
    intro x
    simp only [a,ratRows,row_apply,gradient_apply,neg_mul,sum_neg_distrib,sum_mul,
      mul_sum,mul_assoc]
    exact congrArg Neg.neg sum_comm
  have ar : realRows a = gradient (realRows B) (fun t i => (v t i : ℝ)) := by
    funext t
    apply LinearMap.ext
    intro x
    simp only [a,realRows,up,row_apply,gradient_apply,Rat.cast_neg,Rat.cast_sum,
      Rat.cast_mul,neg_mul,sum_neg_distrib,sum_mul,mul_sum,mul_assoc]
    exact congrArg Neg.neg sum_comm
  have br : realRhs (intercept c v) =
      intercept (realRhs c) (fun t i => (v t i : ℝ)) := by
    funext t
    simp [realRhs,intercept]
  refine ⟨a,intercept c v,?_,?_⟩
  · rw [aq]
    exact rank_normalized hv h1 hd
  · rw [ar,br]
    refine rank_normalized (kernel_up ?_ ?_ hv) ?_ hd
    · intro i x
      simp only [LinearMap.add_apply,realRows,ratRows,row_up,Rat.cast_add]
    · exact fun i x => row_up (B i) x
    · unfold realRhs
      exact_mod_cast h1


theorem rank_real {d : ℕ} (hd : 1 ≤ d)
    (h : ∃ a b, Rank (K := ℚ) (Edge (ratRows A) (ratRows B) c) d a b) :
    ∃ a b, Rank (K := ℝ) (Edge (realRows A) (realRows B) (realRhs c)) d a b := by
  obtain ⟨_,hu⟩ := (Dual.rank_iff _ _ _ hd).mp h
  obtain ⟨a,b,_,hr⟩ := rational_witness A B c hd hu
  exact ⟨_,_,hr⟩

omit [Fintype I] in
theorem edge_up {x z : Fin n → ℚ} (h : Edge (ratRows A) (ratRows B) c x z) :
    Edge (realRows A) (realRows B) (realRhs c) (up x) (up z) := by
  intro i
  simp only [realRhs,realRows,row_up]
  exact_mod_cast (show c i ≤ row (A i) x + row (B i) z from h i)

omit [Fintype I] in
theorem chain_up {d : ℕ} (h : Displacements (ratRows A) (ratRows B) c d) :
    Displacements (realRows A) (realRows B) (realRhs c) d := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨up x,fun t => up (y t),?_,?_⟩
  · intro i
    simp only [realRhs,realRows,row_up]
    unfold ratRows at hx
    exact_mod_cast hx i
  · intro t ht i
    simp only [realRows,row_up]
    unfold ratRows at hy
    exact_mod_cast hy t ht i

theorem rank_iff {d : ℕ} (hd : 1 ≤ d) :
    (∃ a b, Rank (K := ℚ) (Edge (ratRows A) (ratRows B) c) d a b) ↔
      (∃ a b, Rank (K := ℝ) (Edge (realRows A) (realRows B) (realRhs c)) d a b) := by
  refine ⟨rank_real A B c hd,?_⟩
  rintro ⟨_,_,h⟩
  exact (rank_iff_no_chain _ _ _ hd).mpr (fun s => rank_no_chain h (chain_up A B c s))

theorem runtime_iff (d : ℕ) :
    (∀ z, ¬ PathFrom (Edge (ratRows A) (ratRows B) c) z (d+1)) ↔
      (∀ z, ¬ PathFrom (Edge (realRows A) (realRows B) (realRhs c)) z (d+1)) := by
  constructor
  · intro h
    obtain ⟨u,hk,hpos⟩ := (Dual.runtime_iff _ _ _ _).mp h
    apply (Dual.runtime_iff _ _ _ _).mpr
    refine ⟨fun t i => (u t i : ℝ),kernel_up (fun i => row_up (A i)) (fun i => row_up (B i)) hk,?_⟩
    unfold realRhs
    simp only [← Rat.cast_mul, ← Rat.cast_sum]
    exact Rat.cast_pos.mpr hpos
  · rintro h z ⟨x,rfl,hx⟩
    exact h _ ⟨fun t => up (x t),rfl,fun t ht => edge_up A B c (hx t ht)⟩

end SLC.Transfer
