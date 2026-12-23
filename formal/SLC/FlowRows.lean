import SLC.BellmanCore
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! # Finite linear constraints for the flow within a single transition -/
namespace SLC.FlowRows
open Bellman Finset

variable {K : Type} [Field K] [LinearOrder K] {r : ℕ} (A : Model K r)

inductive Index (r : ℕ) (n : Fin r → ℕ) where
  | weight (i : Fin r) (a : Fin (n i+1))
  | out (i : Fin r) (b : Bool)
  | into (j : Fin r) (b : Bool)
  deriving Fintype

abbrev Row := Index r A.count

def pick (i : Fin r) (a : Fin (A.count i+1)) : Weights A →ₗ[K] K where
  toFun w := w i a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def out (i : Fin r) : Weights A →ₗ[K] K where
  toFun w := ∑ a, w i a
  map_add' _ _ := by simp only [Pi.add_apply,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]

def into (j : Fin r) : Weights A →ₗ[K] K where
  toFun w := ∑ i, ∑ a, w i a * A.row i a j
  map_add' _ _ := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

def lhs : Row A → Weights A →ₗ[K] K
  | .weight i a => pick A i a
  | .out i true => out A i
  | .out i false => -(out A i)
  | .into j true => into A j
  | .into j false => -(into A j)

def coord (i : Fin r) : V K r →ₗ[K] K where
  toFun m := m i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def before : Row A → V K r →ₗ[K] K
  | .out i true => coord i
  | .out i false => -(coord i)
  | _ => 0

def after : Row A → V K r →ₗ[K] K
  | .into j true => coord j
  | .into j false => -(coord j)
  | _ => 0

variable [IsStrictOrderedRing K]

theorem flow_iff (m m' : V K r) :
    Flow A m m' ↔ ∃ w, ∀ i, before A i m + after A i m' ≤ lhs A i w := by
  constructor
  · rintro ⟨w,pos,src,dst⟩
    refine ⟨w,?_⟩
    rintro (⟨i,a⟩ | ⟨i,b⟩ | ⟨j,b⟩)
    · exact (zero_add (0 : K)).le.trans (pos i a)
    · cases b <;> simp [before,after,lhs,coord,out,src]
    · cases b <;> simp [before,after,lhs,coord,into,dst]
  · rintro ⟨w,h⟩
    refine ⟨w,fun i a => ?_,fun i => ?_,fun j => ?_⟩
    · simpa [before,after,lhs,pick] using h (.weight i a)
    · exact le_antisymm (by simpa [before,after,lhs,coord,out] using h (.out i false))
        (by simpa [before,after,lhs,coord,out] using h (.out i true))
    · exact le_antisymm (by simpa [before,after,lhs,coord,into] using h (.into j true))
        (by simpa [before,after,lhs,coord,into] using h (.into j false))

end SLC.FlowRows
