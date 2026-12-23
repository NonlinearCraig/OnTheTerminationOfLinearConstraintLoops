import SLC.Paper.IntegerHullCoefficients
import SLC.Paper.SeparationProduct
import Mathlib.Data.Fintype.EquivFin

/-!
# Numbered integer matrices for the auxiliary problem

Choose bijections for the columns and rows. The integral coefficients
of the lifted system give an ordinary Rows object in those coordinates,
and the pullback is exact for every positive depth.
-/

namespace SLC.IntegerHull.Box
open Finset Separations

variable {n r d t b w : ℕ} {I : Type}

def decode (e : Fin n ⊕ I ≃ Fin d) : QVec d →ₗ[ℚ] Aux.State n I where
  toFun x := (fun j => x (e (.inl j)),fun i => x (e (.inr i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def encodeAux (e : Fin n ⊕ I ≃ Fin d) : Aux.State n I →ₗ[ℚ] QVec d where
  toFun x := fun j => Sum.elim x.1 x.2 (e.symm j)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
    cases e.symm j <;> rfl
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    cases e.symm j <;> rfl

theorem decode_encode (e : Fin n ⊕ I ≃ Fin d) (x : Aux.State n I) :
    decode e (encodeAux e x) = x := by
  ext <;> simp [decode,encodeAux]

private theorem pullback {X Y : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] {R : X → X → Prop} {S : Y → Y → Prop}
    (p : X →ₗ[ℚ] Y) (sub : ∀ x y, R x y → S (p x) (p y)) {k : ℕ}
    (rank : ∃ a b, Chain.Rank (K := ℚ) S k a b) :
    ∃ a b, Chain.Rank (K := ℚ) R k a b := by
  obtain ⟨a,b,h⟩ := rank
  exact ⟨fun i => (a i).comp p,b,fun x y e => h _ _ (sub x y e)⟩

variable [Fintype I] [DecidableEq I]

private theorem expand (e : Fin n ⊕ I ≃ Fin d) (x : QVec d) :
    ∑ j, x j • basis (e.symm j) = decode e x := by
  rw [← Equiv.sum_comp e]
  ext j
  · simp [Fintype.sum_sum_type,Prod.fst_sum,basis,castVec,Rows.unitVec,decode,
      sum_apply,mul_ite,apply_ite (fun q : ℤ => (q:ℚ))]
  · simp [Fintype.sum_sum_type,Prod.snd_sum,basis,decode,sum_apply,mul_ite]

private theorem row_eval (e : Fin n ⊕ I ≃ Fin d) (L : Aux.State n I →ₗ[ℚ] ℚ)
    (x : QVec d) : ∑ j, L (basis (e.symm j)) * x j = L (decode e x) := by
  rw [← expand,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem compiled (P : Rows n r) (height : Height P (2^b))
    (v : I → ZEdge n) (fits : ∀ i, Fits w (v i))
    (e : Fin n ⊕ I ≃ Fin d) (f : Aux.Index r I ≃ Fin t) :
    ∃ Q : Rows d t, Height Q (2 ^ auxExponent n b w) ∧
      ∀ x y, Over ℚ Q x y ↔
        Aux.edge P (fun i => liftPair (v i)) 1 (decode e x) (decode e y) := by
  have h := coefficients P height v fits
  choose c hc ec using fun i => (h (f.symm i)).1
  choose A ha ea using fun i j => ((h (f.symm i)).2 (e.symm j)).1
  choose B hb eb using fun i j => ((h (f.symm i)).2 (e.symm j)).2
  refine ⟨Sync.rows A B c,?_,fun x y => ?_⟩
  · simp only [Height,Sync.rows_rhs,Sync.rows_A,Sync.rows_B]
    exact fun i => ⟨hc i,ha i,hb i⟩
  simp only [Over,Sync.rows_rhs,Sync.rows_A,Sync.rows_B,ec,ea,eb,row_eval]
  constructor
  · intro edge i
    simpa only [Equiv.symm_apply_apply] using edge (f i)
  · exact fun edge i => edge (f.symm i)

omit [DecidableEq I] in
theorem numbered (P : Rows n r) (height : Height P (2^b))
    (v : I → ZEdge n) (fits : ∀ i, Fits w (v i)) :
    ∃ Q : Rows (n + Fintype.card I) (3 * Fintype.card I + r + 2),
      Height Q (2 ^ auxExponent n b w) ∧
      ∀ k, Depth (Over ℚ Q) k ↔
        ∃ a b, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) k a b := by
  classical
  let e := Fintype.equivFinOfCardEq (Aux.size n r I).1
  let f := Fintype.equivFinOfCardEq (Aux.size n r I).2
  obtain ⟨Q,bound,eq⟩ := compiled P height v fits e f
  refine ⟨Q,bound,fun k => ⟨?_,?_⟩⟩
  · apply pullback (encodeAux e)
    intro x y h
    rw [eq,decode_encode,decode_encode]
    exact h
  exact pullback (decode e) (fun x y => (eq x y).mp)

end SLC.IntegerHull.Box
