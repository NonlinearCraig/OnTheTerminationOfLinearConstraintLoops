import SLC.Paper.DeterminantLinear
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Integer matrix-power blocks for the determinant recurrence

The input is an array of matrix-power records. A block with zero free
variables has a literal argument, and its dimensions and binary exponent
are specific to that entry. The output system copies each of these
records once per stage and per row of the current adjugate matrix.
-/

namespace SLC.Determinant

open TimedRows

abbrev Input (r : ℕ) := Fin r → Fin r → Block 0

abbrev Slot (r : ℕ) := Unit ⊕ Fin r × Fin r
abbrev Var (r : ℕ) := Fin (r+1) × Slot r
abbrev ProductIndex (r : ℕ) := Fin r × Fin r × Fin r × Fin r
abbrev Column (r : ℕ) := Var r ⊕ ProductIndex r
abbrev Row (r : ℕ) := (Slot r ⊕ Fin r × Slot r) ⊕ Unit

def width (r : ℕ) := 1 + r*r
def varCount (r : ℕ) := (r+1)*width r
def terms (r : ℕ) := varCount r + r*(r*(r*r))
def equations (r : ℕ) := width r + r*width r + 1

def slotIndex (r : ℕ) : Slot r ≃ Fin (width r) :=
  (Equiv.sumCongr finOneEquiv.symm finProdFinEquiv).trans finSumFinEquiv

def varIndex (r : ℕ) : Var r ≃ Fin (varCount r) :=
  (Equiv.prodCongr (Equiv.refl _) (slotIndex r)).trans finProdFinEquiv

def productIndex (r : ℕ) : ProductIndex r ≃ Fin (r*(r*(r*r))) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

def colIndex (r : ℕ) : Column r ≃ Fin (terms r) :=
  (Equiv.sumCongr (varIndex r) (productIndex r)).trans finSumFinEquiv

def rowIndex (r : ℕ) : Row r ≃ Fin (equations r) :=
  (Equiv.sumCongr ((Equiv.sumCongr (slotIndex r)
    ((Equiv.prodCongr (Equiv.refl _) (slotIndex r)).trans finProdFinEquiv)).trans finSumFinEquiv)
    finOneEquiv.symm).trans finSumFinEquiv

variable {r : ℕ}

def entries (A : Input r) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => (A i j).power

/-- Literal unit multiplier for a free variable. -/
def copy {n : ℕ} (i : Fin n) : Block n := ⟨1,0,fun _ => 1,fun _ => 1,0,some i⟩

theorem copy_power {n : ℕ} (i : Fin n) : (copy i).power = 1 := by
  simp [copy,Block.power,dotProduct]

/-- Preserve the power data, changing only the variable it multiplies. -/
def times {n : ℕ} (u : Block 0) (i : Fin n) : Block n :=
  ⟨u.dim,u.M,u.a,u.b,u.e,some i⟩

def scalar (t : Fin (r+1)) : Var r := (t,.inl ())
def cell (t : Fin (r+1)) (i j : Fin r) : Var r := (t,.inr (i,j))

def term (A : Input r) : Column r → Block (varCount r)
  | .inl v => copy (varIndex r v)
  | .inr (t,i,l,j) => times (A l j) (varIndex r (cell t.castSucc i l))

def read (v : Var r) : Form (Column r) := Form.var (.inl v)
def traceIndex (t : Fin r) (p : Fin r × Fin r) : Column r := .inr (t,p.1,p.2,p.1)
def lineIndex (t i j l : Fin r) : Column r := .inr (t,i,l,j)

/-- All output equations use only the input powers and integer multipliers.
The initial value, the recurrence rows and the sign test have separate tags. -/
def rowForm (side : Bool) : Row r → Form (Column r)
  | .inl (.inl slot) => read (0,slot)
  | .inl (.inr (t,.inl _)) =>
    (Form.scale ((t.val : ℤ)+1) (read (scalar t.succ))).sub
      (Form.weighted (fun _ => 1) (traceIndex t))
  | .inl (.inr (t,.inr (i,j))) =>
    ((read (cell t.succ i j)).add (Form.weighted (fun _ => 1) (lineIndex t i j))).sub
      (if i = j then read (scalar t.succ) else Form.num 0)
  | .inr _ => Form.scale (if side then 1 else -1) (read (scalar (Fin.last r)))

def rhs (side : Bool) : Row r → ℤ
  | .inl (.inl (.inl _)) => 1
  | .inl (.inl (.inr (i,j))) => if i = j then 1 else 0
  | .inl (.inr _) => 0
  | .inr _ => if side then 0 else -1

def equality : Row r → Bool
  | .inl _ => true
  | .inr _ => false

theorem no_offset (side : Bool) (e : Row r) : (rowForm side e).offset = 0 := by
  rcases e with (slot | ⟨t,_ | ⟨i,j⟩⟩) | _
  · rfl
  · simp [rowForm,read,Form.sub,Form.var,Form.scale,Form.weighted]
  · by_cases h : i = j <;> simp [rowForm,read,h,Form.sub,Form.add,Form.var,Form.weighted,Form.num]
  · simp [rowForm,read,Form.scale,Form.var]

/-- The actual finite system fed to Lemma 53. No exponent is unrolled. -/
def system (A : Input r) (side : Bool) : System where
  n := varCount r
  m := terms r
  r := equations r
  term j := term A ((colIndex r).symm j)
  weight i j := (rowForm side ((rowIndex r).symm i)).coeff ((colIndex r).symm j)
  rhs i := rhs side ((rowIndex r).symm i)
  eqn i := equality ((rowIndex r).symm i)

section Semantics

variable {K : Type} [Field K]

def values (U : Matrix (Fin r) (Fin r) ℤ) (x : Var r → K) : Column r → K
  | .inl v => x v
  | .inr (t,i,l,j) => (U l j : K) * x (cell t.castSucc i l)

theorem term_value (A : Input r) (side : Bool) (x : Fin (varCount r) → K) (c : Column r) :
    (system A side).value x (colIndex r c) =
      values (entries A) (fun v => x (varIndex r v)) c := by
  simp only [System.value,system,Equiv.symm_apply_apply]
  rcases c with v | ⟨t,i,l,j⟩
  · simp only [term,copy_power,Int.cast_one,one_mul]
    rfl
  · rfl

theorem row_value (A : Input r) (side : Bool) (x : Fin (varCount r) → K) (e : Row r) :
    (system A side).row ((system A side).value x) (rowIndex r e) =
      (rowForm side e).eval (values (entries A) (fun v => x (varIndex r v))) := by
  rw [Form.eval,no_offset,Int.cast_zero,add_zero]
  change (∑ i : Fin (terms r), ((system A side).weight (rowIndex r e) i : K) *
    (system A side).value x i) = _
  rw [← Equiv.sum_comp (colIndex r)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [term_value]
  simp only [system,Equiv.symm_apply_apply]

variable [LinearOrder K]

def Holds (U : Matrix (Fin r) (Fin r) ℤ) (side : Bool) (x : Var r → K) : Prop :=
  ∀ e : Row r, if equality e then (rowForm side e).eval (values U x) = (rhs side e : K)
    else (rowForm side e).eval (values U x) ≤ (rhs side e : K)

theorem system_iff (A : Input r) (side : Bool) :
    (system A side).Feasible K ↔ ∃ x : Var r → K, Holds (entries A) side x := by
  have each (x : Fin (varCount r) → K) (e : Row r) :
      (if (system A side).eqn (rowIndex r e) then
        (system A side).row ((system A side).value x) (rowIndex r e) =
          ((system A side).rhs (rowIndex r e) : K)
      else (system A side).row ((system A side).value x) (rowIndex r e) ≤
        ((system A side).rhs (rowIndex r e) : K)) ↔
      (if equality e then (rowForm side e).eval (values (entries A)
        (fun v => x (varIndex r v))) = (rhs side e : K)
      else (rowForm side e).eval (values (entries A)
        (fun v => x (varIndex r v))) ≤ (rhs side e : K)) := by
    rw [row_value]
    simp only [system,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun v => x (varIndex r v),fun e => (each x e).mp (h _)⟩
  · rintro ⟨x,h⟩
    refine ⟨fun i => x ((varIndex r).symm i),fun i => ?_⟩
    obtain ⟨e,rfl⟩ := (rowIndex r).surjective i
    apply (each _ e).mpr
    simpa only [Equiv.symm_apply_apply] using h e

end Semantics
end SLC.Determinant
