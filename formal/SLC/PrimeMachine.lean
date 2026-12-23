import SLC.Machine
import SLC.Register
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Finite two-counter routines

The first counter holds a product of prime powers. At every instruction
boundary the second counter is empty. Multiplication and trial division
use only unit increments and the consuming branch of `Machine.Instr`.
The arithmetic proofs here work for arbitrary positive bounded factors.
-/

namespace SLC.Prime

open Machine
open Machine.Normalize (input)

variable {R L : Type} {B : ℕ}

/-! ## Determinism and finite computations -/

private theorem unique_step {F : L → Instr L} {x y z : Config L}
    (a : Step F x y) (b : Step F x z) : y = z := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  have he : y.pc = z.pc ∧ u = v := by
    cases h : F x.pc with
    | halt => rw [h] at hu; exact False.elim hu
    | inc i q =>
      rw [h] at hu hv
      exact ⟨hu.1.trans hv.1.symm, hu.2.trans hv.2.symm⟩
    | branch i q r =>
      rw [h] at hu hv
      have au := eu i
      have av := ev i
      rcases hu with ⟨hy,rfl⟩ | ⟨hy,rfl⟩ <;> rcases hv with ⟨hz,rfl⟩ | ⟨hz,rfl⟩
      · exact ⟨hy.trans hz.symm,rfl⟩
      · simp [onCounter, Effect] at au av; omega
      · simp [onCounter, Effect] at au av; omega
      · exact ⟨hy.trans hz.symm,rfl⟩
  obtain ⟨pc,rfl⟩ := he
  have reg : y.reg = z.reg := by
    funext i
    have hy := eu i
    have hz := ev i
    cases h : u i <;> simp only [h,Effect] at hy hz <;> omega
  cases y
  cases z
  exact congr (congrArg Config.mk pc) reg

/-- The final counter contents are arbitrary, as in `Machine.Halts`. -/
inductive Time (F : L → Instr L) : ℕ → Config L → Prop
  | done {x} : F x.pc = .halt → Time F 0 x
  | next {k x y} : Step F x y → Time F k y → Time F (k+1) x

theorem time_of_halts {F : L → Instr L} {x : Config L} (h : Halts F x) :
    ∃ k, Time F k x := by
  induction h with
  | done he => exact ⟨0,.done he⟩
  | next st _ ih =>
    obtain ⟨k,t⟩ := ih
    exact ⟨k+1,.next st t⟩

theorem time_tail {F : L → Instr L} {x y : Config L} {k : ℕ}
    (h : Time F k x) (e : Step F x y) : ∃ j < k, Time F j y := by
  cases h with
  | done hf =>
    obtain ⟨_, offer, _⟩ := e
    rw [hf] at offer
    exact False.elim offer
  | @next n _ z st rest =>
    obtain rfl := unique_step e st
    exact ⟨n,Nat.lt_succ_self _,rest⟩

inductive Run (F : L → Instr L) : Config L → Config L → Prop
  | nil {x} : Run F x x
  | cons {x y z} : Step F x y → Run F y z → Run F x z

variable {F : L → Instr L} {x y z : Config L}

theorem Run.append (h : Run F x y) (g : Run F y z) : Run F x z := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem Run.tail (h : Run F x y) {k : ℕ} (t : Time F k x) : ∃ j ≤ k, Time F j y := by
  induction h generalizing k with
  | nil => exact ⟨_,le_rfl,t⟩
  | cons e _ ih =>
    obtain ⟨j,hj,g⟩ := time_tail t e
    obtain ⟨m,hm,v⟩ := ih g
    exact ⟨m,hm.trans hj.le,v⟩

theorem Run.prepend (h : Run F x y) (t : Halts F y) : Halts F x := by
  induction h with
  | nil => exact t
  | cons e _ ih => exact .next e (ih t)

/-- A register instruction takes at least one two-counter step. -/
def Advance (F : L → Instr L) (x y : Config L) : Prop :=
  ∃ z, Step F x z ∧ Run F z y

theorem Advance.tail (h : Advance F x y) {k : ℕ} (t : Time F k x) : ∃ j < k, Time F j y := by
  obtain ⟨_,st,r⟩ := h
  obtain ⟨j,hj,g⟩ := time_tail t st
  obtain ⟨m,hm,v⟩ := r.tail g
  exact ⟨m,lt_of_le_of_lt hm hj,v⟩

theorem Advance.prepend (h : Advance F x y) (t : Halts F y) : Halts F x := by
  obtain ⟨_,st,r⟩ := h
  exact .next st (r.prepend t)

/-! ## Elementary steps -/

def cfg (q : L) (a b : ℕ) : Config L := ⟨q,input a b⟩

variable {q l r : L}

private theorem incA (h : F q = .inc false l) (a b : ℕ) :
    Step F (cfg q a b) (cfg l (a+1) b) := by
  refine ⟨_, by rw [show (cfg q a b).pc = q from rfl,h]; exact ⟨rfl,rfl⟩, ?_⟩
  intro i
  cases i <;> rfl

private theorem incB (h : F q = .inc true l) (a b : ℕ) :
    Step F (cfg q a b) (cfg l a (b+1)) := by
  refine ⟨_, by rw [show (cfg q a b).pc = q from rfl,h]; exact ⟨rfl,rfl⟩, ?_⟩
  intro i
  cases i <;> rfl

private theorem zeroA (h : F q = .branch false l r) (b : ℕ) :
    Step F (cfg q 0 b) (cfg l 0 b) := by
  refine ⟨_, by rw [show (cfg q 0 b).pc = q from rfl,h]; exact .inl ⟨rfl,rfl⟩, ?_⟩
  intro i
  cases i
  · exact ⟨rfl,rfl⟩
  · rfl

private theorem zeroB (h : F q = .branch true l r) (a : ℕ) :
    Step F (cfg q a 0) (cfg l a 0) := by
  refine ⟨_, by rw [show (cfg q a 0).pc = q from rfl,h]; exact .inl ⟨rfl,rfl⟩, ?_⟩
  intro i
  cases i
  · rfl
  · exact ⟨rfl,rfl⟩

private theorem decA (h : F q = .branch false l r) (a b : ℕ) :
    Step F (cfg q (a+1) b) (cfg r a b) := by
  refine ⟨_, by rw [show (cfg q (a+1) b).pc = q from rfl,h]; exact .inr ⟨rfl,rfl⟩, ?_⟩
  intro i
  cases i <;> rfl

private theorem decB (h : F q = .branch true l r) (a b : ℕ) :
    Step F (cfg q a (b+1)) (cfg r a b) := by
  refine ⟨_, by rw [show (cfg q a (b+1)).pc = q from rfl,h]; exact .inr ⟨rfl,rfl⟩, ?_⟩
  intro i
  cases i <;> rfl

/-! ## The finite program -/

/-- A common finite bound is used for both the factors and the residues. -/
abbrev Index (B : ℕ) := Fin (B+2)

inductive Label (L : Type) (B : ℕ) where
  | main (pc : L)
  | mul (m : Index B) (l : L)
  | addB (m : Index B) (l : L) (k : Index B)
  | back (m : Index B) (l : L)
  | addA (m : Index B) (l : L) (k : Index B)
  | divide (m : Index B) (z p : L) (r : Index B)
  | bump (m : Index B) (z p : L)
  deriving Fintype

def addA (m : Index B) (l : L) (k : ℕ) (h : k < B+2) : Label L B :=
  match k with
  | 0 => .back m l
  | n+1 => .addA m l ⟨n, by omega⟩

def addB (m : Index B) (l : L) (k : ℕ) (h : k < B+2) : Label L B :=
  match k with
  | 0 => .mul m l
  | n+1 => .addB m l ⟨n, by omega⟩

def full (m : Index B) (z p : L) (r : Index B) : Label L B :=
  if r.val = 0 then .back ⟨1, by omega⟩ p else addA m z r.val r.isLt

def tick (m : Index B) (z p : L) (r : Index B) : Label L B :=
  if h : r.val + 1 < m.val then .divide m z p ⟨r.val+1,by omega⟩ else .bump m z p

/-- The dispatch branch tests an empty scratch counter. Both targets
are the same, and only its zero branch is enabled at an instruction boundary. -/
def program (w : R → Index B) (M : L → Register.Instr R L) :
    Label L B → Instr (Label L B)
  | .main pc => match M pc with
    | .halt => .halt
    | .inc i l => .branch true (.mul (w i) l) (.mul (w i) l)
    | .branch i z p => .branch true (.divide (w i) z p 0) (.divide (w i) z p 0)
  | .mul m l => .branch false (.back ⟨1, by omega⟩ l) (addB m l m.val m.isLt)
  | .addB m l k => .inc true (addB m l k.val k.isLt)
  | .back m l => .branch true (.main l) (addA m l m.val m.isLt)
  | .addA m l k => .inc false (addA m l k.val k.isLt)
  | .divide m z p r => .branch false (full m z p r) (tick m z p r)
  | .bump m z p => .inc true (.divide m z p 0)



variable (w : R → Index B) (M : L → Register.Instr R L)

private theorem addA_run (m : Index B) (l : L) (k : ℕ) (hk : k < B+2) (a b : ℕ) :
    Run (program w M) (cfg (addA m l k hk) a b) (cfg (.back m l) (a+k) b) := by
  induction k generalizing a with
  | zero => exact .nil
  | succ k ih =>
    have e : program w M (addA m l (k+1) hk) =
        .inc false (addA m l k (by omega)) := rfl
    refine .cons (incA e a b) ?_
    rw [show a + (k+1) = a+1+k by omega]
    exact ih _ (a+1)

private theorem addB_run (m : Index B) (l : L) (k : ℕ) (hk : k < B+2) (a b : ℕ) :
    Run (program w M) (cfg (addB m l k hk) a b) (cfg (.mul m l) a (b+k)) := by
  induction k generalizing b with
  | zero => exact .nil
  | succ k ih =>
    have e : program w M (addB m l (k+1) hk) =
        .inc true (addB m l k (by omega)) := rfl
    refine .cons (incB e a b) ?_
    rw [show b + (k+1) = b+1+k by omega]
    exact ih _ (b+1)

/-- Transfer the second counter to the first, multiplying its contents by m. -/
private theorem back_run (m : Index B) (l : L) (a b : ℕ) :
    Run (program w M) (cfg (.back m l) a b) (cfg (.main l) (a+m.val*b) 0) := by
  have e : program w M (.back m l) = .branch true (.main l) (addA m l m.val m.isLt) := rfl
  induction b generalizing a with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact .cons (zeroB e a) .nil
  | succ b ih =>
    refine .cons (decB e a b) ((addA_run w M m l m.val m.isLt a b).append ?_)
    rw [Nat.mul_succ, show a + (m.val*b+m.val) = a + m.val + m.val*b by omega]
    exact ih _

private theorem copy_run (l : L) (b : ℕ) :
    Run (program w M) (cfg (.back ⟨1, by omega⟩ l) 0 b) (cfg (.main l) b 0) := by
  simpa only [one_mul,zero_add] using back_run w M ⟨1,by omega⟩ l 0 b

private theorem mul_run (m : Index B) (l : L) (a b : ℕ) :
    Run (program w M) (cfg (.mul m l) a b) (cfg (.main l) (b+m.val*a) 0) := by
  have e : program w M (.mul m l) =
      .branch false (.back ⟨1, by omega⟩ l) (addB m l m.val m.isLt) := rfl
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact .cons (zeroA e b) (copy_run w M l b)
  | succ a ih =>
    refine .cons (decA e a b) ((addB_run w M m l m.val m.isLt a b).append ?_)
    rw [Nat.mul_succ, show b + (m.val*a+m.val) = b + m.val + m.val*a by omega]
    exact ih _

/-- A nonzero residue restores the input. Only exact division keeps
the quotient and takes the positive branch. -/
def result (m : Index B) (z p : L) (n : ℕ) : Config (Label L B) :=
  if m.val ∣ n then cfg (.main p) (n / m.val) 0 else cfg (.main z) n 0

private theorem full_run (m : Index B) (z p : L) (r : Index B) (hr : r.val < m.val)
    (b : ℕ) :
    Run (program w M) (cfg (full m z p r) 0 b) (result m z p (m.val*b+r.val)) := by
  unfold full result
  by_cases he : r.val = 0
  · rw [if_pos he,he,Nat.add_zero (m.val*b),if_pos (dvd_mul_right m.val b),
      Nat.mul_div_cancel_left _ (by omega : 0 < m.val)]
    exact copy_run w M p b
  · have nd : ¬m.val ∣ m.val*b+r.val := by
      intro h
      have dv := (Nat.dvd_add_iff_right (dvd_mul_right m.val b)).mpr h
      exact (not_le_of_gt hr) (Nat.le_of_dvd (by omega) dv)
    rw [if_neg he, if_neg nd]
    refine (addA_run w M m z r.val r.isLt 0 b).append ?_
    rw [zero_add, Nat.add_comm (m.val*b) r.val]
    exact back_run w M m z r.val b

/-- During trial division the first counter holds the unprocessed input,
the second counts complete groups, and r is stored in finite control. -/
private theorem div_run (m : Index B) (z p : L) (a b : ℕ) (r : Index B)
    (hr : r.val < m.val) :
    Run (program w M) (cfg (.divide m z p r) a b)
      (result m z p (m.val*b+r.val+a)) := by
  induction a generalizing b r with
  | zero =>
    have e : program w M (.divide m z p r) = .branch false (full m z p r) (tick m z p r) := rfl
    exact .cons (zeroA e b) (full_run w M m z p r hr b)
  | succ a ih =>
    have e : program w M (.divide m z p r) = .branch false (full m z p r) (tick m z p r) := rfl
    refine .cons (decA e a b) ?_
    by_cases lt : r.val+1 < m.val
    · rw [tick, dif_pos lt, show m.val*b+r.val+(a+1) = m.val*b+(r.val+1)+a by omega]
      exact ih b ⟨r.val+1,by omega⟩ lt
    · rw [tick,dif_neg lt]
      have inc : program w M (.bump m z p) = .inc true (.divide m z p 0) := rfl
      refine .cons (incB inc a b) ?_
      rw [show m.val*b+r.val+(a+1) = m.val*(b+1)+(0 : Index B).val+a by
        rw [Nat.mul_succ,Fin.val_zero]; omega]
      exact ih (b+1) 0 (by rw [Fin.val_zero]; omega)

theorem mul_step {pc l : L} {i : R} (op : M pc = .inc i l) (n : ℕ) :
    Advance (program w M) (cfg (.main pc) n 0) (cfg (.main l) ((w i).val*n) 0) := by
  have e : program w M (.main pc) = .branch true (.mul (w i) l) (.mul (w i) l) := by
    rw [program,op]
  refine ⟨_,zeroB e n,?_⟩
  simpa only [zero_add] using mul_run w M (w i) l n 0

theorem div_step {pc z p : L} {i : R} (op : M pc = .branch i z p)
    (hm : 0 < (w i).val) (n : ℕ) :
    Advance (program w M) (cfg (.main pc) n 0) (result (w i) z p n) := by
  have e : program w M (.main pc) =
      .branch true (.divide (w i) z p 0) (.divide (w i) z p 0) := by
    rw [program,op]
  refine ⟨_,zeroB e n,?_⟩
  simpa only [Nat.mul_zero,Fin.val_zero,zero_add] using div_run w M (w i) z p n 0 0 hm

end SLC.Prime
