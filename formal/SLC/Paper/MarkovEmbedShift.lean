import SLC.Paper.MarkovEmbed
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A block shift to serialize the observations within a round

The matrix only applies the data update when the last block wraps to
the first. Its dimension is independent of the number of rounds.
-/

namespace SLC.MarkovEmbed

open Matrix Finset Reachable

variable {I R : Type} [Fintype I] {l r : ℕ}

def active (b : Fin (l+1)) (x : I → ℚ) : Fin (l+1) × I → ℚ :=
  fun p => if p.1 = b then x p.2 else 0

theorem active_mul (A : Matrix R (Fin (l+1) × I) ℚ) (b : Fin (l+1)) (x : I → ℚ) :
    A *ᵥ active b x = (Matrix.of fun i j => A i (b,j)) *ᵥ x := by
  funext i
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type,sum_comm]
  simp [active,mul_ite]

def read (O : Fin (l+1) → Matrix R I ℚ) : Matrix R (Fin (l+1) × I) ℚ :=
  Matrix.of fun i p => O p.1 i p.2

theorem read_active (O : Fin (l+1) → Matrix R I ℚ) (b : Fin (l+1)) (x : I → ℚ) :
    read O *ᵥ active b x = O b *ᵥ x := by
  rw [active_mul]
  rfl

def advance (b : Fin (l+1)) : Fin (l+1) := Fin.lastCases 0 (fun i => i.succ) b

variable [DecidableEq I] (T : Matrix I I ℚ)

/-- Circulate the blocks. Only the last block is transformed by T. -/
def shift (l : ℕ) : Matrix (Fin (l+1) × I) (Fin (l+1) × I) ℚ :=
  Matrix.of fun p q => if p.1 = advance q.1 then
    (if q.1 = Fin.last l then T else 1) p.2 q.2 else 0

theorem shift_step (b : Fin (l+1)) (x : I → ℚ) :
    shift T l *ᵥ active b x =
      active (advance b) ((if b = Fin.last l then T else 1) *ᵥ x) := by
  rw [active_mul]
  funext p
  by_cases h : p.1 = advance b <;> simp [Matrix.mulVec,dotProduct,active,shift,h]

theorem shift_run (b : Fin (l+1)) (x : I → ℚ) :
    (shift T l ^ b.val) *ᵥ active 0 x = active b x := by
  induction b using Fin.induction with
  | zero => simp
  | succ i ih =>
    change (shift T l ^ (i.castSucc.val + 1)) *ᵥ active 0 x = _
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,shift_step]
    simp [advance]

theorem shift_wrap (l : ℕ) (x : I → ℚ) :
    (shift T l ^ (l+1)) *ᵥ active 0 x = active 0 (T *ᵥ x) := by
  change (shift T l ^ ((Fin.last l).val + 1)) *ᵥ active 0 x = _
  rw [pow_succ',← Matrix.mulVec_mulVec,shift_run,shift_step]
  simp [advance]

theorem shift_rounds (j l : ℕ) (x : I → ℚ) :
    (shift T l ^ (j*(l+1))) *ᵥ active 0 x = active 0 ((T ^ j) *ᵥ x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,add_comm (j*(l+1)),pow_add,← Matrix.mulVec_mulVec,ih,shift_wrap,pow_succ',
      ← Matrix.mulVec_mulVec]

theorem read_shift (O : Fin (l+1) → Matrix (Fin r) I ℚ) (x : I → ℚ)
    (j : ℕ) (b : Fin (l+1)) :
    read O *ᵥ (shift T l ^ (j*(l+1)+b.val)) *ᵥ active 0 x = O b *ᵥ (T ^ j) *ᵥ x := by
  rw [add_comm (j*(l+1)),pow_add,← Matrix.mulVec_mulVec,shift_rounds,shift_run,read_active]

omit [DecidableEq I] in
theorem hull_comp {B : Type} [Fintype B] (e : I ≃ B) (v : B → Fin r → ℚ) :
    InHull (fun i => v (e i)) 0 ↔ InHull v 0 := by
  constructor
  · rintro ⟨w,hw,sw,z⟩
    refine ⟨fun b => w (e.symm b),fun b => hw _,(Equiv.sum_comp e.symm w).trans sw,?_⟩
    rw [← Equiv.sum_comp e]
    simpa only [Equiv.symm_apply_apply] using z
  · rintro ⟨w,hw,sw,z⟩
    exact ⟨fun i => w (e i),fun i => hw _,(Equiv.sum_comp e w).trans sw,
      (Equiv.sum_comp e (fun b => w b • v b)).trans z⟩

/-- Last time in the serialized list, with the orbit starting at zero. -/
def horizon (m k : ℕ) : ℕ := (k+1)*(m+2)-1

theorem horizon_pos (m k : ℕ) : 0 < horizon m k := by
  unfold horizon
  rw [Nat.succ_mul]
  omega

theorem horizon_length (m k : ℕ) : horizon m k + 1 = (k+1)*(m+2) := by
  unfold horizon
  rw [Nat.succ_mul]
  omega

variable {m : ℕ} {B : Type} (e : B ≃ Fin (m+2))

def times (k : ℕ) : Fin (k+1) × B ≃ Fin (horizon m k+1) :=
  ((Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv).trans
    (finCongr (horizon_length m k).symm)

theorem times_val (k : ℕ) (t : Fin (k+1) × B) :
    (times e k t).val = t.1.val * (m+2) + (e t.2).val := by
  change (e t.2).val + (m+2) * t.1.val = _
  rw [mul_comm,add_comm]

theorem shift_hull [Fintype B] (O : B → Matrix (Fin r) I ℚ) (x : I → ℚ) (k : ℕ) :
    InHull (fun t : Fin (k+1) × B => O t.2 *ᵥ (T ^ t.1.val) *ᵥ x) 0 ↔
      InHull (fun j : Fin (horizon m k + 1) =>
        read (fun b => O (e.symm b)) *ᵥ (shift T (m+1) ^ j.val) *ᵥ active 0 x) 0 := by
  rw [← hull_comp (times e k) (fun j : Fin (horizon m k + 1) =>
      read (fun b => O (e.symm b)) *ᵥ (shift T (m+1) ^ j.val) *ᵥ active 0 x)]
  simp only [times_val,read_shift,Equiv.symm_apply_apply]

end SLC.MarkovEmbed
