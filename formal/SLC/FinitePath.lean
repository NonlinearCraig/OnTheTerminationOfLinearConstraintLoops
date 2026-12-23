import SLC.Rational
import SLC.Feasibility
import Mathlib.Logic.Encodable.Pi

/-!
# A Boolean matrix for the integer quantifiers

Reduce n edges to one finite feasibility test on n blocks of d integers.
The variables are displacements from the prescribed start, so no extra
equality constraints are needed for the initial state.
-/

namespace SLC

variable {d r : ℕ}

namespace Rows

variable (P : Rows d r) (z : Vec d) (n : ℕ)

def disp (u : Fin n × Fin d → ℤ) : ℕ → Vec d
  | 0 => 0
  | t+1 => fun j => if ht : t < n then u (⟨t, ht⟩, j) else 0

private theorem disp_add (u v : Fin n × Fin d → ℤ) :
    disp n (u+v) = disp n u + disp n v := by
  funext t j
  cases t <;> simp [disp]
  split <;> simp

def unroll (p : Fin n × Fin r) : (Fin n × Fin d → ℤ) →+ ℤ where
  toFun u := P.val (disp n u) p.1 p.2
  map_zero' := by
    have : disp (d := d) n 0 = 0 := by funext t j; cases t <;> simp [disp]
    simp [this]
  map_add' := by
    intro u v
    rw [disp_add, P.val_add]

def bound (p : Fin n × Fin r) := P.rhs p.2 - P.lhs p.2 (z,z)

def test : Bool := Feasibility.check (P.unroll n) (P.bound z n)

theorem test_iff : P.test z n = true ↔ PathFrom P.Step z n := by
  unfold test
  rw [Feasibility.check_iff]
  let base := fun _ : ℕ => z
  have shift (u : Fin n × Fin d → ℤ) (t : Fin n) (i : Fin r) :
      P.bound z n (t,i) ≤ P.unroll n (t,i) u ↔
      P.rhs i ≤ P.val (disp n u + base) t i := by
    rw [P.val_add]
    exact sub_le_iff_le_add
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨disp n u + base, by simp [disp, base], ?_⟩
    intro t ht i
    exact (shift u ⟨t, ht⟩ i).mp (hu _)
  · rintro ⟨x, hx, good⟩
    let u := fun p : Fin n × Fin d => x (p.1.val+1) p.2 - z p.2
    have lift (t : ℕ) (ht : t ≤ n) : (disp n u + base) t = x t := by
      funext j
      cases t with
      | zero => simp [disp, base, hx]
      | succ k => simp [disp, base, u, Nat.lt_of_succ_le ht]
    refine ⟨u, ?_⟩
    rintro ⟨t, i⟩
    apply (shift u t i).mpr
    unfold val
    rw [lift _ t.isLt.le, lift _ t.isLt]
    exact good _ t.isLt i

end Rows

def startOf (d code : ℕ) : Vec d := (Encodable.decode code : Option (Vec d)).getD 0

theorem startOf_encode (z : Vec d) : startOf d (Encodable.encode z) = z := by
  simp [startOf, Encodable.encodek]

variable (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ)

/-- Finite, executable test for one start code and one depth. -/
def finiteTest (code n : ℕ) : Bool := (clearRows A B h).test (startOf d code) n

theorem finiteTest_iff (code n : ℕ) :
    finiteTest A B h code n = true ↔ PathFrom (rationalStep A B h) (startOf d code) n := by
  unfold finiteTest
  rw [Rows.test_iff, clearRows_correct]

/-- Proposition 8, expressed with two natural quantifiers and the verified
Boolean test. This does not assert a mathlib ComputablePred instance for
a particular serialization of the whole input. -/
theorem nontermination_normal_form :
    Nontermination (rationalStep A B h) ↔
      ∃ code : ℕ, ∀ n : ℕ, finiteTest A B h code n = true := by
  rw [nontermination_iff]
  simp only [finiteTest_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Encodable.encode z, by simpa only [startOf_encode] using hz⟩
  · rintro ⟨code, hcode⟩
    exact ⟨_, hcode⟩

theorem termination_normal_form :
    ¬ Nontermination (rationalStep A B h) ↔
      ∀ code : ℕ, ∃ n : ℕ, finiteTest A B h code n = false := by
  rw [nontermination_normal_form]
  simp

end SLC
