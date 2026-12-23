import SLC.Paper.ThreeClockData
import Mathlib.Computability.Primrec.Basic

/-!
# Primitive recursive codes for three-clock tables

The five pairs in a delta have their ordinary signed integer encoding.
A family of binary tables is presented by the vertex count, the two
distinguished indices and a primitive recursive transition lookup.
-/

namespace RC3

abbrev DeltaTuple := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

def unpackD : D ≃ DeltaTuple where
  toFun d := ((d.i.a,d.i.b),(d.j.a,d.j.b),(d.k.a,d.k.b),(d.z.c,d.z.r),(d.w.c,d.w.r))
  invFun u := ⟨⟨u.1.1,u.1.2⟩,⟨u.2.1.1,u.2.1.2⟩,⟨u.2.2.1.1,u.2.2.1.2⟩,
    ⟨u.2.2.2.1.1,u.2.2.2.1.2⟩,⟨u.2.2.2.2.1,u.2.2.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance deltaCode : Primcodable D := Primcodable.ofEquiv _ unpackD

theorem unpackD_pr : Primrec unpackD := Primrec.of_equiv (e := unpackD)

structure Family where
  v : ℕ → ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  s : ℕ → ℕ → Bool → ℕ × D
  hp : ∀ n, p n < v n
  hq : ∀ n, q n < v n
  inside : ∀ n i b, i < v n → (s n i b).1 < v n
  v_pr : Primrec v
  p_pr : Primrec p
  q_pr : Primrec q
  s_pr : Primrec fun z : ℕ × ℕ × Bool => s z.1 z.2.1 z.2.2

namespace Family

variable (f : Family) (n : ℕ)

def P : Fin (f.v n) := ⟨f.p n,f.hp n⟩
def Q : Fin (f.v n) := ⟨f.q n,f.hq n⟩
def step (i : Fin (f.v n)) (b : Bool) : Fin (f.v n) × D :=
  (⟨(f.s n i.val b).1,f.inside n i.val b i.isLt⟩,(f.s n i.val b).2)

def Valid : Prop :=
  f.P n ≠ f.Q n ∧ f.step n (f.P n) false = (f.P n,idle) ∧
  f.step n (f.Q n) false = (f.Q n,idle) ∧ f.step n (f.Q n) true = (f.P n,idle) ∧
  ∀ v b, SmallDelta (f.step n v b).2

def Reaches : Prop := SLC.Budgets.Walk (Edge (f.step n)) (f.P n,blank) (f.Q n,blank)

end Family

end RC3
