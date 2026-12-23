import SLC.Rows
import Mathlib.Data.Fin.VecNotation

/-!
# Four integer coordinates for the finite-depth spectrum

The coordinates are x, y, s, u. Without a timer the fourth coordinate
is unrestricted and remains constant. A finite runtime is a positive
natural number. The guard is imposed only at the source of an edge.
-/

namespace SLC.Spectrum

def K : Option ℕ → ℤ
  | none => 1
  | some n => (n : ℤ) + 1

def timerGuard : Option ℕ → Vec 4 → Prop
  | none, _ => True
  | some n, x => 0 ≤ x 3 ∧ x 3 ≤ ((n : ℤ) - 1) * K (some n) * x 2

def guard (M : ℕ) (t : Option ℕ) (x : Vec 4) : Prop :=
  1 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 0 ∧
    x 0 ≤ (M : ℤ) * x 1 + K t * x 2 ∧ timerGuard t x

def tick : Option ℕ → Vec 4 → ℤ
  | none, x => x 3
  | some n, x => x 3 + K (some n) * x 2 - 1

def update (t : Option ℕ) (x : Vec 4) : Vec 4 :=
  ![2 * x 0 - x 1, 2 * x 1, x 2, tick t x]

def Step (M : ℕ) (t : Option ℕ) (x y : Vec 4) : Prop :=
  guard M t x ∧ y = update t x

theorem K_pos (t : Option ℕ) : 1 ≤ K t := by
  cases t <;> simp only [K] <;> omega

theorem deterministic {M : ℕ} {t : Option ℕ} {x y z : Vec 4}
    (h : Step M t x y) (h' : Step M t x z) : y = z :=
  h.2.trans h'.2.symm

end SLC.Spectrum
