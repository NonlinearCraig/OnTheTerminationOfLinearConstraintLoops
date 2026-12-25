import SLC.Paths
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Basic

namespace SLC

abbrev Vec (d : ℕ) := Fin d → ℤ

/-- Integer rows after clearing denominators. Each left side is additive on
the pair of successive states. -/
structure Rows (d r : ℕ) where
  lhs : Fin r → (Vec d × Vec d →+ ℤ)
  rhs : Fin r → ℤ

namespace Rows

variable {d r : ℕ} (P : Rows d r)

def Step (x y : Vec d) : Prop := ∀ i, P.rhs i ≤ P.lhs i (x, y)

def val (x : ℕ → Vec d) (t : ℕ) (i : Fin r) : ℤ := P.lhs i (x t, x (t+1))

@[simp] theorem val_zero (t : ℕ) (i : Fin r) : P.val 0 t i = 0 :=
  map_zero (P.lhs i)

theorem val_add (x y : ℕ → Vec d) (t : ℕ) (i : Fin r) :
    P.val (x + y) t i = P.val x t i + P.val y t i :=
  map_add (P.lhs i) (x t, x (t+1)) (y t, y (t+1))

theorem val_sub (x y : ℕ → Vec d) (t : ℕ) (i : Fin r) :
    P.val (x - y) t i = P.val x t i - P.val y t i :=
  map_sub (P.lhs i) (x t, x (t+1)) (y t, y (t+1))

theorem val_smul (c : ℤ) (x : ℕ → Vec d) (t : ℕ) (i : Fin r) :
    P.val (c • x) t i = c * P.val x t i := by
  rw [val, val, Pi.smul_apply, Pi.smul_apply, ← Prod.smul_mk, map_zsmul, zsmul_eq_mul, Int.cast_id]


end Rows
end SLC
