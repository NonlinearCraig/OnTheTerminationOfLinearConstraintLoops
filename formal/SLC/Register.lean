import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Basic

/-! A deterministic finite-register machine. The positive branch consumes
one unit. Labels and registers are arbitrary finite types at compilation. -/
namespace SLC.Register

inductive Instr (R L : Type) where
  | halt
  | inc (i : R) (next : L)
  | branch (i : R) (zero positive : L)

variable {R L : Type} [DecidableEq R]

def input (i : R) (n : ℕ) : R → ℕ := fun j => if j = i then n else 0

inductive Halts (M : L → Instr R L) : L → (R → ℕ) → Prop
  | done {pc x} (op : M pc = .halt) : Halts M pc x
  | inc {pc x i l} (op : M pc = .inc i l)
      (tail : Halts M l (Function.update x i (x i + 1))) : Halts M pc x
  | zero {pc x i z p} (op : M pc = .branch i z p)
      (h : x i = 0) (tail : Halts M z x) : Halts M pc x
  | pos {pc x i z p} (op : M pc = .branch i z p)
      (h : 0 < x i) (tail : Halts M p (Function.update x i (x i - 1))) : Halts M pc x

end SLC.Register
