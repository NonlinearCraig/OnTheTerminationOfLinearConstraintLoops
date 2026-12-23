import SLC.FinitePath
import SLC.Concise.GuardChecked

/-! Small executable regression tests, separate from the proof modules. -/
open SLC

private def one (a : ℚ) : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => a
private def fromInt (a : ℤ) := Encodable.encode (fun _ : Fin 1 => a)

-- The guard is x ≥ 1/2. Clearing denominators must also scale the RHS.
#guard finiteTest (one 1) (one 0) (fun _ => 1/2) (fromInt 0) 0
#guard !(finiteTest (one 1) (one 0) (fun _ => 1/2) (fromInt 0) 1)
#guard finiteTest (one 1) (one 0) (fun _ => 1/2) (fromInt 1) 1

-- A negative successor is necessary. A positive successor is necessary.
#guard finiteTest (one 0) (one (-1)) (fun _ => 1) (fromInt 0) 1
#guard finiteTest (one 0) (one 1) (fun _ => 1) (fromInt 0) 1

-- Conjunctions and vectors may be empty.
#guard finiteTest (0 : Matrix (Fin 0) (Fin 1) ℚ) 0 0 (fromInt 0) 2
#guard !(finiteTest (0 : Matrix (Fin 1) (Fin 0) ℚ) 0 (fun _ => 1) 0 1)
#guard finiteTest (0 : Matrix (Fin 1) (Fin 0) ℚ) 0 (fun _ => -1) 0 1


-- Eventual nonnegativity ignores an initial deficit but detects negative drift.
open SLC.Concise.Differences in
#guard last 2 (fun k => (k : ℚ)^2 - 100) = 2

open SLC.Concise.Differences in
#guard last 2 (fun k => 100 - (k : ℚ)) = -1

open SLC.Concise.Differences in
#guard last 2 (fun _ => 0) = 0

-- Period two is essential for a reflection.
private def reflect : Vec 1 →+ Vec 1 := -(AddMonoidHom.id _)
open SLC.Concise.GuardOrbit in
#guard identityTest reflect 2 1

open SLC.Concise.GuardOrbit in
#guard !(identityTest reflect 1 1)

-- A row with zero variables is feasible exactly when the right hand side is nonpositive.
private def constantRow (rhs : ℤ) : Rows 0 1 := ⟨fun _ => 0,fun _ => rhs⟩
open SLC.Concise.GuardOrbit in
#guard test (constantRow 0) 0 (fun _ => 0) 1 1 1

open SLC.Concise.GuardOrbit in
#guard !(test (constantRow 1) 0 (fun _ => 0) 1 1 1)
