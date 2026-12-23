import SLC.PhysicalPair
import SLC.TrialProgramTable

namespace SLC.Physical
open SLC.Phases (Phase)
open SLC.TrialProgram (Program Label)
variable {R L V : Type} {n : ℕ}

/-- Expand the binary table one operation at a time. Each operation
comprises two slots with independently chosen repetition counts. -/
inductive Expansion (D : V → Bool → Duo R × Option V) :
    Option V → Phase → List (Letter R) → Phase → Prop
  | done (q) : Expansion D none q [] q
  | more {v d u q w z} (b : Bool) (r s : ℕ)
      (edge : D v b = (d,u)) (tail : Expansion D u (Duo.phase q) w z) :
      Expansion D (some v) q (d.pair q r s ++ w) z

def growth [DecidableEq R] (P : Program R L n) (v : Label L n) (b : Bool) :
    Duo R × Option (Label L n) :=
  let (o,u) := TrialProgram.table P v b
  let f := grow o false
  let g := grow o true
  match u with
  | none => (⟨.switch₁,.switch₂,f,g,fun _ => rfl⟩,none)
  | some t => (⟨.grow,.grow,f,g,fun _ => rfl⟩,some t)

def constantStage (R : Type) (tick : ℤ) (v : CountPulse.PC) (b : Bool) :
    Duo R × Option CountPulse.PC :=
  let (o,u) := CountPulse.table v b
  (⟨.stay,.stay,pulse o false tick,pulse o true tick,fun _ => rfl⟩,u)

end SLC.Physical
