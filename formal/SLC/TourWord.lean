import SLC.Stages

/-! Words between the two distinguished control labels, omitting waits. -/
namespace SLC.Physical
open SLC.TrialProgram (Program)
open SLC.Phases (Phase)
open SLC.Blocks (word)

variable {R L : Type} {r : ℕ}

def prelude (R : Type) := word (warm R TrialClock.warmup) 0

def closing (R : Type) (q : Phase) (i j k : ℕ) :=
  strip .abc q (finish (R := R) true) i ++
    (strip .ab (Phases.next q) (finish false) j ++
      strip .a (Duo.phase q) (finish false) k)

def TourWord [DecidableEq R] (P : Program R L r) (w : List (Letter R)) : Prop :=
  ∃ (u v z : List (Letter R)) (q s t : Phase) (i j k : ℕ),
    Expansion (growth P) (some .selectE) 0 u q ∧
    Expansion (constantStage R 1) (some (.up 0)) q v s ∧
    Expansion (constantStage R (-1)) (some (.up 0)) s z t ∧
    w = prelude R ++ (u ++ (v ++ (z ++ closing R t i j k)))

end SLC.Physical
