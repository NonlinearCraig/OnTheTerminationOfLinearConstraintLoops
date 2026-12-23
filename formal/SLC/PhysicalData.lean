import SLC.PhysicalWord

/-! Register and sign projections of edge-by-edge words. -/
namespace SLC.Physical
open SLC.TrialProgram (Cell)
open SLC.Machine (Pair)
open SLC.Clocks (Balance)
variable {R : Type}

abbrev Bank (R : Type) := Cell R → Pair

def Counters (x : Bank R) (w : List (Letter R)) (y : Bank R) : Prop :=
  ∀ j, Balance (x j).c (w.map (fun e => (e.delta j).c)) (y j).c ∧
    Balance (x j).r (w.map (fun e => (e.delta j).r)) (y j).r

def value (x : Bank R) (w : List (Letter R)) (k : ℕ) (j : Cell R) : ℤ :=
  (x j).c + (((w.map (fun e => (e.delta j).c)).take k).sum)

def Signed (a : R) (p : ℕ) (B : ℤ) (x : Bank R) (w : List (Letter R)) : Prop :=
  ∀ k, (h : k < w.length) →
    value x w k .alpha ≤ B ∧ value x w k .c - value x w k (.reg a) ≤ (p : ℤ) * (w[k]'h).sign

def enc (n : ℕ) (x : TrialProgram.Store R) : Bank R := fun j => Machine.encode n (x j)

def RegisterBound (N : ℕ) (x : Bank R) (w : List (Letter R)) : Prop :=
  ∀ k y, Counters x (w.take k) y → ∀ j, (y j).c + (y j).r ≤ (N : ℤ)

end SLC.Physical
