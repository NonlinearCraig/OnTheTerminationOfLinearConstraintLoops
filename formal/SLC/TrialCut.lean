import SLC.ControlVisits
import SLC.PhysicalPair

/-!
# Cutting an exact tour at the first control labels

A control visit ignores the simulation coordinates. An exact visit
additionally requires zero core. Induction on earlier indices allows
the two finite-word verifications to convert the latter stopping rule
to the former.
-/

namespace SLC.TrialCut

open SLC.Physical
open SLC.Blocks (Vertex Shape root compile)
open SLC.PhysicalBudgets (Emits)
open SLC.ControlVisits (At)
open SLC.RoundGraph (Tour)

variable {H V R : Type} [Fintype R] {a : R} {p q i : ℕ}
    {w : List (Letter R)} {g : V → Bool → V × Letter R}

theorem emits_take {x : ℕ → V × State R} (em : Emits a p g x w) (q : ℕ) :
    Emits a p g x (w.take q) := by
  intro j hj
  have lt : j < w.length := by rw [List.length_take] at hj; omega
  rw [List.getElem_take]
  exact em j lt

theorem emits_drop {x : ℕ → V × State R} (em : Emits a p g x w) (q : ℕ) :
    Emits a p g (fun j => x (q+j)) (w.drop q) := by
  intro j hj
  have lt : q+j < w.length := by rw [List.length_drop] at hj; omega
  rw [List.getElem_drop]
  exact em (q+j) lt

structure Leg (a : R) (p : ℕ) (f : H → Bool → H × Shape (Letter R)) (P Q : H)
    (x : ℕ → Vertex H × State R) (w : List (Letter R)) : Prop where
  em : Emits a p (compile f) x w
  start : At P (x 0)
  last : (x w.length).1 = root Q
  first : ∀ i < w.length, (x i).1 ≠ root Q
  pos : 0 < w.length
  ctl : ControlWords.BlockPath f P w Q
  path : Path a p (x 0).2.B.toNat Core.zero w (x w.length).2.core

variable {f : H → Bool → H × Shape (Letter R)} {P Q : H} {x : ℕ → Vertex H × State R}

theorem leg (neq : P ≠ Q) (em : Emits a p (compile f) x w)
    (start : At P (x 0)) (last : (x w.length).1 = root Q)
    (first : ∀ i < w.length, (x i).1 ≠ root Q) : Leg a p f P Q x w := by
  have pos : 0 < w.length := by
    by_contra h
    rw [show w.length = 0 by omega] at last
    exact neq (Vertex.root.inj (start.1.symm.trans last))
  obtain ⟨_,_,step⟩ := em 0 pos
  have b : 0 ≤ (x 0).2.B := (step.1.1.2 .alpha).1.trans step.1.2.1
  obtain ⟨ctl,_,tr⟩ := ControlWords.of_emits em start.1 last
  refine ⟨em,start,last,first,pos,ctl,?_⟩
  rw [start.2] at tr
  unfold Path
  rw [Int.toNat_of_nonneg b]
  exact tr

theorem leg_take (neq : P ≠ Q) (em : Emits a p (compile f) x w)
    (start : At P (x 0)) (le : i ≤ w.length) (last : (x i).1 = root Q)
    (first : ∀ j < i, (x j).1 ≠ root Q) : Leg a p f P Q x (w.take i) := by
  apply leg neq (emits_take em i) start <;> rwa [List.length_take_of_le le]

theorem leg_drop (neq : P ≠ Q) (em : Emits a p (compile f) x w)
    (start : At P (x q)) (le : q ≤ w.length) (last : (x w.length).1 = root Q)
    (first : ∀ j, q ≤ j → j < w.length → (x j).1 ≠ root Q) :
    Leg a p f P Q (fun j => x (q+j)) (w.drop q) := by
  apply leg neq (emits_drop em q) start
  · rw [List.length_drop,Nat.add_sub_of_le le]
    exact last
  · intro j hj
    rw [List.length_drop] at hj
    exact first _ (by omega) (by omega)

theorem suffix (em : Emits a p (compile f) x w) (le : i ≤ w.length) :
    Blocks.Trace (State.Step a p) (x i).2 (w.drop i) (x w.length).2 := by
  have tr := (emits_drop em i).traces.2.1
  simpa only [Nat.add_zero,List.length_drop,Nat.add_sub_of_le le] using tr

theorem front_path (tr : Leg a p f P Q x (w.take i)) (le : i ≤ w.length) :
    Path a p (x 0).2.B.toNat Core.zero (w.take i) (x i).2.core := by
  simpa only [List.length_take_of_le le] using tr.path

theorem back_path (tr : Leg a p f Q P (fun j => x (q+j)) (w.drop q))
    (le : q ≤ w.length) :
    Path a p (x q).2.B.toNat Core.zero (w.drop q) (x w.length).2.core := by
  simpa only [Nat.add_zero,List.length_drop,Nat.add_sub_of_le le] using tr.path

structure Cuts (a : R) (p : ℕ) (f : H → Bool → H × Shape (Letter R)) (P Q : H)
    (x : ℕ → Vertex H × State R) (w : List (Letter R)) (q : ℕ) : Prop where
  noQ : ∀ i < q, (x i).1 ≠ root Q
  noP : ∀ i, q ≤ i → i < w.length → (x i).1 ≠ root P
  front : Leg a p f P Q x (w.take q)
  back : Leg a p f Q P (fun j => x (q+j)) (w.drop q)

private theorem earlier (neq : P ≠ Q) (em : Emits a p (compile f) x w)
    (start : At P (x 0)) (le : q ≤ w.length)
    (avoid : ∀ i, 0 < i → i < q → ¬ At Q (x i))
    (exactVisit : ∀ i, i ≤ q → Leg a p f P Q x (w.take i) → (x i).2.core = Core.zero) :
    ∀ i < q, (x i).1 ≠ root Q := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi last
    have bd := hi.le.trans le
    have path := leg_take neq em start bd last (fun j hj => ih j hj (hj.trans hi))
    have pos := path.pos
    rw [List.length_take_of_le bd] at pos
    exact avoid i pos hi ⟨last,exactVisit i hi.le path⟩

theorem cut (neq : P ≠ Q) (em : Emits a p (compile f) x w)
    (tour : Tour (At P) (At Q) x q w.length)
    (out : ∀ i, i ≤ q → Leg a p f P Q x (w.take i) → (x i).2.core = Core.zero)
    (ret : ∀ i, q+i ≤ w.length →
      Leg a p f Q P (fun j => x (q+j)) ((w.drop q).take i) → (x (q+i)).2.core = Core.zero) :
    Cuts a p f P Q x w q := by
  have le := tour.later.le
  have noQ := earlier neq em tour.startP le tour.firstQ out
  have short := earlier (q := w.length-q) neq.symm (emits_drop em q) tour.atQ
    (by rw [List.length_drop])
    (fun i ip il => tour.firstP (q+i) (by omega) (by omega))
    (fun i il => ret i (by omega))
  have noP : ∀ i, q ≤ i → i < w.length → (x i).1 ≠ root P := by
    intro i hi lt
    have h := short (i-q) (by omega)
    rwa [Nat.add_sub_of_le hi] at h
  exact ⟨noQ,noP,leg_take neq em tour.startP le tour.atQ.1 noQ,
    leg_drop neq.symm em tour.atQ le tour.endP.1 noP⟩

end SLC.TrialCut
