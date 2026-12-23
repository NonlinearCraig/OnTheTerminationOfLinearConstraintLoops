import SLC.Concise.CommonFamily
import SLC.Paper.BoundedGraphHard

/-!
# Common dimension and reference matrix in Theorem 65

The matrix, the dimension, both row counts and the bit coordinate are
independent of the bounded tape length, its input and the natural parameter.
The bounded instance is simulated from all starts via Theorem 32's reset.
The complexity cost of encoding a bounded tape is a separate question.
-/

namespace SLC.CommonMatrix

open Isolation Bit Separations.Sync BoundedGraph BoundedGraph.Tape

def Two {n r : ℕ} (M : Fin n → Vec n) (P : ℕ → Rows n r) (i : Fin n) : Prop :=
  Single P ∧
  (∃ C, 0 ≤ C ∧ ∀ p, CloseTo M C (FE (P p)) ∧ Segment (FE (P p)) i ∧
    Binary (P p) ∧ Free (P p) i) ∧
  Family.SigmaComplete (fun p => Nontermination (P p).Step) ∧
  Family.PiComplete (fun p => ¬Nontermination (P p).Step)

def One {n t : ℕ} (M : Fin n → Vec n) (P : Rows n t) (accept : Prop) : Prop :=
  Deterministic P ∧ (∃ C, 0 ≤ C ∧ CloseTo M C (FE P)) ∧
  (accept ↔ Nontermination P.Step)

theorem two_padded (d : ℕ) :
    ∃ (n r : ℕ) (M : Fin n → Vec n) (P : ℕ → Rows (n+d) r) (i : Fin (n+d)),
    Two (diag M (0 : Fin d → Vec d)) P i := by
  obtain ⟨n,r,P,M,C,i,h,hc,all,ns,ts⟩ := Bit.two_successors
  let J := fun p => join (P p) (pad d)
  let N : Fin d → Vec d := 0
  refine ⟨n+1,_,M,J,Fin.castAdd d i,?_⟩
  · have eq : (fun p => Nontermination (J p).Step) =
        (fun p => Nontermination (P p).Step) := by
      funext p
      exact propext ((runs _ _).trans (and_iff_left (padding_runs d)))
    have neq : (fun p => ¬Nontermination (J p).Step) = (fun p => ¬Nontermination (P p).Step) :=
      congrArg (fun f : ℕ → Prop => fun p => ¬f p) eq
    refine ⟨single_left h _,⟨C,hc,?_⟩,eq.symm ▸ ns,neq.symm ▸ ts⟩
    intro p
    obtain ⟨dev,seg,_,fr⟩ := all p
    have sl := segment (P p) i seg d
    exact ⟨close _ _ dev (close_pad N hc),sl,binary_of_segment sl,free_left _ _ _ fr⟩

theorem same_matrix {Q b : ℕ} (T : Machine Q b) :
    ∃ (n r t : ℕ) (M : Fin n → Vec n) (P : ℕ → Rows n r) (i : Fin n),
      Two M P i ∧ ∀ (s : ℕ) (init : Config Q b s),
      ∃ R : Rows n t, One M R (Reset.Accepts (Next T) (End T) init) := by
  let d := Fintype.card (Col Q b)
  let t := Fintype.card (Row Q b)
  obtain ⟨n,r,M,J,i,h⟩ := two_padded d
  refine ⟨n+d,r,((n+n)+(n+n))+t,diag M (0 : Fin d → Vec d),J,i,h,?_⟩
  · intro s init
    obtain ⟨R,_,real,det,_,acc,_⟩ := hardness32 T init
    refine ⟨join (pad n) R,determined R det,bounded M R real,?_⟩
    rw [runs,and_iff_right (padding_runs _)]
    exact acc

end SLC.CommonMatrix
