import SLC.Branching.Successors
import SLC.Concise.LabelsInput

/-!
# A terminating finite check for the successor bounds of Theorem 65

The queries below take only the input rows. Their specifications are
about all integer sources and targets, with no box hypotheses.
-/
namespace SLC.Branching.Successors
open SLC.Labels

variable {n r k w : ℕ} (P : Rows n r)

def tuples (w n : ℕ) : (k : ℕ) → List (Fin k → Vec n)
  | 0 => [0]
  | k+1 => (points w n).flatMap fun x => (tuples w n k).map (Fin.cons x)

theorem in_tuples (y : Fin k → Vec n) (h : ∀ i, FitsVec w (y i)) :
    y ∈ tuples w n k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ l ih =>
    rw [tuples,List.mem_flatMap]
    refine ⟨_,in_points (h 0),List.mem_map.mpr ⟨_,ih (Fin.tail y) (fun i => h i.succ),?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

def hit (x : Vec n) (y : Fin k → Vec n) : Bool :=
  decide ((∀ i j, P.rhs j ≤ P.lhs j (x,y i)) ∧ ∀ i j, y i = y j → i = j)

theorem hit_iff (x : Vec n) (y : Fin k → Vec n) :
    hit P x y = true ↔ (∀ i, P.Step x (y i)) ∧ Function.Injective y := by
  rw [hit,decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun f _ _ => f _ _,fun f _ _ h => f h⟩

def check (k : ℕ) : Bool :=
  let w := width k n (inputBits P)
  (points w n).any fun x => (tuples w n k).any (hit P x)

theorem check_iff (k : ℕ) : check P k = true ↔ collision P k := by
  simp only [check,List.any_eq_true,hit_iff]
  constructor
  · rintro ⟨x,_,y,_,h⟩
    exact ⟨x,y,h⟩
  · intro h
    obtain ⟨z,edges,inj,small⟩ := compress P (input_height P) h
    have fit (i) : FitsVec (width k n (inputBits P)) (unpack z i) :=
      fun j => small_iff.mpr (small (i,j)).le
    exact ⟨_,in_points (fit none),_,in_tuples (fun i => unpack z (some i))
      (fun i => fit _),edges,inj⟩

theorem functional : check P 2 = false ↔ SLC.Labels.Functional P := by
  rw [← Bool.not_eq_true,check_iff]
  constructor
  · intro h x y z a b
    by_contra ne
    apply h
    refine ⟨x, ![y,z], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact a
      · exact b
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne]
  · rintro h ⟨x,y,a,b⟩
    exact (show (0 : Fin 2) ≠ 1 by decide) (b (h (a 0) (a 1)))

theorem binary : check P 3 = false ↔ SLC.Bit.Binary P := by
  rw [← Bool.not_eq_true,check_iff]
  constructor
  · intro h x y z w a b c
    by_contra bad
    push Not at bad
    obtain ⟨yz,yw,zw⟩ := bad
    apply h
    refine ⟨x, ![y,z,w], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact a
      · exact b
      · exact c
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [yz,yw,zw,Ne.symm yz,Ne.symm yw,Ne.symm zw]
  · rintro h ⟨x,y,a,b⟩
    rcases h (a 0) (a 1) (a 2) with e|e|e
    · exact (show (0 : Fin 3) ≠ 1 by decide) (b e)
    · exact (show (0 : Fin 3) ≠ 2 by decide) (b e)
    · exact (show (1 : Fin 3) ≠ 2 by decide) (b e)

/-- In the single-successor case only the eventual periodic guards
remain after the finite checks and the small matrix recovery. -/
theorem single (hf : check P 2 = false) (h : ∃ M, RealDeviation P M) :
    Nontermination P.Step ↔ ∃ a s, SLC.Labels.check (2^boxWidth P) (data P) a s = true ∧
      Passes P (chosen P) s (offset (data P) a) :=
  periodic_from_input P ((functional P).mp hf) h

end SLC.Branching.Successors
