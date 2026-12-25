import SLC.Bellman
import Mathlib.Data.Rat.Cast.Order

/-!
# The same rational iteration over any ordered field

The coordinate maxima and the action comparisons commute with the
canonical rational embedding. In particular the signal has exactly
the same sign, including equality at the threshold.
-/

namespace SLC.Bellman

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}

def liftVec (x : V ℚ r) : V K r := fun i => (x i : K)

theorem cast_total (x : V ℚ r) : (∑ i, liftVec K x i) = ((∑ i, x i : ℚ) : K) :=
  (map_sum (Rat.castHom K) x Finset.univ).symm

theorem cube_cast {v : V ℚ r} (h : Cube v) : Cube (liftVec K v) := by
  intro i
  change 0 ≤ (v i : K) ∧ (v i : K) ≤ 1
  exact_mod_cast h i

theorem mass_cast {m : V ℚ r} (h : Mass m) : Mass (liftVec K m) := by
  refine ⟨fun i => Rat.cast_nonneg.mpr (h.1 i),?_⟩
  rw [cast_total]
  exact_mod_cast h.2

theorem prob_cast {μ : V ℚ r} (h : Prob μ) : Prob (liftVec K μ) := by
  refine ⟨fun i => Rat.cast_nonneg.mpr (h.1 i),?_⟩
  rw [cast_total,h.2,Rat.cast_one]

def liftModel (A : Model ℚ r) : Model K r where
  count := A.count
  row := fun i a => liftVec K (A.row i a)
  valid := fun i a => mass_cast K (A.valid i a)

theorem dot_cast (m v : V ℚ r) :
    dot (liftVec K m) (liftVec K v) = ((dot m v : ℚ) : K) := by
  rw [dot,dot,← cast_total K (fun i => m i * v i)]
  simp [liftVec]

theorem F_cast (A : Model ℚ r) (v : V ℚ r) :
    F (liftModel K A) (liftVec K v) = liftVec K (F A v) := by
  funext i
  change F (liftModel K A) (liftVec K v) i = ((F A v i : ℚ) : K)
  apply le_antisymm
  · obtain ⟨a,e⟩ := max_row (liftModel K A) (liftVec K v) i
    rw [e]
    change dot (liftVec K (A.row i a)) (liftVec K v) ≤ _
    rw [dot_cast]
    exact Rat.cast_le.mpr (row_le A v i a)
  · obtain ⟨a,e⟩ := max_row A v i
    rw [e,← dot_cast]
    exact row_le (liftModel K A) (liftVec K v) i a

theorem iter_cast (A : Model ℚ r) (v : V ℚ r) (j : ℕ) :
    (F (liftModel K A))^[j] (liftVec K v) = liftVec K ((F A)^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,F_cast]

theorem power_cast (A : Model ℚ r) (μ v : V ℚ r) (j : ℕ) (i : Fin r) :
    ((F (liftModel K A))^[j] (liftVec K v)) i >
      dot (liftVec K μ) ((F (liftModel K A))^[j] (liftVec K v)) ↔
    ((F A)^[j] v) i > dot μ ((F A)^[j] v) := by
  rw [iter_cast,dot_cast]
  exact Rat.cast_lt

theorem flow_cast {A : Model ℚ r} {m n : V ℚ r} (e : Flow A m n) :
    Flow (liftModel K A) (liftVec K m) (liftVec K n) := by
  obtain ⟨w,pos,src,dst⟩ := e
  refine ⟨fun i => liftVec K (w i),fun i a => Rat.cast_nonneg.mpr (pos i a),?_,?_⟩
  · intro i
    exact (cast_total K (w i)).trans (congrArg (fun a : ℚ => (a : K)) (src i))
  · intro j
    change (n j : K) = ∑ i, ∑ a, (w i a : K) * (A.row i a j : K)
    rw [dst,← cast_total K (fun i => ∑ a, w i a * A.row i a j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((∑ a, w i a * A.row i a j : ℚ) : K) = _
    rw [← cast_total K (fun a => w i a * A.row i a j)]
    simp [liftVec]

theorem Q_cast {A : Model ℚ r} {x m y n : V ℚ r} (e : Q A x m y n) :
    Q (liftModel K A) (liftVec K x) (liftVec K m) (liftVec K y) (liftVec K n) := by
  refine ⟨⟨cube_cast K e.src.1,mass_cast K e.src.2⟩,⟨cube_cast K e.dst.1,mass_cast K e.dst.2⟩,
    ?_,flow_cast K e.flow⟩
  intro i a
  change dot (liftVec K (A.row i a)) (liftVec K x) ≤ (y i : K)
  rw [dot_cast]
  exact Rat.cast_le.mpr (e.lower i a)

end SLC.Bellman
