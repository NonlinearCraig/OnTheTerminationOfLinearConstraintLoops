import SLC.Paper.TilingWord

/-!
# The short branch and the promise in Theorem 48

The two unrelaxed register equations and the pins still hold on this
branch. Only the local tests receive the additive allowance 4N+4.
-/

namespace SLC.Tiling

open TimedRows

variable {b W : ℕ} {T : Table b}

def blank (b j : ℕ) : State b :=
  ⟨j+1,Clock.full 1 j,0,0,0,1,⟨0,0,0⟩,⟨0,0,0⟩,0,0⟩

theorem blank_bound {j : ℕ} (hj : j < N W) : Bound W (blank b j) := by
  have clk := Clock.full_valid (h := (1 : ℤ)) le_rfl hj.le
  have nn := sq_nonneg ((j : ℤ) - W)
  refine ⟨?_,clk,⟨le_rfl,le_rfl⟩,?_,?_,⟨zero_le_one,le_rfl⟩,?_,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  · simp only [blank]
    omega
  · simp [blank,near,Clock.full]
  · simp [blank,near,Clock.full_slack,nn]
  · simp [blank]

theorem blank_local (hw : 2 ≤ W) {j : ℕ} (hj : j < N W) :
    Local T W (blank b j) (blank b (j+1)) (relax W 1) := by
  have h : Axis.Normal W ⟨0,0,0⟩ := by unfold Axis.Normal bit; simp; omega
  have f : Axis.Flags W ⟨0,0,0⟩ (relax W 1) := by simp [Axis.Flags,relax]; omega
  have pairs (rule : Fin b → Fin b → Bool) : PairTest rule 0 0 0 (relax W 1) := by
    intro i k _
    simp [relax]
    omega
  refine ⟨fun _ => ⟨le_rfl,zero_le_one⟩,h,h,?_,?_,?_,f,f,pairs _,pairs _,?_⟩
  all_goals simp [blank,near,CornerTest,relax]
  all_goals omega

theorem baseline (hw : 2 ≤ W) : Path (Edge T W) (N W-1) := by
  refine ⟨blank b,fun j hj =>
    ⟨blank_bound (by omega),blank_bound (by omega),?_,Clock.full_tick _ _,?_,?_,rfl,rfl,
      blank_local hw (by omega)⟩⟩
  all_goals simp [blank]

theorem path_iff (hw : 2 ≤ W) (m : ℕ) :
    Path (Edge T W) m ↔ m < N W ∨ m = N W ∧ Tiled T W := by
  constructor
  · intro p
    rcases (upper p).eq_or_lt with he|hl
    · subst m
      exact Or.inr ⟨rfl,(full_iff hw).mp p⟩
    · exact Or.inl hl
  · rintro (hl|⟨rfl,h⟩)
    · obtain ⟨w,g⟩ := baseline (T := T) hw
      exact ⟨w,fun j hj => g j (by omega)⟩
    · exact (full_iff hw).mpr h

theorem exact_length (hw : 2 ≤ W) :
    (Runtime (Edge T W) (N W) ↔ Tiled T W) ∧
    (Runtime (Edge T W) (N W-1) ↔ ¬Tiled T W) := by
  have hn := side_lt hw
  refine ⟨⟨fun h => (full_iff hw).mp h.1,fun tile => ⟨(full_iff hw).mpr tile,
    fun _ p => upper p⟩⟩,?_,?_⟩
  · intro short tile
    have := short.2 _ ((full_iff hw).mpr tile)
    omega
  · intro no
    refine ⟨baseline hw,fun m p => ?_⟩
    have := ((path_iff hw m).mp p).resolve_right (fun h => no h.2)
    omega

end SLC.Tiling
