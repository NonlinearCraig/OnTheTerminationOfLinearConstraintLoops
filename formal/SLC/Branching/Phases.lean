import SLC.Concise.Candidate
import SLC.Concise.LabelsFinite

/-!
# A single finite search for all residual guards of Proposition 68

The inputs to this step are the common quotient equations and the
cleared affine forms for the forward differences. The test guesses
one vector before checking the phases. Its coordinate bound does
not involve the number of phases or the number of guard rows.
-/

namespace SLC.Branching.Phases
open Finset Concise.Candidate Concise.Differences

variable {n d q b : ℕ} {I J : Type} [Fintype I] [Fintype J]

private theorem match_zero {K : Type} [PartialOrder K] [Zero K] {a b : K} (h : Match a b) :
    a = 0 ↔ b = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff (a := b)]
  exact and_congr h.2 h.1

private theorem match_last {f g : Seq} (h : ∀ k ≤ d,
    Match (delta^[k] f 0) (delta^[k] g 0)) : Match (last d f) (last d g) := by
  induction d generalizing f g with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    have eq := ih (f := delta f) (g := delta g) (fun k hk =>
      by simpa only [Function.iterate_succ_apply] using h (k+1) (by omega))
    rw [last,last]
    simp only [match_zero eq]
    split
    · exact h 0 (by omega)
    · exact eq

/-- One finite index set includes the quotient equalities and every
row, phase and order of forward difference. -/
abbrev Index (I J : Type) (q d : ℕ) := J ⊕ (I × Fin q × Fin (d+1))

variable (a : Index I J q d → Vec n) (c : Index I J q d → ℤ)
  (F : Vec n → I → Seq)

def value (z : Vec n) (u : Index I J q d) := (∑ j, a u j * z j) - c u

/-- Every difference may use its own positive clearing denominator. -/
def Cleared : Prop :=
  ∀ i (t : Fin q) (k : Fin (d+1)), ∃ s : ℚ, 0 < s ∧ ∀ z : Vec n,
    s * (delta^[k.val] (phase d t (F z i)) 0) = (value a c z (.inr (i,t,k)) : ℚ)

def Equations (z : Vec n) : Prop := ∀ j, value a c z (.inl j) = 0

def passes (z : Vec n) : Bool :=
  decide ((∀ j, value a c z (.inl j) = 0) ∧
    ∀ i (t : Fin q), 0 ≤ last d (phase d t (F z i)))

def search (b : ℕ) : Bool :=
  (SLC.Labels.points (Short.bits n (b+1)) n).any (passes a c F)

private theorem rel {u v : ℚ} {s : ℚ} {x y : ℤ} (hs : 0 < s) (hx : s*u = (x : ℚ))
    (hy : s*v = (y : ℚ)) (h : Match x y) : Match u v := by
  have z : Match (s*u) (s*v) := by
    rw [hx,hy]
    unfold Match at h ⊢
    exact_mod_cast h
  unfold Match at *
  rw [← mul_zero s, mul_le_mul_iff_right₀ hs,mul_le_mul_iff_right₀ hs,
    mul_le_mul_iff_right₀ hs,mul_le_mul_iff_right₀ hs] at z
  exact z

theorem shared (hq : 0 < q)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^b) (hc : ∀ i, (c i).natAbs ≤ 2^b)
    (clear : Cleared a c F)
    (deg : ∀ z i (t : Fin q), Degree d (phase d t (F z i))) :
    search a c F b = true ↔
      ∃ z, Equations a c z ∧ ∃ N, ∀ t ≥ N, ∀ i, 0 ≤ F z i t := by
  simp only [search,List.any_eq_true,passes,decide_eq_true_eq]
  constructor
  · rintro ⟨z,_,eq,h⟩
    exact ⟨z,eq,(all_phases hq (F z) (deg z)).mpr h⟩
  · rintro ⟨x,eq,g⟩
    have ok := (all_phases hq (F x) (deg x)).mp g
    obtain ⟨y,fit,agree⟩ := sign_box a c x ha hc
    refine ⟨y,SLC.Labels.in_points (fun j => SLC.Labels.small_iff.mpr (fit j).le),
      fun j => (match_zero (agree (.inl j))).mp (eq j),fun i t => ?_⟩
    have hh : Match (last d (phase d t (F x i))) (last d (phase d t (F y i))) := by
      apply match_last
      intro k hk
      let l : Fin (d+1) := ⟨k,Nat.lt_succ_of_le hk⟩
      obtain ⟨s,hs,h⟩ := clear i t l
      exact rel hs (h x) (h y) (agree (.inr (i,t,l)))
    exact hh.1.mp (ok i t)

end SLC.Branching.Phases
