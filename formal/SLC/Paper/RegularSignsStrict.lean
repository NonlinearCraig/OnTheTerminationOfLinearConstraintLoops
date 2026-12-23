import SLC.Paper.RegularSignsControlled
import SLC.Paper.RegularSignsReal

/-!
# A rational run with stable signs for systems of strict inequalities

A strict real execution is sufficient. Regularize it first, then round
all coordinates simultaneously. The slack rows retain their positive
margins. The other affine tests, including those vanishing on the
regular trajectory, have a common stable tail after rounding.
-/

namespace SLC.RegularSigns
open Finset Chain Covers
noncomputable section

variable {d r m k : ℕ} {K : Type} [Field K] [LinearOrder K]

def Strict (G : Fin r → Test d) (x y : Point K d) : Prop :=
  ∀ i, 0 < ((G i).constant : K) +
    ∑ j, (((G i).source j : K) * x j + ((G i).target j : K) * y j)

private theorem strict_real (G : Fin r → Test d)
    (nt : Nontermination (Strict (K := ℝ) G)) :
    ∃ x : ℕ → Point ℝ d, (∀ n, Strict G (x n) (x (n+1))) ∧
      ∀ j, Split (fun n => x n j) := by
  let A (i : Fin r) := row (fun j => ((G i).source j : ℝ))
  let B (i : Fin r) := row (fun j => ((G i).target j : ℝ))
  let c (i : Fin r) := -((G i).constant : ℝ)
  have eq : Strict (K := ℝ) G = Mixed A B c id := by
    funext x y
    apply propext
    have test (i : Fin r) :
        0 < ((G i).constant : ℝ) + ∑ j, (((G i).source j : ℝ) * x j +
          ((G i).target j : ℝ) * y j) ↔ c i < A i x + B i y := by
      rw [sum_add_distrib]
      simp only [A,B,c,row_apply]
      constructor <;> intro h <;> linarith only [h]
    exact ⟨fun h => ⟨fun i => ((test i).mp (h i)).le,fun i => (test i).mp (h i)⟩,
      fun h i => (test i).mpr (h.2 i)⟩
  rw [eq] at nt
  simpa only [eq] using real_mixed_run nt

def transition (F : Test d) (i : Fin 2) (j : Fin d) : ℝ :=
  if i.val = 0 then F.source j else F.target j

theorem transition_apply (F : Test d) (x : ℕ → Point ℝ d) (n : ℕ) :
    (F.constant : ℝ) + window (transition F) x n = response F x n := by
  simp [window,transition,Fin.sum_univ_two,response,sum_add_distrib]

theorem lift_response (F : Test d) (x : ℕ → Point ℚ d) (n : ℕ) :
    response F (lift x) n = ((response (K := ℚ) F x n : ℚ) : ℝ) := by
  simp [response,lift]

/-- Real strict feasibility of an infinite path implies rational strict
feasibility with a common cutoff for all requested transition tests. -/
theorem strict_rational_run (G : Fin r → Test d) (F : Fin m → Test d)
    (nt : Nontermination (Strict (K := ℝ) G)) :
    ∃ y : ℕ → Point ℚ d, (∀ n, Strict G (y n) (y (n+1))) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n+1)) = (F i).sign (y N) (y (N+1)) := by
  obtain ⟨x,run,hx⟩ := strict_real G nt
  let H := Sum.elim G F
  choose rate pos good using fun i => (response_split (H i) hx).controlled
  have forms (i) : Controlled (rate i) 0
      (fun n => ((H i).constant : ℝ) + window (transition (H i)) x n) := by
    simp only [transition_apply]
    exact good i
  obtain ⟨b,hb⟩ := round_family (fun i => transition (H i)) (fun i _ => ((H i).constant : ℝ))
    rate (fun _ => 0) x pos forms
  simp only [transition_apply] at hb
  have guards (i : Fin r) : ∃ N, ∀ n ≥ N, 0 < response (G i) b n := by
    have margin := (good (.inl i)).of_positive (pos _) (fun n => run n i)
    obtain ⟨N,hN⟩ := ((hb (.inl i)).2.1 margin).positive (pos _)
    refine ⟨N,fun n hn => ?_⟩
    have h : 0 < response (G i) (lift b) n := hN n hn
    rw [lift_response] at h
    exact Rat.cast_pos.mp h
  choose cut ok using guards
  let N := ∑ i, cut i
  let y (n : ℕ) := b (n+N)
  refine ⟨y,fun n i => ?_,common_cutoff F fun i => ?_⟩
  · have le : cut i ≤ N := single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ i)
    unfold y
    rw [show n+1+N=n+N+1 by omega]
    exact ok i (n+N) (le.trans (Nat.le_add_left _ _))
  obtain ⟨M,hM⟩ := (hb (.inr i)).1.sign_constant
  have signs (n : ℕ) (hn : M ≤ n) :
      (F i).sign (b n) (b (n+1)) = (F i).sign (b M) (b (M+1)) := by
    rw [← lift_sign,← lift_sign (F i) b M]
    exact hM n hn
  refine ⟨M,fun n hn => ?_⟩
  unfold y
  rw [show n+1+N=n+N+1 by omega,show M+1+N=M+N+1 by omega]
  exact (signs (n+N) (by omega)).trans (signs (M+N) (by omega)).symm

theorem strict_rational_stabilizes (G : Fin r → Test d) (F : Fin m → Test d) :
    Stabilizes (Strict (K := ℚ) G) F := by
  rintro ⟨_,x,_,run⟩
  have real : Nontermination (Strict (K := ℝ) G) := by
    refine ⟨lift x 0,lift x,rfl,fun n i => ?_⟩
    change 0 < response (G i) (lift x) n
    rw [lift_response]
    exact Rat.cast_pos.mpr (run n i)
  obtain ⟨y,hy,N,hN⟩ := strict_rational_run G F real
  exact ⟨y,hy,fun i => ⟨N,hN i⟩⟩

theorem strict_rational_terminating_cover (G : Fin r → Test d)
    (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y : Point ℚ d, Strict G x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (member (K := ℚ) F (U a))) :
    ¬ Nontermination (Strict (K := ℚ) G) :=
  Covers.terminating_cover _ F U (strict_rational_stabilizes G F) cover terminates

end
end SLC.RegularSigns
