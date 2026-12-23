import SLC.Paper.RegularSignsEqualities
import SLC.Paper.RegularSignsMixed

/-!
# The real sign assertion of Theorem 13 and Corollary 14

There is no growth assumption on the given infinite trajectory. Split
every signed coordinate, introduce the nonnegative slacks and a unit
scale, regularize the homogeneous system, then normalize by its positive
constant scale. Strict rows are preserved since their slacks are positive
infinitely often.
-/

namespace SLC.RegularSigns
open Chain Covers
noncomputable section

variable {J : Type} {d r m k : ℕ}
  {A B : Fin r → Point ℝ d →ₗ[ℝ] ℝ} {c : Fin r → ℝ} {sel : J → Fin r}

namespace Homogenize

abbrev Index (d r : ℕ) := Unit ⊕ (Bool × Fin d) ⊕ Fin r
abbrev State (d r : ℕ) := Index d r → ℝ

def obs (j : Index d r) : State d r →ₗ[ℝ] ℝ where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scale : State d r →ₗ[ℝ] ℝ := obs (.inl ())

def difference : State d r →ₗ[ℝ] Point ℝ d where
  toFun x j := x (.inr (.inl (true,j))) - x (.inr (.inl (false,j)))
  map_add' x y := by funext j; exact add_sub_add_comm _ _ _ _
  map_smul' a x := by funext j; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub]

def gap (i : Fin r) : State d r →ₗ[ℝ] ℝ := obs (.inr (.inr i))

def left (A : Fin r → Point ℝ d →ₗ[ℝ] ℝ) (c : Fin r → ℝ) :
    Unit ⊕ Fin r → State d r →ₗ[ℝ] ℝ :=
  Sum.elim (fun _ => scale) (fun i => (A i).comp difference - c i • scale - gap i)

def right (B : Fin r → Point ℝ d →ₗ[ℝ] ℝ) : Unit ⊕ Fin r → State d r →ₗ[ℝ] ℝ :=
  Sum.elim (fun _ => -scale) (fun i => (B i).comp difference)

theorem equation (y z : State d r) :
    (∀ i, left A c i y + right B i z = 0) ↔
      scale z = scale y ∧ ∀ i, A i (difference y) + B i (difference z) =
        c i * scale y + gap i y := by
  constructor
  · intro h
    have eq : scale y + -scale z = 0 := h (.inl ())
    refine ⟨(sub_eq_zero.mp eq).symm,fun i => ?_⟩
    have e : A i (difference y) - c i * scale y - gap i y + B i (difference z) = 0 := h (.inr i)
    linarith only [e]
  rintro ⟨s,eq⟩ (j|i)
  · change scale y + -scale z = 0
    rw [s,add_neg_cancel]
  change A i (difference y) - c i * scale y - gap i y + B i (difference z) = 0
  linarith only [eq i]

def initial (A B : Fin r → Point ℝ d →ₗ[ℝ] ℝ) (c : Fin r → ℝ) (x : ℕ → Point ℝ d)
    (n : ℕ) : State d r :=
  Sum.elim (fun _ => 1) (Sum.elim (fun p =>
    if p.1 then max (x n p.2) 0 + 1 else max (-x n p.2) 0 + 1)
    (slack A B c (x n) (x (n+1))))

theorem initial_read (x : ℕ → Point ℝ d) (n : ℕ) :
    difference (initial A B c x n) = x n := by
  funext j
  change (max (x n j) 0 + 1) - (max (-x n j) 0 + 1) = x n j
  rcases le_total 0 (x n j) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  ring

theorem positive_run (x : ℕ → Point ℝ d)
    (run : ∀ n, Mixed A B c sel (x n) (x (n+1))) :
    ∃ z : ℕ → State d r, (∀ n i, left A c i (z n) + right B i (z (n+1)) = 0) ∧
      (∀ n, 0 < scale (z n)) ∧ (∀ n i, 0 ≤ gap i (z n)) ∧
      (∀ n j, 0 < gap (sel j) (z n)) ∧ ∀ j, Split (fun n => z n j) := by
  let u := initial A B c x
  have eq (n : ℕ) : ∀ i, left A c i (u n) + right B i (u (n+1)) = 0 := by
    apply (equation _ _).mpr
    refine ⟨rfl,fun i => ?_⟩
    unfold u
    rw [initial_read,initial_read]
    change A i (x n) + B i (x (n+1)) = c i * 1 + slack A B c (x n) (x (n+1)) i
    rw [slack,mul_one,add_sub_cancel]
  have nn (n : ℕ) : ∀ j, 0 ≤ u n j := by
    rintro (j|⟨b,j⟩|i)
    · exact zero_le_one
    · cases b <;> exact add_nonneg (le_max_right _ _) zero_le_one
    exact sub_nonneg.mpr ((run n).1 i)
  obtain ⟨z,system,nonneg,split,supp⟩ := regularize_equalities _ _ u eq nn
  exact ⟨z,system,fun n => (supp (.inl ())).1 (fun N => ⟨N,le_rfl,zero_lt_one⟩) n,
    fun n i => nonneg n (.inr (.inr i)),fun n j =>
      (supp (.inr (.inr (sel j)))).1
        (fun N => ⟨N,le_rfl,sub_pos.mpr ((run N).2 j)⟩) n,split⟩

end Homogenize

open Homogenize

/-- Real mixed affine relations have a single infinite execution whose
coordinates are all killed by products of positive-root differences. -/
theorem real_mixed_run (nt : Nontermination (Mixed A B c sel)) :
    ∃ y : ℕ → Point ℝ d, (∀ n, Mixed A B c sel (y n) (y (n+1))) ∧
      ∀ j, Split (fun n => y n j) := by
  obtain ⟨_,x,_,run⟩ := nt
  obtain ⟨z,eq,pos,nn,strict,split⟩ := positive_run x run
  let a := scale (z 0)
  have ap : 0 < a := pos 0
  have fixed (n : ℕ) : scale (z n) = a := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((equation _ _).mp (eq n)).1.trans ih
  let y (n : ℕ) := a⁻¹ • difference (z n)
  have eval (n : ℕ) (i : Fin r) : A i (y n) + B i (y (n+1)) =
      c i + a⁻¹ * gap i (z n) := by
    have e := ((equation _ _).mp (eq n)).2 i
    rw [fixed n] at e
    simp only [y,map_smul,smul_eq_mul,← mul_add,e]
    rw [mul_add,mul_left_comm a⁻¹ (c i) a,inv_mul_cancel₀ ap.ne',mul_one]
  refine ⟨y,fun n => ⟨fun i => ?_,fun j => ?_⟩,fun j => ?_⟩
  · rw [eval]
    exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr ap).le (nn n i))
  · rw [eval]
    exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr ap) (strict n j))
  have s := ((split (.inr (.inl (true,j)))).add
    ((split (.inr (.inl (false,j)))).scale (-1))).scale a⁻¹
  simpa only [y,difference,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    neg_one_mul,sub_eq_add_neg] using s

/-- The real sign assertion of Theorem 13, with zero as a separate sign. -/
theorem real_mixed_stabilizes (A B : Fin r → Point ℝ d →ₗ[ℝ] ℝ) (c : Fin r → ℝ)
    (sel : J → Fin r) (F : Fin m → Test d) : Stabilizes (Mixed A B c sel) F := by
  intro nt
  obtain ⟨y,run,split⟩ := real_mixed_run nt
  have reg : Tail y := ⟨0,split⟩
  exact ⟨y,run,fun i => reg.signs (F i)⟩

/-- Corollary 14 on all finite mixed systems over the reals. -/
theorem real_mixed_terminating_cover (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, Mixed A B c sel x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (member (K := ℝ) F (U a))) :
    ¬ Nontermination (Mixed A B c sel) :=
  Covers.terminating_cover _ F U (real_mixed_stabilizes A B c sel F) cover terminates

theorem real_stabilizes (A B : Fin r → Point ℝ d →ₗ[ℝ] ℝ) (c : Fin r → ℝ)
    (F : Fin m → Test d) : Stabilizes (Edge A B c) F := by
  let f : Empty → Fin r := Empty.elim
  have eq : Mixed A B c f = Edge A B c := by funext x y; simp [Mixed]
  rw [← eq]
  exact real_mixed_stabilizes A B c f F

theorem real_terminating_cover (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, Edge A B c x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (member (K := ℝ) F (U a))) :
    ¬ Nontermination (Edge A B c) :=
  Covers.terminating_cover _ F U (real_stabilizes A B c F) cover terminates

end
end SLC.RegularSigns
