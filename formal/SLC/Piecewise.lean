import SLC.Covers
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
Relative power of scalar rankings, multiphase rankings and transition
invariants. A DTI covers endpoints of all nonempty paths. A scalar
piecewise ranking may change its affine formula across an edge.
-/

namespace SLC.Piecewise

open SLC.Covers (Sign)
open SLC.Ranking (Affine HasDepth)
open SLC.Budgets (Walk)
open Finset

deriving instance DecidableEq, Fintype for Sign

variable {d k : ℕ} {X : Type} {K : Type}

def CoversPaths [Zero K] [One K] [Sub K] [LE K]
    (R : X → X → Prop) (f : Fin k → X → K) : Prop :=
  ∀ x y z, R x y → Walk R y z → ∃ i, 0 ≤ f i x ∧ 1 ≤ f i x - f i z

def DTI (R : Vec d → Vec d → Prop) : Prop :=
  ∃ k : ℕ, ∃ f : Fin k → Affine d, CoversPaths R (fun i => (f i).eval)

def sign (x : ℚ) : Sign :=
  if x < 0 then .negative else if x = 0 then .zero else .positive

def cell (test : Fin k → Affine d) (x : Vec d) : Fin k → Sign :=
  fun i => sign ((test i).eval x)

def scalar (test : Fin k → Affine d) (form : (Fin k → Sign) → Affine d) (x : Vec d) : ℚ :=
  (form (cell test x)).eval x

def Ranks (R : X → X → Prop) (f : X → ℚ) : Prop :=
  ∀ x y, R x y → 0 ≤ f x ∧ 1 ≤ f x - f y

def PW (R : Vec d → Vec d → Prop) : Prop :=
  ∃ k : ℕ, ∃ test : Fin k → Affine d, ∃ form : (Fin k → Sign) → Affine d,
    Ranks R (scalar test form)



/-! ## Any finite cover of the transitive closure proves termination -/

private lemma walk_add {R : X → X → Prop} {a b c : X} (w : Walk R a b) (v : Walk R b c) :
    Walk R a c := by
  induction w with
  | nil => exact v
  | cons step _ ih => exact .cons step (ih v)

private lemma segment {R : X → X → Prop} {x : ℕ → X} (run : ∀ i, R (x i) (x (i+1)))
    {i j : ℕ} (h : i ≤ j) : Walk R (x i) (x j) := by
  induction j, h using Nat.le_induction with
  | base => exact .nil _
  | succ j _ ih => exact walk_add ih (.cons (run j) (.nil _))

/-- Dickson's lemma on the vector of truncated floors replaces the
infinite Ramsey argument. The functions may have real values. -/
theorem CoversPaths.terminates [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {R : X → X → Prop} {f : Fin k → X → K} (h : CoversPaths R f) :
    ¬ Nontermination R := by
  rintro ⟨_, x, _, run⟩
  let score (t : ℕ) (i : Fin k) := ⌊f i (x t) + 1⌋₊
  obtain ⟨i,j,hij,hmono⟩ := wellQuasiOrdered_le score
  obtain ⟨a, hs, hd⟩ := h _ _ _ (run i) (segment run hij)
  have ht : score j a ≤ ⌊f a (x i)⌋₊ := Nat.floor_mono (by linarith only [hd])
  have hu : score i a = ⌊f a (x i)⌋₊ + 1 := Nat.floor_add_one hs
  exact Nat.not_succ_le_self _ (hu ▸ (hmono a).trans ht)

theorem DTI.terminates {R : Vec d → Vec d → Prop} (h : DTI R) : ¬ Nontermination R := by
  obtain ⟨_, _, hf⟩ := h
  exact hf.terminates

theorem mp_dti {R : Vec d → Vec d → Prop} (h : HasDepth R) : DTI R := by
  obtain ⟨k,f,hf⟩ := h
  exact ⟨k+1,f,fun _ _ _ e w => Ranking.covers_paths hf e w⟩

theorem Ranks.paths {R : X → X → Prop} {g : X → ℚ} (h : Ranks R g)
    {x y z : X} (e : R x y) (w : Walk R y z) : 0 ≤ g x ∧ 1 ≤ g x - g z := by
  have mono : g z ≤ g y := by
    clear e
    induction w with
    | nil => exact le_rfl
    | cons e _ ih => linarith only [ih, (h _ _ e).2]
  exact ⟨(h _ _ e).1, by linarith only [mono,(h _ _ e).2]⟩

theorem Ranks.terminates {R : X → X → Prop} {g : X → ℚ} (h : Ranks R g) :
    ¬ Nontermination R := by
  have cover : CoversPaths R (fun _ : Fin 1 => g) := fun _ _ _ e w => ⟨0,h.paths e w⟩
  exact cover.terminates

/-! ## Crossing a cell boundary on the integer lattice -/

private def scaled (f : Affine d) (u : ℚ) : Affine d :=
  ⟨fun i => u * f.coeff i, u * f.constant⟩

private lemma scaled_eval (f : Affine d) (u : ℚ) (x : Vec d) :
    (scaled f u).eval x = u * f.eval x := by
  simp only [Affine.eval, scaled, mul_add, mul_sum, mul_assoc]

private lemma clear_one (r : ℚ) (D : ℕ) (h : r.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * r = z := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨(n : ℤ) * r.num, ?_⟩
  rw [Nat.cast_mul, mul_comm _ (n : ℚ), mul_assoc, Rat.den_mul_eq_num,
    Int.cast_mul, Int.cast_natCast]

private lemma clear_test (f : Affine d) :
    ∃ D : ℕ, 0 < D ∧ ∀ x, ∃ z : ℤ, (D : ℚ) * f.eval x = z := by
  let D := f.constant.den * ∏ i, (f.coeff i).den
  have hc : f.constant.den ∣ D := dvd_mul_right _ _
  have ha (i) : (f.coeff i).den ∣ D :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => (f.coeff j).den) (mem_univ i)) _
  obtain ⟨z,hz⟩ := clear_one f.constant D hc
  choose a he using fun i => clear_one _ D (ha i)
  refine ⟨D, Nat.mul_pos (Rat.den_pos _) (prod_pos fun _ _ => Rat.den_pos _), fun x =>
    ⟨z + ∑ i, a i * x i, ?_⟩⟩
  simp only [Affine.eval, mul_add, hz, mul_sum, ← mul_assoc, he, Int.cast_add, Int.cast_sum,
    Int.cast_mul]

private lemma sign_clear {D : ℕ} {x : ℚ} {z : ℤ} (hp : 0 < D) (hz : (D : ℚ) * x = z) :
    sign x = if z < 0 then .negative else if z = 0 then .zero else .positive := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hp
  have hn : x < 0 ↔ z < 0 := by
    rw [← Int.cast_lt (R := ℚ), Int.cast_zero, ← hz]
    exact ⟨fun h => mul_neg_of_pos_of_neg hd h, fun h =>
      lt_of_not_ge fun h' => (not_lt_of_ge (mul_nonneg hd.le h')) h⟩
  have he : x = 0 ↔ z = 0 := by
    rw [← Int.cast_inj (α := ℚ), Int.cast_zero, ← hz, mul_eq_zero]
    simp [hd.ne']
  simp only [sign, hn, he]

private def Useful (f : Affine d) (x y : Vec d) :=
  0 ≤ f.eval x ∧ 1 ≤ f.eval x - f.eval y

private lemma boundary (f : Affine d) :
    ∃ a b : Affine d, ∀ x y, sign (f.eval x) ≠ sign (f.eval y) →
      Useful a x y ∨ Useful b x y := by
  obtain ⟨D,hd,h⟩ := clear_test f
  refine ⟨scaled f D, scaled f (-D : ℚ), fun x y hn => ?_⟩
  obtain ⟨u,hu⟩ := h x
  obtain ⟨v,hv⟩ := h y
  rw [sign_clear hd hu, sign_clear hd hv] at hn
  have hdiff : (0 ≤ u ∧ v + 1 ≤ u) ∨ (u ≤ 0 ∧ u + 1 ≤ v) := by
    split_ifs at hn <;> first | contradiction | omega
  simp only [Useful, scaled_eval, neg_mul, hu, hv]
  rcases hdiff with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    have a : (0 : ℚ) ≤ u := by exact_mod_cast h₁
    have b : (v : ℚ) + 1 ≤ u := by exact_mod_cast h₂
    exact ⟨a, by linarith⟩
  · right
    have a : (u : ℚ) ≤ 0 := by exact_mod_cast h₁
    have b : (u : ℚ) + 1 ≤ v := by exact_mod_cast h₂
    constructor <;> linarith

private lemma finite_cover {R : Vec d → Vec d → Prop} {I : Type} [Fintype I]
    (f : I → Affine d)
    (h : ∀ x y z, R x y → Walk R y z → ∃ i, Useful (f i) x z) : DTI R := by
  let e := Fintype.equivFin I
  refine ⟨_, fun j => f (e.symm j), fun x y z a w => ?_⟩
  obtain ⟨i,hi⟩ := h x y z a w
  refine ⟨e i, ?_⟩
  dsimp only
  rw [e.symm_apply_apply]
  exact hi

/-- The finite family consists of the formulas and both orientations
of every test after clearing denominators. -/
theorem pw_dti {R : Vec d → Vec d → Prop} (h : PW R) : DTI R := by
  obtain ⟨k,tests,forms,rank⟩ := h
  choose a b split using fun i => boundary (tests i)
  apply finite_cover (Sum.elim forms (Sum.elim a b))
  intro x y z e w
  by_cases same : cell tests x = cell tests z
  · have hr := rank.paths e w
    unfold scalar at hr
    rw [← same] at hr
    exact ⟨.inl (cell tests x), hr⟩
  · obtain ⟨i,hi⟩ := not_forall.mp (mt funext same)
    rcases split i x z hi with left | right
    · exact ⟨.inr (.inl i), left⟩
    · exact ⟨.inr (.inr i), right⟩

end SLC.Piecewise
