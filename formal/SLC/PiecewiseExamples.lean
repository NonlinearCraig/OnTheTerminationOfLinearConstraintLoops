import SLC.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.BigOperators

/-!
Integer separations for the piecewise ranking theorem. The shear and flip
arguments work on any affine copy of the respective relation. We use the
same proofs again on invariant slices of their conjunction.
-/

namespace SLC.Piecewise

open SLC.Covers (Sign)
open SLC.Ranking (Affine HasDepth Multiphase)
open SLC.Budgets (Walk)
open Finset

variable {d k : ℕ}

private def coord (i : Fin d) : Affine d := ⟨fun j => if j = i then 1 else 0, 0⟩
private def rev (i : Fin d) : Affine d := ⟨fun j => if j = i then -1 else 0, 1⟩

@[simp] private lemma coord_eval (i : Fin d) (x : Vec d) : (coord i).eval x = (x i : ℚ) := by
  simp [coord, Affine.eval, ite_mul]

@[simp] private lemma rev_eval (i : Fin d) (x : Vec d) : (rev i).eval x = 1 - (x i : ℚ) := by
  simp [rev, Affine.eval, ite_mul, sub_eq_add_neg]

/-! ## Stabilization on the upper right part of the integer plane -/

private lemma dominates {a : ℚ} (ha : 0 < a) (b : ℚ) :
    ∃ M : ℤ, ∀ x : ℤ, M ≤ x → 0 < a * x + b := by
  obtain ⟨M,hM⟩ := exists_int_gt (-b/a)
  refine ⟨M, fun x hx => ?_⟩
  have hh := (div_lt_iff₀ ha).mp (hM.trans_le (Int.cast_le.mpr hx))
  linarith only [hh]

private lemma fixed_sign (a b : ℚ) :
    ∃ s : Sign, ∃ N : ℤ, ∀ x : ℤ, N ≤ x → sign (a * x + b) = s := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨N,hN⟩ := dominates (neg_pos.mpr h) (-b)
    refine ⟨.negative, N, fun x hx => ?_⟩
    exact if_pos (by linarith only [hN x hx])
  · exact ⟨sign b, 0, fun x _ => by simp [h]⟩
  · obtain ⟨N,hN⟩ := dominates h b
    exact ⟨.positive, N, fun x hx => by
      simp [sign, (hN x hx).not_gt, (hN x hx).ne']⟩

private lemma plane_sign (a b c : ℚ) :
    ∃ s : Sign, ∃ M : ℤ, ∀ x : ℤ, M ≤ x → ∃ N : ℤ, ∀ y : ℤ, N ≤ y →
      sign (a*x + b*y + c) = s := by
  rcases lt_trichotomy b 0 with h | h | h
  · refine ⟨.negative, 0, fun x _ => ?_⟩
    obtain ⟨N,hN⟩ := dominates (neg_pos.mpr h) (-(a*x + c))
    exact ⟨N, fun y hy => if_pos (by linarith only [hN y hy])⟩
  · obtain ⟨s,M,hM⟩ := fixed_sign a c
    exact ⟨s,M,fun x hx => ⟨0,fun y _ => by simpa [h] using hM x hx⟩⟩
  · refine ⟨.positive, 0, fun x _ => ?_⟩
    obtain ⟨N,hN⟩ := dominates h (a*x + c)
    refine ⟨N,fun y hy => ?_⟩
    have gt : 0 < a*x + b*y + c := by linarith only [hN y hy]
    simp [sign, gt.not_gt, gt.ne']

private lemma together {P : Fin k → ℤ → Prop}
    (h : ∀ i, ∃ M : ℤ, ∀ t, M ≤ t → P i t) :
    ∃ M : ℤ, ∀ t, M ≤ t → ∀ i, P i t := by
  choose m hm using h
  refine ⟨∑ i, max 0 (m i), fun t ht i => hm i t ?_⟩
  exact (le_max_right 0 _).trans ((single_le_sum
    (f := fun j => max 0 (m j)) (fun _ _ => le_max_left _ _) (mem_univ i)).trans ht)

private def Plane (point : ℤ → ℤ → Vec d) :=
  ∀ f : Affine d, ∃ a b c : ℚ, ∀ x y, f.eval (point x y) = a*x + b*y + c

private lemma one_formula (point : ℤ → ℤ → Vec d) (plane : Plane point)
    (test : Fin k → Affine d) (form : (Fin k → Sign) → Affine d) :
    ∃ a b c : ℚ, ∃ M : ℤ, ∀ x : ℤ, M ≤ x → ∃ N : ℤ, ∀ y : ℤ, N ≤ y →
      scalar test form (point x y) = a*x + b*y + c := by
  have ht (i : Fin k) : ∃ s : Sign, ∃ M : ℤ, ∀ x : ℤ, M ≤ x → ∃ N : ℤ, ∀ y : ℤ, N ≤ y →
      cell test (point x y) i = s := by
    obtain ⟨a,b,c,he⟩ := plane (test i)
    simp only [cell, he]
    exact plane_sign a b c
  choose s hs using ht
  obtain ⟨a,b,c,hf⟩ := plane (form s)
  obtain ⟨M,hM⟩ := together hs
  refine ⟨a,b,c,M,fun x hx => ?_⟩
  obtain ⟨N,hN⟩ := together (hM x hx)
  refine ⟨N,fun y hy => ?_⟩
  rw [scalar, show cell test (point x y) = s from funext (hN y hy), hf]

/-! ## The shear admits two phases and no scalar pieces -/

private lemma high {R : Vec d → Vec d → Prop} {f : Vec d → ℚ} (rank : Ranks R f)
    (point : ℤ → ℤ → Vec d)
    (step : ∀ x y, 0 ≤ y → R (point x y) (point (x-1) (y+x-1)))
    (n : ℕ) (x : ℤ) : ∃ N : ℤ, ∀ y : ℤ, N ≤ y → (n : ℚ) ≤ f (point x y) := by
  induction n generalizing x with
  | zero =>
    exact ⟨0,fun y hy => by simpa using (rank _ _ (step x y hy)).1⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih (x-1)
    refine ⟨max 0 (N-x+1), fun y hy => ?_⟩
    rw [Nat.cast_succ]
    linarith only [(rank _ _ (step x y (by omega))).2, hN (y+x-1) (by omega)]

private lemma shear_obstruction {R : Vec d → Vec d → Prop}
    (point : ℤ → ℤ → Vec d) (plane : Plane point)
    (step : ∀ x y, 0 ≤ y → R (point x y) (point (x-1) (y+x-1))) :
    ¬ PW R := by
  rintro ⟨k,test,form,rank⟩
  obtain ⟨a,b,c,M,hM⟩ := one_formula point plane test form
  have hb : 0 < b := by
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt (a*M+c)
    obtain ⟨N,hN⟩ := hM M le_rfl
    obtain ⟨Y,hY⟩ := high rank point step n M
    let y := max 0 (max N Y)
    have h₁ := hY y (by unfold y; omega)
    rw [hN y (by unfold y; omega)] at h₁
    have h₂ : (0 : ℚ) ≤ (y : ℚ) := by exact_mod_cast (show 0 ≤ y by unfold y; omega)
    linarith only [h₁, hn, mul_nonpos_of_nonpos_of_nonneg h h₂]
  obtain ⟨X,hX⟩ := dominates hb (-a)
  let x := max X M + 1
  obtain ⟨N,hN⟩ := hM x (by unfold x; omega)
  obtain ⟨Y,hY⟩ := hM (x-1) (by unfold x; omega)
  let y := max 0 (max N (Y-x+1))
  have hd := (rank _ _ (step x y (by unfold y; omega))).2
  rw [hN y (by unfold y; omega), hY _ (by unfold y; omega)] at hd
  have hl := hX (x-1) (by unfold x; omega)
  simp only [Int.cast_sub, Int.cast_one, Int.cast_add] at hd hl
  linarith only [hd,hl]

def shear (s t : Vec 2) : Prop :=
  0 ≤ s 1 ∧ t 0 = s 0 - 1 ∧ t 1 = s 1 + s 0 - 1

private lemma shear_phases :
    Multiphase shear (fun i : Fin 2 => (coord i).eval) := by
  intro x y e
  obtain ⟨hy,h₀,h₁⟩ := e
  by_cases hx : 0 ≤ x 0
  · refine ⟨0, ?_, ?_, ?_⟩
    · simpa using hx
    · intro j hj; exact (not_lt_of_ge (Fin.zero_le j) hj).elim
    · intro j hj
      have hj' : j = 0 := le_antisymm hj (Fin.zero_le j)
      simp [hj', h₀]
  · refine ⟨1, by simpa using hy, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 := by
        fin_cases j
        · rfl
        · exact False.elim ((by decide : ¬ (1 : Fin 2) < 1) hj)
      simpa [hj'] using (show x 0 ≤ 0 by omega)
    · intro j _
      have h : (x 0 : ℚ) ≤ 0 := by exact_mod_cast (show x 0 ≤ 0 by omega)
      fin_cases j
      · simp [h₀]
      · change 1 ≤ (coord 1).eval x - (coord 1).eval y
        simp only [coord_eval, h₁, Int.cast_sub, Int.cast_one, Int.cast_add]
        linarith

theorem shear_separates : HasDepth shear ∧ ¬ PW shear := by
  refine ⟨⟨1,coord,shear_phases⟩, shear_obstruction (fun x y => ![x,y]) ?_ ?_⟩
  · intro f
    refine ⟨f.coeff 0, f.coeff 1, f.constant, fun x y => ?_⟩
    simp [Affine.eval, Fin.sum_univ_two, add_comm]
  · exact fun _ _ h => ⟨h,rfl,rfl⟩

/-! ## An integer scalar ranking which no tuple of phases can replace -/

def flip (s t : Vec 1) : Prop := 0 ≤ s 0 ∧ t 0 = 1 - 2 * s 0

private def flipForm (s : Fin 1 → Sign) : Affine 1 :=
  ⟨fun _ => 0, match s 0 with
    | .negative => 0
    | .zero => 2
    | .positive => 1⟩

private lemma flip_value (x : Vec 1) :
    scalar (fun _ : Fin 1 => coord 0) flipForm x =
    if x 0 < 0 then 0 else if x 0 = 0 then 2 else 1 := by
  simp [scalar, flipForm, Affine.eval, cell, sign, coord]
  split_ifs <;> rfl

private lemma flip_obstruction {R : Vec d → Vec d → Prop} (point : ℤ → Vec d)
    (line : ∀ f : Affine d, ∃ a c : ℚ, ∀ u, f.eval (point u) = a*u + c)
    (step : ∀ u, 0 ≤ u → R (point u) (point (1-2*u))) : ¬ HasDepth R := by
  rintro ⟨_,f,hf⟩
  obtain ⟨a,c,h⟩ := line (f 0)
  have d₀ := Ranking.first_drops hf (step 0 le_rfl)
  have d₁ := Ranking.first_drops hf (step 1 (by decide))
  simp only [h, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, Int.cast_one] at d₀ d₁
  linarith only [d₀,d₁]

theorem flip_separates : PW flip ∧ ¬ HasDepth flip := by
  constructor
  · refine ⟨1, fun _ => coord 0, flipForm, fun x y e => ?_⟩
    rw [flip_value, flip_value]
    obtain ⟨hx,hy⟩ := e
    by_cases hn : x 0 = 0
    · norm_num [hy, hn]
    · norm_num [if_neg (show ¬ x 0 < 0 by omega), hn, show y 0 < 0 by omega]
  · apply flip_obstruction (fun u => ![u])
    · intro f
      exact ⟨f.coeff 0,f.constant,fun u => by simp [Affine.eval,add_comm]⟩
    · exact fun _ h => ⟨h,rfl⟩

/-! ## A single conjunction outside both classes -/

/-- Coordinates are d, u, x, y in that order. -/
def combined (s t : Vec 4) : Prop :=
  0 ≤ s 0 ∧ s 0 ≤ 1 ∧ t 0 = s 0 ∧ 0 ≤ s 1 ∧ t 1 = s 0 - 2 * s 1 ∧
  0 ≤ s 3 ∧ t 2 = s 2 - (1 - s 0) ∧ t 3 = s 3 + s 2 - (1 - s 0)

private def xy (x : Vec 4) : Vec 2 := ![x 2,x 3]

private lemma project_step {x y : Vec 4} (e : combined x y) (hd : x 0 = 0) :
    shear (xy x) (xy y) := by
  obtain ⟨_,_,_,_,_,g,u,v⟩ := e
  rw [hd] at u v
  exact ⟨g,by simpa [xy] using u,by simpa [xy] using v⟩

private lemma project_walk {x y : Vec 4} (w : Walk combined x y) (hd : x 0 = 0) :
    Walk shear (xy x) (xy y) := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (project_step e hd) (ih (e.2.2.1.trans hd))

private def four : Fin 4 → Affine 4 := ![coord 2,coord 3,coord 1,rev 1]

private lemma flip_paths {x y z : Vec 4} (e : combined x y) (w : Walk combined y z)
    (hd : x 0 = 1) :
    (0 ≤ x 1 ∧ 1 ≤ x 1 - z 1) ∨ (0 ≤ 1 - x 1 ∧ 1 ≤ (1 - x 1) - (1 - z 1)) := by
  obtain ⟨_,_,he,g,hu,_⟩ := e
  cases w with
  | nil => omega
  | cons e' tail =>
    obtain ⟨_,_,_,g',hu',_⟩ := e'
    cases tail with
    | nil => omega
    | cons e'' _ => have := e''.2.2.2.1; omega

theorem combined_dti : DTI combined := by
  refine ⟨4,four,fun x y z e w => ?_⟩
  rcases (show x 0 = 0 ∨ x 0 = 1 by have := e.1; have := e.2.1; omega) with hd | hd
  · obtain ⟨i,h₀,h₁⟩ := Ranking.covers_paths shear_phases (project_step e hd)
      (project_walk w (e.2.2.1.trans hd))
    have which : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact .inl rfl | exact .inr rfl
    rcases which with rfl | rfl
    · exact ⟨0, by simpa [four,xy] using h₀, by simpa [four,xy] using h₁⟩
    · exact ⟨1, by simpa [four,xy] using h₀, by simpa [four,xy] using h₁⟩
  · rcases flip_paths e w hd with h | h
    · refine ⟨2, ?_⟩
      simp only [four, Matrix.cons_val, coord_eval]
      exact_mod_cast h
    · refine ⟨3, ?_⟩
      simp only [four, Matrix.cons_val, rev_eval]
      exact_mod_cast h

theorem combined_no_pw : ¬ PW combined := by
  apply shear_obstruction (fun x y => ![0,0,x,y])
  · intro f
    refine ⟨f.coeff 2, f.coeff 3, f.constant, fun x y => ?_⟩
    simp [Affine.eval, Fin.sum_univ_four, add_comm]
  · intro x y h
    simp [combined,h]

theorem combined_no_mp : ¬ HasDepth combined := by
  apply flip_obstruction (fun u => ![1,u,0,0])
  · intro f
    refine ⟨f.coeff 1,f.constant + f.coeff 0,fun u => ?_⟩
    simp [Affine.eval, Fin.sum_univ_four]
    ring
  · intro u hu
    simp [combined,hu]

theorem strict_union : DTI combined ∧ ¬ (PW combined ∨ HasDepth combined) :=
  ⟨combined_dti, fun h => h.elim combined_no_pw combined_no_mp⟩



/-! ## The same strict separation over the two fields -/

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def evalK (f : Affine d) (x : Fin d → K) : K :=
  f.constant + ∑ i, (f.coeff i : K) * x i

def cellK (test : Fin k → Affine d) (x : Fin d → K) : Fin k → Sign :=
  fun i =>
    if evalK (test i) x < 0 then .negative
    else if evalK (test i) x = 0 then .zero else .positive

def scalarK (test : Fin k → Affine d) (form : (Fin k → Sign) → Affine d) (x : Fin d → K) : K :=
  evalK (form (cellK test x)) x

def PWField (R : (Fin d → K) → (Fin d → K) → Prop) : Prop :=
  ∃ k : ℕ, ∃ test : Fin k → Affine d, ∃ form : (Fin k → Sign) → Affine d,
    ∀ x y, R x y → 0 ≤ scalarK test form x ∧ 1 ≤ scalarK test form x - scalarK test form y

def MPField (R : (Fin d → K) → (Fin d → K) → Prop) : Prop :=
  ∃ k : ℕ, ∃ f : Fin (k+1) → Affine d, ∀ x y, R x y → ∃ i,
    0 ≤ evalK (f i) x ∧ (∀ j, j < i → evalK (f j) x ≤ 0) ∧
    ∀ j, j ≤ i → 1 ≤ evalK (f j) x - evalK (f j) y

private lemma eval_cast (f : Affine d) (x : Vec d) :
    evalK f (fun i => (x i : K)) = (f.eval x : K) := by
  simp [evalK, Affine.eval]

private lemma scalar_cast (test : Fin k → Affine d) (form : (Fin k → Sign) → Affine d)
    (x : Vec d) :
    scalarK test form (fun i => (x i : K)) = (scalar test form x : K) := by
  have hc : cellK test (fun i => (x i : K)) = cell test x := by
    funext i
    simp [cellK, eval_cast, cell, sign]
  rw [scalarK, hc, eval_cast, scalar]

/-- The integer restriction uses the identical test signs, even at zeros. -/
theorem PWField.restrict {R : (Fin d → K) → (Fin d → K) → Prop} {P : Vec d → Vec d → Prop}
    (h : PWField R) (lift : ∀ x y, P x y → R (fun i => x i) (fun i => y i)) : PW P := by
  obtain ⟨m,test,form,hf⟩ := h
  refine ⟨m,test,form,fun x y e => ?_⟩
  have hr := hf _ _ (lift x y e)
  rw [scalar_cast, scalar_cast] at hr
  exact_mod_cast hr

def shearField (x y : Fin 2 → K) : Prop :=
  0 ≤ x 1 ∧ y 0 = x 0 - 1 ∧ y 1 = x 1 + x 0 - 1

theorem field_shear_separates :
    MPField (shearField (K := K)) ∧ ¬ PWField (shearField (K := K)) := by
  constructor
  · have ev (x : Fin 2 → K) (i : Fin 2) : evalK (coord i) x = x i := by
      fin_cases i <;> simp [evalK, coord]
    refine ⟨1,coord,fun x y e => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := e
    simp only [ev]
    by_cases hx : 0 ≤ x 0
    · refine ⟨0,hx,fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim,fun j hj => ?_⟩
      rw [le_antisymm hj (Fin.zero_le j), h₂]
      linarith
    · refine ⟨1,h₁,?_,?_⟩
      · intro j hj
        fin_cases j
        · exact le_of_not_ge hx
        · exact False.elim ((by decide : ¬ (1 : Fin 2) < 1) hj)
      · intro j _
        have which : j = 0 ∨ j = 1 := by fin_cases j <;> first | exact .inl rfl | exact .inr rfl
        rcases which with rfl | rfl <;> linarith
  · intro h
    apply shear_separates.2
    apply h.restrict
    intro x y e
    dsimp only [shearField]
    unfold shear at e
    exact_mod_cast e

end Field

end SLC.Piecewise
