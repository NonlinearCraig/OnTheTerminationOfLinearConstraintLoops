import SLC.Concise.PeriodJordan

/-!
# Lemma 73 with real feasibility systems

The hypotheses on the rational subspace are the two spectral support
properties immediately preceding Lemma 73. For the original slack and
the integer generators, arbitrary tied oscillations are allowed. For
the real generalized eigenvectors, coefficients above the guessed pair
must vanish. The hypotheses do not include an integer approximation, a
dominant asymptotic inequality, or a common time.
-/

namespace SLC.PeriodShift
open Finset RegularSigns

variable {X Y I J : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℝ Y]
  [Fintype I] [Fintype J]

def InSpace (embed : X →+ Y) (U : I → X) (w : Y) : Prop :=
  ∃ a : I → ℝ, w = ∑ i, a i • embed (U i)

variable (T : X →+ X) (A : Y →ₗ[ℝ] Y) (embed : X →+ Y)

/-- The integer and real updates and guard rows are compatible. -/
structure Extends (g : J → X →+ ℝ) (G : J → Y →ₗ[ℝ] ℝ) : Prop where
  update : ∀ x, embed (T x) = A (embed x)
  row : ∀ j x, G j (embed x) = g j x

omit [Fintype J] in
theorem sum_responses {g : J → X →+ ℝ} {G : J → Y →ₗ[ℝ] ℝ}
    (links : Extends T A embed g G) (U : I → X) (a : I → ℝ) (j : J) (t : ℕ) :
    G j (A^[t] (∑ i, a i • embed (U i))) =
      ∑ i, a i * response T (g j) (U i) t := by
  have eq : A^[t] (∑ i, a i • embed (U i)) = ∑ i, a i • embed (power T t (U i)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih,map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul,← links.update]; rfl
  rw [eq,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,links.row]; rfl

theorem sum_witnesses (U : I → X) (roots : Finset ℝ) (w : ℝ → Y)
    (inside : ∀ q ∈ roots, InSpace embed U (w q)) :
    InSpace embed U (∑ q ∈ roots, w q) := by
  classical
  have all (q : ℝ) : ∃ a : I → ℝ, q ∈ roots → w q = ∑ i, a i • embed (U i) := by
    by_cases h : q ∈ roots
    · obtain ⟨a,ha⟩ := inside q h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun p => (h p).elim⟩
  choose a ha using all
  refine ⟨fun i => ∑ q ∈ roots, a q i,?_⟩
  have distribute (i : I) : (∑ q ∈ roots, a q i) • embed (U i) =
      ∑ q ∈ roots, a q i • embed (U i) := by
    let F : ℝ →+ Y := ⟨⟨fun x => x • embed (U i),zero_smul _ _⟩,fun _ _ => add_smul _ _ _⟩
    exact map_sum F (fun q => a q i) roots
  simp only [distribute]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl ha

private theorem iterate_sum (roots : Finset ℝ) (w : ℝ → Y) (t : ℕ) :
    A^[t] (∑ q ∈ roots, w q) = ∑ q ∈ roots, A^[t] (w q) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply',ih,map_sum]

/-- The real feasibility test at one root. The selected vector must
belong to the prescribed rational subspace after scalar extension. -/
def Feasible (G : J → Y →ₗ[ℝ] ℝ) (U : I → X)
    (σ : J → Option (ℝ × ℕ)) (D : ℕ) (q : ℝ) : Prop :=
  ∃ w, InSpace embed U w ∧ chain A q w (D+1) = 0 ∧
    ∀ j k, σ j = some (q,k) → 1 ≤ G j (chain A q w k)

/-- For a row in Z no integer generator affects it at any time.
For a row in E the restriction V rules out terms above the guessed pair. -/
def Spectral (d : ℕ → X) (g : J → X →+ ℝ) (h : J → ℕ → ℝ)
    (G : J → Y →ₗ[ℝ] ℝ) (x : X) (U : I → X) (roots : Finset ℝ) (D : ℕ)
    (σ : J → Option (ℝ × ℕ)) (j : J) : Prop :=
  match σ j with
  | none => (∀ i t, response T (g j) (U i) t = 0) ∧
      ∃ N, ∀ t ≥ N, h j t ≤ g j (orbit T d x t)
  | some (r,k) => r ∈ roots ∧ k ≤ D ∧
      Supported r k (slack T d (g j) (h j) x) ∧
      (∀ i, Supported r k (response T (g j) (U i))) ∧
      ∀ q ∈ roots, ∀ w, InSpace embed U w → chain A q w (D+1) = 0 →
        ∀ l ≤ D, (r < q ∨ (q = r ∧ k < l)) → G j (chain A q w l) = 0

theorem lemma73 (d : ℕ → X) (g : J → X →+ ℝ) (h : J → ℕ → ℝ)
    (G : J → Y →ₗ[ℝ] ℝ) (x : X) (U : I → X) (roots : Finset ℝ) (D : ℕ)
    (σ : J → Option (ℝ × ℕ)) (links : Extends T A embed g G)
    (pos : ∀ q ∈ roots, 0 < q)
    (spec : ∀ j, Spectral T A embed d g h G x U roots D σ j)
    (feas : ∀ q ∈ roots, Feasible A embed G U σ D q) :
    ∃ a : I → ℝ, ∃ K : ℕ, ∀ L : ℕ, K ≤ L → ∃ N, ∀ t ≥ N, ∀ j,
      h j t ≤ g j (orbit T d (x + shift U a L) t) := by
  classical
  have choices (q : ℝ) : ∃ w, q ∈ roots → InSpace embed U w ∧
      chain A q w (D+1) = 0 ∧ ∀ j k, σ j = some (q,k) → 1 ≤ G j (chain A q w k) := by
    by_cases hq : q ∈ roots
    · obtain ⟨w,e⟩ := feas q hq
      exact ⟨w,fun _ => e⟩
    · exact ⟨0,fun z => (hq z).elim⟩
  choose w hw using choices
  obtain ⟨a,ha⟩ := sum_witnesses embed U roots w (fun q hq => (hw q hq).1)
  refine ⟨a,common_shift T d g h x U a (fun j => ?_)⟩
  have sj := spec j
  unfold Spectral at sj
  cases eq : σ j with
  | none =>
    rw [eq] at sj
    obtain ⟨unchanged,N,good⟩ := sj
    exact .inl ⟨unchanged,N,fun t ht => sub_nonneg.mpr (good _ ht)⟩
  | some p =>
    obtain ⟨r,k⟩ := p
    rw [eq] at sj
    obtain ⟨mem,le,base,cols,above⟩ := sj
    have hr := pos r mem
    refine .inr ⟨monomial r k,monomial_nonneg hr k,base.bound hr,
      fun i => (cols i).bound hr,?_⟩
    have dom := real_dominance A (G j) roots w pos (fun q hq => (hw q hq).2.1) mem le
      ((hw r mem).2.2 j k eq) (fun q hq => above q hq _ (hw q hq).1 (hw q hq).2.1)
    have response_eq (t : ℕ) :
        (∑ i, a i * response T (g j) (U i) t) = ∑ q ∈ roots, G j (A^[t] (w q)) := by
      rw [← sum_responses T A embed links,← ha,iterate_sum,map_sum]
    simp only [response_eq]
    exact dom

end SLC.PeriodShift
