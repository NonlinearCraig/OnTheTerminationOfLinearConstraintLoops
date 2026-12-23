import SLC.Concise.PeriodLemma
import SLC.Paper.Transfer
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Integer matrices and rational guard rows in Lemma 73

A rational generating family of V suffices, even if it is redundant.
Clear its denominators once. Each witness of the real systems can then
be expressed in the resulting integral generators. The common time
conclusion is stated with rational guards on an actual integer orbit.
-/

namespace SLC.PeriodShift.Matrices

open Finset Transfer

variable {n : ℕ} {I J : Type}
abbrev Z (n : ℕ) := Fin n → ℤ
abbrev Q (n : ℕ) := Fin n → ℚ
abbrev R (n : ℕ) := Fin n → ℝ

noncomputable def embed : Z n →+ R n where
  toFun x := fun i => x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

def update (T : Fin n → Z n) : Z n →+ Z n where
  toFun x i := ∑ j, T i j * x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add,sum_add_distrib]

noncomputable def realUpdate (T : Fin n → Z n) : R n →ₗ[ℝ] R n where
  toFun x i := ∑ j, (T i j : ℝ) * x j
  map_add' x y := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def guard (G : J → Q n) (j : J) : Z n →+ ℝ :=
  (realRows G j).toAddMonoidHom.comp embed

theorem compatible (T : Fin n → Z n) (G : J → Q n) :
    Extends (update T) (realUpdate T) embed (guard G) (realRows G) := by
  refine ⟨fun x => ?_,fun _ _ => rfl⟩
  funext i
  change ((∑ j, T i j * x j : ℤ) : ℝ) = ∑ j, (T i j : ℝ) * (x j : ℝ)
  simp

theorem guard_eq (G : J → Q n) (j : J) (x : Z n) :
    guard G j x = ((∑ i, G j i * x i : ℚ) : ℝ) := by
  change (∑ i, (G j i : ℝ) * (x i : ℝ)) = _
  simp

variable [Fintype I]

def Span (V : I → Q n) (w : R n) : Prop :=
  ∃ a : I → ℝ, w = ∑ i, a i • up (V i)

/-- Integral generators with exactly the prescribed real span. -/
theorem generators (V : I → Q n) :
    ∃ U : I → Z n, ∀ w, Span V w ↔ InSpace embed U w := by
  let M : Matrix I (Fin n) ℚ := Matrix.of V
  let U : I → Z n := fun i j => M.num i j
  have d : (M.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_ne_zero
  have eq (i : I) : embed (U i) = (M.den : ℝ) • up (V i) := by
    funext j
    have e : (M.num i j : ℚ) = M.den * V i j := by
      rw [mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp
        (M.num_div_den i j).symm |>.symm
    change (M.num i j : ℝ) = (M.den : ℝ) * (V i j : ℝ)
    exact_mod_cast e
  refine ⟨U,fun w => ⟨?_,?_⟩⟩
  · rintro ⟨a,rfl⟩
    refine ⟨fun i => a i / M.den,sum_congr rfl fun i _ => ?_⟩
    rw [eq,smul_smul,div_mul_cancel₀ _ d]
  · rintro ⟨a,rfl⟩
    refine ⟨fun i => a i * M.den,sum_congr rfl fun i _ => ?_⟩
    rw [eq,smul_smul]

theorem generator_mem (U : I → Z n) (i : I) : InSpace embed U (embed (U i)) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0,?_⟩
  simp [ite_smul]

theorem shift_mem (U : I → Z n) (a : I → ℝ) (L : ℕ) :
    InSpace embed U (embed (shift U a L)) := by
  refine ⟨fun i => ((⌊L*a i⌋ : ℤ) : ℝ),?_⟩
  rw [shift,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,Int.cast_smul_eq_zsmul]

variable (T : Fin n → Z n) (d : ℕ → Z n) (G : J → Q n) (h : J → ℕ → ℚ)
    (x : Z n) (V : I → Q n) (roots : Finset ℝ) (D : ℕ) (σ : J → Option (ℝ × ℕ))

/-- Exactly one existential system for each guessed real root. -/
def System (q : ℝ) : Prop :=
  ∃ w, Span V w ∧ chain (realUpdate T) q w (D+1) = 0 ∧
    ∀ j k, σ j = some (q,k) → 1 ≤ realRows G j (chain (realUpdate T) q w k)

/-- Spectral support and the remaining eventually valid guards. -/
def Data (j : J) : Prop :=
  match σ j with
  | none => (∀ b : Z n, Span V (embed b) → ∀ t, response (update T) (guard G j) b t = 0) ∧
      ∃ N, ∀ t ≥ N, h j t ≤ ∑ i, G j i * orbit (update T) d x t i
  | some (r,k) => r ∈ roots ∧ k ≤ D ∧
      Supported r k (slack (update T) d (guard G j) (fun t => h j t) x) ∧
      (∀ b : Z n, Span V (embed b) → Supported r k (response (update T) (guard G j) b)) ∧
      ∀ q ∈ roots, ∀ w, Span V w → chain (realUpdate T) q w (D+1) = 0 →
        ∀ l ≤ D, (r < q ∨ (q = r ∧ k < l)) →
          realRows G j (chain (realUpdate T) q w l) = 0

variable [Fintype J]

theorem integer_shift (pos : ∀ q ∈ roots, 0 < q)
    (spec : ∀ j, Data T d G h x V roots D σ j)
    (real : ∀ q ∈ roots, System T G V D σ q) :
    ∃ b : Z n, Span V (embed b) ∧ ∃ N, ∀ t ≥ N, ∀ j,
      h j t ≤ ∑ i, G j i * orbit (update T) d (x+b) t i := by
  obtain ⟨U,hu⟩ := generators V
  have cols (i : I) : Span V (embed (U i)) := (hu _).mpr (generator_mem U i)
  have good : ∀ j, Spectral (update T) (realUpdate T) embed d
      (guard G) (fun j t => h j t) (realRows G) x U roots D σ j := by
    intro j
    have w := spec j
    unfold Spectral
    unfold Data at w
    cases e : σ j with
    | none =>
      rw [e] at w
      obtain ⟨z,N,ok⟩ := w
      refine ⟨fun i => z _ (cols i),N,fun t ht => ?_⟩
      rw [guard_eq]
      exact Rat.cast_le.mpr (ok t ht)
    | some p =>
      obtain ⟨r,k⟩ := p
      rw [e] at w
      obtain ⟨mem,le,b,c,s⟩ := w
      exact ⟨mem,le,b,fun i => c _ (cols i),fun q hq y hy => s q hq y ((hu _).mpr hy)⟩
  have feas : ∀ q ∈ roots, Feasible (realUpdate T) embed (realRows G) U σ D q := by
    intro q hq
    obtain ⟨w,hw,z,s⟩ := real q hq
    exact ⟨w,(hu _).mp hw,z,s⟩
  obtain ⟨a,K,hK⟩ := lemma73 _ _ _ _ _ _ _ _ _ _ _ _ (compatible T G) pos good feas
  obtain ⟨N,ok⟩ := hK K le_rfl
  refine ⟨shift U a K,(hu _).mpr (shift_mem U a K),N,fun t ht j => ?_⟩
  have y := ok t ht j
  rw [guard_eq] at y
  exact Rat.cast_le.mp y

end SLC.PeriodShift.Matrices
