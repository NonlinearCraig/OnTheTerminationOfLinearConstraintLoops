import SLC.Concise.PeriodicComplete
import SLC.Concise.CyclotomicPeriod
import SLC.Concise.LabelsInput
import SLC.Concise.PromisedInput
import SLC.Branching.Boundary
import SLC.Branching.Phases
import SLC.Branching.Test
import SLC.Paper.DecisionComplexity

/-!
# Complete Branching Theorem 65 and Bounded-Space Periodic Guard Package (Proposition 68)

This module assembles the complete Theorem 65 and Proposition 68 packages:

1. **Proposition 68 (`proposition68_complete`, `labels_guess_polyBounded`)**:
   - Direct bridge between `Labels.Passes P M s d` and the periodic guard system of
     `PeriodicComplete.proposition68_iff`.
   - Canonical rational primary decomposition `ℚ^n = subspaceA T ⊕ subspaceF T`,
     unique `s`-periodic particular solution on `subspaceF T`, residual test
     reduction on `Z`-rows and growing-row necessity on `E`-rows, unconditional
     height bounds (`PeriodicComplete.quotient_periodic_height_bound`) on any
     periodic quotient orbit, shared single-guess finite search (`Branching.Phases.shared`),
     and the cyclotomic specialization (`GuardOrbit.autoChecked_total_of_roots`).
   - Explicit `Polynomial ℕ` bit-width bounds (`labels_guess_polyBounded`) for
     `Labels.inputBits`, `Labels.matrixWidth`, `Labels.boxWidth`, `Labels.offsetWidth`,
     the guessed label `a`, and the binary bit-length of the period `s`.

2. **Theorem 65 One-Successor `PSPACE` Package (`theorem65_one_successor_pspace`)**:
   - Serialized languages `oneSuccessorTermLang` and `fixedMatrixOneSuccessorTermLang M`
     on `Decision.encodePackedRows`.
   - Fixed-dimension, fixed-row-count, fixed-matrix bounded-tape simulation with
     explicit linear bit-length bounds in `(Decision.encodeTapeInstance ⟨s, TM, init⟩).length`.
   - `PSPACEHard` for both `fixedMatrixOneSuccessorTermLang` and `oneSuccessorTermLang`,
     and `PSPACEComplete` for `oneSuccessorTermLang` in `Complexity.CostModel`.

3. **Unified Master Theorem 65 (`theorem65_complete`)**:
   - Packages together in one common dimension `n` and one common reference matrix `M`:
     (a) the two-successor `Π⁰₂`-complete / `Σ⁰₂`-complete family with single-entry variation
         and exact real-fibre segment endpoints; and
     (b) the one-successor `PSPACE`-complete bounded-deviation termination problem together
         with the parameter-free polynomial-space reduction `Labels.periodic_from_input`
         and `labels_guess_polyBounded`.
-/

noncomputable section

namespace SLC.Concise.BranchingComplete

open Filter Finset Matrix Polynomial
open SLC.Labels SLC.Bit SLC.Isolation SLC.CommonMatrix SLC.Coding
open SLC.BoundedGraph SLC.BoundedGraph.Tape
open SLC.Complexity SLC.Complexity.Decision
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight
open SLC.Branching SLC.Branching.Phases SLC.Branching.Successors

/-! ## Section 1: Proposition 68 Bridge and Polynomial Bit-Width Bounds -/

section Proposition68

/-- Periodic forcing sequence obtained by reducing phase indices modulo `s`. -/
def modForcing {n : ℕ} (d : ℕ → Vec n) (s : ℕ) : ℕ → Vec n :=
  fun t => d (t % s)

theorem modForcing_periodic {n : ℕ} (d : ℕ → Vec n) (s : ℕ) (t : ℕ) :
    modForcing d s (t + s) = modForcing d s t := by
  simp [modForcing, Nat.add_mod_right]

/-- Rational matrix guard rows `G_i = A_i + B_i M` corresponding to `Labels.J P M i`. -/
def guardRows {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n) : Fin r → QVec n :=
  fun i j => (P.A i j : ℚ) + ∑ k : Fin n, (P.B i k : ℚ) * (GuardOrbit.mat M k j : ℚ)

/-- Periodic right-hand-side thresholds `g_i(t) = c_i - P.lhs_i(0, d_{t mod s})`. -/
def guardThresholds {n r : ℕ} (P : Rows n r) (d_per : ℕ → Vec n) : Fin r → ℕ → ℚ :=
  fun i t => ((P.rhs i - P.lhs i (0, d_per t) : ℤ) : ℚ)

theorem guardThresholds_periodic {n r : ℕ} (P : Rows n r) (d : ℕ → Vec n)
    (s : ℕ) (j : Fin r) (t : ℕ) :
    guardThresholds P (modForcing d s) j (t + s) = guardThresholds P (modForcing d s) j t := by
  simp [guardThresholds, modForcing_periodic d s t]

theorem update_mat_eq {n : ℕ} (M : Vec n →+ Vec n) (x : Vec n) :
    update (fun i => GuardOrbit.mat M i) x = M x := by
  ext i
  change (∑ j : Fin n, M (Rows.unitVec j) i * x j) = M x i
  rw [Labels.entry M x i]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem guardRows_dot_eq_J {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)
    (i : Fin r) (z : Vec n) :
    guardRows P M i ⬝ᵥ (fun j => (z j : ℚ)) = (Labels.J P M i z : ℚ) := by
  rw [Labels.J_apply, Rows.lhs_eq]
  simp only [guardRows, dotProduct, add_mul, Finset.sum_add_distrib, Int.cast_add,
    Int.cast_sum, Int.cast_mul]
  congr 1
  have hB : ∑ j : Fin n, (∑ k : Fin n, (P.B i k : ℚ) * (GuardOrbit.mat M k j : ℚ)) * (z j : ℚ) =
      ∑ k : Fin n, (P.B i k : ℚ) * (M z k : ℚ) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hent := Labels.entry M z k
    have hq := congrArg (Int.cast : ℤ → ℚ) hent
    simp only [Int.cast_sum, Int.cast_mul] at hq
    rw [hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (GuardOrbit.mat M k j : ℚ) * (z j : ℚ) = (z j : ℚ) * (M (Rows.unitVec j) k : ℚ)
    rw [GuardOrbit.mat, mul_comm]
  exact hB

/-- Direct equivalence between `Labels.Passes P M s d` and existence of an integer initial
state `x` whose `mat M`-orbit satisfies all periodic rational guards `guardRows` / `guardThresholds`
eventually. -/
theorem passes_iff_periodic_guard {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)
    (s : ℕ) (d : ℕ → Vec n) :
    Labels.Passes P M s d ↔
      ∃ x : Vec n, ∃ N, ∀ t ≥ N, ∀ j : Fin r,
        guardThresholds P (modForcing d s) j t ≤
          ∑ i, guardRows P M j i * orbit (update (fun k => GuardOrbit.mat M k)) (modForcing d s) x t i := by
  constructor
  · rintro ⟨z, hrec, N, hg⟩
    have hz_orb : ∀ t, z t = orbit (update (fun k => GuardOrbit.mat M k)) (modForcing d s) (z 0) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [hrec t, orbit, update_mat_eq, ih]
        rfl
    refine ⟨z 0, N, fun t ht j => ?_⟩
    have hgt := hg t ht j
    rw [hz_orb t] at hgt
    have hle : guardThresholds P (modForcing d s) j t ≤
        (Labels.J P M j (orbit (update (fun k => GuardOrbit.mat M k)) (modForcing d s) (z 0) t) : ℚ) := by
      unfold guardThresholds
      exact_mod_cast hgt
    rwa [← guardRows_dot_eq_J P M j] at hle
  · rintro ⟨x, N, hg⟩
    refine ⟨orbit (update (fun k => GuardOrbit.mat M k)) (modForcing d s) x,
      fun t => ?_, N, fun t ht j => ?_⟩
    · rw [orbit, update_mat_eq]
      rfl
    · have hgt := hg t ht j
      change guardThresholds P (modForcing d s) j t ≤
        guardRows P M j ⬝ᵥ (fun i => (orbit (update (fun k => GuardOrbit.mat M k)) (modForcing d s) x t i : ℚ)) at hgt
      rw [guardRows_dot_eq_J P M j] at hgt
      unfold guardThresholds at hgt
      exact_mod_cast hgt

/-- When every complex characteristic root of `mat M` is `0` or a root of unity,
the canonical growing subspace `subspaceF (mat M)` is trivial (`⊥`) and `subspaceA (mat M) = ⊤`. -/
theorem subspaceF_eq_bot_of_roots {n : ℕ} (M : Vec n →+ Vec n)
    (hroots : ∀ z ∈ ((GuardOrbit.mat M).map (Int.castRingHom ℂ)).charpoly.roots,
      z = 0 ∨ ∃ m : ℕ, 0 < m ∧ z ^ m = 1) :
    subspaceF (GuardOrbit.mat M) = ⊥ ∧ subspaceA (GuardOrbit.mat M) = ⊤ := by
  have hpoly : GuardOrbit.Poly M (universalPeriod n) n :=
    poly_of_cyclotomic_roots M hroots
  let castQ : Vec n → QVec n := fun v i => (v i : ℚ)
  have hT_step : ∀ v : Vec n, T_Q (GuardOrbit.mat M) (castQ v) = castQ (GuardOrbit.T M v) := by
    intro v
    ext i
    change (∑ j : Fin n, (GuardOrbit.mat M i j : ℚ) * (v j : ℚ)) = (M v i : ℚ)
    have hent := congrArg (Int.cast : ℤ → ℚ) (Labels.entry M v i)
    simp only [Int.cast_sum, Int.cast_mul] at hent
    rw [hent]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (M (Rows.unitVec j) i : ℚ) * (v j : ℚ) = (v j : ℚ) * (M (Rows.unitVec j) i : ℚ)
    ring
  have hT_pow : ∀ (k : ℕ) (v : Vec n),
      (T_Q (GuardOrbit.mat M) ^ k) (castQ v) = castQ ((GuardOrbit.T M ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, hT_step, pow_succ', Module.End.mul_apply]
  have hsub_pow : ∀ (p k : ℕ) (v : Vec n),
      ((T_Q (GuardOrbit.mat M) ^ p - 1) ^ k) (castQ v) =
        castQ (((GuardOrbit.T M ^ p - 1) ^ k) v) := by
    intro p k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply,
        LinearMap.sub_apply, Module.End.one_apply, LinearMap.sub_apply, Module.End.one_apply,
        hT_pow]
      ext i
      simp [castQ]
  have hMA : M_A (GuardOrbit.mat M) = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x = ∑ j : Fin n, x j • castQ (Rows.unitVec j) := by
      ext i
      simp [castQ, Rows.unitVec, Finset.sum_apply, mul_ite]
    rw [hx, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, M_A, Module.End.mul_apply, hT_pow, hsub_pow]
    have h0 : ((GuardOrbit.T M ^ universalPeriod n - 1) ^ n * GuardOrbit.T M ^ n)
        (Rows.unitVec j) = 0 := by
      rw [hpoly, LinearMap.zero_apply]
    change x j • castQ (((GuardOrbit.T M ^ universalPeriod n - 1) ^ n * GuardOrbit.T M ^ n)
      (Rows.unitVec j)) = 0
    rw [h0]
    ext i
    simp [castQ]
  constructor
  · rw [subspaceF, hMA, LinearMap.range_zero]
  · rw [subspaceA, hMA, LinearMap.ker_zero]

/-- **Proposition 68 Complete Bounded-Space Periodic Guard Package**:
For any `P : Rows n r`, integral matrix `M : Vec n →+ Vec n` (`T := mat M`), period `s > 0`,
and periodic forcing `d_per t = d (t % s)`:
1. Canonical rational primary decomposition `ℚ^n = subspaceA T ⊕ subspaceF T` and unique
   `s`-periodic particular solution `u : ℕ → subspaceF T`.
2. Two-way `proposition68_iff` equivalence for any `T`-invariant subspace `V ≤ subspaceF T`
   and spectral guard assignment `(roots, D, σ)`: quotient closure + existence of a `V`-shift
   satisfying all guards `Z ∪ E` (which implies `Labels.Passes P M s d`) is equivalent to
   `projF T (z_0) - u_0 ∈ V` together with the finite forward-difference residual test
   at period `q = s * universalPeriod n` on `Z`-rows.
3. No-growing-modes specialization (`V = ⊥`, `σ = fun _ => none`): `Labels.Guard` holds
   eventually from `x` with `projF T (z_0) = u_0` iff the forward-difference residual test
   passes on all `r` rows.
4. Growing-row necessity (`growing_row_necessity`): any growing complex spectral term on
   a guard row forces a real eigenvalue `r > 1` with positive leading Jordan coefficient.
5. Unconditional quotient height bound (`quotient_periodic_height_bound`): for ANY period `s > 0`,
   every `s`-periodic quotient orbit in `Q_mod T V` satisfies `2 + ‖ū_t‖ ≤ 2 ^ unconditionalWidth m b s u`.
6. Shared single-guess finite residual search (`Branching.Phases.shared`). -/
theorem proposition68_complete {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Vec n) :
    let T := GuardOrbit.mat M
    let d_per := modForcing d s
    let d_Q : ℕ → QVec n := fun t i => (d_per t i : ℚ)
    let G := guardRows P M
    let g := guardThresholds P d_per
    -- (1) Canonical decomposition and unique periodic solution on ℱ
    IsCompl (subspaceA T) (subspaceF T) ∧
    (∃! u : ℕ → QVec n, (∀ t, u t ∈ subspaceF T) ∧
      Orbit (T_Q T) (fun t => projF T (d_Q t)) u ∧ ∀ t, u (t + s) = u t) ∧
    -- (2) General two-way Proposition 68 equivalence + bridge to `Labels.Passes`
    (∀ {I : Type} [Fintype I] {V : Submodule ℚ (QVec n)},
      V ≤ subspaceF T → (∀ v ∈ V, T_Q T v ∈ V) →
      ∀ (V_gens : I → QVec n), (∀ w : QVec n, w ∈ V ↔ RatSpan V_gens w) →
      ∀ (x : Vec n) (roots : Finset ℝ), (∀ q ∈ roots, 0 < q) → ∀ (D : ℕ)
      (σ : Fin r → Option (ℝ × ℕ)),
      (∀ j, σ j = none → ∀ v ∈ V, G j ⬝ᵥ v = 0) →
      (∀ j r₀ k, σ j = some (r₀, k) → RowSpectral (fun i => T i) d_per G g x V_gens roots D σ j) →
      (∀ r₀ ∈ roots, System (fun i => T i) G V_gens D σ r₀) →
      ∀ {u : ℕ → QVec n}, (∀ t, u t ∈ subspaceF T) →
      Orbit (T_Q T) (fun t => projF T (d_Q t)) u → (∀ t, u (t + s) = u t) →
      ((R_proj T V (castOrbit T d_per x s) = R_proj T V (castOrbit T d_per x 0) ∧
        ∃ b : Vec n, (fun i => (b i : ℚ)) ∈ V ∧
          ∃ N, ∀ t ≥ N, ∀ j : Fin r,
            g j t ≤ ∑ i, G j i * orbit (update (fun i => T i)) d_per (x + b) t i) ↔
        (projF T (castOrbit T d_per x 0) - u 0 ∈ V ∧
          ∀ j : Fin r, σ j = none →
            ∀ b_phase : Fin (s * universalPeriod n),
              0 ≤ last n (phase n b_phase
                (Differences.residual (castOrbit T d_per x) (dotLin (G j)) (g j))))) ∧
      ((projF T (castOrbit T d_per x 0) - u 0 ∈ V ∧
          ∀ j : Fin r, σ j = none →
            ∀ b_phase : Fin (s * universalPeriod n),
              0 ≤ last n (phase n b_phase
                (Differences.residual (castOrbit T d_per x) (dotLin (G j)) (g j)))) →
        Labels.Passes P M s d)) ∧
    -- (3) Zero-growing-mode specialization (`V = ⊥`, all rows in `Z`)
    (∀ (x : Vec n) {u : ℕ → QVec n},
      (∀ t, u t ∈ subspaceF T) →
      Orbit (T_Q T) (fun t => projF T (d_Q t)) u → (∀ t, u (t + s) = u t) →
      ((R_proj T ⊥ (castOrbit T d_per x s) = R_proj T ⊥ (castOrbit T d_per x 0) ∧
        ∃ N, ∀ t ≥ N, ∀ j : Fin r,
          g j t ≤ ∑ i, G j i * orbit (update (fun i => T i)) d_per x t i) ↔
        (projF T (castOrbit T d_per x 0) = u 0 ∧
          ∀ j : Fin r, ∀ b_phase : Fin (s * universalPeriod n),
            0 ≤ last n (phase n b_phase
              (Differences.residual (castOrbit T d_per x) (dotLin (G j)) (g j)))))) ∧
    -- (4) Growing-row necessity
    (∀ {V : Submodule ℚ (QVec n)}, V ≤ subspaceF T → (∀ v ∈ V, T_Q T v ∈ V) →
      ∀ (x b : Vec n) (j : Fin r),
      R_proj T V (castOrbit T d_per x s) = R_proj T V (castOrbit T d_per x 0) →
      (∃ N, ∀ t ≥ N, g j t ≤ G j ⬝ᵥ castOrbit T d_per (x + b) t) →
      ∀ {u : ℕ → QVec n}, (∀ t, u t ∈ subspaceF T) →
      Orbit (T_Q T) (fun t => projF T (d_Q t)) u → (∀ t, u (t + s) = u t) →
      (∃ (μ : ℂ) (k : ℕ), 1 < ‖μ‖ ∧
        SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realRowLinear (fun i => (G j i : ℝ)))
          (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
            (SLC.Spectral.realVec (fun i => ((projF T (castOrbit T d_per x 0) - u 0 +
              (fun m => (b m : ℚ))) i : ℝ)))) μ k ≠ 0) →
      ∃ (r₀ : ℝ) (k : ℕ), 1 < r₀ ∧
        (∃ y : Fin n → ℝ, y ≠ 0 ∧ (T.map (Int.cast : ℤ → ℝ)) *ᵥ y = r₀ • y) ∧
        0 < (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realRowLinear (fun i => (G j i : ℝ)))
          (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
            (SLC.Spectral.realVec (fun i => ((projF T (castOrbit T d_per x 0) - u 0 +
              (fun m => (b m : ℚ))) i : ℝ)))) r₀ k).re ∧
        (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realRowLinear (fun i => (G j i : ℝ)))
          (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
            (SLC.Spectral.realVec (fun i => ((projF T (castOrbit T d_per x 0) - u 0 +
              (fun m => (b m : ℚ))) i : ℝ)))) r₀ k).im = 0) ∧
    -- (5) Unconditional periodic quotient height bound
    (∀ {m b₀ u₀ : ℕ} {V : Submodule ℚ (QVec n)},
      V ≤ subspaceF T → ∀ (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
      (B : Module.Basis (Fin m) ℚ (Q_mod T V)) {d_orb z : ℕ → QVec n},
      Orbit (T_Q T) d_orb z →
      (∀ t, R_proj T V (z (t + s)) = R_proj T V (z t)) →
      (LinearMap.toMatrix B B (D_quot T V hVinv)).den ≤ 2 ^ b₀ →
      (∀ i j, |(LinearMap.toMatrix B B (D_quot T V hVinv)).num i j| ≤ (2 ^ b₀ : ℤ)) →
      (∀ t i, ‖((B.repr (R_proj T V (d_orb t)) i : ℚ) : ℂ)‖ ≤ (2 : ℝ) ^ u₀) →
      ∀ (t : ℕ),
      2 + ‖fun i : Fin m => ((B.repr (R_proj T V (z t)) i : ℚ) : ℂ)‖ ≤
        (2 : ℝ) ^ unconditionalWidth m b₀ s u₀) := by
  intro T d_per d_Q G g
  have hd_per : ∀ t, d_per (t + s) = d_per t := modForcing_periodic d s
  have hd_Q : ∀ t, d_Q (t + s) = d_Q t := by
    intro t; ext i; simp [d_Q, hd_per t]
  have hg_per : ∀ j t, g j (t + s) = g j t := guardThresholds_periodic P d s
  refine ⟨isCompl_A_F T, exists_unique_periodic_on_F T hs d_Q hd_Q, ?_, ?_, ?_, ?_⟩
  · intro I _ V hVF hVinv V_gens hVspan x roots hpos D σ hZ hE_spec hE_sys u hu_mem hu_orb hu_per
    have h68 := proposition68_iff T hVF hVinv V_gens hVspan hs d_per hd_per G g hg_per x
      roots hpos D σ hZ hE_spec hE_sys hu_mem hu_orb hu_per
    refine ⟨h68, fun hrhs => ?_⟩
    obtain ⟨_, b, _, N, hN⟩ := h68.mpr hrhs
    exact (passes_iff_periodic_guard P M s d).mpr ⟨x + b, N, hN⟩
  · intro x u hu_mem hu_orb hu_per
    have hbot_inv : ∀ v ∈ (⊥ : Submodule ℚ (QVec n)), T_Q T v ∈ (⊥ : Submodule ℚ (QVec n)) := by
      intro v hv
      simp only [Submodule.mem_bot] at hv ⊢
      subst hv
      exact map_zero _
    have hbot_span : ∀ w : QVec n, w ∈ (⊥ : Submodule ℚ (QVec n)) ↔ RatSpan (Empty.elim : Empty → QVec n) w := by
      intro w
      simp only [Submodule.mem_bot]
      constructor
      · rintro rfl; exact ⟨Empty.elim, by simp⟩
      · rintro ⟨c, rfl⟩; simp
    have hZ_bot : ∀ j : Fin r, (fun _ : Fin r => (none : Option (ℝ × ℕ))) j = none →
        ∀ v ∈ (⊥ : Submodule ℚ (QVec n)), G j ⬝ᵥ v = 0 := by
      intro j _ v hv
      simp only [Submodule.mem_bot] at hv
      subst hv
      simp
    have h68 := proposition68_iff T (bot_le : (⊥ : Submodule ℚ (QVec n)) ≤ subspaceF T)
      hbot_inv Empty.elim hbot_span hs d_per hd_per G g hg_per x ∅
      (fun _ h => (Finset.notMem_empty _ h).elim) 0 (fun _ => none) hZ_bot
      (fun _ _ _ h => by simp at h) (fun _ h => (Finset.notMem_empty _ h).elim)
      hu_mem hu_orb hu_per
    have hsub_eq : (projF T (castOrbit T d_per x 0) - u 0 ∈ (⊥ : Submodule ℚ (QVec n))) ↔
        projF T (castOrbit T d_per x 0) = u 0 := by
      rw [Submodule.mem_bot, sub_eq_zero]
    have hex_eq : (∃ b : Vec n, (fun i => (b i : ℚ)) ∈ (⊥ : Submodule ℚ (QVec n)) ∧
        ∃ N, ∀ t ≥ N, ∀ j : Fin r,
          g j t ≤ ∑ i, G j i * orbit (update (fun i => T i)) d_per (x + b) t i) ↔
        ∃ N, ∀ t ≥ N, ∀ j : Fin r,
          g j t ≤ ∑ i, G j i * orbit (update (fun i => T i)) d_per x t i := by
      constructor
      · rintro ⟨b, hb, N, hN⟩
        have hb0 : b = 0 := by
          ext i
          rw [Submodule.mem_bot] at hb
          have hbi : (b i : ℚ) = 0 := congrFun hb i
          exact Int.cast_eq_zero.mp hbi
        subst hb0
        exact ⟨N, fun t ht j => by simpa using hN t ht j⟩
      · rintro ⟨N, hN⟩
        refine ⟨0, ?_, N, fun t ht j => by simpa using hN t ht j⟩
        rw [Submodule.mem_bot]
        ext i; simp
    rw [hex_eq, hsub_eq] at h68
    simpa only [forall_true_left] using h68
  · intro V hVF hVinv x b j hclose hguard u hu_mem hu_orb hu_per hgrow
    exact growing_row_necessity T hVF hVinv hs d_per hd_per x b (G j) (g j) (hg_per j)
      hclose hguard hu_mem hu_orb hu_per hgrow
  · intro m b₀ u₀ V hVF hVinv B d_orb z hz hper hb_den hb_num hu_bd t
    exact quotient_periodic_height_bound T hVF hVinv B hs hz hper hb_den hb_num hu_bd t

/-- Explicit `Polynomial ℕ` bound for `Labels.inputBits P` in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def inputBitsPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X + 1) + Polynomial.C 2 * Polynomial.X * Polynomial.X * (Polynomial.X + 1)

/-- Explicit `Polynomial ℕ` bound for `IntegerHull.Box.rayExponent n b`. -/
noncomputable def rayExponentPoly (pn pb : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C 1 + (Polynomial.C 4 * pn + Polynomial.C 1) + pb) *
    (Polynomial.C 4 * pn + Polynomial.C 1)

/-- Explicit `Polynomial ℕ` bound for `IntegerHull.Box.edgeBits n b ρ`. -/
noncomputable def edgeBitsPoly (pn pb prho : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C 4 * pn + Polynomial.C 1) + prho + rayExponentPoly pn pb

/-- Explicit `Polynomial ℕ` bound for `Labels.matrixWidth P`. -/
noncomputable def matrixWidthPoly : Polynomial ℕ :=
  edgeBitsPoly Polynomial.X (rayExponentPoly Polynomial.X inputBitsPoly)
    ((rayExponentPoly Polynomial.X inputBitsPoly + Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) +
      Polynomial.C 1)

/-- Explicit `Polynomial ℕ` bound for `Labels.boxWidth P`. -/
noncomputable def boxWidthPoly : Polynomial ℕ :=
  edgeBitsPoly Polynomial.X inputBitsPoly Polynomial.X +
    (Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X + inputBitsPoly + matrixWidthPoly + Polynomial.C 2) +
        Polynomial.C 1)

/-- Explicit `Polynomial ℕ` bound for `Labels.offsetWidth P`. -/
noncomputable def offsetWidthPoly : Polynomial ℕ :=
  edgeBitsPoly Polynomial.X inputBitsPoly Polynomial.X + matrixWidthPoly + Polynomial.X + Polynomial.C 1

/-- Explicit `Polynomial ℕ` bound for the label bit-width `Labels.labelBits a`. -/
noncomputable def labelGuessPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X * (boxWidthPoly + Polynomial.C 1))

/-- Explicit `Polynomial ℕ` bound for the binary bit-length `(encodeNat s).length` of the guessed period `s`. -/
noncomputable def periodBitsPoly : Polynomial ℕ :=
  (boxWidthPoly + Polynomial.C 2) * Polynomial.X * Polynomial.X + Polynomial.C 1

private theorem eval_rayExponentPoly {pn pb : Polynomial ℕ} (n b L : ℕ)
    (hn : n ≤ pn.eval L) (hb : b ≤ pb.eval L) :
    IntegerHull.Box.rayExponent n b ≤ (rayExponentPoly pn pb).eval L := by
  simp only [IntegerHull.Box.rayExponent, rayExponentPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 4 hn) le_rfl)) hb)
    (Nat.add_le_add (Nat.mul_le_mul_left 4 hn) le_rfl)

private theorem eval_edgeBitsPoly {pn pb prho : Polynomial ℕ} (n b ρ L : ℕ)
    (hn : n ≤ pn.eval L) (hb : b ≤ pb.eval L) (hr : ρ ≤ prho.eval L) :
    IntegerHull.Box.edgeBits n b ρ ≤ (edgeBitsPoly pn pb prho).eval L := by
  simp only [IntegerHull.Box.edgeBits, edgeBitsPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hn) le_rfl) hr)
    (eval_rayExponentPoly n b L hn hb)

/-- All intermediate bit-widths in `LabelsInput` and the guessed `(a, s)` of `Labels.check`
have explicit `Polynomial ℕ` upper bounds in `(Decision.encodePackedRows ⟨n, r, P⟩).length`. -/
theorem labels_guess_polyBounded {n r : ℕ} (P : Rows n r) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    Labels.inputBits P ≤ inputBitsPoly.eval L ∧
    Labels.matrixWidth P ≤ matrixWidthPoly.eval L ∧
    Labels.boxWidth P ≤ boxWidthPoly.eval L ∧
    Labels.offsetWidth P ≤ offsetWidthPoly.eval L ∧
    ∀ {a : Label n r} {s : ℕ},
      Labels.check (2 ^ Labels.boxWidth P) (Labels.data P) a s = true →
        Labels.labelBits a ≤ n * (r * (Labels.boxWidth P + 1)) ∧
        Labels.labelBits a ≤ labelGuessPoly.eval L ∧
        0 < s ∧ s ≤ 2 ^ ((Labels.boxWidth P + 2) * r * n) ∧
        (Decision.encodeNat s).length ≤ periodBitsPoly.eval L := by
  intro L
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn : n ≤ L := hconv.1
  have hr : r ≤ L := hconv.2.1
  have hH : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  have hlog_le : ∀ {z : ℤ}, z.natAbs ≤ 2 ^ L → z.natAbs.log2 + 1 ≤ L + 1 := fun hz =>
    Nat.add_le_add_right (Decision.log2_le_of_le_two_pow hz) 1
  have h_in : Labels.inputBits P ≤ inputBitsPoly.eval L := by
    have hrhs : labelBits (fun i (_ : Fin 1) => P.rhs i) ≤ L * (L + 1) := by
      calc labelBits (fun i (_ : Fin 1) => P.rhs i)
          = ∑ i : Fin r, ∑ _ : Fin 1, ((P.rhs i).natAbs.log2 + 1) := rfl
        _ ≤ ∑ _i : Fin r, ∑ _j : Fin 1, (L + 1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun _ _ => hlog_le (hH i).1
        _ = r * (L + 1) := by simp
        _ ≤ L * (L + 1) := Nat.mul_le_mul_right _ hr
    have hA : labelBits P.A ≤ L * L * (L + 1) := by
      calc labelBits P.A
          = ∑ i : Fin r, ∑ j : Fin n, ((P.A i j).natAbs.log2 + 1) := rfl
        _ ≤ ∑ _i : Fin r, ∑ _j : Fin n, (L + 1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlog_le ((hH i).2.1 j)
        _ = r * (n * (L + 1)) := by simp
        _ ≤ L * (L * (L + 1)) := Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hn)
        _ = L * L * (L + 1) := by ring
    have hB : labelBits P.B ≤ L * L * (L + 1) := by
      calc labelBits P.B
          = ∑ i : Fin r, ∑ j : Fin n, ((P.B i j).natAbs.log2 + 1) := rfl
        _ ≤ ∑ _i : Fin r, ∑ _j : Fin n, (L + 1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlog_le ((hH i).2.2 j)
        _ = r * (n * (L + 1)) := by simp
        _ ≤ L * (L * (L + 1)) := Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hn)
        _ = L * L * (L + 1) := by ring
    have hsum : Labels.inputBits P ≤ L * (L + 1) + 2 * L * L * (L + 1) := by
      unfold Labels.inputBits
      calc labelBits (fun i (_ : Fin 1) => P.rhs i) + labelBits P.A + labelBits P.B
          ≤ L * (L + 1) + L * L * (L + 1) + L * L * (L + 1) :=
            Nat.add_le_add (Nat.add_le_add hrhs hA) hB
        _ = L * (L + 1) + 2 * L * L * (L + 1) := by ring
    refine hsum.trans ?_
    simp only [inputBitsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  have hX : n ≤ Polynomial.X.eval L := by simpa using hn
  have hXr : r ≤ Polynomial.X.eval L := by simpa using hr
  have h_ray : IntegerHull.Box.rayExponent n (Labels.inputBits P) ≤
      (rayExponentPoly Polynomial.X inputBitsPoly).eval L :=
    eval_rayExponentPoly n (Labels.inputBits P) L hX h_in
  have h_mat : Labels.matrixWidth P ≤ matrixWidthPoly.eval L := by
    unfold Labels.matrixWidth Labels.matrixBits SLC.Branching.Short.bits
    refine eval_edgeBitsPoly n (IntegerHull.Box.rayExponent n (Labels.inputBits P)) _ L hX h_ray ?_
    unfold SLC.Branching.Short.widths
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right h_ray 2) (Nat.add_le_add_right hn 1)) 1
  have h_edge : IntegerHull.Box.edgeBits n (Labels.inputBits P) r ≤
      (edgeBitsPoly Polynomial.X inputBitsPoly Polynomial.X).eval L :=
    eval_edgeBitsPoly n (Labels.inputBits P) r L hX h_in hXr
  have h_box : Labels.boxWidth P ≤ boxWidthPoly.eval L := by
    unfold Labels.boxWidth Labels.radiusBits Labels.width Labels.growth boxWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine Nat.add_le_add h_edge ?_
    refine Nat.mul_le_mul (Nat.add_le_add_right hn 1) ?_
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) 1
    omega
  have h_off : Labels.offsetWidth P ≤ offsetWidthPoly.eval L := by
    unfold Labels.offsetWidth offsetWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  refine ⟨h_in, h_mat, h_box, h_off, fun {a s} hok => ?_⟩
  obtain ⟨hlab, hspos, hslen⟩ := Labels.guess_small P hok
  have hlab_poly : Labels.labelBits a ≤ labelGuessPoly.eval L := by
    refine hlab.trans ?_
    simp only [labelGuessPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.mul_le_mul hn (Nat.mul_le_mul hr (Nat.add_le_add_right h_box 1))
  have hs_len : (Decision.encodeNat s).length ≤ periodBitsPoly.eval L := by
    refine (Decision.length_encodeNat_le_of_le hslen).trans ?_
    simp only [periodBitsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right h_box 2) hr) hn) 1
  exact ⟨hlab, hlab_poly, hspos, hslen, hs_len⟩

/-- **Proposition 68 Shared-Candidate Residual Search and Cyclotomic Specialization**:
Combines `Branching.Phases.shared` (guessing one `b`-bit candidate vector across all phases)
with the cyclotomic period bound `universalPeriod_le_two_pow`, `subspaceF_eq_bot_of_roots`,
and parameter-free termination checking `GuardOrbit.autoChecked_total_of_roots`. -/
theorem proposition68_phases_and_cyclotomic :
    (∀ {n d q b : ℕ} {I J : Type} [Fintype I] [Fintype J]
      (a : Branching.Phases.Index I J q d → Vec n)
      (c : Branching.Phases.Index I J q d → ℤ)
      (F : Vec n → I → Seq),
      0 < q →
      (∀ i j, (a i j).natAbs ≤ 2 ^ b) →
      (∀ i, (c i).natAbs ≤ 2 ^ b) →
      Branching.Phases.Cleared a c F →
      (∀ z i (t : Fin q), Differences.Degree d (Differences.phase d t (F z i))) →
      (Branching.Phases.search a c F b = true ↔
        ∃ z, Branching.Phases.Equations a c z ∧ ∃ N, ∀ t ≥ N, ∀ i, 0 ≤ F z i t)) ∧
    (∀ {n r : ℕ} (P : Rows n r),
      let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
      universalPeriod n ≤ 2 ^ ((2 * n ^ 2 + 1) ^ 2) ∧
      (Decision.encodeNat (universalPeriod n)).length ≤ (2 * L ^ 2 + 1) ^ 2 + 1) ∧
    (∀ {n r : ℕ} (P : Rows n r),
      Labels.Functional P →
      (∃ M, Labels.RealDeviation P M) →
      (∀ z ∈ ((GuardOrbit.mat (Labels.chosen P)).map (Int.castRingHom ℂ)).charpoly.roots,
        z = 0 ∨ ∃ m : ℕ, 0 < m ∧ z ^ m = 1) →
      subspaceF (GuardOrbit.mat (Labels.chosen P)) = ⊥ ∧
      subspaceA (GuardOrbit.mat (Labels.chosen P)) = ⊤ ∧
      ∃ answer, GuardOrbit.autoChecked P = some answer ∧
        (answer = true ↔ ¬ Nontermination P.Step)) := by
  refine ⟨fun a c F hq ha hc hcl hdeg => Branching.Phases.shared a c F hq ha hc hcl hdeg,
    fun {n r} P => ?_, fun {n r} P hf hdev hroots => ?_⟩
  · have hn := (Decision.encodePackedRows_converse_bounds P).1
    have hup := universalPeriod_le_two_pow n
    have hlen : (Decision.encodeNat (universalPeriod n)).length ≤ (2 * n ^ 2 + 1) ^ 2 + 1 :=
      Decision.length_encodeNat_le_of_le hup
    have hmon : (2 * n ^ 2 + 1) ^ 2 + 1 ≤
        (2 * (Decision.encodePackedRows ⟨n, r, P⟩).length ^ 2 + 1) ^ 2 + 1 := by
      have hsq : n ^ 2 ≤ (Decision.encodePackedRows ⟨n, r, P⟩).length ^ 2 :=
        Nat.pow_le_pow_left hn 2
      nlinarith
    exact ⟨hup, hlen.trans hmon⟩
  · obtain ⟨hF, hA⟩ := subspaceF_eq_bot_of_roots (Labels.chosen P) hroots
    exact ⟨hF, hA, GuardOrbit.autoChecked_total_of_roots P hf hdev hroots⟩

end Proposition68

/-! ## Section 2: One-Successor PSPACE-Hardness and PSPACE-Completeness -/

section OneSuccessorPSPACE

/-- Serialized 1-successor bounded-deviation termination language on `Decision.encodePackedRows`. -/
def oneSuccessorTermLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    Decision.decodePackedRows w = some ⟨n, r, P⟩ ∧
    Labels.Functional P ∧
    (∃ M : Vec n →+ Vec n, Labels.RealDeviation P M) ∧
    ¬ Nontermination P.Step

/-- Fixed-dimension, fixed-row-count, fixed-matrix sublanguage of `oneSuccessorTermLang`. -/
def fixedMatrixOneSuccessorTermLang {n t : ℕ} (M : Fin n → Vec n) : Lang :=
  fun w => ∃ R : Rows n t,
    w = Decision.encodePackedRows ⟨n, t, R⟩ ∧
    Branching.Successors.check R 2 = false ∧
    (∃ C : ℝ, 0 ≤ C ∧ Bit.CloseTo M C (Isolation.FE R)) ∧
    ¬ Nontermination R.Step

theorem realDeviation_of_closeTo {n r : ℕ} {P : Rows n r} {M : Fin n → Vec n} {C : ℝ}
    (h : Bit.CloseTo M C (Isolation.FE P)) :
    ∃ M_hom : Vec n →+ Vec n, Labels.RealDeviation P M_hom := by
  let M_hom : Vec n →+ Vec n :=
    { toFun := fun x i => ∑ j : Fin n, M i j * x j
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp [mul_add, Finset.sum_add_distrib] }
  refine ⟨M_hom, C, fun x y hxy i => ?_⟩
  have hM_unit : ∀ j : Fin n, M_hom (Rows.unitVec j) i = M i j := by
    intro j
    simp [M_hom, Rows.unitVec, mul_ite]
  simpa only [Bit.action, hM_unit] using h x y hxy i

theorem closeTo_of_realDeviation {n r : ℕ} {P : Rows n r} {M_hom : Vec n →+ Vec n}
    (h : Labels.RealDeviation P M_hom) :
    ∃ (M : Fin n → Vec n) (C : ℝ), 0 ≤ C ∧ Bit.CloseTo M C (Isolation.FE P) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun i j => M_hom (Rows.unitVec j) i, max C 0, le_max_right C 0, fun x y hxy i => ?_⟩
  exact (hC x y hxy i).trans (le_max_left C 0)

theorem fixedMatrix_subset_oneSuccessorTermLang {n t : ℕ} (M : Fin n → Vec n) :
    ∀ w, fixedMatrixOneSuccessorTermLang (n := n) (t := t) M w → oneSuccessorTermLang w := by
  rintro w ⟨R, rfl, hchk, ⟨C, _, hclose⟩, hterm⟩
  exact ⟨n, t, R, Decision.decodePackedRows_encodePackedRows n t R,
    (Branching.Successors.functional R).mp hchk, realDeviation_of_closeTo hclose, hterm⟩

/-- Fixed dimension `n₀` from `SLC.Bit.two_successors`, independent of `Q`, `b`, `TM`, `s`, `init`. -/
noncomputable def commonN0 : ℕ :=
  Classical.choose Bit.two_successors + 1

/-- Fixed 2-successor base row count from `SLC.Bit.two_successors`. -/
noncomputable def commonR0 : ℕ :=
  Classical.choose (Classical.choose_spec Bit.two_successors) + 1

private noncomputable def commonBitSpec :
    { P : ℕ → Rows commonN0 commonR0 //
      ∃ (M : Fin commonN0 → Vec commonN0) (C : ℝ) (i : Fin commonN0),
        Family.Matrices P ∧ 0 ≤ C ∧
        (∀ p, CloseTo M C (FE (P p)) ∧ Segment (FE (P p)) i ∧ Binary (P p) ∧ Free (P p) i) ∧
        Family.SigmaComplete (fun p => Nontermination (P p).Step) ∧
        Family.PiComplete (fun p => ¬ Nontermination (P p).Step) } :=
  Classical.indefiniteDescription _ (Classical.choose_spec (Classical.choose_spec Bit.two_successors))

private noncomputable def commonM0 : Fin commonN0 → Vec commonN0 :=
  Classical.choose commonBitSpec.2

private noncomputable def commonP0 : ℕ → Rows commonN0 commonR0 :=
  commonBitSpec.1

private noncomputable def commonI0 : Fin commonN0 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec commonBitSpec.2))

private theorem common_bit_two :
    ∃ C : ℝ, Family.Matrices commonP0 ∧ 0 ≤ C ∧
      (∀ p, CloseTo commonM0 C (FE (commonP0 p)) ∧ Segment (FE (commonP0 p)) commonI0 ∧
        Binary (commonP0 p) ∧ Free (commonP0 p) commonI0) ∧
      Family.SigmaComplete (fun p => Nontermination (commonP0 p).Step) ∧
      Family.PiComplete (fun p => ¬ Nontermination (commonP0 p).Step) := by
  have h1 := Classical.choose_spec commonBitSpec.2
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  exact ⟨Classical.choose h1, h3⟩

/-- Common dimension `n` for both the 2-successor and 1-successor families of `(Q, b)`. -/
noncomputable def commonN (Q b : ℕ) : ℕ :=
  commonN0 + Fintype.card (BoundedGraph.Tape.Col Q b)

/-- Common 2-successor row count `r` for `(Q, b)`. -/
noncomputable def commonR (Q b : ℕ) : ℕ :=
  commonR0 +
    ((Fintype.card (BoundedGraph.Tape.Col Q b) + Fintype.card (BoundedGraph.Tape.Col Q b)) +
     (Fintype.card (BoundedGraph.Tape.Col Q b) + Fintype.card (BoundedGraph.Tape.Col Q b)))

/-- Common 1-successor row count `t` for `(Q, b)`. -/
noncomputable def commonT (Q b : ℕ) : ℕ :=
  ((commonN0 + commonN0) + (commonN0 + commonN0)) + Fintype.card (BoundedGraph.Tape.Row Q b)

/-- Common integral reference matrix `M : Fin (commonN Q b) → Vec (commonN Q b)` shared by both
the 2-successor family and the 1-successor bounded-tape simulation for `(Q, b)`. -/
noncomputable def commonM (Q b : ℕ) : Fin (commonN Q b) → Vec (commonN Q b) :=
  Separations.Sync.diag commonM0 (0 : Fin (Fintype.card (BoundedGraph.Tape.Col Q b)) →
    Vec (Fintype.card (BoundedGraph.Tape.Col Q b)))

/-- Common 2-successor 1-parameter family `P : ℕ → Rows (commonN Q b) (commonR Q b)`. -/
noncomputable def commonTwoFamily (Q b : ℕ) (p : ℕ) : Rows (commonN Q b) (commonR Q b) :=
  join (commonP0 p) (pad (Fintype.card (BoundedGraph.Tape.Col Q b)))

/-- Common segment-bit coordinate `i : Fin (commonN Q b)` for `commonTwoFamily Q b`. -/
noncomputable def commonTwoBit (Q b : ℕ) : Fin (commonN Q b) :=
  Fin.castAdd (Fintype.card (BoundedGraph.Tape.Col Q b)) commonI0

/-- Common 1-successor compiled bounded-tape loop `R : Rows (commonN Q b) (commonT Q b)`. -/
noncomputable def commonOneCompile {Q b s : ℕ} (TM : BoundedGraph.Tape.Machine Q b)
    (init : BoundedGraph.Tape.Config Q b s) : Rows (commonN Q b) (commonT Q b) :=
  join (pad commonN0) (Decision.tapeCompiledLoop TM init)

theorem commonTwoFamily_two (Q b : ℕ) :
    CommonMatrix.Two (commonM Q b) (commonTwoFamily Q b) (commonTwoBit Q b) := by
  let D := Fintype.card (BoundedGraph.Tape.Col Q b)
  obtain ⟨C, hmat, hc, all, ns, ts⟩ := common_bit_two
  have eq : (fun p => Nontermination (commonTwoFamily Q b p).Step) =
      (fun p => Nontermination (commonP0 p).Step) := by
    funext p
    exact propext ((runs _ _).trans (and_iff_left (padding_runs D)))
  have neq : (fun p => ¬ Nontermination (commonTwoFamily Q b p).Step) =
      (fun p => ¬ Nontermination (commonP0 p).Step) :=
    congrArg (fun f : ℕ → Prop => fun p => ¬ f p) eq
  refine ⟨single_left hmat _, ⟨C, hc, ?_⟩, eq.symm ▸ ns, neq.symm ▸ ts⟩
  intro p
  obtain ⟨dev, seg, _, fr⟩ := all p
  have sl := segment (commonP0 p) commonI0 seg D
  exact ⟨close _ _ dev (close_pad (0 : Fin D → Vec D) hc), sl, binary_of_segment sl,
    free_left _ _ _ fr⟩

/-- Properties and linear bit-length bound for `commonOneCompile TM init` in the common
dimension `commonN Q b`, common row count `commonT Q b`, and common matrix `commonM Q b`. -/
theorem commonOneCompile_spec {Q b s : ℕ} (TM : BoundedGraph.Tape.Machine Q b)
    (init : BoundedGraph.Tape.Config Q b s) :
    let R := commonOneCompile TM init
    CommonMatrix.One (commonM Q b) R (Reset.Accepts (Next TM) (End TM) init) ∧
    Branching.Successors.check R 2 = false ∧
    Labels.Functional R ∧
    (∃ C : ℝ, 0 ≤ C ∧ Bit.CloseTo (commonM Q b) C (Isolation.FE R)) ∧
    (∃ M_hom : Vec (commonN Q b) →+ Vec (commonN Q b), Labels.RealDeviation R M_hom) ∧
    Isolation.Height R (4 * relax Q b s) ∧
    4 * relax Q b s < (2 : ℤ) ^ coeffBits Q b s ∧
    (¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Nontermination R.Step) ∧
    (¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Coding.NT R.toInput) ∧
    (Decision.encodePackedRows ⟨commonN Q b, commonT Q b, R⟩).length ≤
      (commonT Q b * (12 * commonN Q b + 4) * (2 * Q + b + 4) * 2 + 4) *
        (Decision.encodeTapeInstance ⟨s, TM, init⟩).length +
      Decision.packedRowsSizePoly.eval
        (max (commonN Q b) (commonT Q b) + (8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 1)) := by
  intro R
  let σ := Fintype.equivFin (BoundedGraph.Tape.Col Q b)
  let τ := Fintype.equivFin (BoundedGraph.Tape.Row Q b)
  let R_tape := Decision.tapeCompiledLoop TM init
  have hspec := Decision.tapeCompiledLoop_spec TM init
  have hb : 0 < b := Nat.zero_lt_of_lt init.1.2.1.isLt
  have hdet_tape : Isolation.Deterministic R_tape := hspec.2.2.1
  have hB_r : Isolation.Bounded ℝ R_tape := hspec.2.1
  have hht_tape : Isolation.Height R_tape (4 * relax Q b s) :=
    BoundedGraph.Tape.height TM init σ τ
  have hcb : 4 * relax Q b s < (2 : ℤ) ^ coeffBits Q b s :=
    BoundedGraph.Tape.coefficient_bits Q s hb
  have hc_pos : 1 ≤ 4 * relax Q b s := by
    have u := big_enough Q b s
    have v := init.1.1.isLt
    unfold Tape.radius at u
    omega
  have hacc_tape : Reset.Accepts (Next TM) (End TM) init ↔ Nontermination R_tape.Step :=
    (BoundedGraph.Tape.simulation TM init).1.trans (BoundedGraph.Tape.nt_iff TM init σ τ).symm
  have hacc : Reset.Accepts (Next TM) (End TM) init ↔ Nontermination R.Step :=
    hacc_tape.trans ((runs (pad commonN0) R_tape).trans (and_iff_right (padding_runs commonN0))).symm
  have hdet : Isolation.Deterministic R := determined R_tape hdet_tape
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ Bit.CloseTo (commonM Q b) C (Isolation.FE R) :=
    bounded commonM0 R_tape hB_r
  have hone : CommonMatrix.One (commonM Q b) R (Reset.Accepts (Next TM) (End TM) init) :=
    ⟨hdet, hbd, hacc⟩
  have hchk : Branching.Successors.check R 2 = false :=
    (Branching.Successors.functional R).mpr (fun {x y z} => hdet x y z)
  have hfunc : Labels.Functional R := (Branching.Successors.functional R).mp hchk
  have hreal : ∃ M_hom : Vec (commonN Q b) →+ Vec (commonN Q b), Labels.RealDeviation R M_hom :=
    realDeviation_of_closeTo hbd.choose_spec.2
  have hht : Isolation.Height R (4 * relax Q b s) :=
    join_height (pad_height commonN0 hc_pos) hht_tape (by omega)
  have hrej : ¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Nontermination R.Step :=
    not_congr hacc
  have hnt : ¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Coding.NT R.toInput :=
    not_congr (hacc.trans (Rows.decode_nt _).symm)
  have hentry_lt : ∀ z : ℤ, |z| ≤ 4 * relax Q b s → z.natAbs < 2 ^ coeffBits Q b s := by
    intro z hz
    have hlt : |z| < (2 : ℤ) ^ coeffBits Q b s := hz.trans_lt hcb
    have hnat : (z.natAbs : ℤ) < ((2 ^ coeffBits Q b s : ℕ) : ℤ) := by simpa using hlt
    exact_mod_cast hnat
  have hA : ∀ i j, (R.A i j).natAbs < 2 ^ coeffBits Q b s :=
    fun i j => hentry_lt _ ((hht i).2 j).1
  have hB : ∀ i j, (R.B i j).natAbs < 2 ^ coeffBits Q b s :=
    fun i j => hentry_lt _ ((hht i).2 j).2
  have hc : ∀ i, (R.rhs i).natAbs < 2 ^ coeffBits Q b s :=
    fun i => hentry_lt _ (hht i).1
  let d := commonN Q b
  let t := commonT Q b
  let cbits := coeffBits Q b s
  have hrowCap : ∀ row ∈ List.ofFn (fun i : Fin t => (R.A i, R.B i, R.rhs i)),
      (Decision.encodeRow d row.1 row.2.1 row.2.2).length ≤
        3 * d * (2 * cbits + 6) + 2 * cbits + 8 := by
    intro row hrow
    rw [List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    exact Decision.length_encodeRow_le (hA i) (hB i) (hc i)
  have hlist_len := Decision.length_encodeList_le hrowCap
  rw [List.length_ofFn] at hlist_len
  have hlen_raw : (Decision.encodePackedRows ⟨d, t, R⟩).length ≤
      2 * d + 2 + (2 * t + 2 + t * (2 * (3 * d * (2 * cbits + 6) + 2 * cbits + 8) + 2)) := by
    have h_enc : (Decision.encodePackedRows ⟨d, t, R⟩).length =
        2 * d + 2 + (2 * t + 2 + (Decision.encodeList
          (fun row : (Fin d → ℤ) × (Fin d → ℤ) × ℤ => Decision.encodeRow d row.1 row.2.1 row.2.2)
          (List.ofFn fun i : Fin t => (R.A i, R.B i, R.rhs i))).length) := by
      unfold Decision.encodePackedRows
      simp only [length_pair, length_unary]
    rw [h_enc]
    exact Nat.add_le_add_left (Nat.add_le_add_left hlist_len _) _
  let cbits0 := 8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 1
  have hcb_split : cbits = cbits0 + (2 * Q + b + 4) * 2 * s := by
    dsimp only [cbits, cbits0, coeffBits, Tape.bits]
    ring
  have hs_le : s ≤ (Decision.encodeTapeInstance ⟨s, TM, init⟩).length :=
    Decision.le_length_encodeTapeInstance TM init
  have hpoly0 : 2 * d + 2 + (2 * t + 2 + t * (2 * (3 * d * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2)) ≤
      Decision.packedRowsSizePoly.eval (max d t + cbits0) := by
    have hd_le : d ≤ max d t + cbits0 := (le_max_left d t).trans (Nat.le_add_right _ _)
    have ht_le : t ≤ max d t + cbits0 := (le_max_right d t).trans (Nat.le_add_right _ _)
    have hc_le : cbits0 ≤ max d t + cbits0 := Nat.le_add_left _ _
    have h1 : 3 * d * (2 * cbits0 + 6) ≤
        3 * (max d t + cbits0) * (2 * (max d t + cbits0) + 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd_le) (by omega)
    have h2 : t * (2 * (3 * d * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2) ≤
        (max d t + cbits0) *
          (2 * (3 * (max d t + cbits0) * (2 * (max d t + cbits0) + 6) +
            2 * (max d t + cbits0) + 8) + 2) :=
      Nat.mul_le_mul ht_le (by omega)
    simp only [Decision.packedRowsSizePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hlen_bound : (Decision.encodePackedRows ⟨d, t, R⟩).length ≤
      (t * (12 * d + 4) * (2 * Q + b + 4) * 2 + 4) *
        (Decision.encodeTapeInstance ⟨s, TM, init⟩).length +
      Decision.packedRowsSizePoly.eval (max d t + cbits0) := by
    rw [hcb_split] at hlen_raw
    have hdiff : 2 * d + 2 + (2 * t + 2 +
        t * (2 * (3 * d * (2 * (cbits0 + (2 * Q + b + 4) * 2 * s) + 6) +
          2 * (cbits0 + (2 * Q + b + 4) * 2 * s) + 8) + 2)) =
        (2 * d + 2 + (2 * t + 2 + t * (2 * (3 * d * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2))) +
        t * (12 * d + 4) * (2 * Q + b + 4) * 2 * s := by ring
    rw [hdiff] at hlen_raw
    have hmul : t * (12 * d + 4) * (2 * Q + b + 4) * 2 * s ≤
        (t * (12 * d + 4) * (2 * Q + b + 4) * 2 + 4) *
          (Decision.encodeTapeInstance ⟨s, TM, init⟩).length :=
      Nat.mul_le_mul (by omega) hs_le
    exact (hlen_raw.trans (Nat.add_le_add hpoly0 hmul)).trans_eq (Nat.add_comm _ _)
  exact ⟨hone, hchk, hfunc, hbd, hreal, hht, hcb, hrej, hnt, hlen_bound⟩

/-- **Theorem 65 One-Successor `PSPACE`-Hardness**:
Reducing from `boundedTapeRejectsLang Q b` via `commonOneCompile` establishes `PSPACEHard`
for BOTH the fixed-dimension, fixed-row-count, fixed-matrix language
`fixedMatrixOneSuccessorTermLang (commonM Q b)` AND the general serialized language
`oneSuccessorTermLang`. -/
theorem theorem65_one_successor_pspaceHard (M_cost : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M_cost (Decision.boundedTapeRejectsLang Q b))
    (g : Word → Word) (p : M_cost.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M_cost p g t)
    (hg_valid : ∀ (s : ℕ) (TM : BoundedGraph.Tape.Machine Q b)
      (init : BoundedGraph.Tape.Config Q b s),
      g (Decision.encodeTapeInstance ⟨s, TM, init⟩) =
        Decision.encodePackedRows ⟨commonN Q b, commonT Q b, commonOneCompile TM init⟩)
    (hg_bad : ∀ x : Word, Decision.decodeTapeInstance Q b x = none → g x = []) :
    PSPACEHard M_cost (fixedMatrixOneSuccessorTermLang (t := commonT Q b) (commonM Q b)) ∧
    PSPACEHard M_cost oneSuccessorTermLang := by
  let n := commonN Q b
  let rowT := commonT Q b
  let M_ref := commonM Q b
  have hnil_enc : ∀ X, Decision.encodePackedRows X ≠ [] := fun X => pair_ne_nil _ _
  have hnil_dec : Decision.decodePackedRows [] = none := by
    simp [Decision.decodePackedRows, unpair]
  have hred_fixed : PolyReducible M_cost (Decision.boundedTapeRejectsLang Q b)
      (fixedMatrixOneSuccessorTermLang (t := rowT) M_ref) := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : Decision.decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad
        simp at hbad
      · rintro ⟨R, heq, _⟩
        exact absurd heq.symm (hnil_enc _)
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq : x = Decision.encodeTapeInstance ⟨s, TM, init⟩ :=
        (Decision.decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := commonOneCompile_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec', hrej⟩
        rw [Decision.decodeTapeInstance_encodeTapeInstance] at hdec'
        cases Option.some.inj hdec'
        exact ⟨commonOneCompile TM init, rfl, hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.2.2.1.mp hrej⟩
      · rintro ⟨R', heq, _, _, hterm⟩
        have hs := Decision.encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hs
        obtain ⟨_, hs2⟩ := hs
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨_, hs3⟩ := hs2
        have hR' : commonOneCompile TM init = R' := hs3
        subst hR'
        exact ⟨s, TM, init, Decision.decodeTapeInstance_encodeTapeInstance TM init,
          hspec.2.2.2.2.2.2.2.1.mpr hterm⟩
  have hred_gen : PolyReducible M_cost (Decision.boundedTapeRejectsLang Q b) oneSuccessorTermLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : Decision.decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad
        simp at hbad
      · rintro ⟨n', r', P', hbad, _⟩
        rw [hnil_dec] at hbad
        simp at hbad
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq : x = Decision.encodeTapeInstance ⟨s, TM, init⟩ :=
        (Decision.decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := commonOneCompile_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec', hrej⟩
        rw [Decision.decodeTapeInstance_encodeTapeInstance] at hdec'
        cases Option.some.inj hdec'
        exact ⟨n, rowT, commonOneCompile TM init,
          Decision.decodePackedRows_encodePackedRows n rowT _,
          hspec.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1.mp hrej⟩
      · rintro ⟨n', r', P', hdec', _, _, hterm⟩
        rw [Decision.decodePackedRows_encodePackedRows] at hdec'
        cases Option.some.inj hdec'
        exact ⟨s, TM, init, Decision.decodeTapeInstance_encodeTapeInstance TM init,
          hspec.2.2.2.2.2.2.2.1.mpr hterm⟩
  exact ⟨PSPACEHard.of_reducible M_cost hTapeHard hred_fixed,
    PSPACEHard.of_reducible M_cost hTapeHard hred_gen⟩

/-- **Theorem 65 One-Successor `PSPACE`-Hardness & `PSPACE`-Completeness**:
Combines `theorem65_one_successor_pspaceHard` with a polynomial-space decider in `M_cost`
for `oneSuccessorTermLang`. -/
theorem theorem65_one_successor_pspace (M_cost : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M_cost (Decision.boundedTapeRejectsLang Q b))
    (g : Word → Word) (p_comp : M_cost.Program) (t_comp : ℕ → ℕ)
    (ht_comp : PolyTime t_comp) (hcomp : Computes M_cost p_comp g t_comp)
    (hg_valid : ∀ (s : ℕ) (TM : BoundedGraph.Tape.Machine Q b)
      (init : BoundedGraph.Tape.Config Q b s),
      g (Decision.encodeTapeInstance ⟨s, TM, init⟩) =
        Decision.encodePackedRows ⟨commonN Q b, commonT Q b, commonOneCompile TM init⟩)
    (hg_bad : ∀ x : Word, Decision.decodeTapeInstance Q b x = none → g x = [])
    (p_space : M_cost.Program) (s_space : ℕ → ℕ) (hs_space : PolyTime s_space)
    (hSpaceDec : DecidesSpace M_cost p_space oneSuccessorTermLang s_space) :
    PSPACEHard M_cost (fixedMatrixOneSuccessorTermLang (t := commonT Q b) (commonM Q b)) ∧
    PSPACEHard M_cost oneSuccessorTermLang ∧
    PSPACEComplete M_cost oneSuccessorTermLang := by
  have hHard := theorem65_one_successor_pspaceHard M_cost Q b hTapeHard g p_comp t_comp
    ht_comp hcomp hg_valid hg_bad
  exact ⟨hHard.1, hHard.2, ⟨⟨p_space, s_space, hs_space, hSpaceDec⟩, hHard.2⟩⟩

end OneSuccessorPSPACE

/-! ## Section 3: Unified Master Theorem 65 -/

section MasterTheorem65

/-- Promise-preserving computable reduction for `Source.Sigma2` predicates into a `Two M P i` family. -/
theorem two_reduce_sigma {n r : ℕ} {M : Fin n → Vec n} {P : ℕ → Rows n r} {i : Fin n}
    (h : CommonMatrix.Two M P i) {α : Type} [Primcodable α] {A : α → Prop} (ha : Source.Sigma2 A) :
    ∃ f : α → Input, Computable f ∧
      (∀ x, ∃ p, f x = (P p).toInput) ∧
      ∀ x, Promised (f x) ∧ (A x ↔ Coding.NT (f x)) := by
  obtain ⟨g, hg, red⟩ := h.2.2.1.2 ha
  obtain ⟨C, hc, all⟩ := h.2.1
  refine ⟨_, h.1.primitive.to_comp.comp hg, fun x => ⟨g x, rfl⟩, fun x => ?_⟩
  refine ⟨⟨M, C, i, hc, ?_⟩, (red x).trans (P (g x)).decode_nt.symm⟩
  change CloseTo M C (FE (system (P (g x)).toInput)) ∧
    Segment (FE (system (P (g x)).toInput)) i ∧ Binary (system (P (g x)).toInput) ∧
    Free (system (P (g x)).toInput) i
  rw [roundtrip]
  exact all (g x)

/-- Structural part of Theorem 65 (independent of `CostModel` hypotheses):
for any alphabet/control bounds `(Q, b)`, a single common dimension `n = commonN Q b` and single
reference matrix `M = commonM Q b` simultaneously witness both the 2-successor `Π⁰₂`/`Σ⁰₂`
boundary and the 1-successor bounded-tape simulation, together with the parameter-free
reduction to Proposition 68 (`Labels.periodic_from_input` + `labels_guess_polyBounded`). -/
theorem theorem65_structural (Q b : ℕ) :
    let n := commonN Q b
    let r := commonR Q b
    let t := commonT Q b
    let M := commonM Q b
    let P : ℕ → Rows n r := commonTwoFamily Q b
    let i := commonTwoBit Q b
    -- (a) Two-successor boundary
    Pi2 (fun z => ¬ Coding.NT z) ∧
    Source.Sigma2 Coding.NT ∧
    CommonMatrix.Two M P i ∧
    (∀ p, Branching.Successors.check (P p) 3 = false ∧ Branching.Endpoints (P p) i) ∧
    (∀ {α : Type} [Primcodable α] {A : α → Prop}, Pi2 A →
      ∃ f : α → Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, Promised (f x) ∧ (A x ↔ ¬ Coding.NT (f x))) ∧
    (∀ {α : Type} [Primcodable α] {A : α → Prop}, Source.Sigma2 A →
      ∃ f : α → Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, Promised (f x) ∧ (A x ↔ Coding.NT (f x))) ∧
    -- (b1) One-successor bounded-tape simulation in the VERY SAME `(n, M)`
    (∀ {s : ℕ} (TM : BoundedGraph.Tape.Machine Q b) (init : BoundedGraph.Tape.Config Q b s),
      let R := commonOneCompile TM init
      CommonMatrix.One M R (Reset.Accepts (Next TM) (End TM) init) ∧
      Branching.Successors.check R 2 = false ∧
      (∃ C : ℝ, 0 ≤ C ∧ Bit.CloseTo M C (Isolation.FE R)) ∧
      Isolation.Height R (4 * relax Q b s) ∧
      4 * relax Q b s < (2 : ℤ) ^ coeffBits Q b s ∧
      (¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Nontermination R.Step) ∧
      (¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Coding.NT R.toInput) ∧
      (Decision.encodePackedRows ⟨n, t, R⟩).length ≤
        (t * (12 * n + 4) * (2 * Q + b + 4) * 2 + 4) *
          (Decision.encodeTapeInstance ⟨s, TM, init⟩).length +
        Decision.packedRowsSizePoly.eval
          (max n t + (8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 1))) ∧
    -- (b2) Parameter-free periodic reduction + polynomial bit-width bounds on `(a, s)`
    (∀ {n' r' : ℕ} (P' : Rows n' r'),
      Branching.Successors.check P' 2 = false →
      (∃ M', Labels.RealDeviation P' M') →
      (Nontermination P'.Step ↔ ∃ a s,
        Labels.check (2 ^ Labels.boxWidth P') (Labels.data P') a s = true ∧
        Labels.Passes P' (Labels.chosen P') s (Labels.offset (Labels.data P') a)) ∧
      (∀ {a s}, Labels.check (2 ^ Labels.boxWidth P') (Labels.data P') a s = true →
        let L := (Decision.encodePackedRows ⟨n', r', P'⟩).length
        Labels.labelBits a ≤ n' * (r' * (Labels.boxWidth P' + 1)) ∧
        Labels.labelBits a ≤ labelGuessPoly.eval L ∧
        0 < s ∧ s ≤ 2 ^ ((Labels.boxWidth P' + 2) * r' * n') ∧
        (Decision.encodeNat s).length ≤ periodBitsPoly.eval L)) := by
  let n := commonN Q b
  let r := commonR Q b
  let t := commonT Q b
  let M := commonM Q b
  let P : ℕ → Rows n r := commonTwoFamily Q b
  let i := commonTwoBit Q b
  have htwo := commonTwoFamily_two Q b
  refine ⟨termination_upper, uniform_upper, htwo, fun p => ?_,
    fun ha => CommonMatrix.Two.reduce htwo ha, fun ha => two_reduce_sigma htwo ha,
    fun {s} TM init => ?_, fun {n' r'} P' hchk hdev => ?_⟩
  · obtain ⟨C, _, g⟩ := htwo.2.1
    exact ⟨(Branching.Successors.binary _).mpr (g p).2.2.1, Branching.endpoints (g p).2.1⟩
  · have hspec := commonOneCompile_spec TM init
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2⟩
  · refine ⟨Branching.Successors.single P' hchk hdev, fun {a s} hok => ?_⟩
    exact (labels_guess_polyBounded P').2.2.2.2 hok

/-- **Unified Master Theorem 65**:
Packages together in one common dimension `n = commonN Q b` and one common reference matrix
`M = commonM Q b`:
(a) the two-successor `Π⁰₂`-complete / `Σ⁰₂`-complete family with single-entry variation and
    exact real-fibre segment endpoints under promise-preserving computable reductions; and
(b) the one-successor bounded-tape simulation with linear `encodePackedRows` bit-length,
    `PSPACEHard` for `fixedMatrixOneSuccessorTermLang M` and `oneSuccessorTermLang`,
    `PSPACEComplete` for `oneSuccessorTermLang` in `CostModel`, and the parameter-free
    reduction to polynomial-bit periodic guard checking (`Labels.periodic_from_input` +
    `labels_guess_polyBounded`). -/
theorem theorem65_complete (M_cost : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M_cost (Decision.boundedTapeRejectsLang Q b))
    (g : Word → Word) (p_comp : M_cost.Program) (t_comp : ℕ → ℕ)
    (ht_comp : PolyTime t_comp) (hcomp : Computes M_cost p_comp g t_comp)
    (hg_valid : ∀ (s : ℕ) (TM : BoundedGraph.Tape.Machine Q b)
      (init : BoundedGraph.Tape.Config Q b s),
      g (Decision.encodeTapeInstance ⟨s, TM, init⟩) =
        Decision.encodePackedRows ⟨commonN Q b, commonT Q b, commonOneCompile TM init⟩)
    (hg_bad : ∀ x : Word, Decision.decodeTapeInstance Q b x = none → g x = [])
    (p_space : M_cost.Program) (s_space : ℕ → ℕ) (hs_space : PolyTime s_space)
    (hSpaceDec : DecidesSpace M_cost p_space oneSuccessorTermLang s_space) :
    let n := commonN Q b
    let r := commonR Q b
    let t := commonT Q b
    let M := commonM Q b
    let P : ℕ → Rows n r := commonTwoFamily Q b
    let i := commonTwoBit Q b
    -- (a) Two-successor boundary
    Pi2 (fun z => ¬ Coding.NT z) ∧
    Source.Sigma2 Coding.NT ∧
    CommonMatrix.Two M P i ∧
    (∀ p, Branching.Successors.check (P p) 3 = false ∧ Branching.Endpoints (P p) i) ∧
    (∀ {α : Type} [Primcodable α] {A : α → Prop}, Pi2 A →
      ∃ f : α → Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, Promised (f x) ∧ (A x ↔ ¬ Coding.NT (f x))) ∧
    (∀ {α : Type} [Primcodable α] {A : α → Prop}, Source.Sigma2 A →
      ∃ f : α → Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, Promised (f x) ∧ (A x ↔ Coding.NT (f x))) ∧
    -- (b) One-successor boundary in the VERY SAME `(n, M)`
    (∀ {s : ℕ} (TM : BoundedGraph.Tape.Machine Q b) (init : BoundedGraph.Tape.Config Q b s),
      let R := commonOneCompile TM init
      CommonMatrix.One M R (Reset.Accepts (Next TM) (End TM) init) ∧
      Branching.Successors.check R 2 = false ∧
      (∃ C : ℝ, 0 ≤ C ∧ Bit.CloseTo M C (Isolation.FE R)) ∧
      Isolation.Height R (4 * relax Q b s) ∧
      4 * relax Q b s < (2 : ℤ) ^ coeffBits Q b s ∧
      (¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Nontermination R.Step) ∧
      (¬ Reset.Accepts (Next TM) (End TM) init ↔ ¬ Coding.NT R.toInput) ∧
      (Decision.encodePackedRows ⟨n, t, R⟩).length ≤
        (t * (12 * n + 4) * (2 * Q + b + 4) * 2 + 4) *
          (Decision.encodeTapeInstance ⟨s, TM, init⟩).length +
        Decision.packedRowsSizePoly.eval
          (max n t + (8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 1))) ∧
    PSPACEHard M_cost (fixedMatrixOneSuccessorTermLang (t := t) M) ∧
    PSPACEHard M_cost oneSuccessorTermLang ∧
    PSPACEComplete M_cost oneSuccessorTermLang ∧
    (∀ {n' r' : ℕ} (P' : Rows n' r'),
      Branching.Successors.check P' 2 = false →
      (∃ M', Labels.RealDeviation P' M') →
      (Nontermination P'.Step ↔ ∃ a s,
        Labels.check (2 ^ Labels.boxWidth P') (Labels.data P') a s = true ∧
        Labels.Passes P' (Labels.chosen P') s (Labels.offset (Labels.data P') a)) ∧
      (∀ {a s}, Labels.check (2 ^ Labels.boxWidth P') (Labels.data P') a s = true →
        let L := (Decision.encodePackedRows ⟨n', r', P'⟩).length
        Labels.labelBits a ≤ n' * (r' * (Labels.boxWidth P' + 1)) ∧
        Labels.labelBits a ≤ labelGuessPoly.eval L ∧
        0 < s ∧ s ≤ 2 ^ ((Labels.boxWidth P' + 2) * r' * n') ∧
        (Decision.encodeNat s).length ≤ periodBitsPoly.eval L)) := by
  have hstruct := theorem65_structural Q b
  have hps := theorem65_one_successor_pspace M_cost Q b hTapeHard g p_comp t_comp
    ht_comp hcomp hg_valid hg_bad p_space s_space hs_space hSpaceDec
  exact ⟨hstruct.1, hstruct.2.1, hstruct.2.2.1, hstruct.2.2.2.1, hstruct.2.2.2.2.1,
    hstruct.2.2.2.2.2.1, hstruct.2.2.2.2.2.2.1, hps.1, hps.2.1, hps.2.2,
    hstruct.2.2.2.2.2.2.2⟩

end MasterTheorem65

end SLC.Concise.BranchingComplete
