import SLC.Unconditional.VerifiersPSPACE
import SLC.Unconditional.MatveevUnitData
import SLC.Unconditional.CompilersTapeAndOrbits
import SLC.Unconditional.UniversalHardness
import SLC.Concise.BranchingComplete
import SLC.Paper.SignsCover
import Mathlib.RingTheory.AdjoinRoot

/-!
# Unconditional Proposition 68 & `InPSPACE` for Theorem 65 (`VerifiersPSPACETop`)

This module extends `SLC.Unconditional.VerifiersPSPACE` (`namespace SLC.Unconditional.VerifiersB`)
with Section 3:
1. **`proposition68_unconditional`** (`#68`): zero-`UnitData` unconditional Proposition 68
   package combining `BranchingComplete.proposition68_complete`,
   `MatveevBounds.matveev_unit_circle_separation`, `MatveevBounds.lemma74_log_unconditional`,
   `MatveevBounds.quotient_periodic_height_log_bound`, `MatveevBounds.matveevWidth_polyBounded`,
   `BranchingComplete.labels_guess_polyBounded`, and
   `BranchingComplete.proposition68_phases_and_cyclotomic`.
2. **`oneSuccessorTermLang_inPSPACE`** (`#65`): unconditional polynomial-space membership of
   `SLC.Concise.BranchingComplete.oneSuccessorTermLang` in `Turing.turingCostModel`.
-/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight
open SLC.Unconditional.MatveevBounds
open Arith

/-! ## Section 3a: Unconditional Proposition 68 (`#68`) -/

section Proposition68Unconditional

/-- **Unconditional Proposition 68 (zero-`UnitData` logarithmic-period package)**:
discharges the arithmetic unit-circle separation data unconditionally via Matveev's linear
forms in logarithms (`MatveevBounds.matveev_unit_circle_separation`), upgrading the quotient
periodic height bound to `matveevWidth` (polynomial in `m + b₀ + l + u₀` for `s ≤ 2 ^ l`),
alongside the complete two-way Proposition 68 equivalence, zero-growing-mode specialization,
growing-row necessity, shared single-guess finite search, cyclotomic specialization, and
explicit `Polynomial ℕ` bit-width bounds on `(a, s)`. -/
theorem proposition68_unconditional {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Vec n) :
    let T := SLC.Concise.GuardOrbit.mat M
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
                (SLC.Concise.Differences.residual (castOrbit T d_per x) (dotLin (G j)) (g j))))) ∧
      ((projF T (castOrbit T d_per x 0) - u 0 ∈ V ∧
          ∀ j : Fin r, σ j = none →
            ∀ b_phase : Fin (s * universalPeriod n),
              0 ≤ last n (phase n b_phase
                (SLC.Concise.Differences.residual (castOrbit T d_per x) (dotLin (G j)) (g j)))) →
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
              (SLC.Concise.Differences.residual (castOrbit T d_per x) (dotLin (G j)) (g j)))))) ∧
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
    -- (5) Unconditional Matveev logarithmic-period quotient height bound (`s ≤ 2 ^ l`)
    (∀ {m b₀ l u₀ : ℕ} {V : Submodule ℚ (QVec n)},
      s ≤ 2 ^ l →
      V ≤ subspaceF T → ∀ (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
      (B : Module.Basis (Fin m) ℚ (Q_mod T V)) {d_orb z : ℕ → QVec n},
      Orbit (T_Q T) d_orb z →
      (∀ t, R_proj T V (z (t + s)) = R_proj T V (z t)) →
      (LinearMap.toMatrix B B (D_quot T V hVinv)).den ≤ 2 ^ b₀ →
      (∀ i j, |(LinearMap.toMatrix B B (D_quot T V hVinv)).num i j| ≤ (2 ^ b₀ : ℤ)) →
      (∀ t i, ‖((B.repr (R_proj T V (d_orb t)) i : ℚ) : ℂ)‖ ≤ (2 : ℝ) ^ u₀) →
      ∀ (t : ℕ),
      2 + ‖fun i : Fin m => ((B.repr (R_proj T V (z t)) i : ℚ) : ℂ)‖ ≤
        (2 : ℝ) ^ (matveevWidth m m b₀ l u₀)) ∧
    -- (6) Polynomial bound on `matveevWidth` and Matveev unit-circle separation
    ((∃ p : Polynomial ℕ, ∀ n d b l u, matveevWidth n d b l u ≤ p.eval (n + d + b + l + u)) ∧
     (∀ {n' b q s' : ℕ}, 0 < q → q ≤ 2 ^ b →
      ∀ (M_Z : Matrix (Fin n') (Fin n') ℤ), (∀ i j, |M_Z i j| ≤ (2 ^ b : ℤ)) →
      ∀ {z : ℂ}, z ∈ (((q : ℂ)⁻¹ • M_Z.map (Int.castRingHom ℂ))).charpoly.roots →
      ‖z‖ = 1 → 2 ≤ s' → z ^ s' ≠ 1 →
      1 ≤ (s' : ℝ) ^ (matveevUnitExp n' b) * ‖z ^ s' - 1‖)) ∧
    -- (7) Shared finite residual search, cyclotomic bound, and parameter-free `(a, s)` bounds
    ((∀ {n' d' q b' : ℕ} {I J : Type} [Fintype I] [Fintype J]
        (a_sh : SLC.Branching.Phases.Index I J q d' → Vec n')
        (c_sh : SLC.Branching.Phases.Index I J q d' → ℤ)
        (F_sh : Vec n' → I → SLC.Concise.Differences.Seq),
        0 < q → (∀ i j, (a_sh i j).natAbs ≤ 2 ^ b') → (∀ i, (c_sh i).natAbs ≤ 2 ^ b') →
        SLC.Branching.Phases.Cleared a_sh c_sh F_sh →
        (∀ z i (t : Fin q), SLC.Concise.Differences.Degree d' (SLC.Concise.Differences.phase d' t (F_sh z i))) →
        (SLC.Branching.Phases.search a_sh c_sh F_sh b' = true ↔
          ∃ z, SLC.Branching.Phases.Equations a_sh c_sh z ∧ ∃ N, ∀ t ≥ N, ∀ i, 0 ≤ F_sh z i t)) ∧
     (let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
      Labels.inputBits P ≤ inputBitsPoly.eval L ∧
      Labels.matrixWidth P ≤ matrixWidthPoly.eval L ∧
      Labels.boxWidth P ≤ boxWidthPoly.eval L ∧
      Labels.offsetWidth P ≤ offsetWidthPoly.eval L ∧
      ∀ {a : Label n r} {s' : ℕ},
        Labels.check (2 ^ Labels.boxWidth P) (Labels.data P) a s' = true →
          Labels.labelBits a ≤ n * (r * (Labels.boxWidth P + 1)) ∧
          Labels.labelBits a ≤ labelGuessPoly.eval L ∧
          0 < s' ∧ s' ≤ 2 ^ ((Labels.boxWidth P + 2) * r * n) ∧
          (Decision.encodeNat s').length ≤ periodBitsPoly.eval L)) := by
  have h68 := SLC.Concise.BranchingComplete.proposition68_complete P M hs d
  have hph := SLC.Concise.BranchingComplete.proposition68_phases_and_cyclotomic
  have hbd := SLC.Concise.BranchingComplete.labels_guess_polyBounded P
  refine ⟨h68.1, h68.2.1, h68.2.2.1, h68.2.2.2.1, h68.2.2.2.2.1,
    fun {m b₀ l u₀ V} hl hVF hVinv B {d_orb z} hz hper hb_den hb_num hu_bd t =>
      MatveevBounds.quotient_periodic_height_log_bound (SLC.Concise.GuardOrbit.mat M) hVF hVinv B hs hl
        hz hper hb_den hb_num hu_bd t,
    ⟨MatveevBounds.matveevWidth_polyBounded,
      fun hq hqb M_Z hM z hz hz1 hs2 hne =>
        MatveevBounds.matveev_unit_circle_separation hq hqb M_Z hM hz hz1 hs2 hne⟩,
    hph.1, hbd⟩

end Proposition68Unconditional

/-! ## Section 3b: `InPSPACE` for `oneSuccessorTermLang` (Theorem 65, `#65`) -/

section Theorem65PSPACE

/-! ### Part 1: Valid Packed Rows, Functional, Feasibility, and RealDeviation -/

private theorem unary_add_unary' (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

private theorem packed_fst3' {n r : ℕ} (P : Rows n r) :
    fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
  simp [Decision.encodePackedRows]

/-- Additive homomorphism `Vec n →+ Vec n` built from an integer matrix `M : Fin n → Fin n → ℤ`. -/
def matHom {n : ℕ} (M : Fin n → Fin n → ℤ) : Vec n →+ Vec n where
  toFun x i := ∑ j : Fin n, M i j * x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]

theorem matHom_unitVec {n : ℕ} (M : Fin n → Fin n → ℤ) (i j : Fin n) :
    matHom M (Rows.unitVec j) i = M i j := by
  simp [matHom, Rows.unitVec, mul_ite]

private theorem int_bounds_of_natAbs_le {v : ℤ} {N : ℕ} (h : v.natAbs ≤ N) :
    -(N : ℤ) ≤ v ∧ v ≤ (N : ℤ) := by
  have h1 : (v.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr h
  rw [← Int.abs_eq_natAbs] at h1
  exact abs_le.mp h1

private theorem encodeFinVec_inj {α : Type} {enc : α → Word} (henc : Function.Injective enc)
    {m : ℕ} : Function.Injective (encodeFinVec enc : (Fin m → α) → Word) := by
  intro u v h
  have h1 : encodeList id (List.map enc (List.ofFn u)) =
      encodeList id (List.map enc (List.ofFn v)) := by
    rw [← encodeList_eq_encodeList_id, ← encodeList_eq_encodeList_id]
    exact h
  have h2 := congrArg (decodeList some) h1
  rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
    decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at h2
  have h' := Option.some.inj h2
  funext i
  have hg := congrArg (fun l : List Word => l[i.val]?) h'
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some,
    Option.some.injEq] at hg
  exact henc hg

/-- `Feasibleℚ P ↔ ∃ x y, Over ℝ P x y` by `SLC.Paper.dense_cover`. -/
theorem feasibleQ_iff_overReal {n r : ℕ} (P : Rows n r) :
    Feasibleℚ P ↔ ∃ x y : Fin n → ℝ, SLC.Separations.Over ℝ P x y := by
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨fun j => (x j : ℝ), fun j => (y j : ℝ), fun i => ?_⟩
    have hi := (SLC.Isolation.matrix_iff P x y).mp hxy i
    have hiR : (P.rhs i : ℝ) ≤ (∑ j, (P.A i j : ℝ) * (x j : ℝ)) + ∑ j, (P.B i j : ℝ) * (y j : ℝ) := by
      exact_mod_cast hi
    exact hiR
  · rintro ⟨x, y, hxy⟩
    by_contra hnf
    let A : Fin r → Fin n ⊕ Fin n → ℚ := fun i =>
      Sum.elim (fun j => P.A i j) (fun j => P.B i j)
    let c : Fin r → ℚ := fun i => P.rhs i
    let U : Empty → Unit → Fin n ⊕ Fin n → ℝ := fun e => nomatch e
    let b : Empty → Unit → ℝ := fun e => nomatch e
    have hcov : ∀ w : Fin n ⊕ Fin n → ℚ, (∀ i, c i ≤ ∑ j, A i j * w j) →
        ∃ g : Empty, ∀ l : Unit, b g l ≤ ∑ j, U g l j * (w j : ℝ) := by
      intro w hw
      exfalso
      apply hnf
      refine ⟨fun j => w (.inl j), fun j => w (.inr j), (SLC.Isolation.matrix_iff P _ _).mpr fun i => ?_⟩
      have hi := hw i
      simpa only [c, A, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hi
    have hx : ∀ i, (c i : ℝ) ≤ ∑ j, (A i j : ℝ) * (Sum.elim x y) j := by
      intro i
      simpa only [c, A, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Rat.cast_intCast] using hxy i
    obtain ⟨g, _⟩ := SLC.Paper.dense_cover A c U b hcov (Sum.elim x y) hx
    exact Empty.elim g

/-- Language of valid serialized `Rows n r` words. -/
def validPackedRowsLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r), w = Decision.encodePackedRows ⟨n, r, P⟩

theorem validPackedRowsLang_hasBinaryLoop : HasBinaryLoop validPackedRowsLang :=
  HasBinaryLoop.ofPolyTimeBool (polyTime_isValidPackedRows RegDSL.regDSL_kit RegDSL.regDSL_kit.id)
    (fun w => (isValidPackedRowsWord_iff_exists w).symm)

theorem validPackedRowsLang_inPSPACE :
    InPSPACE Turing.turingCostModel validPackedRowsLang :=
  validPackedRowsLang_hasBinaryLoop.toInPSPACE

/-- Language of valid serialized `Rows n r` with `Labels.Functional P`. -/
def functionalPackedLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    w = Decision.encodePackedRows ⟨n, r, P⟩ ∧ Labels.Functional P

/-- Explicit `Polynomial ℕ` bound for `Branching.Successors.width 2 n (Labels.inputBits P)`. -/
def funcWidthPoly : Polynomial ℕ :=
  (C 12 * X + C 1) + ((inputBitsPoly + C 2) * (C 3 * X + C 1) + C 1) +
    (C 1 + (C 12 * X + C 1) + inputBitsPoly) * (C 12 * X + C 1)

theorem le_funcWidthPoly {n r : ℕ} (P : Rows n r) :
    SLC.Branching.Successors.width 2 n (Labels.inputBits P) ≤
      funcWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length := by
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  have hn : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  have hin : Labels.inputBits P ≤ inputBitsPoly.eval L := (labels_guess_polyBounded P).1
  unfold SLC.Branching.Successors.width SLC.Branching.Short.bits SLC.Branching.Short.widths
    IntegerHull.Box.edgeBits IntegerHull.Box.rayExponent
  rw [SLC.Branching.Successors.dimension]
  simp only [funcWidthPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  dsimp only [L] at hn hin
  have h1 : 4 * ((2 + 1) * n) + 1 ≤ 12 * L + 1 := by omega
  have h2 : (Labels.inputBits P + 2) * ((2 + 1) * n + 1) + 1 ≤
      (inputBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length + 2) *
        (3 * (Decision.encodePackedRows ⟨n, r, P⟩).length + 1) + 1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
  have h3 : (1 + (4 * ((2 + 1) * n) + 1) + Labels.inputBits P) * (4 * ((2 + 1) * n) + 1) ≤
      (1 + (12 * (Decision.encodePackedRows ⟨n, r, P⟩).length + 1) +
        inputBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) *
        (12 * (Decision.encodePackedRows ⟨n, r, P⟩).length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Decode a segment `[off, off + len)` of signed integers centered at `shift = 2 ^ b`. -/
def sliceIntVec (xs : List ℕ) (off len : ℕ) (shift : ℤ) : Fin len → ℤ :=
  fun j => (xs.getD (off + j.val) 0 : ℤ) - shift

/-- Word version of `sliceIntVec`: returns `encodeFinVec encodeInt ...`. -/
def sliceIntVecWord (wxs wOff wLen wShiftInt : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    let wi := sndWord s
    let wxs' := fst (fst s)
    let wOff' := fst (sndWord (fst s))
    let wSh' := sndWord (sndWord (fst s))
    let wn := getNatAtWord (listLengthUnaryWord wxs') wxs' (natAddWord wOff' (unaryToNatWord wi))
    intSubWord (intOfNatWord wn) wSh')
    wLen (pair wxs (pair wOff wShiftInt))

theorem polyTime_sliceIntVec (kit : PolyTimeKit) {fxs fOff fLen fSh : Word → Word}
    (hxs : TMPolyTime fxs) (hOff : TMPolyTime fOff) (hLen : TMPolyTime fLen) (hSh : TMPolyTime fSh) :
    TMPolyTime (fun x => sliceIntVecWord (fxs x) (fOff x) (fLen x) (fSh x)) := by
  have helem : TMPolyTime (fun s =>
      let wi := sndWord s
      let wxs' := fst (fst s)
      let wOff' := fst (sndWord (fst s))
      let wSh' := sndWord (sndWord (fst s))
      let wn := getNatAtWord (listLengthUnaryWord wxs') wxs' (natAddWord wOff' (unaryToNatWord wi))
      intSubWord (intOfNatWord wn) wSh') := by
    have hwi := kit.snd
    have hwxs' := kit.comp kit.fst kit.fst
    have hwOff' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwSh' := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have hidx := polyTime_natAdd kit hwOff' (polyTime_unaryToNat kit hwi)
    have hwn := polyTime_getNatAt kit (polyTime_listLengthUnary kit hwxs') hwxs' hidx
    exact polyTime_intSub kit (polyTime_intOfNat kit hwn) hwSh'
  exact polyTime_ofFnUnaryWith2 kit helem hLen (kit.pair_fun hxs (kit.pair_fun hOff hSh))

theorem sliceIntVecWord_spec (xs : List ℕ) (off len : ℕ) (hlen : off + len ≤ xs.length)
    (sh : ℤ) :
    sliceIntVecWord (encodeList encodeNat xs) (encodeNat off) (unary len) (encodeInt sh) =
      encodeFinVec encodeInt (sliceIntVec xs off len sh) := by
  unfold sliceIntVecWord
  rw [ofFnUnaryWithWord_eq, encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  dsimp only
  have hj : off + j.val < xs.length := by omega
  have hlen_w : listLengthUnaryWord (encodeList encodeNat xs) = unary xs.length := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
  simp only [fst_pair, sndWord_pair, unaryToNatWord_unary,
    natAddWord_encodeNat, hlen_w, getNatAtWord_encodeList hj,
    intOfNatWord_encodeNat, intSubWord_encodeInt, sliceIntVec, List.getD_eq_getElem _ _ hj]

/-- Compute `unary (p.eval L)` from `wL = unary L` for any `p : Polynomial ℕ`. -/
def unaryPolyEvalWord (p : Polynomial ℕ) (wL : Word) : Word :=
  unary ((p.eval wL.length))

private theorem polyTime_unaryPolyEval (kit : PolyTimeKit) (p : Polynomial ℕ) :
    TMPolyTime (fun w => unary (p.eval w.length)) := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
    refine tmpoly_congr (fun w => ?_) (kit.append ihf ihg)
    simp only [Polynomial.eval_add, unary, List.replicate_add]
  | monomial k a =>
    have hpow : TMPolyTime (fun w => unary (w.length ^ k)) := by
      refine Nat.rec ?_ ?_ k
      · refine tmpoly_congr (fun _ => ?_) (kit.const (unary 1))
        simp
      · intro k' ihk
        refine tmpoly_congr (fun w => ?_) (polyTime_unaryMul kit ihk (kit.comp kit.unaryLen kit.id))
        rw [unaryMulWord_unary, pow_succ]
    refine tmpoly_congr (fun w => ?_) (polyTime_unaryMul kit (kit.const (unary a)) hpow)
    simp [unaryMulWord_unary]

private theorem polyTime_unaryPolyEval_comp (kit : PolyTimeKit) (p : Polynomial ℕ)
    {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => unary (p.eval (f x).length)) :=
  kit.comp (polyTime_unaryPolyEval kit p) hf

private def funcFailPred (w : Word) (xs : List ℕ) : Prop :=
  ∃ (n r : ℕ) (P : Rows n r),
    w = Decision.encodePackedRows ⟨n, r, P⟩ ∧
    xs.length = 3 * n ∧
    let B : ℤ := (2 ^ funcWidthPoly.eval w.length : ℕ)
    let x := sliceIntVec xs 0 n B
    let y0 := sliceIntVec xs n n B
    let y1 := sliceIntVec xs (2 * n) n B
    P.Step x y0 ∧ P.Step x y1 ∧ y0 ≠ y1

private def funcFailCheckWord (p : Word) : Word :=
  if isPair2 p then
    let w := fst p
    let wxs := sndWord p
    if !(isValidPackedRowsWord w).isEmpty && !(isValidListWord isValidNatWord wxs).isEmpty then
      let wn := fst3 w
      let wnNat := unaryToNatWord wn
      let w3n := wn ++ wn ++ wn
      if (listLengthUnaryWord wxs == w3n) then
        let wB := unary (funcWidthPoly.eval w.length)
        let wSh := intOfNatWord (twoPowNatWord wB)
        let wx := sliceIntVecWord wxs (encodeNat 0) wn wSh
        let wy0 := sliceIntVecWord wxs wnNat wn wSh
        let wy1 := sliceIntVecWord wxs (natAddWord wnNat wnNat) wn wSh
        if !(rowsStepWord w wx wy0).isEmpty &&
           !(rowsStepWord w wx wy1).isEmpty &&
           !(wy0 == wy1) then [true] else []
      else []
    else []
  else []

private theorem polyTime_funcFailCheck (kit : PolyTimeKit) :
    TMPolyTime funcFailCheckWord := by
  have hpq := kit.comp kit.isPair kit.id
  have hw := kit.fst
  have hwxs := kit.snd
  have hv := polyTime_and kit (polyTime_isValidPackedRows kit hw)
    (polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxs)
  have hwn := polyTime_fst3 kit hw
  have hwnNat := polyTime_unaryToNat kit hwn
  have hw3n := kit.append hwn (kit.append hwn hwn)
  have hlenEq := kit.wordEq (polyTime_listLengthUnary kit hwxs) hw3n
  have hwB := polyTime_unaryPolyEval_comp kit funcWidthPoly hw
  have hwSh := polyTime_intOfNat kit (polyTime_twoPowNat kit hwB)
  have hwx := polyTime_sliceIntVec kit hwxs (kit.const (encodeNat 0)) hwn hwSh
  have hwy0 := polyTime_sliceIntVec kit hwxs hwnNat hwn hwSh
  have hwy1 := polyTime_sliceIntVec kit hwxs (polyTime_natAdd kit hwnNat hwnNat) hwn hwSh
  have hs0 := polyTime_rowsStep kit hw hwx hwy0
  have hs1 := polyTime_rowsStep kit hw hwx hwy1
  have hneq := kit.comp kit.isEmpty (kit.ite (kit.wordEq hwy0 hwy1) (kit.const [true]) (kit.const []))
  have hc := polyTime_and kit hs0 (polyTime_and kit hs1 hneq)
  have hmid := kit.ite hlenEq (kit.ite hc (kit.const [true]) (kit.const [])) (kit.const [])
  refine tmpoly_congr (fun p => ?_) (kit.ite hpq (kit.ite hv hmid (kit.const [])) (kit.const []))
  unfold funcFailCheckWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  cases (unpair p).isSome <;> simp

private theorem funcFailCheckWord_iff (p : Word) :
    (!(funcFailCheckWord p).isEmpty) = true ↔
      ∃ w xs, p = pair w (encodeList encodeNat xs) ∧ funcFailPred w xs := by
  constructor
  · intro hp
    unfold funcFailCheckWord at hp
    by_cases hpair : isPair2 p = true
    · rw [if_pos hpair] at hp
      obtain ⟨⟨w, wxs⟩, hup⟩ := Option.isSome_iff_exists.mp (by simpa [isPair2] using hpair)
      have hpw : p = pair w wxs := pair_of_unpair hup
      subst hpw
      simp only [fst_pair, sndWord_pair] at hp
      by_cases hv : ((!(isValidPackedRowsWord w).isEmpty) &&
          !(isValidListWord isValidNatWord wxs).isEmpty) = true
      · rw [if_pos hv] at hp
        simp only [Bool.and_eq_true] at hv
        obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists w).mp hv.1
        have hdec := (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff
          isValidNatWord isValidNatWord_eq_true_iff wxs).mp hv.2
        obtain ⟨xs, hxs_dec⟩ := Option.isSome_iff_exists.mp hdec
        have hxs_eq : wxs = encodeList encodeNat xs :=
          (decodeList_eq_some_iff decodeNat_eq_some_iff wxs xs).mp hxs_dec
        subst hxs_eq
        have hlen_wxs : listLengthUnaryWord (encodeList encodeNat xs) = unary xs.length := by
          rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
        have h3n : unary n ++ unary n ++ unary n = unary (3 * n) := by
          rw [unary_add_unary', unary_add_unary']; congr 1; omega
        rw [packed_fst3' P, unaryToNatWord_unary, hlen_wxs, h3n] at hp
        by_cases hlen : (unary xs.length == unary (3 * n)) = true
        · rw [if_pos hlen] at hp
          have hxs_len : xs.length = 3 * n := unary_injective (beq_iff_eq.mp hlen)
          set B : ℤ := ((2 ^ funcWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length : ℕ) : ℤ)
          have h2B : intOfNatWord (twoPowNatWord (unary (funcWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length))) =
              encodeInt B := by
            rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
          rw [h2B, natAddWord_encodeNat,
            show n + n = 2 * n from by omega,
            sliceIntVecWord_spec xs 0 n (by omega) B,
            sliceIntVecWord_spec xs n n (by omega) B,
            sliceIntVecWord_spec xs (2 * n) n (by omega) B,
            rowsStepWord_encode P, rowsStepWord_encode P] at hp
          by_cases hs0 : P.Step (sliceIntVec xs 0 n B) (sliceIntVec xs n n B)
          · by_cases hs1 : P.Step (sliceIntVec xs 0 n B) (sliceIntVec xs (2 * n) n B)
            · have hne_word : (!(encodeFinVec encodeInt (sliceIntVec xs n n B) ==
                  encodeFinVec encodeInt (sliceIntVec xs (2 * n) n B))) = true := by
                simp only [if_pos hs0, if_pos hs1, List.isEmpty_cons, Bool.not_false,
                  Bool.true_and] at hp
                split_ifs at hp with hc
                · exact hc
                · simp at hp
              have hne : sliceIntVec xs n n B ≠ sliceIntVec xs (2 * n) n B := by
                intro heq
                rw [heq, beq_self_eq_true] at hne_word
                simp at hne_word
              exact ⟨_, xs, rfl, n, r, P, rfl, hxs_len, hs0, hs1, hne⟩
            · simp [hs0, hs1] at hp
          · simp [hs0] at hp
        · have hf : (unary xs.length == unary (3 * n)) = false := by
            cases h : (unary xs.length == unary (3 * n)) <;> simp_all
          rw [if_neg (by simp [hf])] at hp; simp at hp
      · rw [if_neg hv] at hp; simp at hp
    · rw [if_neg hpair] at hp; simp at hp
  · rintro ⟨w, xs, rfl, n, r, P, rfl, hxs_len, hs0, hs1, hne⟩
    unfold funcFailCheckWord
    have hpair : isPair2 (pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xs)) = true := by
      simp [isPair2, unpair_pair]
    have hv1 : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hv2 : (!(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
        isValidNatWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeNat_encodeNat]; rfl)
    have hlen_wxs : listLengthUnaryWord (encodeList encodeNat xs) = unary xs.length := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    have h3n : unary n ++ unary n ++ unary n = unary (3 * n) := by
      rw [unary_add_unary', unary_add_unary']; congr 1; omega
    set B : ℤ := ((2 ^ funcWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length : ℕ) : ℤ)
    have h2B : intOfNatWord (twoPowNatWord (unary (funcWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length))) =
        encodeInt B := by
      rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
    have hne_w : (encodeFinVec encodeInt (sliceIntVec xs n n B) ==
        encodeFinVec encodeInt (sliceIntVec xs (2 * n) n B)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact hne (encodeFinVec_inj encodeInt_injective heq)
    rw [if_pos hpair]
    simp only [fst_pair, sndWord_pair, hv1, hv2, Bool.and_self, ↓reduceIte,
      packed_fst3' P, unaryToNatWord_unary, hlen_wxs, h3n, hxs_len, beq_self_eq_true,
      h2B, natAddWord_encodeNat, show n + n = 2 * n from by omega,
      sliceIntVecWord_spec xs 0 n (by omega) B,
      sliceIntVecWord_spec xs n n (by omega) B,
      sliceIntVecWord_spec xs (2 * n) n (by omega) B,
      rowsStepWord_encode P, if_pos hs0, if_pos hs1, hne_w]
    simp

theorem functionalPackedLang_hasBinaryLoop : HasBinaryLoop functionalPackedLang := by
  let kit := RegDSL.regDSL_kit
  have hpred : HasBinaryLoop (fun p => ∃ w xs, p = pair w (encodeList encodeNat xs) ∧ funcFailPred w xs) :=
    HasBinaryLoop.ofPolyTimeBool (polyTime_funcFailCheck kit) (fun p => (funcFailCheckWord_iff p).symm)
  let dimFn : Word → ℕ := fun w => if !(isValidPackedRowsWord w).isEmpty then 3 * (fst3 w).length else 0
  let boundFn : Word → ℕ := fun w => 2 * (2 ^ funcWidthPoly.eval w.length) + 1
  have hdim_pt : TMPolyTime (fun w => unary (dimFn w)) := by
    have hwn := polyTime_fst3 kit kit.id
    have h3n := kit.append hwn (kit.append hwn hwn)
    refine tmpoly_congr (fun w => ?_) (kit.ite (polyTime_isValidPackedRows kit kit.id) h3n (kit.const []))
    unfold dimFn
    by_cases hv : (!(isValidPackedRowsWord w).isEmpty) = true
    · obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists w).mp hv
      rw [if_pos hv, if_pos hv, packed_fst3' P, unary_add_unary', unary_add_unary', length_unary]
      congr 1; omega
    · rw [if_neg hv, if_neg hv]; rfl
  have hbound_pt : TMPolyTime (fun w => encodeNat (boundFn w)) := by
    have hwP := polyTime_twoPowNat kit (polyTime_unaryPolyEval kit funcWidthPoly)
    refine tmpoly_congr (fun w => ?_) (polyTime_natAdd kit (polyTime_natAdd kit hwP hwP) (kit.const (encodeNat 1)))
    dsimp only [boundFn]
    rw [twoPowNatWord_unary, natAddWord_encodeNat, natAddWord_encodeNat]
    congr 1; omega
  have hbound_pos : ∀ w, 0 < boundFn w := fun _ => by dsimp only [boundFn]; omega
  have hex := HasBinaryLoop.existsBoundedTuple funcFailPred hpred dimFn boundFn hdim_pt hbound_pt hbound_pos
  refine HasBinaryLoop.congr (fun w => ?_) (HasBinaryLoop.inter validPackedRowsLang_hasBinaryLoop (HasBinaryLoop.co hex))
  constructor
  · rintro ⟨⟨n, r, P, rfl⟩, hno⟩
    refine ⟨n, r, P, rfl, ?_⟩
    rw [← SLC.Branching.Successors.functional]
    by_contra hchk
    have htrue : SLC.Branching.Successors.check P 2 = true := by
      cases h : SLC.Branching.Successors.check P 2 <;> simp_all
    have hcol := (SLC.Branching.Successors.check_iff P 2).mp htrue
    obtain ⟨z, hed, hinj, hsm⟩ := SLC.Branching.Successors.compress P (Labels.input_height P) hcol
    let W := funcWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
    let B : ℤ := (2 ^ W : ℕ)
    have hW_ge : SLC.Branching.Successors.width 2 n (Labels.inputBits P) ≤ W := le_funcWidthPoly P
    have hz_bd : ∀ c, (z c).natAbs ≤ 2 ^ W := fun c =>
      (hsm c).le.trans (Nat.pow_le_pow_right (by decide) hW_ge)
    let x0 := SLC.Branching.Successors.unpack z none
    let y0 := SLC.Branching.Successors.unpack z (some 0)
    let y1 := SLC.Branching.Successors.unpack z (some 1)
    let xs := List.ofFn (fun j : Fin n => (x0 j + B).toNat) ++
      List.ofFn (fun j : Fin n => (y0 j + B).toNat) ++
      List.ofFn (fun j : Fin n => (y1 j + B).toNat)
    apply hno
    refine ⟨xs, ?_, ?_, n, r, P, rfl, ?_, ?_⟩
    · have hv : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
        (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
      simp only [dimFn, hv, ↓reduceIte, packed_fst3' P, length_unary, xs,
        List.length_append, List.length_ofFn]
      omega
    · intro c hc
      simp only [xs, List.mem_append, List.mem_ofFn] at hc
      have hB_le : ∀ v : ℤ, v.natAbs ≤ 2 ^ W → (v + B).toNat < 2 * 2 ^ W + 1 := fun v hv => by
        have hv1 := int_bounds_of_natAbs_le hv
        dsimp only [B]; omega
      rcases hc with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · exact hB_le _ (hz_bd (none, j))
      · exact hB_le _ (hz_bd (some 0, j))
      · exact hB_le _ (hz_bd (some 1, j))
    · simp only [xs, List.length_append, List.length_ofFn]; omega
    · have hx_eq : sliceIntVec xs 0 n B = x0 := by
        ext j
        have hlt : j.val < xs.length := by simp [xs]; omega
        rw [sliceIntVec, zero_add, List.getD_eq_getElem _ _ hlt]
        simp only [xs, List.append_assoc]
        rw [List.getElem_append_left (by simp [j.isLt])]
        simp only [List.getElem_ofFn, Fin.eta]
        have hv1 := (int_bounds_of_natAbs_le (hz_bd (none, j))).1
        dsimp only [B, x0, SLC.Branching.Successors.unpack]; omega
      have hy0_eq : sliceIntVec xs n n B = y0 := by
        ext j
        have hlt : n + j.val < xs.length := by simp [xs]; omega
        rw [sliceIntVec, List.getD_eq_getElem _ _ hlt]
        simp only [xs, List.append_assoc]
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.add_sub_cancel_left]
        rw [List.getElem_append_left (by simp [j.isLt])]
        simp only [List.getElem_ofFn, Fin.eta]
        have hv1 := (int_bounds_of_natAbs_le (hz_bd (some 0, j))).1
        dsimp only [B, y0, SLC.Branching.Successors.unpack]; omega
      have hy1_eq : sliceIntVec xs (2 * n) n B = y1 := by
        ext j
        have hlt : 2 * n + j.val < xs.length := by simp [xs]; omega
        rw [sliceIntVec, List.getD_eq_getElem _ _ hlt]
        simp only [xs]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_ofFn, show 2 * n + j.val - (n + n) = j.val by omega,
          List.getElem_ofFn, Fin.eta]
        have hv1 := (int_bounds_of_natAbs_le (hz_bd (some 1, j))).1
        dsimp only [B, y1, SLC.Branching.Successors.unpack]; omega
      dsimp only [B, W] at hx_eq hy0_eq hy1_eq
      change P.Step (sliceIntVec xs 0 n _) (sliceIntVec xs n n _) ∧
        P.Step (sliceIntVec xs 0 n _) (sliceIntVec xs (2 * n) n _) ∧
        sliceIntVec xs n n _ ≠ sliceIntVec xs (2 * n) n _
      rw [hx_eq, hy0_eq, hy1_eq]
      refine ⟨hed 0, hed 1, fun h01 => ?_⟩
      exact (by decide : (0 : Fin 2) ≠ 1) (hinj h01)
  · rintro ⟨n, r, P, rfl, hfunc⟩
    refine ⟨⟨n, r, P, rfl⟩, ?_⟩
    rintro ⟨xs, _, _, n', r', P', heq, hlen, hs0, hs1, hne⟩
    have hcongr := Decision.encodePackedRows_injective heq
    simp only [Sigma.mk.inj_iff] at hcongr
    obtain ⟨rfl, hs2⟩ := hcongr
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
    obtain ⟨rfl, hs3⟩ := hs2
    cases hs3
    exact hne (hfunc hs0 hs1)

theorem functionalPackedLang_inPSPACE :
    InPSPACE Turing.turingCostModel functionalPackedLang :=
  functionalPackedLang_hasBinaryLoop.toInPSPACE

/-- Language of valid serialized `Rows n r` with `Feasibleℚ P`. -/
def feasiblePackedLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    w = Decision.encodePackedRows ⟨n, r, P⟩ ∧ Feasibleℚ P

theorem feasiblePackedLang_inPSPACE :
    InPSPACE Turing.turingCostModel feasiblePackedLang :=
  packedRows_feasible_inPSPACE

theorem notFeasiblePackedLang_inPSPACE :
    InPSPACE Turing.turingCostModel (fun w => validPackedRowsLang w ∧ ¬ feasiblePackedLang w) :=
  inPSPACE_inter validPackedRowsLang_inPSPACE (inPSPACE_co feasiblePackedLang_inPSPACE)

/-- Explicit `Polynomial ℕ` bound for `IntegerHull.Box.rayExponent n (Labels.inputBits P)`. -/
def rayExpBoundPoly : Polynomial ℕ :=
  (C 1 + (C 4 * X + C 1) + inputBitsPoly) * (C 4 * X + C 1)

theorem le_rayExpBoundPoly {n r : ℕ} (P : Rows n r) :
    IntegerHull.Box.rayExponent n (Labels.inputBits P) ≤
      rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length := by
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  have hn : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  have hin : Labels.inputBits P ≤ inputBitsPoly.eval L := (labels_guess_polyBounded P).1
  unfold IntegerHull.Box.rayExponent
  simp only [rayExpBoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  dsimp only [L] at hn hin
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Decode a signed `Fin n × Fin n → ℤ` matrix centered at `shift`. -/
def sliceIntMat (xs : List ℕ) (off n : ℕ) (shift : ℤ) : Fin n → Fin n → ℤ :=
  fun i j => (xs.getD (off + (i.val * n + j.val)) 0 : ℤ) - shift

/-- Check `M * x = y` (`matHom M x = y`) in `Word`. -/
def matVecEqWord (wn wM wx wy : Word) : Word :=
  let errs := ofFnUnaryWithWord (fun s =>
    let wi := sndWord s
    let wM' := fst (fst s)
    let wx' := fst (sndWord (fst s))
    let wy' := sndWord (sndWord (fst s))
    let row := listGetWord wi wM'
    let rhs := ratDotWord (listMapWord intToRatWord row) (listMapWord intToRatWord wx')
    let lhs := intToRatWord (listGetWord wi wy')
    if lhs == rhs then [] else [true])
    wn (pair wM (pair wx wy))
  if errs == ofFnUnaryWord (fun _ => []) wn then [true] else []

theorem polyTime_matVecEq (kit : PolyTimeKit) {fn fM fx fy : Word → Word}
    (hn : TMPolyTime fn) (hM : TMPolyTime fM) (hx : TMPolyTime fx) (hy : TMPolyTime fy) :
    TMPolyTime (fun x => matVecEqWord (fn x) (fM x) (fx x) (fy x)) := by
  have helem : TMPolyTime (fun s =>
      let wi := sndWord s
      let wM' := fst (fst s)
      let wx' := fst (sndWord (fst s))
      let wy' := sndWord (sndWord (fst s))
      let row := listGetWord wi wM'
      let rhs := ratDotWord (listMapWord intToRatWord row) (listMapWord intToRatWord wx')
      let lhs := intToRatWord (listGetWord wi wy')
      if lhs == rhs then [] else [true]) := by
    have hwi := kit.snd
    have hwM' := kit.comp kit.fst kit.fst
    have hwx' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwy' := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have hrow := polyTime_listGet kit hwi hwM'
    have hrhs := polyTime_ratDot kit (polyTime_listMap kit (polyTime_intToRat kit kit.id) hrow)
      (polyTime_listMap kit (polyTime_intToRat kit kit.id) hwx')
    have hlhs := polyTime_intToRat kit (polyTime_listGet kit hwi hwy')
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.wordEq hlhs hrhs) (kit.const []) (kit.const [true]))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have herrs := polyTime_ofFnUnaryWith2 kit helem hn (kit.pair_fun hM (kit.pair_fun hx hy))
  have hzeros := polyTime_ofFnUnary kit (kit.const []) hn
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq herrs hzeros) (kit.const [true]) (kit.const []))
  unfold matVecEqWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private theorem encodeNatList_inj : Function.Injective (encodeList encodeNat) := by
  intro u v h
  have h1 := congrArg (decodeList decodeNat) h
  rw [decodeList_encodeList decodeNat_encodeNat, decodeList_encodeList decodeNat_encodeNat] at h1
  exact Option.some.inj h1

theorem matVecEqWord_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x y : Vec n) :
    (!(matVecEqWord (unary n) (encodeFinMatrix encodeInt M)
        (encodeFinVec encodeInt x) (encodeFinVec encodeInt y)).isEmpty) = true ↔
      y = matHom M x := by
  unfold matVecEqWord
  rw [ofFnUnaryWithWord_eq]
  have hZeros : ofFnUnaryWord (fun _ => ([] : Word)) (unary n) =
      encodeList id ((List.finRange n).map fun _ : Fin n => ([] : Word)) := by
    unfold ofFnUnaryWord; rw [ofFnUnaryWithWord_eq]
  have herrs : encodeList id ((List.finRange n).map fun i : Fin n =>
      (fun s =>
        let wi := sndWord s; let wM' := fst (fst s)
        let wx' := fst (sndWord (fst s)); let wy' := sndWord (sndWord (fst s))
        let row := listGetWord wi wM'
        let rhs := ratDotWord (listMapWord intToRatWord row) (listMapWord intToRatWord wx')
        let lhs := intToRatWord (listGetWord wi wy')
        if lhs == rhs then [] else [true])
        (pair (pair (encodeFinMatrix encodeInt M)
          (pair (encodeFinVec encodeInt x) (encodeFinVec encodeInt y))) (unary i.val))) =
      encodeList id ((List.finRange n).map fun i : Fin n =>
        if y i = matHom (fun r c => M r c) x i then ([] : Word) else [true]) := by
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    simp only [fst_pair, sndWord_pair]
    have hrow : listGetWord (unary i.val) (encodeFinMatrix encodeInt M) = encodeFinVec encodeInt (M i) := by
      unfold encodeFinMatrix
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt])]
      simp [encodeFinVec]
    have hy : listGetWord (unary i.val) (encodeFinVec encodeInt y) = encodeInt (y i) := by
      rw [encodeFinVec_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt])]
      simp
    rw [hrow, hy, encodeFinVec_intToRat, encodeFinVec_intToRat, ratDotWord_encodeFinVec,
      intToRatWord_encodeInt]
    have hsum : (∑ j : Fin n, (M i j : ℚ) * (x j : ℚ)) = (matHom (fun r c => M r c) x i : ℚ) := by
      simp [matHom]
    rw [hsum]
    by_cases heq : y i = matHom (fun r c => M r c) x i
    · simp [heq]
    · have hne : (encodeRat (y i : ℚ) == encodeRat (matHom (fun r c => M r c) x i : ℚ)) = false := by
        rw [beq_eq_false_iff_ne]
        intro hc
        exact heq (Int.cast_injective (encodeRat_injective hc))
      rw [if_neg (by rw [hne]; simp), if_neg heq]
  dsimp only at herrs
  change (!List.isEmpty (if _ == ofFnUnaryWord (fun _ => []) (unary n) then [true] else [])) = true ↔ _
  rw [herrs, hZeros]
  have hiff : (encodeList id ((List.finRange n).map fun i : Fin n =>
        if y i = matHom M x i then ([] : Word) else [true]) ==
        encodeList id ((List.finRange n).map fun _ : Fin n => ([] : Word))) = true ↔
      y = matHom M x := by
    rw [beq_iff_eq]
    constructor
    · intro heq
      funext i
      have hid := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
      have h' := congrArg (decodeList some) heq
      rw [hid, hid] at h'
      have hm := Option.some.inj h'
      have hg := congrArg (fun l : List Word => l[i.val]?) hm
      simp only [List.getElem?_eq_getElem (by simp [i.isLt] : i.val < ((List.finRange n).map _).length),
        List.getElem_map, List.getElem_finRange, Fin.coe_cast, Fin.cast_mk, Fin.eta] at hg
      by_contra hnot
      rw [if_neg hnot] at hg
      cases hg
    · intro hy; subst hy; apply congrArg (encodeList id); refine List.map_congr_left fun i _ => by simp
  by_cases hy : y = matHom M x
  · rw [if_pos (hiff.mpr hy)]; simp [hy]
  · have hf : (encodeList id ((List.finRange n).map fun i : Fin n =>
        if y i = matHom M x i then ([] : Word) else [true]) ==
        encodeList id ((List.finRange n).map fun _ : Fin n => ([] : Word))) = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hy (hiff.mp ht)
    rw [if_neg (by rw [hf]; simp)]; simp [hy]

/-- Word helper: decode an `n × n` matrix starting at offset `0` in `wxs` (`encodeList encodeNat xs`). -/
def sliceIntMatWord (wn wxs wShiftInt : Word) : Word :=
  let wnNat := unaryToNatWord wn
  ofFnUnaryWithWord (fun s =>
    let wi := sndWord s
    let wn' := fst (fst s)
    let wnNat' := fst (sndWord (fst s))
    let wxs' := fst (sndWord (sndWord (fst s)))
    let wSh' := sndWord (sndWord (sndWord (fst s)))
    let wOff := natMulWord (unaryToNatWord wi) wnNat'
    sliceIntVecWord wxs' wOff wn' wSh')
    wn (pair wn (pair wnNat (pair wxs wShiftInt)))

theorem polyTime_sliceIntMat (kit : PolyTimeKit) {fn fxs fSh : Word → Word}
    (hn : TMPolyTime fn) (hxs : TMPolyTime fxs) (hSh : TMPolyTime fSh) :
    TMPolyTime (fun x => sliceIntMatWord (fn x) (fxs x) (fSh x)) := by
  have helem : TMPolyTime (fun s =>
      let wi := sndWord s
      let wn' := fst (fst s)
      let wnNat' := fst (sndWord (fst s))
      let wxs' := fst (sndWord (sndWord (fst s)))
      let wSh' := sndWord (sndWord (sndWord (fst s)))
      let wOff := natMulWord (unaryToNatWord wi) wnNat'
      sliceIntVecWord wxs' wOff wn' wSh') := by
    have hwi := kit.snd
    have hwn' := kit.comp kit.fst kit.fst
    have hwnNat' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwxs' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwSh' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwOff := polyTime_natMul kit (polyTime_unaryToNat kit hwi) hwnNat'
    exact polyTime_sliceIntVec kit hwxs' hwOff hwn' hwSh'
  exact polyTime_ofFnUnaryWith2 kit helem hn
    (kit.pair_fun hn (kit.pair_fun (polyTime_unaryToNat kit hn) (kit.pair_fun hxs hSh)))

theorem sliceIntMatWord_spec {n : ℕ} (xs : List ℕ) (hlen : n * n ≤ xs.length) (sh : ℤ) :
    sliceIntMatWord (unary n) (encodeList encodeNat xs) (encodeInt sh) =
      encodeFinMatrix encodeInt (Matrix.of (sliceIntMat xs 0 n sh)) := by
  unfold sliceIntMatWord encodeFinMatrix
  rw [unaryToNatWord_unary, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  dsimp only
  simp only [Function.comp_apply, fst_pair, sndWord_pair, unaryToNatWord_unary, natMulWord_encodeNat]
  have hi : i.val * n + n ≤ xs.length := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    exact this.trans hlen
  rw [sliceIntVecWord_spec xs (i.val * n) n hi sh]
  change encodeFinVec encodeInt (sliceIntVec xs (i.val * n) n sh) =
    encodeFinVec encodeInt (Matrix.of (sliceIntMat xs 0 n sh) i)
  congr 1
  ext j
  simp [sliceIntVec, sliceIntMat]

/-- Given `pair w wM_enc` (`w = encodePackedRows ⟨n, r, P⟩`, `wM_enc = encodeFinMatrix encodeInt M`),
check if `xs` (`2 * n` centered naturals) witnesses `¬ Tested P (matHom M) (rayExpBoundPoly.eval w.length)`. -/
private def notRayTestedPred (p : Word) (xs : List ℕ) : Prop :=
  ∃ (n r : ℕ) (P : Rows n r) (M : Fin n → Fin n → ℤ),
    p = pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeFinMatrix encodeInt M) ∧
    xs.length = 2 * n ∧
    let B : ℤ := (2 ^ rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length : ℕ)
    let z1 := sliceIntVec xs 0 n B
    let z2 := sliceIntVec xs n n B
    (∀ j, (z1 j).natAbs ≤ (2 ^ rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)) ∧
    (∀ j, (z2 j).natAbs ≤ (2 ^ rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)) ∧
    (∀ i : Fin r, 0 ≤ P.lhs i (z1, z2)) ∧
    z2 ≠ matHom M z1

private def rowsHomoWord (wp wx wy : Word) : Word :=
  let wr := snd3 wp
  let wrows := thd3 wp
  let wrx := listMapWord intToRatWord wx
  let wry := listMapWord intToRatWord wy
  let errs := ofFnUnaryWithWord (fun p =>
    let row := listGetWord (sndWord p) (fst (fst p))
    let rx := fst (sndWord (fst p))
    let ry := sndWord (sndWord (fst p))
    let wA := listMapWord intToRatWord (snd3 row)
    let wB := listMapWord intToRatWord (thd3 row)
    if !(ratLeWord (encodeRat 0) (ratAddWord (ratDotWord wA rx) (ratDotWord wB ry))).isEmpty
    then [] else [true]) wr (pair wrows (pair wrx wry))
  if errs == ofFnUnaryWord (fun _ => []) wr then [true] else []

private theorem polyTime_rowsHomo (kit : PolyTimeKit) {fwp fwx fwy : Word → Word}
    (hwp : TMPolyTime fwp) (hwx : TMPolyTime fwx) (hwy : TMPolyTime fwy) :
    TMPolyTime (fun x => rowsHomoWord (fwp x) (fwx x) (fwy x)) := by
  let wrFn := polyTime_snd3 kit hwp
  let wrowsFn := polyTime_thd3 kit hwp
  let wrxFn := polyTime_listMap kit (polyTime_intToRat kit kit.id) hwx
  let wryFn := polyTime_listMap kit (polyTime_intToRat kit kit.id) hwy
  have hcand : TMPolyTime (fun p =>
      let row := listGetWord (sndWord p) (fst (fst p))
      let rx := fst (sndWord (fst p))
      let ry := sndWord (sndWord (fst p))
      let wA := listMapWord intToRatWord (snd3 row)
      let wB := listMapWord intToRatWord (thd3 row)
      if !(ratLeWord (encodeRat 0) (ratAddWord (ratDotWord wA rx) (ratDotWord wB ry))).isEmpty
      then [] else [true]) := by
    let hrow := polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)
    let hrx := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    let hry := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    let hwA := polyTime_listMap kit (polyTime_intToRat kit kit.id) (polyTime_snd3 kit hrow)
    let hwB := polyTime_listMap kit (polyTime_intToRat kit kit.id) (polyTime_thd3 kit hrow)
    let hrhs := polyTime_ratAdd kit (polyTime_ratDot kit hwA hrx) (polyTime_ratDot kit hwB hry)
    exact kit.ite (polyTime_ratLe kit (kit.const (encodeRat 0)) hrhs) (kit.const []) (kit.const [true])
  have herrs := polyTime_ofFnUnaryWith2 kit hcand wrFn (kit.pair_fun wrowsFn (kit.pair_fun wrxFn wryFn))
  have hzeros := polyTime_ofFnUnary kit (kit.const []) wrFn
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq herrs hzeros) (kit.const [true]) (kit.const []))
  unfold rowsHomoWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private theorem rowsHomoWord_encode {n r : ℕ} (P : Rows n r) (x y : Vec n) :
    rowsHomoWord (encodePackedRows ⟨n, r, P⟩) (encodeFinVec encodeInt x) (encodeFinVec encodeInt y) =
      if ∀ i : Fin r, 0 ≤ P.lhs i (x, y) then [true] else [] := by
  classical
  unfold rowsHomoWord
  dsimp only
  have hwr : snd3 (encodePackedRows ⟨n, r, P⟩) = unary r := by simp [encodePackedRows]
  have hwrows : thd3 (encodePackedRows ⟨n, r, P⟩) =
      encodeList id (List.ofFn fun i : Fin r => encodeRow n (P.A i) (P.B i) (P.rhs i)) := by
    simp [encodePackedRows, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
  rw [hwr, hwrows, encodeFinVec_intToRat, encodeFinVec_intToRat, ofFnUnaryWithWord_eq]
  have herr : encodeList id ((List.finRange r).map (fun i : Fin r =>
      (fun p =>
        let row := listGetWord (sndWord p) (fst (fst p))
        let rx := fst (sndWord (fst p)); let ry := sndWord (sndWord (fst p))
        let wA := listMapWord intToRatWord (snd3 row); let wB := listMapWord intToRatWord (thd3 row)
        if !(ratLeWord (encodeRat 0) (ratAddWord (ratDotWord wA rx) (ratDotWord wB ry))).isEmpty
        then [] else [true])
      (pair (pair (encodeList id (List.ofFn fun i : Fin r => encodeRow n (P.A i) (P.B i) (P.rhs i)))
        (pair (encodeFinVec encodeRat (fun j => (x j : ℚ)))
              (encodeFinVec encodeRat (fun j => (y j : ℚ))))) (unary i.val)))) =
      encodeList id ((List.finRange r).map (fun i : Fin r =>
        if 0 ≤ P.lhs i (x, y) then [] else [true])) := by
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    have hget : listGetWord (unary i.val)
        (encodeList id (List.ofFn fun k : Fin r => encodeRow n (P.A k) (P.B k) (P.rhs k))) =
        encodeRow n (P.A i) (P.B i) (P.rhs i) := by
      rw [listGetWord_encodeList i.val _ (by simp [i.isLt])]; simp
    have hwA : listMapWord intToRatWord (snd3 (encodeRow n (P.A i) (P.B i) (P.rhs i))) =
        encodeFinVec encodeRat (fun j => (P.A i j : ℚ)) := by
      simp only [encodeRow, snd3_pair3]; exact encodeFinVec_intToRat (P.A i)
    have hwB : listMapWord intToRatWord (thd3 (encodeRow n (P.A i) (P.B i) (P.rhs i))) =
        encodeFinVec encodeRat (fun j => (P.B i j : ℚ)) := by
      simp only [encodeRow, thd3_pair3]; exact encodeFinVec_intToRat (P.B i)
    simp only [fst_pair, sndWord_pair, hget, hwA, hwB, ratDotWord_encodeFinVec,
      ratAddWord_encodeRat, ratLeWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq]
    have hiff : ((0 : ℚ) ≤ (∑ j : Fin n, (P.A i j : ℚ) * (x j : ℚ)) +
        ∑ j : Fin n, (P.B i j : ℚ) * (y j : ℚ)) ↔ 0 ≤ P.lhs i (x, y) := by
      rw [P.lhs_eq]; norm_cast
    by_cases hp : 0 ≤ P.lhs i (x, y)
    · simp [hiff.mpr hp, hp]
    · simp [mt hiff.mp hp, hp]
  have hzeros : ofFnUnaryWord (fun _ => []) (unary r) =
      encodeList id ((List.finRange r).map (fun _ : Fin r => [])) := by
    unfold ofFnUnaryWord; rw [ofFnUnaryWithWord_eq]
  rw [herr, hzeros]
  by_cases hstep : ∀ i : Fin r, 0 ≤ P.lhs i (x, y)
  · have hlist : encodeList id ((List.finRange r).map (fun i : Fin r =>
        if 0 ≤ P.lhs i (x, y) then [] else [true])) =
        encodeList id ((List.finRange r).map (fun _ : Fin r => [])) := by
      apply congrArg (encodeList id); refine List.map_congr_left fun i _ => by simp [hstep i]
    rw [hlist, beq_self_eq_true, if_pos rfl, if_pos hstep]
  · have hneq : (encodeList id ((List.finRange r).map (fun i : Fin r =>
        if 0 ≤ P.lhs i (x, y) then [] else [true])) ==
        encodeList id ((List.finRange r).map (fun _ : Fin r => []))) = false := by
      rw [beq_eq_false_iff_ne, ne_eq]; intro heq
      have hinj := congrArg (decodeList some) heq
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj
      have hmap := Option.some.inj hinj
      apply hstep; intro i; by_contra hnot
      have hget := congrArg (fun l : List Word => l[i.val]?) hmap
      simp [i.isLt, hnot] at hget
    rw [hneq, if_neg (by simp), if_neg hstep]

theorem eq_of_realDeviation_nonneg {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)
    (h : Labels.RealDeviation P M) (hfeas : Feasibleℚ P) (z : SLC.IntegerHull.ZEdge n)
    (hz : ∀ i : Fin r, 0 ≤ P.lhs i z) : z.2 = M z.1 := by
  obtain ⟨x, y, e⟩ := (feasibleQ_iff_overReal P).mp hfeas
  obtain ⟨C, hc⟩ := h
  let t : ℝ := 2 * |C| + 1
  have pos : 0 < t := by unfold t; positivity
  let u (j : Fin n) := x j + t * z.1 j
  let v (j : Fin n) := y j + t * z.2 j
  have translated : ∀ (a : Vec n) (x0 : Fin n → ℝ) (z0 : Vec n),
      (∑ j, (a j : ℝ) * (x0 j + t * z0 j)) =
        (∑ j, (a j : ℝ) * x0 j) + t * ((∑ j, a j * z0 j : ℤ) : ℝ) := by
    intro a x0 z0
    simp only [mul_add, sum_add_distrib, Int.cast_sum, Int.cast_mul, mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
  have step : SLC.Separations.Over ℝ P u v := by
    intro i
    unfold u v
    rw [translated, translated, add_add_add_comm, ← mul_add, ← Int.cast_add, ← Rows.lhs_eq]
    exact le_add_of_le_of_nonneg (e i) (mul_nonneg pos.le (by exact_mod_cast hz i))
  funext i
  by_contra ne
  have low : 1 ≤ |z.2 i - M z.1 i| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have low' : (1 : ℝ) ≤ |(z.2 i : ℝ) - M z.1 i| := by exact_mod_cast low
  have hle : t ≤ |t * ((z.2 i : ℝ) - M z.1 i)| := by
    rw [abs_mul, abs_of_pos pos]
    exact le_mul_of_one_le_right pos.le low'
  have base := abs_le.mp (hc _ _ e i)
  have upd := hc _ _ step i
  have mm : M z.1 i = ∑ j, M (Rows.unitVec j) i * z.1 j := by
    simpa only [mul_comm] using Labels.entry M z.1 i
  unfold u v at upd
  rw [translated (fun j => M (Rows.unitVec j) i), ← mm, abs_le] at upd
  have upper : |t * ((z.2 i : ℝ) - M z.1 i)| ≤ 2 * C := by
    rw [abs_le]
    constructor <;> linarith only [upd, base]
  have bad := hle.trans upper
  unfold t at bad
  linarith only [bad, le_abs_self C]

private def notRayTestedPred2 (p : Word) (xs : List ℕ) : Prop :=
  ∃ (n r : ℕ) (P : Rows n r) (xsM : List ℕ),
    p = pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xsM) ∧
    xsM.length = n * n ∧
    xs.length = 2 * n ∧
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let BM : ℤ := ((2 ^ matrixWidthPoly.eval L : ℕ) : ℤ)
    let B : ℤ := ((2 ^ rayExpBoundPoly.eval L : ℕ) : ℤ)
    let M := sliceIntMat xsM 0 n BM
    let z1 := sliceIntVec xs 0 n B
    let z2 := sliceIntVec xs n n B
    (∀ i : Fin r, 0 ≤ P.lhs i (z1, z2)) ∧
    z2 ≠ matHom M z1

private def notRayTestedCheckWord2 (q : Word) : Word :=
  if isPair2 q then
    let p := fst q
    let wxs := sndWord q
    if isPair2 p then
      let w := fst p
      let wxsM := sndWord p
      if !(isValidPackedRowsWord w).isEmpty &&
         !(isValidListWord isValidNatWord wxsM).isEmpty &&
         !(isValidListWord isValidNatWord wxs).isEmpty then
        let wn := fst3 w
        let wnNat := unaryToNatWord wn
        let wn2 := unaryMulWord wn wn
        let w2n := wn ++ wn
        if (listLengthUnaryWord wxsM == wn2) && (listLengthUnaryWord wxs == w2n) then
          let wBM := intOfNatWord (twoPowNatWord (unary (matrixWidthPoly.eval w.length)))
          let wB := intOfNatWord (twoPowNatWord (unary (rayExpBoundPoly.eval w.length)))
          let wM := sliceIntMatWord wn wxsM wBM
          let wz1 := sliceIntVecWord wxs (encodeNat 0) wn wB
          let wz2 := sliceIntVecWord wxs wnNat wn wB
          if !(rowsHomoWord w wz1 wz2).isEmpty && (matVecEqWord wn wM wz1 wz2).isEmpty
          then [true] else []
        else []
      else []
    else []
  else []

private theorem polyTime_notRayTestedCheck2 (kit : PolyTimeKit) :
    TMPolyTime notRayTestedCheckWord2 := by
  have hq := kit.comp kit.isPair kit.id
  have hp := kit.fst
  have hwxs := kit.snd
  have hp2 := kit.comp kit.isPair hp
  have hw := kit.comp kit.fst hp
  have hwxsM := kit.comp kit.snd hp
  have hv1 := polyTime_isValidPackedRows kit hw
  have hv2 := polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxsM
  have hv3 := polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxs
  have hv := polyTime_and kit hv1 (polyTime_and kit hv2 hv3)
  have hwn := polyTime_fst3 kit hw
  have hwnNat := polyTime_unaryToNat kit hwn
  have hwn2 := polyTime_unaryMul kit hwn hwn
  have hw2n := kit.append hwn hwn
  have hlen := polyTime_and kit (kit.wordEq (polyTime_listLengthUnary kit hwxsM) hwn2)
    (kit.wordEq (polyTime_listLengthUnary kit hwxs) hw2n)
  have hwBM := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit matrixWidthPoly hw))
  have hwB := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit rayExpBoundPoly hw))
  have hwM := polyTime_sliceIntMat kit hwn hwxsM hwBM
  have hwz1 := polyTime_sliceIntVec kit hwxs (kit.const (encodeNat 0)) hwn hwB
  have hwz2 := polyTime_sliceIntVec kit hwxs hwnNat hwn hwB
  have hhom := polyTime_rowsHomo kit hw hwz1 hwz2
  have hneq := kit.comp kit.isEmpty (polyTime_matVecEq kit hwn hwM hwz1 hwz2)
  have hchk := polyTime_and kit hhom hneq
  have hbody := kit.ite hlen (kit.ite hchk (kit.const [true]) (kit.const [])) (kit.const [])
  refine tmpoly_congr (fun q => ?_)
    (kit.ite hq (kit.ite hp2 (kit.ite hv hbody (kit.const [])) (kit.const [])) (kit.const []))
  unfold notRayTestedCheckWord2 isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private theorem notRayTestedCheckWord2_iff (q : Word) :
    (∃ p xs, q = pair p (encodeList encodeNat xs) ∧ notRayTestedPred2 p xs) ↔
      (!(notRayTestedCheckWord2 q).isEmpty) = true := by
  rw [iff_comm]
  constructor
  · intro hq
    unfold notRayTestedCheckWord2 at hq
    by_cases hq_pair : isPair2 q = true
    · rw [if_pos hq_pair] at hq
      obtain ⟨⟨p, wxs⟩, hq_up⟩ := Option.isSome_iff_exists.mp (by simpa [isPair2] using hq_pair)
      have hq_eq : q = pair p wxs := pair_of_unpair hq_up
      subst hq_eq
      simp only [fst_pair, sndWord_pair] at hq
      by_cases hp_pair : isPair2 p = true
      · rw [if_pos hp_pair] at hq
        obtain ⟨⟨w, wxsM⟩, hp_up⟩ := Option.isSome_iff_exists.mp (by simpa [isPair2] using hp_pair)
        have hp_eq : p = pair w wxsM := pair_of_unpair hp_up
        subst hp_eq
        simp only [fst_pair, sndWord_pair] at hq
        by_cases hv : (((!(isValidPackedRowsWord w).isEmpty) &&
            !(isValidListWord isValidNatWord wxsM).isEmpty) &&
            !(isValidListWord isValidNatWord wxs).isEmpty) = true
        · rw [if_pos hv] at hq
          simp only [Bool.and_eq_true] at hv
          obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
          obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists w).mp hv1
          have hdecM := (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff
            isValidNatWord isValidNatWord_eq_true_iff wxsM).mp hv2
          obtain ⟨xsM, hxsM_dec⟩ := Option.isSome_iff_exists.mp hdecM
          have hxsM_eq : wxsM = encodeList encodeNat xsM :=
            (decodeList_eq_some_iff decodeNat_eq_some_iff wxsM xsM).mp hxsM_dec
          subst hxsM_eq
          have hdec := (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff
            isValidNatWord isValidNatWord_eq_true_iff wxs).mp hv3
          obtain ⟨xs, hxs_dec⟩ := Option.isSome_iff_exists.mp hdec
          have hxs_eq : wxs = encodeList encodeNat xs :=
            (decodeList_eq_some_iff decodeNat_eq_some_iff wxs xs).mp hxs_dec
          subst hxs_eq
          have hlenM : listLengthUnaryWord (encodeList encodeNat xsM) = unary xsM.length := by
            rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
          have hlen : listLengthUnaryWord (encodeList encodeNat xs) = unary xs.length := by
            rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
          have hn2 : unaryMulWord (unary n) (unary n) = unary (n * n) := unaryMulWord_unary n n
          have h2n : unary n ++ unary n = unary (2 * n) := by
            rw [unary_add_unary']; congr 1; omega
          rw [packed_fst3' P, unaryToNatWord_unary, hlenM, hlen, hn2, h2n] at hq
          by_cases hl : ((unary xsM.length == unary (n * n)) &&
              (unary xs.length == unary (2 * n))) = true
          · rw [if_pos hl] at hq
            simp only [Bool.and_eq_true, beq_iff_eq] at hl
            have hxsM_len : xsM.length = n * n := unary_injective hl.1
            have hxs_len : xs.length = 2 * n := unary_injective hl.2
            set L := (Decision.encodePackedRows ⟨n, r, P⟩).length
            set BM : ℤ := ((2 ^ matrixWidthPoly.eval L : ℕ) : ℤ)
            set B : ℤ := ((2 ^ rayExpBoundPoly.eval L : ℕ) : ℤ)
            have h2BM : intOfNatWord (twoPowNatWord (unary (matrixWidthPoly.eval L))) = encodeInt BM := by
              rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
            have h2B : intOfNatWord (twoPowNatWord (unary (rayExpBoundPoly.eval L))) = encodeInt B := by
              rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
            rw [h2BM, h2B,
              sliceIntMatWord_spec xsM (le_of_eq hxsM_len.symm) BM,
              sliceIntVecWord_spec xs 0 n (by omega) B,
              sliceIntVecWord_spec xs n n (by omega) B,
              rowsHomoWord_encode P] at hq
            by_cases hhom : ∀ i : Fin r, 0 ≤ P.lhs i (sliceIntVec xs 0 n B, sliceIntVec xs n n B)
            · simp only [if_pos hhom, List.isEmpty_cons, Bool.not_false, Bool.true_and] at hq
              have hmv : (matVecEqWord (unary n) (encodeFinMatrix encodeInt (sliceIntMat xsM 0 n BM))
                  (encodeFinVec encodeInt (sliceIntVec xs 0 n B))
                  (encodeFinVec encodeInt (sliceIntVec xs n n B))).isEmpty = true := by
                split_ifs at hq with hc
                · exact hc
                · simp at hq
              have hne : sliceIntVec xs n n B ≠ matHom (sliceIntMat xsM 0 n BM) (sliceIntVec xs 0 n B) := by
                intro heq
                have ht := (matVecEqWord_spec (sliceIntMat xsM 0 n BM) (sliceIntVec xs 0 n B)
                  (sliceIntVec xs n n B)).mpr heq
                rw [hmv] at ht; simp at ht
              exact ⟨_, xs, rfl, n, r, P, xsM, rfl, hxsM_len, hxs_len, hhom, hne⟩
            · simp [hhom] at hq
          · rw [if_neg hl] at hq; simp at hq
        · rw [if_neg hv] at hq; simp at hq
      · rw [if_neg hp_pair] at hq; simp at hq
    · rw [if_neg hq_pair] at hq; simp at hq
  · rintro ⟨p, xs, rfl, n, r, P, xsM, rfl, hxsM_len, hxs_len, hhom, hne⟩
    unfold notRayTestedCheckWord2
    have hq_pair : isPair2 (pair (pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xsM))
        (encodeList encodeNat xs)) = true := by simp [isPair2, unpair_pair]
    have hp_pair : isPair2 (pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xsM)) = true := by
      simp [isPair2, unpair_pair]
    have hv1 : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hv2 : (!(isValidListWord isValidNatWord (encodeList encodeNat xsM)).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
        isValidNatWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeNat_encodeNat]; rfl)
    have hv3 : (!(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
        isValidNatWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeNat_encodeNat]; rfl)
    have hlenM : listLengthUnaryWord (encodeList encodeNat xsM) = unary xsM.length := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    have hlen : listLengthUnaryWord (encodeList encodeNat xs) = unary xs.length := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    have hn2 : unaryMulWord (unary n) (unary n) = unary (n * n) := unaryMulWord_unary n n
    have h2n : unary n ++ unary n = unary (2 * n) := by rw [unary_add_unary']; congr 1; omega
    set L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    set BM : ℤ := ((2 ^ matrixWidthPoly.eval L : ℕ) : ℤ)
    set B : ℤ := ((2 ^ rayExpBoundPoly.eval L : ℕ) : ℤ)
    have h2BM : intOfNatWord (twoPowNatWord (unary (matrixWidthPoly.eval L))) = encodeInt BM := by
      rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
    have h2B : intOfNatWord (twoPowNatWord (unary (rayExpBoundPoly.eval L))) = encodeInt B := by
      rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
    dsimp only [L] at h2BM h2B
    have hmv_empty : (matVecEqWord (unary n) (encodeFinMatrix encodeInt (Matrix.of (sliceIntMat xsM 0 n BM)))
        (encodeFinVec encodeInt (sliceIntVec xs 0 n B))
        (encodeFinVec encodeInt (sliceIntVec xs n n B))).isEmpty = true := by
      by_contra hnot
      have hne_false : (!(matVecEqWord (unary n) (encodeFinMatrix encodeInt (Matrix.of (sliceIntMat xsM 0 n BM)))
          (encodeFinVec encodeInt (sliceIntVec xs 0 n B))
          (encodeFinVec encodeInt (sliceIntVec xs n n B))).isEmpty) = true := by
        cases h : (matVecEqWord _ _ _ _).isEmpty <;> simp_all
      exact hne ((matVecEqWord_spec (Matrix.of (sliceIntMat xsM 0 n BM)) _ _).mp hne_false)
    rw [if_pos hq_pair]
    simp only [fst_pair, sndWord_pair, hp_pair, ↓reduceIte, hv1, hv2, hv3, Bool.and_self,
      packed_fst3' P, unaryToNatWord_unary, hlenM, hlen, hn2, h2n, hxsM_len, hxs_len,
      beq_self_eq_true, h2BM, h2B,
      sliceIntMatWord_spec xsM (le_of_eq hxsM_len.symm) BM,
      sliceIntVecWord_spec xs 0 n (by omega) B,
      sliceIntVecWord_spec xs n n (by omega) B,
      rowsHomoWord_encode P, if_pos hhom, hmv_empty, Bool.and_self]
    simp

/-- Language of valid serialized `Rows n r` having `∃ M, Labels.RealDeviation P M`. -/
def realDeviationPackedLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    w = Decision.encodePackedRows ⟨n, r, P⟩ ∧
    (∃ M : Vec n →+ Vec n, Labels.RealDeviation P M)

theorem realDeviationPackedLang_inPSPACE :
    InPSPACE Turing.turingCostModel realDeviationPackedLang := by
  let kit := RegDSL.regDSL_kit
  have hnot_bl : HasBinaryLoop (fun q => ∃ p xs, q = pair p (encodeList encodeNat xs) ∧ notRayTestedPred2 p xs) :=
    HasBinaryLoop.ofPolyTimeBool (polyTime_notRayTestedCheck2 kit) notRayTestedCheckWord2_iff
  let dim2Fn : Word → ℕ := fun p =>
    if isPair2 p then if !(isValidPackedRowsWord (fst p)).isEmpty then 2 * (fst3 (fst p)).length else 0 else 0
  let bound2Fn : Word → ℕ := fun p =>
    if isPair2 p then 2 * (2 ^ rayExpBoundPoly.eval (fst p).length) + 1 else 1
  have hdim2_pt : TMPolyTime (fun p => unary (dim2Fn p)) := by
    have hp := kit.comp kit.isPair kit.id
    have hw := kit.fst
    have hwn := polyTime_fst3 kit hw
    have h2n := kit.append hwn hwn
    refine tmpoly_congr (fun p => ?_)
      (kit.ite hp (kit.ite (polyTime_isValidPackedRows kit hw) h2n (kit.const [])) (kit.const []))
    unfold dim2Fn
    simp only [isPair2, not_isEmpty_ite_bool, not_isEmpty_boolWord]
    by_cases hp0 : (unpair p).isSome = true
    · rw [if_pos hp0, if_pos hp0]
      by_cases hv : (!(isValidPackedRowsWord (fst p)).isEmpty) = true
      · obtain ⟨n, r, P, hfp⟩ := (isValidPackedRowsWord_iff_exists (fst p)).mp hv
        rw [if_pos hv, if_pos hv, hfp, packed_fst3' P, unary_add_unary']
        simp [show n + n = 2 * n from by omega]
      · rw [if_neg hv, if_neg hv]; rfl
    · rw [if_neg hp0, if_neg hp0]; rfl
  have hbound2_pt : TMPolyTime (fun p => encodeNat (bound2Fn p)) := by
    have hp := kit.comp kit.isPair kit.id
    have hwB := polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit rayExpBoundPoly kit.fst)
    have hval := polyTime_natAdd kit (polyTime_natAdd kit hwB hwB) (kit.const (encodeNat 1))
    refine tmpoly_congr (fun p => ?_) (kit.ite hp hval (kit.const (encodeNat 1)))
    unfold bound2Fn
    simp only [isPair2, not_isEmpty_ite_bool, not_isEmpty_boolWord]
    by_cases hp0 : (unpair p).isSome = true
    · rw [if_pos hp0, if_pos hp0, twoPowNatWord_unary, natAddWord_encodeNat, natAddWord_encodeNat]
      congr 1; omega
    · rw [if_neg hp0, if_neg hp0]
  have hbound2_pos : ∀ p, 0 < bound2Fn p := fun p => by
    unfold bound2Fn; split_ifs <;> omega
  have hex2 := HasBinaryLoop.existsBoundedTuple notRayTestedPred2 hnot_bl dim2Fn bound2Fn
    hdim2_pt hbound2_pt hbound2_pos
  let rayGoodPred : Word → List ℕ → Prop := fun w xsM =>
    ∃ (n r : ℕ) (P : Rows n r),
      w = Decision.encodePackedRows ⟨n, r, P⟩ ∧
      xsM.length = n * n ∧
      ¬ (∃ xs, xs.length = dim2Fn (pair w (encodeList encodeNat xsM)) ∧
        (∀ c ∈ xs, c < bound2Fn (pair w (encodeList encodeNat xsM))) ∧
        notRayTestedPred2 (pair w (encodeList encodeNat xsM)) xs)
  let validWMWord : Word → Word := fun p =>
    if isPair2 p then
      let w := fst p; let wxsM := sndWord p
      if !(isValidPackedRowsWord w).isEmpty && !(isValidListWord isValidNatWord wxsM).isEmpty then
        let wn := fst3 w
        if listLengthUnaryWord wxsM == unaryMulWord wn wn then [true] else []
      else []
    else []
  have hvalidWM_pt : TMPolyTime validWMWord := by
    have hp := kit.comp kit.isPair kit.id
    have hw := kit.fst
    have hwxsM := kit.snd
    have hv := polyTime_and kit (polyTime_isValidPackedRows kit hw)
      (polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxsM)
    have hwn := polyTime_fst3 kit hw
    have hlen := kit.wordEq (polyTime_listLengthUnary kit hwxsM) (polyTime_unaryMul kit hwn hwn)
    refine tmpoly_congr (fun p => ?_)
      (kit.ite hp (kit.ite hv (kit.ite hlen (kit.const [true]) (kit.const [])) (kit.const [])) (kit.const []))
    unfold validWMWord isPair2
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  have hvalidWM_bl : HasBinaryLoop (fun p =>
      ∃ (w : Word) (xsM : List ℕ), p = pair w (encodeList encodeNat xsM) ∧
        (∃ (n r : ℕ) (P : Rows n r), w = Decision.encodePackedRows ⟨n, r, P⟩ ∧ xsM.length = n * n)) := by
    refine HasBinaryLoop.ofPolyTimeBool hvalidWM_pt (fun p => ?_)
    rw [iff_comm]
    constructor
    · intro hp
      unfold validWMWord at hp
      by_cases hp0 : isPair2 p = true
      · rw [if_pos hp0] at hp
        obtain ⟨⟨w, wxsM⟩, hup⟩ := Option.isSome_iff_exists.mp (by simpa [isPair2] using hp0)
        have hp_eq := pair_of_unpair hup; subst hp_eq
        simp only [fst_pair, sndWord_pair] at hp
        by_cases hv : ((!(isValidPackedRowsWord w).isEmpty) &&
            !(isValidListWord isValidNatWord wxsM).isEmpty) = true
        · rw [if_pos hv] at hp
          simp only [Bool.and_eq_true] at hv
          obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists w).mp hv.1
          have hdec := (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff
            isValidNatWord isValidNatWord_eq_true_iff wxsM).mp hv.2
          obtain ⟨xsM, hdec_eq⟩ := Option.isSome_iff_exists.mp hdec
          have hxsM_eq := (decodeList_eq_some_iff decodeNat_eq_some_iff wxsM xsM).mp hdec_eq
          subst hxsM_eq
          have hlen : listLengthUnaryWord (encodeList encodeNat xsM) = unary xsM.length := by
            rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
          rw [packed_fst3' P, hlen, unaryMulWord_unary] at hp
          by_cases hleq : (unary xsM.length == unary (n * n)) = true
          · exact ⟨_, xsM, rfl, n, r, P, rfl, unary_injective (beq_iff_eq.mp hleq)⟩
          · rw [if_neg hleq] at hp; simp at hp
        · rw [if_neg hv] at hp; simp at hp
      · rw [if_neg hp0] at hp; simp at hp
    · rintro ⟨w, xsM, rfl, n, r, P, rfl, hlen⟩
      unfold validWMWord
      have hp0 : isPair2 (pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xsM)) = true := by
        simp [isPair2, unpair_pair]
      have hv1 : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
        (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
      have hv2 : (!(isValidListWord isValidNatWord (encodeList encodeNat xsM)).isEmpty) = true :=
        (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
          isValidNatWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeNat_encodeNat]; rfl)
      have hl : listLengthUnaryWord (encodeList encodeNat xsM) = unary xsM.length := by
        rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
      rw [if_pos hp0]
      simp [fst_pair, sndWord_pair, hv1, hv2, packed_fst3' P, hl, hlen, unaryMulWord_unary]
  have hrayGood_pair : HasBinaryLoop (fun p => ∃ w xsM, p = pair w (encodeList encodeNat xsM) ∧ rayGoodPred w xsM) := by
    refine HasBinaryLoop.congr (fun p => ?_) (HasBinaryLoop.inter hvalidWM_bl (HasBinaryLoop.co hex2))
    constructor
    · rintro ⟨⟨w, xsM, rfl, n, r, P, rfl, hlen⟩, hco⟩
      exact ⟨_, xsM, rfl, n, r, P, rfl, hlen, hco⟩
    · rintro ⟨w, xsM, rfl, n, r, P, rfl, hlen, hgood⟩
      exact ⟨⟨_, xsM, rfl, n, r, P, rfl, hlen⟩, hgood⟩
  let dimMFn : Word → ℕ := fun w =>
    if !(isValidPackedRowsWord w).isEmpty then (fst3 w).length * (fst3 w).length else 0
  let boundMFn : Word → ℕ := fun w => 2 * (2 ^ matrixWidthPoly.eval w.length) + 1
  have hdimM_pt : TMPolyTime (fun w => unary (dimMFn w)) := by
    have hwn := polyTime_fst3 kit kit.id
    refine tmpoly_congr (fun w => ?_)
      (kit.ite (polyTime_isValidPackedRows kit kit.id) (polyTime_unaryMul kit hwn hwn) (kit.const []))
    unfold dimMFn
    by_cases hv : (!(isValidPackedRowsWord w).isEmpty) = true
    · obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists w).mp hv
      rw [if_pos hv, if_pos hv, packed_fst3' P, unaryMulWord_unary, length_unary]
    · rw [if_neg hv, if_neg hv]; rfl
  have hboundM_pt : TMPolyTime (fun w => encodeNat (boundMFn w)) := by
    have hwBM := polyTime_twoPowNat kit (polyTime_unaryPolyEval kit matrixWidthPoly)
    refine tmpoly_congr (fun w => ?_) (polyTime_natAdd kit (polyTime_natAdd kit hwBM hwBM) (kit.const (encodeNat 1)))
    dsimp only [boundMFn]
    rw [twoPowNatWord_unary, natAddWord_encodeNat, natAddWord_encodeNat]
    congr 1; omega
  have hboundM_pos : ∀ w, 0 < boundMFn w := fun _ => by dsimp only [boundMFn]; omega
  have hrayGood_ps : InPSPACE Turing.turingCostModel
      (fun w => ∃ xsM, xsM.length = dimMFn w ∧ (∀ c ∈ xsM, c < boundMFn w) ∧ rayGoodPred w xsM) :=
    (HasBinaryLoop.existsBoundedTuple rayGoodPred hrayGood_pair dimMFn boundMFn
      hdimM_pt hboundM_pt hboundM_pos).toInPSPACE
  have hcomb := inPSPACE_union (inPSPACE_inter feasiblePackedLang_inPSPACE hrayGood_ps) notFeasiblePackedLang_inPSPACE
  have hlang : (fun w => (feasiblePackedLang w ∧
        (∃ xsM, xsM.length = dimMFn w ∧ (∀ c ∈ xsM, c < boundMFn w) ∧ rayGoodPred w xsM)) ∨
        (validPackedRowsLang w ∧ ¬ feasiblePackedLang w)) = realDeviationPackedLang := by
    funext w
    apply propext
    constructor
    · rintro (⟨⟨n, r, P, rfl, hfeas⟩, ⟨xsM, _, hxsM_bd, n', r', P', heq, hxsM_len, hno⟩⟩ |
          ⟨⟨n, r, P, rfl⟩, hnf⟩)
      · have hcongr := Decision.encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hcongr
        obtain ⟨rfl, hs2⟩ := hcongr
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨rfl, hs3⟩ := hs2
        cases hs3
        let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
        let BM : ℤ := ((2 ^ matrixWidthPoly.eval L : ℕ) : ℤ)
        let B : ℤ := ((2 ^ rayExpBoundPoly.eval L : ℕ) : ℤ)
        let M := sliceIntMat xsM 0 n BM
        have hM_bd : Labels.MatrixSize (matHom M) (matrixWidthPoly.eval L) := by
          intro i j
          rw [matHom_unitVec, Labels.small_iff]
          have hlt : i.val * n + j.val < xsM.length := by
            have hmul : i.val * n + n ≤ n * n := by
              simpa [Nat.succ_mul] using Nat.mul_le_mul_right n i.isLt
            omega
          dsimp only [M]
          rw [sliceIntMat, zero_add, List.getD_eq_getElem _ _ hlt]
          have hmem := hxsM_bd _ (List.getElem_mem hlt)
          dsimp only [boundMFn] at hmem
          have h1 : |((xsM[i.val * n + j.val] : ℤ) - BM)| ≤ ((2 ^ matrixWidthPoly.eval L : ℕ) : ℤ) :=
            abs_le.mpr (by dsimp only [BM, L] at hmem ⊢; omega)
          rw [Int.abs_eq_natAbs] at h1
          exact Int.ofNat_le.mp h1
        have htested : Labels.Tested P (matHom M) (Labels.inputBits P) := by
          intro z hz
          obtain ⟨hb, hpos⟩ := (Labels.rays_iff P z).mp hz
          have hray_le : IntegerHull.Box.rayExponent n (Labels.inputBits P) ≤ rayExpBoundPoly.eval L :=
            le_rayExpBoundPoly P
          have hz1_bd : ∀ j, (z.1 j).natAbs ≤ 2 ^ rayExpBoundPoly.eval L := fun j =>
            (hb.1 j).trans (Nat.pow_le_pow_right (by decide) hray_le)
          have hz2_bd : ∀ j, (z.2 j).natAbs ≤ 2 ^ rayExpBoundPoly.eval L := fun j =>
            (hb.2 j).trans (Nat.pow_le_pow_right (by decide) hray_le)
          let xs : List ℕ := List.ofFn (fun j : Fin n => (z.1 j + B).toNat) ++
            List.ofFn (fun j : Fin n => (z.2 j + B).toNat)
          have hv : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
            (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
          have hdim_eq : dim2Fn (pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xsM)) = 2 * n := by
            dsimp only [dim2Fn]
            rw [if_pos (by simp [isPair2, unpair_pair]), fst_pair, if_pos hv, packed_fst3' P, length_unary]
          have hbd_eq : bound2Fn (pair (Decision.encodePackedRows ⟨n, r, P⟩) (encodeList encodeNat xsM)) =
              2 * (2 ^ rayExpBoundPoly.eval L) + 1 := by
            dsimp only [bound2Fn]
            rw [if_pos (by simp [isPair2, unpair_pair]), fst_pair]
          have hz1_eq : sliceIntVec xs 0 n B = z.1 := by
            ext j
            have hlt : j.val < xs.length := by simp [xs]; omega
            rw [sliceIntVec, zero_add, List.getD_eq_getElem _ _ hlt]
            simp only [xs]
            rw [List.getElem_append_left (by simp [j.isLt])]
            simp only [List.getElem_ofFn, Fin.eta]
            have hv1 := (int_bounds_of_natAbs_le (hz1_bd j)).1
            dsimp only [B]; omega
          have hz2_eq : sliceIntVec xs n n B = z.2 := by
            ext j
            have hlt : n + j.val < xs.length := by simp [xs]
            rw [sliceIntVec, List.getD_eq_getElem _ _ hlt]
            simp only [xs]
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.eta]
            have hv1 := (int_bounds_of_natAbs_le (hz2_bd j)).1
            dsimp only [B]; omega
          by_contra hne
          apply hno
          refine ⟨xs, by rw [hdim_eq]; simp only [xs, List.length_append, List.length_ofFn]; omega,
            ?_, n, r, P, xsM, rfl, hxsM_len, by simp only [xs, List.length_append, List.length_ofFn]; omega, ?_⟩
          · intro c hc
            rw [hbd_eq]
            simp only [xs, List.mem_append, List.mem_ofFn] at hc
            rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · have hv1 := int_bounds_of_natAbs_le (hz1_bd j)
              dsimp only [B]; omega
            · have hv1 := int_bounds_of_natAbs_le (hz2_bd j)
              dsimp only [B]; omega
          · dsimp only [L, BM, B, M] at hz1_eq hz2_eq ⊢
            change (∀ i, 0 ≤ P.lhs i (sliceIntVec xs 0 n _, sliceIntVec xs n n _)) ∧
              sliceIntVec xs n n _ ≠ matHom (sliceIntMat xsM 0 n _) (sliceIntVec xs 0 n _)
            rw [hz1_eq, hz2_eq]
            exact ⟨hpos, fun hEq => hne hEq⟩
        exact ⟨n, r, P, rfl, matHom M, Labels.real_of_tested P (matHom M) (Labels.input_height P) hM_bd htested⟩
      · refine ⟨n, r, P, rfl, 0, ⟨0, fun x y hxy => ?_⟩⟩
        exfalso
        apply hnf
        exact ⟨n, r, P, rfl, (feasibleQ_iff_overReal P).mpr ⟨x, y, hxy⟩⟩
    · rintro ⟨n, r, P, rfl, hdev⟩
      by_cases hfeas : Feasibleℚ P
      · left
        refine ⟨⟨n, r, P, rfl, hfeas⟩, ?_⟩
        obtain ⟨hreal, hmsize⟩ := Labels.choose_matrix P hdev
        let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
        let BM : ℤ := ((2 ^ matrixWidthPoly.eval L : ℕ) : ℤ)
        have hmw_le : Labels.matrixWidth P ≤ matrixWidthPoly.eval L := (labels_guess_polyBounded P).2.1
        let M_mat : Fin n → Fin n → ℤ := fun i j => Labels.chosen P (Rows.unitVec j) i
        have hM_bd : ∀ i j, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval L := fun i j =>
          (Labels.small_iff.mp (hmsize i j)).trans (Nat.pow_le_pow_right (by decide) hmw_le)
        let xsM : List ℕ := List.ofFn fun idx : Fin (n * n) =>
          if h0 : n = 0 then 0 else
          (M_mat ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
            ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h0)⟩ + BM).toNat
        refine ⟨xsM, ?_, ?_, n, r, P, rfl, ?_, ?_⟩
        · have hv : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
            (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
          dsimp only [dimMFn]
          rw [if_pos hv, packed_fst3' P, length_unary]
          simp [xsM]
        · intro c hc
          simp only [xsM, List.mem_ofFn] at hc
          obtain ⟨idx, rfl⟩ := hc
          dsimp only [boundMFn]
          split_ifs with h0
          · positivity
          · let i₀ : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
            let j₀ : Fin n := ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h0)⟩
            have hv1 := int_bounds_of_natAbs_le (hM_bd i₀ j₀)
            dsimp only [BM, L, i₀, j₀] at hv1 ⊢; omega
        · simp [xsM]
        · rintro ⟨xs, hxs_len_dim, hxs_bd, n', r', P', xsM', hpeq, hxsM'_len, hxs_len, hhom, hne⟩
          have hpeq1 := congrArg fst hpeq
          have hpeq2 := congrArg sndWord hpeq
          simp only [fst_pair, sndWord_pair] at hpeq1 hpeq2
          have hcongr := Decision.encodePackedRows_injective hpeq1
          simp only [Sigma.mk.inj_iff] at hcongr
          obtain ⟨rfl, hs2⟩ := hcongr
          simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
          obtain ⟨rfl, hs3⟩ := hs2
          cases hs3
          have hxsM_eq : xsM = xsM' := encodeNatList_inj hpeq2
          subst hxsM_eq
          have hM_eq : sliceIntMat xsM 0 n BM = M_mat := by
            ext i j
            have hn0 : n ≠ 0 := by intro h0; exact absurd i.isLt (by omega)
            have hidx_lt : i.val * n + j.val < n * n := by
              have := Nat.add_lt_add_left j.isLt (i.val * n)
              have hmul : i.val * n + n ≤ n * n := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right n i.isLt
              omega
            have hlen_xsM : xsM.length = n * n := by simp [xsM]
            rw [sliceIntMat, zero_add, List.getD_eq_getElem _ _ (by omega)]
            simp only [xsM, List.getElem_ofFn, dif_neg hn0]
            have hdiv : (i.val * n + j.val) / n = i.val := by
              rw [mul_comm (i.val) n, Nat.mul_add_div (Nat.pos_of_ne_zero hn0), Nat.div_eq_of_lt j.isLt, add_zero]
            have hmod : (i.val * n + j.val) % n = j.val := by
              rw [mul_comm (i.val) n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            have hv1 := (int_bounds_of_natAbs_le (hM_bd i j)).1
            have hfin1 : (⟨(i.val * n + j.val) / n, Nat.div_lt_of_lt_mul hidx_lt⟩ : Fin n) = i :=
              Fin.ext hdiv
            have hfin2 : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩ : Fin n) = j :=
              Fin.ext hmod
            rw [hfin1, hfin2]; omega
          have hhom_M : matHom (sliceIntMat xsM 0 n BM) = Labels.chosen P := by
            rw [hM_eq]
            refine AddMonoidHom.ext fun x => funext fun i => ?_
            rw [Labels.entry (Labels.chosen P) x i, matHom]
            simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, M_mat]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hhom_M] at hne
          exact hne (eq_of_realDeviation_nonneg P (Labels.chosen P) hreal hfeas _ hhom)
      · right
        exact ⟨⟨n, r, P, rfl⟩, fun ⟨_, _, P', heq, hf⟩ => hfeas (by
          have hcongr := Decision.encodePackedRows_injective heq
          simp only [Sigma.mk.inj_iff] at hcongr
          obtain ⟨rfl, hs2⟩ := hcongr
          simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
          obtain ⟨rfl, hs3⟩ := hs2
          cases hs3; exact hf)⟩
  exact hlang ▸ hcomb

/-! ### Part 2: Algebraic, Spectral & Polynomial-Bit Lemmas for Proposition 68 Certificates -/

private theorem coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Any monic polynomial `fQ : ℚ[X]` dividing `χ.map (algebraMap ℤ ℚ)` for monic `χ : ℤ[X]`
comes from a monic integer polynomial `f : ℤ[X]`. -/
theorem monic_int_of_rat_dvd {χ : ℤ[X]} (hχ : χ.Monic) {fQ : ℚ[X]} (hfQ : fQ.Monic)
    (hdvd : fQ ∣ χ.map (algebraMap ℤ ℚ)) :
    ∃ f : ℤ[X], f.Monic ∧ fQ = f.map (algebraMap ℤ ℚ) := by
  have hsp : Polynomial.Splits (fQ.map (algebraMap ℚ ℂ)) :=
    IsAlgClosed.splits _
  obtain ⟨r, hr⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
  have hlead_map : (fQ.map (algebraMap ℚ ℂ)).leadingCoeff = 1 := by
    rw [Polynomial.Monic.leadingCoeff (hfQ.map _)]
  rw [hlead_map, Polynomial.C_1, one_mul] at hr
  have hroot_int : ∀ μ ∈ r, IsIntegral ℤ μ := by
    intro μ hμ
    have hμ0 : Polynomial.eval μ (fQ.map (algebraMap ℚ ℂ)) = 0 := by
      rw [hr, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero
        (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C μ, Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩, by simp⟩)
    have hdvdC : fQ.map (algebraMap ℚ ℂ) ∣ χ.map (algebraMap ℤ ℂ) := by
      have hmap : χ.map (algebraMap ℤ ℂ) = (χ.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]; congr 1
      rw [hmap]
      exact Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
    obtain ⟨Q, hQ⟩ := hdvdC
    have hχ0 : Polynomial.aeval μ χ = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ, Polynomial.eval_mul, hμ0, zero_mul]
    exact ⟨χ, hχ, hχ0⟩
  have hprod_int : ∀ (s : Multiset ℂ) (i : ℕ), (∀ μ ∈ s, IsIntegral ℤ μ) →
      IsIntegral ℤ ((s.map fun a => Polynomial.X - Polynomial.C a).prod.coeff i) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro i _
      simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
      split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
    | cons a s ih =>
      intro i hs
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
      refine IsIntegral.sum _ fun p _ => IsIntegral.mul ?_ (ih p.2 fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
      have ha : IsIntegral ℤ a := hs a (Multiset.mem_cons_self a s)
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      exact IsIntegral.sub (by split_ifs <;> [exact isIntegral_one; exact isIntegral_zero])
        (by split_ifs <;> [exact ha; exact isIntegral_zero])
  have hcoeff_int : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = fQ.coeff i := by
    intro i
    have hintC : IsIntegral ℤ ((fQ.coeff i : ℚ) : ℂ) := by
      have hce : ((fQ.coeff i : ℚ) : ℂ) = (fQ.map (algebraMap ℚ ℂ)).coeff i := by
        simp [Polynomial.coeff_map]
      rw [hce, hr]
      exact hprod_int r i hroot_int
    have hintQ : IsIntegral ℤ (fQ.coeff i) := by
      obtain ⟨P, hPm, hP0⟩ := hintC
      refine ⟨P, hPm, (algebraMap ℚ ℂ).injective ?_⟩
      rw [map_zero, ← hP0]
      simp only [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
    exact IsIntegrallyClosed.isIntegral_iff.mp hintQ
  choose c hc using hcoeff_int
  refine ⟨∑ i ∈ Finset.range (fQ.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i, ?_, ?_⟩
  · have hdeg : (∑ i ∈ Finset.range (fQ.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i).natDegree =
        fQ.natDegree := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      · rw [coeff_finset_sum]
        simp only [Polynomial.coeff_C_mul_X_pow]
        have h1 : (c fQ.natDegree : ℚ) = 1 := by
          rw [hc fQ.natDegree]
          exact hfQ.leadingCoeff
        have hne : c fQ.natDegree ≠ 0 := fun h0 => by rw [h0, Int.cast_zero] at h1; norm_num at h1
        simpa [Finset.mem_range, Nat.lt_succ_self] using hne
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_finset_sum]
    have h1 : (c fQ.natDegree : ℚ) = 1 := (hc fQ.natDegree).trans hfQ.leadingCoeff
    have hcz : c fQ.natDegree = 1 := Int.cast_injective (h1.trans Int.cast_one.symm)
    simpa [Polynomial.coeff_C_mul_X_pow, Finset.mem_range, Nat.lt_succ_self] using hcz
  · ext i
    rw [Polynomial.coeff_map, coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < fQ.natDegree + 1
    · simp [hi, hc i]
    · have hi' : fQ.natDegree < i := by omega
      simp [hi, Polynomial.coeff_eq_zero_of_natDegree_lt hi']

/-- Vieta coefficient bound for any monic `f : ℤ[X]` whose rational cast divides a nonzero
integer polynomial `χ : ℤ[X]` of degree `≤ D` and coefficients bounded by `2 ^ B`. -/
theorem vieta_monic_factor_bound {χ f : ℤ[X]} (hχ : χ ≠ 0) {D B : ℕ}
    (hdegχ : χ.natDegree ≤ D) (hcoeffχ : ∀ i, (χ.coeff i).natAbs ≤ 2 ^ B)
    (hf : f.Monic) (hdvd : f.map (algebraMap ℤ ℚ) ∣ χ.map (algebraMap ℤ ℚ)) :
    f.natDegree ≤ D ∧ ∀ i, (f.coeff i).natAbs ≤ 2 ^ (D * (B + 2) + D) := by
  have hχQ_ne : χ.map (algebraMap ℤ ℚ) ≠ 0 :=
    fun h => hχ (Polynomial.map_injective _ (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) (by simpa using h))
  have hdeg_le : f.natDegree ≤ D := by
    have hd := Polynomial.natDegree_le_of_dvd hdvd hχQ_ne
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)),
      Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ))] at hd
    exact hd.trans hdegχ
  refine ⟨hdeg_le, fun i => ?_⟩
  have hsp : Polynomial.Splits (f.map (algebraMap ℤ ℂ)) := IsAlgClosed.splits _
  obtain ⟨r, hr⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
  have hlead : (f.map (algebraMap ℤ ℂ)).leadingCoeff = 1 :=
    (hf.map (algebraMap ℤ ℂ)).leadingCoeff
  rw [hlead, Polynomial.C_1, one_mul] at hr
  have hrcard : r.card ≤ D := by
    have hc := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
      Polynomial.natDegree_multiset_prod_of_monic _
        (fun _ hm => by rcases Multiset.mem_map.mp hm with ⟨μ, _, rfl⟩; exact Polynomial.monic_X_sub_C μ)] at hc
    have hsum : (Multiset.map Polynomial.natDegree (Multiset.map (fun x : ℂ => Polynomial.X - Polynomial.C x) r)).sum =
        r.card := by
      rw [Multiset.map_map]
      simp [Polynomial.natDegree_X_sub_C]
    rw [hsum] at hc
    omega
  have hroots : ∀ μ ∈ r, ‖μ‖ ≤ (2 : ℝ) ^ (B + 1) := by
    intro μ hμ
    have hfμ : Polynomial.aeval μ f = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hr, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero
        (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C μ, Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩, by simp⟩)
    have hχμ : Polynomial.aeval μ χ = 0 := by
      have hdvdC : f.map (algebraMap ℤ ℂ) ∣ χ.map (algebraMap ℤ ℂ) := by
        have h1 : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) := by
          rw [Polynomial.map_map]; congr 1
        have h2 : χ.map (algebraMap ℤ ℂ) = (χ.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) := by
          rw [Polynomial.map_map]; congr 1
        rw [h1, h2]
        exact Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
      obtain ⟨Q, hQ⟩ := hdvdC
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ, Polynomial.eval_mul]
      rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hfμ
      rw [hfμ, zero_mul]
    exact SLC.Routes.ShortA5Bounds.int_poly_complex_root_le hχ hcoeffχ hχμ
  have hprod_bd : ∀ (s : Multiset ℂ) (k : ℕ), (∀ μ ∈ s, ‖μ‖ ≤ (2 : ℝ) ^ (B + 1)) →
      ‖((s.map fun a => Polynomial.X - Polynomial.C a).prod.coeff k)‖ ≤
        ((s.card.choose k : ℕ) : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (s.card - k) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro k _
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_one]
    | cons a s ih =>
      intro k hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      have ha : ‖a‖ ≤ (2 : ℝ) ^ (B + 1) := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ μ ∈ s, ‖μ‖ ≤ (2 : ℝ) ^ (B + 1) := fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (norm_sub_le _ _).trans ?_
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, norm_zero, zero_add, norm_mul,
          Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ]
        calc
          ‖a‖ * ‖(Multiset.map (fun x => Polynomial.X - Polynomial.C x) s).prod.coeff 0‖
            ≤ (2 : ℝ) ^ (B + 1) * (((s.card.choose 0 : ℕ) : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (s.card - 0)) :=
              mul_le_mul ha (ih 0 hs') (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (B + 1) * ((2 : ℝ) ^ (B + 1)) ^ s.card := by simp
          _ = ((2 : ℝ) ^ (B + 1)) ^ s.card * (2 : ℝ) ^ (B + 1) := mul_comm _ _
      | succ k =>
        rw [Polynomial.coeff_X_mul, norm_mul]
        have ih1 := ih k hs'
        have ih2 := ih (k + 1) hs'
        have h2p : ‖a‖ * ‖((s.map fun x => Polynomial.X - Polynomial.C x).prod).coeff (k + 1)‖ ≤
            (s.card.choose (k + 1) : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (s.card - k) := by
          rcases lt_or_ge s.card (k + 1) with hlt | hge
          · rw [Nat.choose_eq_zero_of_lt hlt]
            have hdeg_s : ((s.map fun x => Polynomial.X - Polynomial.C x).prod).natDegree ≤ s.card := by
              rw [Polynomial.natDegree_multiset_prod_of_monic _
                (fun _ hm => by rcases Multiset.mem_map.mp hm with ⟨μ, _, rfl⟩; exact Polynomial.monic_X_sub_C μ),
                Multiset.map_map]
              simp [Polynomial.natDegree_X_sub_C]
            have hc0 : ((s.map fun x => Polynomial.X - Polynomial.C x).prod).coeff (k + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_s.trans_lt hlt)
            simp [hc0]
          · have hsub : s.card - (k + 1) + 1 = s.card - k := by omega
            calc
              ‖a‖ * ‖((s.map fun x => Polynomial.X - Polynomial.C x).prod).coeff (k + 1)‖
                ≤ (2 : ℝ) ^ (B + 1) * ((s.card.choose (k + 1) : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (s.card - (k + 1))) :=
                  mul_le_mul ha ih2 (norm_nonneg _) (by positivity)
              _ = (s.card.choose (k + 1) : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (s.card - (k + 1) + 1) := by
                  rw [pow_succ']; ring
              _ = (s.card.choose (k + 1) : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (s.card - k) := by rw [hsub]
        have hch : (s.card + 1).choose (k + 1) = s.card.choose k + s.card.choose (k + 1) := by
          rw [Nat.choose_succ_succ, add_comm]
        rw [Nat.add_sub_add_right, hch, Nat.cast_add, add_mul]
        linarith
  have hi_bd := hprod_bd r i hroots
  have hce : ‖((f.map (algebraMap ℤ ℂ)).coeff i)‖ = ((f.coeff i).natAbs : ℝ) := by
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast]
  rw [← hr, hce] at hi_bd
  have hch_le : (r.card.choose i : ℝ) ≤ (2 : ℝ) ^ D := by
    exact_mod_cast (Nat.choose_le_two_pow r.card i).trans (Nat.pow_le_pow_right (by decide) hrcard)
  have hpow_le : ((2 : ℝ) ^ (B + 1)) ^ (r.card - i) ≤ (2 : ℝ) ^ (D * (B + 1)) := by
    calc
      ((2 : ℝ) ^ (B + 1)) ^ (r.card - i) ≤ ((2 : ℝ) ^ (B + 1)) ^ D :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hrcard)
      _ = (2 : ℝ) ^ (D * (B + 1)) := by rw [← pow_mul, mul_comm]
  have hcomb_bd : ((f.coeff i).natAbs : ℝ) ≤ (2 : ℝ) ^ (D * (B + 2) + D) := by
    calc
      ((f.coeff i).natAbs : ℝ) ≤ (r.card.choose i : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ (r.card - i) := hi_bd
      _ ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ (D * (B + 1)) :=
          mul_le_mul hch_le hpow_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (D + D * (B + 1)) := (pow_add _ _ _).symm
      _ = (2 : ℝ) ^ (D * (B + 2)) := by congr 1; ring
      _ ≤ (2 : ℝ) ^ (D * (B + 2) + D) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast hcomb_bd

/-- Explicit `Polynomial ℕ` bounding `T.charpoly` coefficients in `n + B`. -/
def charpolyWidthPoly : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.X * (Polynomial.X + Polynomial.C 2)

theorem charpoly_Z_bound {n B : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hT : ∀ i j, (T i j).natAbs ≤ 2 ^ B) :
    T.charpoly.Monic ∧ T.charpoly.natDegree = n ∧
      ∀ i, (T.charpoly.coeff i).natAbs ≤ 2 ^ (charpolyWidthPoly.eval (n + B)) := by
  refine ⟨Matrix.charpoly_monic T, by simp, fun i => ?_⟩
  have hA_H : SLC.Uniform.Heights (Matrix.charmatrix T) (2 ^ (B + 1)) := by
    intro a b c
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs with hab
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      have hTb : |T a b| ≤ (2 : ℤ) ^ B := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hT a b
      rcases c with _ | _ | _
      · simp; exact hTb.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_succ B))
      · simp; have : (1 : ℤ) ≤ (2 : ℤ) ^ B := by exact_mod_cast Nat.one_le_pow B 2 (by decide)
        have := Int.natAbs_add_le 1 (-T a b)
        omega
      · simp
    · simp only [zero_sub, Polynomial.coeff_neg, Polynomial.coeff_C, abs_neg]
      split_ifs
      · have hTb : |T a b| ≤ (2 : ℤ) ^ B := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hT a b
        exact hTb.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_succ B))
      · simp
  have hA_D : SLC.Uniform.Degrees (Matrix.charmatrix T) 1 := by
    intro a b
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    · simp
  have hdet := hA_H.det hA_D i
  change |T.charpoly.coeff i| ≤ (SLC.Uniform.detHeight n 1 (2 ^ (B + 1)) : ℤ) at hdet
  have hnat : (T.charpoly.coeff i).natAbs ≤ SLC.Uniform.detHeight n 1 (2 ^ (B + 1)) := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact hdet
  refine hnat.trans ?_
  unfold SLC.Uniform.detHeight
  have hfac : n.factorial ≤ 2 ^ (n * n) := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    calc
      n.factorial ≤ n ^ n := h1
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left h2 n
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hbase : (1 + 1) * 2 ^ (B + 1) = 2 ^ (B + 2) := by ring
  rw [hbase, ← pow_mul]
  have hexp : n * n + (B + 2) * n ≤ charpolyWidthPoly.eval (n + B) := by
    dsimp only [charpolyWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    nlinarith
  calc
    n.factorial * 2 ^ ((B + 2) * n) ≤ 2 ^ (n * n) * 2 ^ ((B + 2) * n) :=
      Nat.mul_le_mul_right _ hfac
    _ = 2 ^ (n * n + (B + 2) * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (charpolyWidthPoly.eval (n + B)) := Nat.pow_le_pow_right (by decide) hexp

/-- Explicit `Polynomial ℕ` bounding the Sylvester Bezout multiplier `c_A` and coefficients
of `U_bez, V_bez` in `D + B`. -/
def sylvesterPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ 2 +
    (Polynomial.C 2 * Polynomial.X) * (Polynomial.X + Polynomial.C 1)

private def sylvesterMat (p q : ℤ[X]) :
    Matrix (Fin (q.natDegree + p.natDegree)) (Fin (q.natDegree + p.natDegree)) ℤ :=
  fun row col =>
    if col.val < q.natDegree then
      if col.val ≤ row.val ∧ row.val - col.val ≤ p.natDegree then p.coeff (row.val - col.val) else 0
    else
      let k := col.val - q.natDegree
      if k ≤ row.val ∧ row.val - k ≤ q.natDegree then q.coeff (row.val - k) else 0

private theorem det_map_int_rat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (M.map (algebraMap ℤ ℚ)).det = (M.det : ℚ) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]

private theorem sylvesterMat_mulVec (p q : ℤ[X])
    (U_v : Fin q.natDegree → ℚ) (V_v : Fin p.natDegree → ℚ) :
    let UQ : ℚ[X] := ∑ j : Fin q.natDegree, Polynomial.C (U_v j) * Polynomial.X ^ j.val
    let VQ : ℚ[X] := ∑ j : Fin p.natDegree, Polynomial.C (V_v j) * Polynomial.X ^ j.val
    let w : Fin (q.natDegree + p.natDegree) → ℚ := fun col =>
      if h : col.val < q.natDegree then U_v ⟨col.val, h⟩
      else V_v ⟨col.val - q.natDegree, by omega⟩
    ∀ row : Fin (q.natDegree + p.natDegree),
      (((sylvesterMat p q).map (algebraMap ℤ ℚ)) *ᵥ w) row =
        (UQ * p.map (algebraMap ℤ ℚ) + VQ * q.map (algebraMap ℤ ℚ)).coeff row.val := by
  intro UQ VQ w row
  have hUq : ∀ k, UQ.coeff k = if hk : k < q.natDegree then U_v ⟨k, hk⟩ else 0 := by
    intro k
    change (∑ j : Fin q.natDegree, Polynomial.C (U_v j) * Polynomial.X ^ j.val).coeff k = _
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hne
        exact if_neg (fun h => hne (Fin.ext h.symm))
      · simp
    · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
  have hVq : ∀ k, VQ.coeff k = if hk : k < p.natDegree then V_v ⟨k, hk⟩ else 0 := by
    intro k
    change (∑ j : Fin p.natDegree, Polynomial.C (V_v j) * Polynomial.X ^ j.val).coeff k = _
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hne
        exact if_neg (fun h => hne (Fin.ext h.symm))
      · simp
    · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_ratCast,
    Polynomial.coeff_add, Polynomial.coeff_mul]
  rw [Fin.sum_univ_add (a := q.natDegree) (b := p.natDegree)]
  congr 1
  · rw [Finset.sum_fin_eq_sum_range, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub1 : Finset.filter (fun k => k < q.natDegree) (Finset.range (row.val + 1)) =
        Finset.filter (fun k => k ≤ row.val) (Finset.range q.natDegree) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (row.val + 1)) (fun k => k < q.natDegree)]
    have h0 : ∑ k ∈ Finset.filter (fun k => ¬ k < q.natDegree) (Finset.range (row.val + 1)),
        UQ.coeff k * (p.map (algebraMap ℤ ℚ)).coeff (row.val - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      simp [hUq k, hk']
    rw [h0, add_zero, hsub1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_dq : k < q.natDegree := Finset.mem_range.mp hk
    simp only [dif_pos hk_dq]
    by_cases hk_row : k ≤ row.val
    · rw [if_pos hk_row, hUq k, dif_pos hk_dq]
      have hS1 : sylvesterMat p q row (Fin.castAdd p.natDegree ⟨k, hk_dq⟩) =
          if row.val - k ≤ p.natDegree then p.coeff (row.val - k) else 0 := by
        simp [sylvesterMat, hk_dq, hk_row]
      have hw1 : w (Fin.castAdd p.natDegree ⟨k, hk_dq⟩) = U_v ⟨k, hk_dq⟩ := by
        simp [w, hk_dq]
      rw [hS1, hw1]
      by_cases hrd : row.val - k ≤ p.natDegree
      · rw [if_pos hrd, Polynomial.coeff_map, eq_intCast, mul_comm]
      · have hgt : p.natDegree < row.val - k := by omega
        have hp0 : (p.map (algebraMap ℤ ℚ)).coeff (row.val - k) = 0 := by
          rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
        rw [if_neg hrd, hp0, mul_zero, map_zero, zero_mul]
    · rw [if_neg hk_row]
      have hS0 : sylvesterMat p q row (Fin.castAdd p.natDegree ⟨k, hk_dq⟩) = 0 := by
        simp [sylvesterMat, hk_dq, hk_row]
      rw [hS0, map_zero, zero_mul]
  · rw [Finset.sum_fin_eq_sum_range, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (row.val + 1)) (fun k => k < p.natDegree)]
    have h0 : ∑ k ∈ Finset.filter (fun k => ¬ k < p.natDegree) (Finset.range (row.val + 1)),
        VQ.coeff k * (q.map (algebraMap ℤ ℚ)).coeff (row.val - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      simp [hVq k, hk']
    rw [h0, add_zero]
    have hsub2 : Finset.filter (fun k => k < p.natDegree) (Finset.range (row.val + 1)) =
        Finset.filter (fun k => k ≤ row.val) (Finset.range p.natDegree) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsub2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_dp : k < p.natDegree := Finset.mem_range.mp hk
    have hnot : ¬ (q.natDegree + k < q.natDegree) := by omega
    simp only [dif_pos hk_dp]
    by_cases hk_row : k ≤ row.val
    · rw [if_pos hk_row, hVq k, dif_pos hk_dp]
      have hS2 : sylvesterMat p q row (Fin.natAdd q.natDegree ⟨k, hk_dp⟩) =
          if row.val - k ≤ q.natDegree then q.coeff (row.val - k) else 0 := by
        simp [sylvesterMat, hnot, hk_row]
      have hw2 : w (Fin.natAdd q.natDegree ⟨k, hk_dp⟩) = V_v ⟨k, hk_dp⟩ := by
        simp [w, hnot]
      rw [hS2, hw2]
      by_cases hrd : row.val - k ≤ q.natDegree
      · rw [if_pos hrd, Polynomial.coeff_map, eq_intCast, mul_comm]
      · have hgt : q.natDegree < row.val - k := by omega
        have hq0 : (q.map (algebraMap ℤ ℚ)).coeff (row.val - k) = 0 := by
          rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
        rw [if_neg hrd, hq0, mul_zero, map_zero, zero_mul]
    · rw [if_neg hk_row]
      have hS0 : sylvesterMat p q row (Fin.natAdd q.natDegree ⟨k, hk_dp⟩) = 0 := by
        simp [sylvesterMat, hnot, hk_row]
      rw [hS0, map_zero, zero_mul]

/-- Explicit Sylvester matrix Bezout identity for coprime monic integer polynomials. -/
theorem sylvester_bezout_bound {p q : ℤ[X]} (hp : p.Monic) (_hq : q.Monic)
    {D B : ℕ} (hdp : p.natDegree ≤ D) (hdq : q.natDegree ≤ D)
    (hcp : ∀ i, (p.coeff i).natAbs ≤ 2 ^ B) (hcq : ∀ i, (q.coeff i).natAbs ≤ 2 ^ B)
    (hcop : IsCoprime (p.map (algebraMap ℤ ℚ)) (q.map (algebraMap ℤ ℚ))) :
    ∃ (U V : ℤ[X]) (c : ℕ), 0 < c ∧
      c ≤ 2 ^ (sylvesterPoly.eval (D + B)) ∧
      U.natDegree ≤ D ∧ V.natDegree ≤ D ∧
      (∀ i, (U.coeff i).natAbs ≤ 2 ^ (sylvesterPoly.eval (D + B))) ∧
      (∀ i, (V.coeff i).natAbs ≤ 2 ^ (sylvesterPoly.eval (D + B))) ∧
      U * p + V * q = Polynomial.C (c : ℤ) := by
  let dp := p.natDegree
  let dq := q.natDegree
  let m := dq + dp
  by_cases hm0 : m = 0
  · have hdp0 : dp = 0 := by omega
    have hp1 : p = 1 := by
      have hpC := Polynomial.eq_C_of_natDegree_eq_zero hdp0
      have hlead : p.coeff 0 = 1 := by
        have hlc := hp.leadingCoeff
        rwa [Polynomial.leadingCoeff, show p.natDegree = 0 from hdp0] at hlc
      rw [hpC, hlead, Polynomial.C_1]
    refine ⟨1, 0, 1, zero_lt_one, Nat.one_le_pow _ _ (by decide), by simp, by simp,
      fun i => by simp [Polynomial.coeff_one]; split_ifs <;> [simpa using Nat.one_le_pow _ _ (by decide); exact Nat.zero_le _],
      fun _ => by simp, by simp [hp1]⟩
  have hS_det_ne : (sylvesterMat p q).det ≠ 0 := by
    intro hdet0
    have hdetQ : ((sylvesterMat p q).map (algebraMap ℤ ℚ)).det = 0 := by
      rw [det_map_int_rat, hdet0, Int.cast_zero]
    obtain ⟨w, hw0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    let U_v : Fin dq → ℚ := fun j => w ⟨j.val, by omega⟩
    let V_v : Fin dp → ℚ := fun j => w ⟨dq + j.val, by omega⟩
    let UQ : ℚ[X] := ∑ j : Fin dq, Polynomial.C (U_v j) * Polynomial.X ^ j.val
    let VQ : ℚ[X] := ∑ j : Fin dp, Polynomial.C (V_v j) * Polynomial.X ^ j.val
    have hw_eq : w = fun col : Fin m =>
        if h : col.val < dq then U_v ⟨col.val, h⟩ else V_v ⟨col.val - dq, by omega⟩ := by
      ext col
      split_ifs with h
      · rfl
      · exact congrArg w (Fin.ext (by dsimp [m]; omega))
    have hdegU : UQ.natDegree < dq ∨ UQ = 0 := by
      by_cases hu0 : UQ = 0
      · exact Or.inr hu0
      · left
        have hle : UQ.natDegree ≤ dq - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        have hdq_pos : 0 < dq := by
          by_contra hdq0
          have hEmpty : IsEmpty (Fin dq) := ⟨fun j => hdq0 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
          exact hu0 (by dsimp only [UQ]; exact Finset.sum_eq_zero fun j _ => False.elim (hEmpty.false j))
        omega
    have hdegV : VQ.natDegree < dp ∨ VQ = 0 := by
      by_cases hv0 : VQ = 0
      · exact Or.inr hv0
      · left
        have hle : VQ.natDegree ≤ dp - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        have hdp_pos : 0 < dp := by
          by_contra hdp0
          have hEmpty : IsEmpty (Fin dp) := ⟨fun j => hdp0 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
          exact hv0 (by dsimp only [VQ]; exact Finset.sum_eq_zero fun j _ => False.elim (hEmpty.false j))
        omega
    have hcomb_deg : (UQ * p.map (algebraMap ℤ ℚ) + VQ * q.map (algebraMap ℤ ℚ)).natDegree < m ∨
        UQ * p.map (algebraMap ℤ ℚ) + VQ * q.map (algebraMap ℤ ℚ) = 0 := by
      by_cases h0 : UQ * p.map (algebraMap ℤ ℚ) + VQ * q.map (algebraMap ℤ ℚ) = 0
      · exact Or.inr h0
      · left
        have hp_deg : (p.map (algebraMap ℤ ℚ)).natDegree = dp :=
          Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) p
        have hq_deg : (q.map (algebraMap ℤ ℚ)).natDegree = dq :=
          Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) q
        have h1 : (UQ * p.map (algebraMap ℤ ℚ)).natDegree < m ∨ UQ * p.map (algebraMap ℤ ℚ) = 0 := by
          rcases hdegU with hlt | hzu
          · left; exact Polynomial.natDegree_mul_le.trans_lt (by rw [hp_deg]; omega)
          · right; simp [hzu]
        have h2 : (VQ * q.map (algebraMap ℤ ℚ)).natDegree < m ∨ VQ * q.map (algebraMap ℤ ℚ) = 0 := by
          rcases hdegV with hlt | hzv
          · left; exact Polynomial.natDegree_mul_le.trans_lt (by rw [hq_deg]; omega)
          · right; simp [hzv]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · rcases h1 with hlt | hz
          · exact hlt
          · rw [hz, Polynomial.natDegree_zero]; omega
        · rcases h2 with hlt | hz
          · exact hlt
          · rw [hz, Polynomial.natDegree_zero]; omega
    have hpoly0 : UQ * p.map (algebraMap ℤ ℚ) + VQ * q.map (algebraMap ℤ ℚ) = 0 := by
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < m
      · have hk0 := congrFun hker ⟨k, hk⟩
        rw [Pi.zero_apply, hw_eq] at hk0
        rw [← sylvesterMat_mulVec p q U_v V_v ⟨k, hk⟩]
        exact hk0
      · rcases hcomb_deg with hlt | hz
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [hz, Polynomial.coeff_zero]
    have hdvd_pq : p.map (algebraMap ℤ ℚ) ∣ VQ * q.map (algebraMap ℤ ℚ) := by
      refine ⟨-UQ, ?_⟩
      have hneg := eq_neg_of_add_eq_zero_right hpoly0
      rw [hneg]; ring
    have hdvd_V : p.map (algebraMap ℤ ℚ) ∣ VQ := hcop.dvd_of_dvd_mul_right hdvd_pq
    have hVQ0 : VQ = 0 := by
      rcases hdegV with hlt | hz
      · by_contra hvne
        have hd := Polynomial.natDegree_le_of_dvd hdvd_V hvne
        rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) p] at hd
        omega
      · exact hz
    have hUQ0 : UQ = 0 := by
      rw [hVQ0, zero_mul, add_zero] at hpoly0
      have hp_ne : p.map (algebraMap ℤ ℚ) ≠ 0 :=
        fun h => hp.ne_zero (Polynomial.map_injective _ (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) (by simpa using h))
      exact (mul_eq_zero.mp hpoly0).resolve_right hp_ne
    apply hw0
    ext col
    rw [hw_eq, Pi.zero_apply]
    dsimp only
    split_ifs with h
    · have hc := congrArg (fun f : ℚ[X] => f.coeff col.val) hUQ0
      rw [Polynomial.coeff_zero] at hc
      change (∑ j : Fin dq, Polynomial.C (U_v j) * Polynomial.X ^ j.val).coeff col.val = 0 at hc
      rw [coeff_finset_sum] at hc
      simp only [Polynomial.coeff_C_mul_X_pow] at hc
      rw [Finset.sum_eq_single ⟨col.val, h⟩] at hc
      · simpa using hc
      · intro b _ hne
        exact if_neg (fun he => hne (Fin.ext he.symm))
      · simp
    · have hc := congrArg (fun f : ℚ[X] => f.coeff (col.val - dq)) hVQ0
      rw [Polynomial.coeff_zero] at hc
      change (∑ j : Fin dp, Polynomial.C (V_v j) * Polynomial.X ^ j.val).coeff (col.val - dq) = 0 at hc
      rw [coeff_finset_sum] at hc
      simp only [Polynomial.coeff_C_mul_X_pow] at hc
      rw [Finset.sum_eq_single ⟨col.val - dq, by omega⟩] at hc
      · simpa using hc
      · intro b _ hne
        exact if_neg (fun he => hne (Fin.ext he.symm))
      · simp
  let e0 : Fin m → ℤ := fun row => if row.val = 0 then 1 else 0
  let signS : ℤ := if 0 ≤ (sylvesterMat p q).det then 1 else -1
  let c : ℕ := (sylvesterMat p q).det.natAbs
  have hc_pos : 0 < c := Int.natAbs_pos.mpr hS_det_ne
  have hc_eq : signS * (sylvesterMat p q).det = (c : ℤ) := by
    dsimp only [signS, c]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · have hn : (sylvesterMat p q).det < 0 := lt_of_not_ge h
      rw [Int.ofNat_natAbs_of_nonpos hn.le]; ring
  let xZ : Fin m → ℤ := signS • ((sylvesterMat p q).adjugate *ᵥ e0)
  let U : ℤ[X] := ∑ j : Fin dq, Polynomial.C (xZ ⟨j.val, by omega⟩) * Polynomial.X ^ j.val
  let V : ℤ[X] := ∑ j : Fin dp, Polynomial.C (xZ ⟨dq + j.val, by omega⟩) * Polynomial.X ^ j.val
  have hS_bd : SLC.Uniform.Heights ((sylvesterMat p q).map Polynomial.C) (2 ^ B) := by
    intro row col k
    rw [Matrix.map_apply, Polynomial.coeff_C]
    split_ifs with hk
    · subst hk
      dsimp only [sylvesterMat]
      split_ifs
      · rw [← Int.natCast_natAbs]; exact_mod_cast hcp _
      · simp
      · rw [← Int.natCast_natAbs]; exact_mod_cast hcq _
      · simp
    · simp
  have hS_deg : SLC.Uniform.Degrees ((sylvesterMat p q).map Polynomial.C) 0 :=
    fun _ _ => (Polynomial.natDegree_C _).le
  have hdet_bd : |(sylvesterMat p q).det| ≤ (SLC.Uniform.detHeight m 0 (2 ^ B) : ℤ) := by
    have hd := hS_bd.det hS_deg 0
    have hmap : ((sylvesterMat p q).map Polynomial.C).det = Polynomial.C (sylvesterMat p q).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [hmap, Polynomial.coeff_C_zero] at hd
    exact hd
  have hadj_bd : ∀ i j, |(sylvesterMat p q).adjugate i j| ≤ (SLC.Uniform.detHeight (m - 1) 0 (2 ^ B) : ℤ) := by
    intro i j
    have ha := hS_bd.adj hS_deg i j 0
    have hmap : ((sylvesterMat p q).map Polynomial.C).adjugate = (sylvesterMat p q).adjugate.map Polynomial.C := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rw [hmap, Matrix.map_apply, Polynomial.coeff_C_zero] at ha
    exact ha
  have hdetH_le : SLC.Uniform.detHeight m 0 (2 ^ B) ≤ 2 ^ (sylvesterPoly.eval (D + B)) := by
    unfold SLC.Uniform.detHeight
    have hm_le : m ≤ 2 * D := by dsimp [m, dp, dq]; omega
    have hfac : m.factorial ≤ 2 ^ (m * m) := by
      have h1 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
      have h2 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      exact h1.trans ((Nat.pow_le_pow_left h2 m).trans_eq (pow_mul 2 m m).symm)
    have hbase : ((0 + 1) * 2 ^ B) ^ m = 2 ^ (B * m) := by
      rw [zero_add, one_mul, ← pow_mul, mul_comm]
    rw [hbase]
    have hexp : m * m + B * m ≤ sylvesterPoly.eval (D + B) := by
      dsimp only [sylvesterPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      nlinarith
    calc
      m.factorial * 2 ^ (B * m) ≤ 2 ^ (m * m) * 2 ^ (B * m) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (m * m + B * m) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (sylvesterPoly.eval (D + B)) := Nat.pow_le_pow_right (by decide) hexp
  have hxZ_bd : ∀ col : Fin m, (xZ col).natAbs ≤ 2 ^ (sylvesterPoly.eval (D + B)) := by
    intro col
    have hcol : xZ col = signS * (sylvesterMat p q).adjugate col ⟨0, Nat.pos_of_ne_zero hm0⟩ := by
      simp only [xZ, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, e0]
      rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hm0⟩]
      · simp
      · intro b _ hne
        have hb0 : b.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hb0]
      · simp
    have hnat : (xZ col).natAbs ≤ SLC.Uniform.detHeight (m - 1) 0 (2 ^ B) := by
      rw [← Int.ofNat_le, Int.natCast_natAbs, hcol, abs_mul]
      have hs1 : |signS| = 1 := by dsimp [signS]; split_ifs <;> norm_num
      rw [hs1, one_mul]
      exact hadj_bd col ⟨0, Nat.pos_of_ne_zero hm0⟩
    refine hnat.trans (le_trans ?_ hdetH_le)
    unfold SLC.Uniform.detHeight
    refine Nat.mul_le_mul (Nat.factorial_le (Nat.sub_le _ _)) ?_
    exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
  have hS_xZ : ∀ row : Fin m, (sylvesterMat p q *ᵥ xZ) row = (c : ℤ) * e0 row := by
    intro row
    have hmul : sylvesterMat p q *ᵥ xZ = (signS * (sylvesterMat p q).det) • e0 := by
      dsimp only [xZ]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    rw [hmul, Pi.smul_apply, smul_eq_mul, hc_eq]
  have heq_Q : (U * p + V * q).map (algebraMap ℤ ℚ) =
      (Polynomial.C (c : ℤ)).map (algebraMap ℤ ℚ) := by
    have hdeg_lhs : (U * p + V * q).natDegree < m ∨ U * p + V * q = 0 := by
      by_cases h0 : U * p + V * q = 0
      · exact Or.inr h0
      · left
        have hdu : U.natDegree < dq ∨ U = 0 := by
          by_cases hu0 : U = 0
          · exact Or.inr hu0
          · left
            have hle : U.natDegree ≤ dq - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
            have hdq0 : 0 < dq := by
              by_contra hq0
              have hEmpty : IsEmpty (Fin dq) := ⟨fun j => hq0 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
              exact hu0 (by dsimp only [U]; exact Finset.sum_eq_zero fun j _ => False.elim (hEmpty.false j))
            omega
        have hdv : V.natDegree < dp ∨ V = 0 := by
          by_cases hv0 : V = 0
          · exact Or.inr hv0
          · left
            have hle : V.natDegree ≤ dp - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
            have hdp0 : 0 < dp := by
              by_contra hp0
              have hEmpty : IsEmpty (Fin dp) := ⟨fun j => hp0 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
              exact hv0 (by dsimp only [V]; exact Finset.sum_eq_zero fun j _ => False.elim (hEmpty.false j))
            omega
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · rcases hdu with hlt | hz
          · exact Polynomial.natDegree_mul_le.trans_lt (by omega)
          · rw [hz, zero_mul, Polynomial.natDegree_zero]; omega
        · rcases hdv with hlt | hz
          · exact Polynomial.natDegree_mul_le.trans_lt (by omega)
          · rw [hz, zero_mul, Polynomial.natDegree_zero]; omega
    ext k
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
    by_cases hk : k < m
    · have hmulQ := sylvesterMat_mulVec p q (fun j => (xZ ⟨j.val, by omega⟩ : ℚ))
        (fun j => (xZ ⟨dq + j.val, by omega⟩ : ℚ)) ⟨k, hk⟩
      have hUmap : U.map (algebraMap ℤ ℚ) =
          ∑ j : Fin dq, Polynomial.C ((xZ ⟨j.val, by omega⟩ : ℚ)) * Polynomial.X ^ j.val := by
        simp [U, Polynomial.map_sum]
      have hVmap : V.map (algebraMap ℤ ℚ) =
          ∑ j : Fin dp, Polynomial.C ((xZ ⟨dq + j.val, by omega⟩ : ℚ)) * Polynomial.X ^ j.val := by
        simp [V, Polynomial.map_sum]
      have hrow_Q : (((sylvesterMat p q).map (algebraMap ℤ ℚ)) *ᵥ fun col : Fin (q.natDegree + p.natDegree) =>
            if h : col.val < q.natDegree then (xZ ⟨col.val, by exact lt_of_lt_of_le h (Nat.le_add_right _ _)⟩ : ℚ)
            else (xZ ⟨dq + (col.val - q.natDegree), by dsimp only [m, dq, dp]; omega⟩ : ℚ)) ⟨k, hk⟩ =
          ((c : ℤ) * e0 ⟨k, hk⟩ : ℚ) := by
        have hvec : (fun col : Fin (q.natDegree + p.natDegree) =>
            if h : col.val < q.natDegree then (xZ ⟨col.val, by exact lt_of_lt_of_le h (Nat.le_add_right _ _)⟩ : ℚ)
            else (xZ ⟨dq + (col.val - q.natDegree), by dsimp only [m, dq, dp]; omega⟩ : ℚ)) =
            fun col => (xZ col : ℚ) := by
          ext col
          split_ifs with h
          · rfl
          · exact congrArg (fun idx : Fin m => (xZ idx : ℚ)) (Fin.ext (by dsimp [m, dq]; omega))
        rw [hvec]
        have heq := congrArg (Int.cast : ℤ → ℚ) (hS_xZ ⟨k, hk⟩)
        simpa [Matrix.mulVec, dotProduct] using heq
      rw [hUmap, hVmap, ← hmulQ, hrow_Q]
      simp only [e0, Polynomial.map_C, eq_intCast, Polynomial.coeff_C]
      by_cases hk0 : k = 0 <;> simp [hk0]
    · have hk0 : (U * p + V * q).coeff k = 0 := by
        rcases hdeg_lhs with hlt | hz
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [hz, Polynomial.coeff_zero]
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, Polynomial.coeff_map, hk0,
        map_zero, Polynomial.map_C, Polynomial.coeff_C, if_neg (by omega)]
  refine ⟨U, V, c, hc_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnat : c ≤ SLC.Uniform.detHeight m 0 (2 ^ B) := by
      dsimp [c]
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact hdet_bd
    exact hnat.trans hdetH_le
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · intro i
    dsimp only [U]
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < dq
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [hxZ_bd]
      · intro b _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
      · simp
    · rw [Finset.sum_eq_zero fun b _ => if_neg (by omega), Int.natAbs_zero]
      exact Nat.zero_le _
  · intro i
    dsimp only [V]
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < dp
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [hxZ_bd]
      · intro b _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
      · simp
    · rw [Finset.sum_eq_zero fun b _ => if_neg (by omega), Int.natAbs_zero]
      exact Nat.zero_le _
  · exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective heq_Q

private theorem modByMonic_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) {g : R[X]} (_hg : g.Monic) :
    (∑ k ∈ s, f k) %ₘ g = ∑ k ∈ s, (f k %ₘ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_modByMonic]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

private theorem geom_poly_mul_sub (a : ℂ) (t : ℕ) :
    (∑ k ∈ Finset.range t, Polynomial.C (a ^ (t - 1 - k)) * Polynomial.X ^ k) *
      (Polynomial.X - Polynomial.C a) + Polynomial.C (a ^ t) = Polynomial.X ^ t := by
  induction t with
  | zero => simp
  | succ n ihn =>
    have hsplit : ∑ k ∈ Finset.range (n + 1), Polynomial.C (a ^ (n - k)) * Polynomial.X ^ k =
        Polynomial.C (a ^ n) +
          Polynomial.X * ∑ k ∈ Finset.range n, Polynomial.C (a ^ (n - 1 - k)) * Polynomial.X ^ k := by
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, add_comm, Finset.mul_sum]
      refine congrArg (Polynomial.C (a ^ n) + ·) (Finset.sum_congr rfl fun k hk => ?_)
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [show n - (k + 1) = n - 1 - k by omega, pow_succ']
      ring
    have hsub : (∑ k ∈ Finset.range n, Polynomial.C (a ^ (n - 1 - k)) * Polynomial.X ^ k) *
          (Polynomial.X - Polynomial.C a) = Polynomial.X ^ n - Polynomial.C (a ^ n) :=
      eq_sub_of_add_eq (by simpa using ihn)
    have hap : Polynomial.C (a ^ (n + 1)) = Polynomial.C (a ^ n) * Polynomial.C a := by
      rw [pow_succ, map_mul]
    rw [Nat.add_sub_cancel, hsplit, add_mul, mul_assoc, hsub, hap]
    ring

private theorem pow_mod_multiset_prod_bound :
    ∀ (s : Multiset ℂ) (t : ℕ), (∀ μ ∈ s, ‖μ‖ ≤ 1) →
      ∃ q r : ℂ[X],
        r + (s.map fun μ => Polynomial.X - Polynomial.C μ).prod * q = Polynomial.X ^ t ∧
        r.degree < (s.map fun μ => Polynomial.X - Polynomial.C μ).prod.degree ∧
        ∀ j, ‖r.coeff j‖ ≤ (2 * ((t : ℝ) + 1)) ^ s.card := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro t _
    refine ⟨Polynomial.X ^ t, 0, by simp, by simp, fun j => by simp⟩
  | cons a s ih =>
    intro t hs
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ μ ∈ s, ‖μ‖ ≤ 1 := fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
    let g : ℂ[X] := (s.map fun μ => Polynomial.X - Polynomial.C μ).prod
    have hfa_monic : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hg_monic : g.Monic :=
      Polynomial.monic_multiset_prod_of_monic s (fun μ => Polynomial.X - Polynomial.C μ)
        (fun μ _ => Polynomial.monic_X_sub_C μ)
    have hsum_ex : ∀ m : ℕ, ∃ q1 r1 : ℂ[X],
        r1 + g * q1 = ∑ k ∈ Finset.range m, Polynomial.C (a ^ (t - 1 - k)) * Polynomial.X ^ k ∧
        r1.degree < g.degree ∧
        ∀ i : ℕ, ‖r1.coeff i‖ ≤ (m : ℝ) * (2 * ((m : ℝ) + 1)) ^ s.card := by
      intro m
      induction m with
      | zero =>
        refine ⟨0, 0, by simp, ?_, fun i => by simp⟩
        exact lt_of_le_of_lt bot_le (by
          rw [show g.degree = (s.card : WithBot ℕ) from by
            dsimp only [g]
            rw [Polynomial.degree_multiset_prod_of_monic _ fun _ hm => by
              rcases Multiset.mem_map.mp hm with ⟨μ, _, rfl⟩; exact Polynomial.monic_X_sub_C μ]
            simp [Polynomial.degree_X_sub_C]]
          exact WithBot.bot_lt_coe s.card)
      | succ m ihm =>
        obtain ⟨q1, r1, h1, h1deg, h1bd⟩ := ihm
        obtain ⟨qk, rk, hk_eq, hk_deg, hk_bd⟩ := ih m hs'
        refine ⟨q1 + Polynomial.C (a ^ (t - 1 - m)) * qk,
          r1 + Polynomial.C (a ^ (t - 1 - m)) * rk, ?_, ?_, fun i => ?_⟩
        · rw [Finset.sum_range_succ, ← h1]
          calc
            r1 + Polynomial.C (a ^ (t - 1 - m)) * rk + g * (q1 + Polynomial.C (a ^ (t - 1 - m)) * qk)
              = (r1 + g * q1) + Polynomial.C (a ^ (t - 1 - m)) * (rk + g * qk) := by ring
            _ = (r1 + g * q1) + Polynomial.C (a ^ (t - 1 - m)) * Polynomial.X ^ m := by rw [hk_eq]
        · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt h1deg ?_)
          refine (Polynomial.degree_mul_le _ _).trans_lt ?_
          have h0 := add_le_add_right (Polynomial.degree_C_le (a := a ^ (t - 1 - m))) rk.degree
          rw [add_zero] at h0
          rw [add_comm]
          exact h0.trans_lt hk_deg
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
          refine (norm_add_le _ _).trans ?_
          have h1' : ‖r1.coeff i‖ ≤ (m : ℝ) * (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ s.card := by
            refine (h1bd i).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
            refine pow_le_pow_left₀ (by positivity) (by push_cast; linarith) s.card
          have h2' : ‖a ^ (t - 1 - m) * rk.coeff i‖ ≤ (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ s.card := by
            rw [norm_mul, norm_pow]
            have hap : ‖a‖ ^ (t - 1 - m) ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
            calc
              ‖a‖ ^ (t - 1 - m) * ‖rk.coeff i‖
                ≤ 1 * (2 * ((m : ℝ) + 1)) ^ s.card := mul_le_mul hap (hk_bd i) (norm_nonneg _) zero_le_one
              _ = (2 * ((m : ℝ) + 1)) ^ s.card := one_mul _
              _ ≤ (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ s.card :=
                  pow_le_pow_left₀ (by positivity) (by push_cast; linarith) s.card
          calc
            ‖r1.coeff i‖ + ‖a ^ (t - 1 - m) * rk.coeff i‖
              ≤ (m : ℝ) * (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ s.card +
                  (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ s.card := add_le_add h1' h2'
            _ = ((m + 1 : ℕ) : ℝ) * (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ s.card := by push_cast; ring
    obtain ⟨q, r1, hr1_eq, hr1_deg, hr1_bd⟩ := hsum_ex t
    let r : ℂ[X] := r1 * (Polynomial.X - Polynomial.C a) + Polynomial.C (a ^ t)
    have hdecomp : r + ((Polynomial.X - Polynomial.C a) * g) * q = Polynomial.X ^ t := by
      calc
        r + ((Polynomial.X - Polynomial.C a) * g) * q
          = (r1 + g * q) * (Polynomial.X - Polynomial.C a) + Polynomial.C (a ^ t) := by
              dsimp only [r]; ring
        _ = (∑ k ∈ Finset.range t, Polynomial.C (a ^ (t - 1 - k)) * Polynomial.X ^ k) *
              (Polynomial.X - Polynomial.C a) + Polynomial.C (a ^ t) := by rw [hr1_eq]
        _ = Polynomial.X ^ t := geom_poly_mul_sub a t
    have hdeg_lt : r.degree < ((Polynomial.X - Polynomial.C a) * g).degree := by
      have hg_deg : g.degree = (s.card : WithBot ℕ) := by
        dsimp only [g]
        rw [Polynomial.degree_multiset_prod_of_monic]
        · simp [Polynomial.degree_X_sub_C]
        · intro p hp
          rcases Multiset.mem_map.mp hp with ⟨μ, _, rfl⟩
          exact Polynomial.monic_X_sub_C μ
      have hprod_deg : ((Polynomial.X - Polynomial.C a) * g).degree = ((s.card + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_mul' (by simp [hfa_monic.leadingCoeff, hg_monic.leadingCoeff]),
          Polynomial.degree_X_sub_C, hg_deg]
        norm_cast
        omega
      rw [hprod_deg]
      have hmul_deg : (r1 * (Polynomial.X - Polynomial.C a)).degree <
          ((s.card + 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [Polynomial.degree_X_sub_C]
        have hr1_lt' : r1.degree < (s.card : WithBot ℕ) := hg_deg ▸ hr1_deg
        have : r1.degree + 1 < (s.card : WithBot ℕ) + 1 := WithBot.add_lt_add_right (by simp) hr1_lt'
        simpa [Nat.cast_add, Nat.cast_one] using this
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt hmul_deg ?_)
      exact (Polynomial.degree_C_le).trans_lt (by norm_cast; omega)
    refine ⟨q, r, ?_, ?_, fun j => ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons]; exact hdecomp
    · rw [Multiset.map_cons, Multiset.prod_cons]; exact hdeg_lt
    · have hcoeff_r : ‖r.coeff j‖ ≤ ‖(r1 * (Polynomial.X - Polynomial.C a)).coeff j‖ + ‖(Polynomial.C (a ^ t)).coeff j‖ := by
        dsimp only [r]
        rw [Polynomial.coeff_add]
        exact norm_add_le _ _
      have hmul_c : ‖(r1 * (Polynomial.X - Polynomial.C a)).coeff j‖ ≤
          2 * ((t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card) := by
        rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        cases j with
        | zero =>
          rw [Polynomial.coeff_mul_X_zero, norm_zero, zero_add]
          have h0 : ‖r1.coeff 0‖ * ‖a‖ ≤ (t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card :=
            calc
              ‖r1.coeff 0‖ * ‖a‖ ≤ ((t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card) * 1 :=
                mul_le_mul (hr1_bd 0) ha (norm_nonneg _) (by positivity)
              _ = (t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card := mul_one _
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ)) (by positivity : (0 : ℝ) ≤ (2 * ((t : ℝ) + 1)) ^ s.card)]
        | succ j =>
          rw [Polynomial.coeff_mul_X]
          have h1 := hr1_bd j
          have h2 : ‖r1.coeff (j + 1)‖ * ‖a‖ ≤ (t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card :=
            calc
              ‖r1.coeff (j + 1)‖ * ‖a‖ ≤ ((t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card) * 1 :=
                mul_le_mul (hr1_bd (j + 1)) ha (norm_nonneg _) (by positivity)
              _ = (t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card := mul_one _
          linarith
      have hCa : ‖(Polynomial.C (a ^ t)).coeff j‖ ≤ (2 * ((t : ℝ) + 1)) ^ s.card := by
        rw [Polynomial.coeff_C]
        split_ifs
        · rw [norm_pow]
          exact (pow_le_one₀ (norm_nonneg a) ha).trans (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]))
        · rw [norm_zero]; positivity
      rw [Multiset.card_cons, pow_succ']
      calc
        ‖r.coeff j‖ ≤ 2 * ((t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card) + (2 * ((t : ℝ) + 1)) ^ s.card :=
          hcoeff_r.trans (add_le_add hmul_c hCa)
        _ ≤ 2 * ((t : ℝ) * (2 * ((t : ℝ) + 1)) ^ s.card) + 2 * (2 * ((t : ℝ) + 1)) ^ s.card := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = 2 * ((t : ℝ) + 1) * (2 * ((t : ℝ) + 1)) ^ s.card := by ring

/-- For any monic `f : ℤ[X]` whose complex roots all satisfy `‖μ‖ ≤ 1`,
every coefficient of `X ^ t %ₘ f` is bounded by `(2 * (t + 1)) ^ f.natDegree`. -/
theorem pow_mod_monic_coeff_bound {f : ℤ[X]} (hf : f.Monic)
    (hroots : ∀ μ : ℂ, Polynomial.aeval μ f = 0 → ‖μ‖ ≤ 1) (t j : ℕ) :
    (((Polynomial.X ^ t : ℤ[X]) %ₘ f).coeff j).natAbs ≤ (2 * (t + 1)) ^ f.natDegree := by
  have hsp : Polynomial.Splits (f.map (algebraMap ℤ ℂ)) := IsAlgClosed.splits _
  obtain ⟨r, hr⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
  have hlead : (f.map (algebraMap ℤ ℂ)).leadingCoeff = 1 :=
    (hf.map (algebraMap ℤ ℂ)).leadingCoeff
  rw [hlead, Polynomial.C_1, one_mul] at hr
  have hrcard : r.card = f.natDegree := by
    have hc := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
      Polynomial.natDegree_multiset_prod_of_monic _
        (fun _ hm => by rcases Multiset.mem_map.mp hm with ⟨μ, _, rfl⟩; exact Polynomial.monic_X_sub_C μ),
      Multiset.map_map] at hc
    simpa [Polynomial.natDegree_X_sub_C] using hc.symm
  have hr_bd : ∀ μ ∈ r, ‖μ‖ ≤ 1 := by
    intro μ hμ
    apply hroots μ
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hr, Polynomial.eval_multiset_prod]
    exact Multiset.prod_eq_zero
      (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C μ, Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩, by simp⟩)
  obtain ⟨q, rem, hdiv, hdeg_rem, hbd⟩ := pow_mod_multiset_prod_bound r t hr_bd
  have hprod_monic : (r.map fun μ => Polynomial.X - Polynomial.C μ).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic r (fun μ => Polynomial.X - Polynomial.C μ)
      (fun μ _ => Polynomial.monic_X_sub_C μ)
  have hrem_eq : (Polynomial.X ^ t : ℂ[X]) %ₘ (r.map fun μ => Polynomial.X - Polynomial.C μ).prod = rem :=
    (Polynomial.div_modByMonic_unique q rem hprod_monic ⟨hdiv, hdeg_rem⟩).2
  have hmap : ((Polynomial.X ^ t : ℤ[X]) %ₘ f).map (algebraMap ℤ ℂ) =
      (Polynomial.X ^ t : ℂ[X]) %ₘ (r.map fun μ => Polynomial.X - Polynomial.C μ).prod := by
    rw [Polynomial.map_modByMonic _ hf, Polynomial.map_pow, Polynomial.map_X, ← hr]
  have hbd_j := hbd j
  rw [← hrem_eq, ← hmap, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast,
    ← Int.cast_abs, ← Int.natCast_natAbs, hrcard] at hbd_j
  exact_mod_cast hbd_j

/-- Polynomial-exponent bound on `T ^ t * P_A` when `f.aeval T * P_A = 0` and all complex
roots of monic `f : ℤ[X]` satisfy `‖μ‖ ≤ 1`. -/
def powOnAPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) * Polynomial.X + Polynomial.C 4

theorem pow_on_A_matrix_bound {n D B Bp : ℕ} {f : ℤ[X]} (hf : f.Monic)
    (hdeg : f.natDegree ≤ D) (hroots : ∀ μ : ℂ, Polynomial.aeval μ f = 0 → ‖μ‖ ≤ 1)
    {T P_A : Matrix (Fin n) (Fin n) ℤ}
    (hT : ∀ i j, (T i j).natAbs ≤ 2 ^ B)
    (hPA : ∀ i j, (P_A i j).natAbs ≤ 2 ^ Bp)
    (hann : Polynomial.aeval T f * P_A = 0) (t : ℕ) (i j : Fin n) :
    ((T ^ t * P_A) i j).natAbs ≤
      2 ^ (powOnAPoly.eval (n + D + B + Bp)) * (t + 1) ^ D := by
  let rem : ℤ[X] := (Polynomial.X ^ t : ℤ[X]) %ₘ f
  have heq : T ^ t * P_A = Polynomial.aeval T rem * P_A := by
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ t : ℤ[X]) f
    have hae := congrArg (Polynomial.aeval T) hdiv
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X] at hae
    calc
      T ^ t * P_A = (Polynomial.aeval T rem + Polynomial.aeval T f * Polynomial.aeval T ((Polynomial.X ^ t : ℤ[X]) /ₘ f)) * P_A := by
        rw [hae]
      _ = Polynomial.aeval T rem * P_A + Polynomial.aeval T ((Polynomial.X ^ t : ℤ[X]) /ₘ f) * (Polynomial.aeval T f * P_A) := by
        rw [add_mul, mul_assoc]
        have hcomm : Commute (Polynomial.aeval T f) (Polynomial.aeval T ((Polynomial.X ^ t : ℤ[X]) /ₘ f)) := by
          rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
        rw [← mul_assoc (Polynomial.aeval T f), hcomm.eq, mul_assoc]
      _ = Polynomial.aeval T rem * P_A := by rw [hann, mul_zero, add_zero]
  rw [heq]
  have hpowT : ∀ (k : ℕ) (a b : Fin n), ((T ^ k) a b).natAbs ≤ n ^ k * (2 ^ B) ^ k := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, pow_zero, pow_zero, mul_one, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc
        ∑ c : Fin n, ((T ^ k) a c * T c b).natAbs
          = ∑ c : Fin n, ((T ^ k) a c).natAbs * (T c b).natAbs := by
              refine Finset.sum_congr rfl fun c _ => Int.natAbs_mul _ _
        _ ≤ ∑ _c : Fin n, (n ^ k * (2 ^ B) ^ k) * 2 ^ B := by
              refine Finset.sum_le_sum fun c _ => Nat.mul_le_mul (ih a c) (hT c b)
        _ = n * (n ^ k * (2 ^ B) ^ k * 2 ^ B) := by simp
        _ = n ^ (k + 1) * (2 ^ B) ^ (k + 1) := by rw [pow_succ', pow_succ]; ring
  have hrem_deg : rem.natDegree < f.natDegree ∨ f.natDegree = 0 := by
    by_cases hf0 : f.natDegree = 0
    · exact Or.inr hf0
    · left
      have hd := Polynomial.degree_modByMonic_lt (Polynomial.X ^ t : ℤ[X]) hf
      by_cases hr0 : rem = 0
      · rw [hr0, Polynomial.natDegree_zero]; omega
      · exact Polynomial.natDegree_lt_iff_degree_lt hr0 |>.mpr (by rwa [Polynomial.degree_eq_natDegree hf.ne_zero] at hd)
  have hrem_sum : Polynomial.aeval T rem =
      ∑ k ∈ Finset.range D, rem.coeff k • (T ^ k) := by
    rcases hrem_deg with hlt | hf0
    · have hrem_ltD : rem.natDegree < D := lt_of_lt_of_le hlt hdeg
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ hrem_ltD]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eq_intCast, ← zsmul_eq_mul]
    · have hf1 : f = 1 := by
        have hfC := Polynomial.eq_C_of_natDegree_eq_zero hf0
        have hlc : f.coeff 0 = 1 := by have h := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, hf0] at h
        rw [hfC, hlc, Polynomial.C_1]
      have hr0 : rem = 0 := by simp [rem, hf1, Polynomial.modByMonic_one]
      simp [hr0]
  have hae_bd : ∀ a b : Fin n, ((Polynomial.aeval T rem) a b).natAbs ≤
      D * (2 * (t + 1)) ^ D * n ^ D * (2 ^ B) ^ D := by
    intro a b
    rw [hrem_sum]
    have hsum_ab : (∑ k ∈ Finset.range D, rem.coeff k • T ^ k) a b =
        ∑ k ∈ Finset.range D, rem.coeff k * (T ^ k) a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsum_ab]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      ∑ k ∈ Finset.range D, (rem.coeff k * (T ^ k) a b).natAbs
        = ∑ k ∈ Finset.range D, (rem.coeff k).natAbs * ((T ^ k) a b).natAbs := by
            refine Finset.sum_congr rfl fun k _ => Int.natAbs_mul _ _
      _ ≤ ∑ _k ∈ Finset.range D, (2 * (t + 1)) ^ D * (n ^ D * (2 ^ B) ^ D) := by
            refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul ?_ ?_
            · exact (pow_mod_monic_coeff_bound hf hroots t k).trans
                (Nat.pow_le_pow_right (by omega) hdeg)
            · refine (hpowT k a b).trans (Nat.mul_le_mul ?_ ?_)
              · cases n with
                | zero => exact absurd a.isLt (by omega)
                | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos m) (Finset.mem_range.mp hk).le
              · exact Nat.pow_le_pow_right (Nat.one_le_pow B 2 (by decide)) (Finset.mem_range.mp hk).le
      _ = D * ((2 * (t + 1)) ^ D * (n ^ D * (2 ^ B) ^ D)) := by simp
      _ = D * (2 * (t + 1)) ^ D * n ^ D * (2 ^ B) ^ D := by ring
  rw [Matrix.mul_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    ∑ c : Fin n, ((Polynomial.aeval T rem) i c * P_A c j).natAbs
      = ∑ c : Fin n, ((Polynomial.aeval T rem) i c).natAbs * (P_A c j).natAbs := by
          refine Finset.sum_congr rfl fun c _ => Int.natAbs_mul _ _
    _ ≤ ∑ _c : Fin n, (D * (2 * (t + 1)) ^ D * n ^ D * (2 ^ B) ^ D) * 2 ^ Bp := by
          refine Finset.sum_le_sum fun c _ => Nat.mul_le_mul (hae_bd i c) (hPA c j)
    _ = n * (D * 2 ^ D * n ^ D * (2 ^ B) ^ D * 2 ^ Bp) * (t + 1) ^ D := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_pow]
          ring
    _ ≤ 2 ^ (powOnAPoly.eval (n + D + B + Bp)) * (t + 1) ^ D := by
          refine Nat.mul_le_mul_right _ ?_
          let L := n + D + B + Bp
          have hnL : n ≤ L := by omega
          have hDL : D ≤ L := by omega
          have hBL : B ≤ L := by omega
          have hBpL : Bp ≤ L := by omega
          have hn2 : n ≤ 2 ^ L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hnL)
          have hD2 : D ≤ 2 ^ L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hDL)
          have h1 : 2 ^ D ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hDL
          have h2 : n ^ D ≤ 2 ^ (L * L) := by
            calc n ^ D ≤ (2 ^ L) ^ D := Nat.pow_le_pow_left hn2 D
              _ = 2 ^ (L * D) := (pow_mul 2 L D).symm
              _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hDL)
          have h3 : (2 ^ B) ^ D ≤ 2 ^ (L * L) := by
            calc (2 ^ B) ^ D = 2 ^ (B * D) := (pow_mul 2 B D).symm
              _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hBL hDL)
          have h4 : 2 ^ Bp ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hBpL
          have hpow1 : n * (D * 2 ^ D * n ^ D * (2 ^ B) ^ D * 2 ^ Bp) ≤
              2 ^ L * (2 ^ L * 2 ^ L * 2 ^ (L * L) * 2 ^ (L * L) * 2 ^ L) := by
            gcongr
          refine hpow1.trans ?_
          simp only [← pow_add]
          simp only [powOnAPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          refine Nat.pow_le_pow_right (by decide) ?_
          change L + (L + L + L * L + L * L + L) ≤ (2 * L + 4) * L + 4
          nlinarith

/-- Integer companion matrix of a monic polynomial `f : ℤ[X]` of degree `d`. -/
private def monicCompanion (f : ℤ[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ :=
  fun i j =>
    if i.val + 1 < f.natDegree then if j.val = i.val + 1 then 1 else 0
    else -f.coeff j.val

private theorem monicCompanion_eigvec {f : ℤ[X]} (hf : f.Monic) (_hf0 : 0 < f.natDegree)
    {μ : ℂ} (hμ : Polynomial.aeval μ f = 0) :
    ((monicCompanion f).map (algebraMap ℤ ℂ)) *ᵥ (fun j : Fin f.natDegree => μ ^ j.val) =
      μ • (fun i : Fin f.natDegree => μ ^ i.val) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val + 1 < f.natDegree
  · have hsingle : ∀ j : Fin f.natDegree,
        (((monicCompanion f i j : ℤ) : ℂ) * μ ^ j.val) =
          if j = ⟨i.val + 1, hi⟩ then μ ^ (i.val + 1) else 0 := by
      intro j
      dsimp only [monicCompanion]
      rw [if_pos hi]
      by_cases hj : j = ⟨i.val + 1, hi⟩
      · subst hj; simp
      · have hjv : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
        simp [hj, hjv]
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial, pow_succ']
  · have hi_eq : i.val + 1 = f.natDegree := by omega
    have hlead1 : (f.coeff f.natDegree : ℂ) = 1 := by
      have hlc : f.coeff f.natDegree = 1 := hf.leadingCoeff
      simp [hlc]
    have hev : μ ^ f.natDegree + ∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * μ ^ j.val = 0 := by
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_self f.natDegree),
        Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range] at hμ
      simp only [eq_intCast] at hμ
      rw [← Polynomial.leadingCoeff, hf.leadingCoeff, Int.cast_one, one_mul] at hμ
      exact hμ
    have hsum : ∑ j : Fin f.natDegree, ((monicCompanion f i j : ℤ) : ℂ) * μ ^ j.val =
        -∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * μ ^ j.val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [monicCompanion]
      rw [if_neg hi]
      simp
    rw [hsum, eq_neg_of_add_eq_zero_right hev,
      show μ ^ f.natDegree = μ ^ (i.val + 1) from congrArg (μ ^ ·) hi_eq.symm, pow_succ']
    ring

private theorem monicCompanion_root_of_eig {f : ℤ[X]} (hf : f.Monic) (hf0 : 0 < f.natDegree)
    {ξ : ℂ} {v : Fin f.natDegree → ℂ} (hv : v ≠ 0)
    (heig : ((monicCompanion f).map (algebraMap ℤ ℂ)) *ᵥ v = ξ • v) :
    Polynomial.aeval ξ f = 0 := by
  have hv_pow : ∀ k : ℕ, (hk : k < f.natDegree) → v ⟨k, hk⟩ = ξ ^ k * v ⟨0, hf0⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hrow := congrFun heig ⟨k, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul] at hrow
      have hsingle : ∀ j : Fin f.natDegree,
          (((monicCompanion f ⟨k, by omega⟩ j : ℤ) : ℂ) * v j) =
            if j = ⟨k + 1, hk⟩ then v ⟨k + 1, hk⟩ else 0 := by
        intro j
        dsimp only [monicCompanion]
        rw [if_pos (by omega)]
        by_cases hj : j = ⟨k + 1, hk⟩
        · subst hj; simp
        · have hjv : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
          simp [hj, hjv]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial] at hrow
      rw [hrow, ih (by omega)]
      ring
  have hv0_ne : v ⟨0, hf0⟩ ≠ 0 := by
    intro h0
    apply hv
    ext ⟨k, hk⟩
    rw [hv_pow k hk, h0, mul_zero, Pi.zero_apply]
  have hlast := congrFun heig ⟨f.natDegree - 1, by omega⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul] at hlast
  have hsum_last : ∑ j : Fin f.natDegree, ((monicCompanion f ⟨f.natDegree - 1, by omega⟩ j : ℤ) : ℂ) * v j =
      -∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * (ξ ^ j.val * v ⟨0, hf0⟩) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [monicCompanion]
    rw [if_neg (by omega), hv_pow j.val j.isLt]
    simp
  have hrhs_last : ξ * v ⟨f.natDegree - 1, by omega⟩ = ξ ^ f.natDegree * v ⟨0, hf0⟩ := by
    rw [hv_pow (f.natDegree - 1) (by omega), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hf0]
  rw [hsum_last, hrhs_last] at hlast
  have hfac : (ξ ^ f.natDegree + ∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * ξ ^ j.val) * v ⟨0, hf0⟩ = 0 := by
    calc
      (ξ ^ f.natDegree + ∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * ξ ^ j.val) * v ⟨0, hf0⟩
        = ξ ^ f.natDegree * v ⟨0, hf0⟩ +
            ∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * (ξ ^ j.val * v ⟨0, hf0⟩) := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [← hlast]; ring
  have hsum0 : ξ ^ f.natDegree + ∑ j : Fin f.natDegree, (f.coeff j.val : ℂ) * ξ ^ j.val = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hv0_ne
  rw [Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_self f.natDegree),
    Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range]
  simp only [eq_intCast]
  rw [← Polynomial.leadingCoeff, hf.leadingCoeff, Int.cast_one, one_mul]
  exact hsum0

private theorem det_list_prod {m : ℕ} {R : Type*} [CommRing R]
    (l : List (Matrix (Fin m) (Fin m) R)) :
    l.prod.det = (l.map Matrix.det).prod := by
  induction l with
  | nil => simp
  | cons A l ih => simp [Matrix.det_mul, ih]

/-- Kronecker's theorem: any monic `f : ℤ[X]` whose complex roots all satisfy `‖μ‖ ≤ 1`
has only `0` and roots of unity as complex roots. -/
theorem kronecker_of_roots_le_one {f : ℤ[X]} (hf : f.Monic)
    (hroots : ∀ μ : ℂ, Polynomial.aeval μ f = 0 → ‖μ‖ ≤ 1)
    {μ : ℂ} (hμ : Polynomial.aeval μ f = 0) :
    μ = 0 ∨ ∃ m : ℕ, 0 < m ∧ μ ^ m = 1 := by
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  right
  have hf0 : 0 < f.natDegree := by
    by_contra hle
    have hd0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hf1 : f = 1 := by
      have hfC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hlc : f.coeff 0 = 1 := by have h := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, hd0] at h
      rw [hfC, hlc, Polynomial.C_1]
    rw [hf1, map_one] at hμ
    exact one_ne_zero hμ
  let d := f.natDegree
  let C_f := monicCompanion f
  have hpow_eig : ∀ m : ℕ, Polynomial.aeval (μ ^ m) (C_f ^ m).charpoly = 0 := by
    intro m
    let v : Fin d → ℂ := fun j => μ ^ j.val
    have hv_ne : v ≠ 0 := by
      intro h0
      have h := congrFun h0 ⟨0, hf0⟩
      dsimp only [v] at h
      simp at h
    have hv_eig : (((C_f ^ m).map (algebraMap ℤ ℂ)) *ᵥ v) = (μ ^ m) • v := by
      induction m with
      | zero => simp [v]
      | succ m ihm =>
        rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul,
          monicCompanion_eigvec hf hf0 hμ, smul_smul, mul_comm (μ ^ m) μ, ← pow_succ']
    have hker : ((Matrix.scalar (Fin d) (μ ^ m) - (C_f ^ m).map (algebraMap ℤ ℂ)) *ᵥ v) = 0 := by
      have hsc : Matrix.scalar (Fin d) (μ ^ m) = (μ ^ m) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases ij : i = j <;> simp [ij]
      rw [Matrix.sub_mulVec, hsc, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, sub_self]
    have hdet : (Matrix.scalar (Fin d) (μ ^ m) - (C_f ^ m).map (algebraMap ℤ ℂ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map] at hdet
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hdet
  have hpow_roots_le : ∀ m : ℕ, ∀ ν : ℂ, Polynomial.aeval ν (C_f ^ m).charpoly = 0 → ‖ν‖ ≤ 1 := by
    intro m ν hν
    cases m with
    | zero =>
      rw [pow_zero, Matrix.charpoly_one, map_pow, map_sub, Polynomial.aeval_X,
        map_one, Fintype.card_fin] at hν
      have hsub := eq_zero_of_pow_eq_zero hν
      simp [sub_eq_zero.mp hsub]
    | succ m =>
      let m1 := m + 1
      have hsp : Polynomial.Splits ((Polynomial.X ^ m1 - Polynomial.C ν : ℂ[X])) := IsAlgClosed.splits _
      obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
      have hlead : (Polynomial.X ^ m1 - Polynomial.C ν : ℂ[X]).leadingCoeff = 1 :=
        (Polynomial.monic_X_pow_sub_C ν (by omega : m1 ≠ 0)).leadingCoeff
      rw [hlead, Polynomial.C_1, one_mul] at hs
      let l : List ℂ := s.toList
      have hprod_l : (l.map fun ξ => Polynomial.X - Polynomial.C ξ).prod =
          (s.map fun ξ => Polynomial.X - Polynomial.C ξ).prod := by
        change ((l.map fun ξ => Polynomial.X - Polynomial.C ξ) : Multiset ℂ[X]).prod = _
        rw [← Multiset.map_coe, Multiset.coe_toList]
      have hmat_fac : (C_f.map (algebraMap ℤ ℂ)) ^ m1 - ν • (1 : Matrix (Fin d) (Fin d) ℂ) =
          (l.map fun ξ => C_f.map (algebraMap ℤ ℂ) - ξ • (1 : Matrix (Fin d) (Fin d) ℂ)).prod := by
        let φ : ℂ[X] →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ := Polynomial.aeval (C_f.map (algebraMap ℤ ℂ))
        have h1 := congrArg φ (hs.trans hprod_l.symm)
        have hprod : ∀ (t : List ℂ), φ (t.map fun ξ => Polynomial.X - Polynomial.C ξ).prod =
            (t.map fun ξ => C_f.map (algebraMap ℤ ℂ) - ξ • (1 : Matrix (Fin d) (Fin d) ℂ)).prod := by
          intro t
          induction t with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.prod_cons, map_mul, iht]
            congr 1
            simp [φ, Algebra.algebraMap_eq_smul_one]
        rw [hprod l] at h1
        simpa [φ, Algebra.algebraMap_eq_smul_one] using h1
      have hdet0 : ((C_f ^ m1).map (algebraMap ℤ ℂ) - ν • (1 : Matrix (Fin d) (Fin d) ℂ)).det = 0 := by
        have h1 : (Matrix.scalar (Fin d) ν - (C_f ^ m1).map (algebraMap ℤ ℂ)).det = 0 := by
          rw [← Matrix.eval_charpoly, Matrix.charpoly_map]
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hν
        have hneg : ((C_f ^ m1).map (algebraMap ℤ ℂ) - ν • (1 : Matrix (Fin d) (Fin d) ℂ)) =
            -(Matrix.scalar (Fin d) ν - (C_f ^ m1).map (algebraMap ℤ ℂ)) := by
          ext i j; by_cases ij : i = j <;> simp [ij]
        rw [hneg, Matrix.det_neg, h1, mul_zero]
      have hpow_map : (C_f ^ m1).map (algebraMap ℤ ℂ) = (C_f.map (algebraMap ℤ ℂ)) ^ m1 := by
        exact (RingHom.mapMatrix (algebraMap ℤ ℂ)).map_pow C_f m1
      rw [hpow_map, hmat_fac, det_list_prod] at hdet0
      have h0mem : (0 : ℂ) ∈ (l.map fun ξ => C_f.map (algebraMap ℤ ℂ) - ξ • (1 : Matrix (Fin d) (Fin d) ℂ)).map Matrix.det :=
        List.prod_eq_zero_iff.mp hdet0
      rcases List.mem_map.mp h0mem with ⟨D, hDmem, hDdet⟩
      rcases List.mem_map.mp hDmem with ⟨ξ, hξl, rfl⟩
      have hξs : ξ ∈ s := Multiset.mem_toList.mp hξl
      obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDdet
      have heig : (C_f.map (algebraMap ℤ ℂ)) *ᵥ v = ξ • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
        exact hker
      have hfξ : Polynomial.aeval ξ f = 0 := monicCompanion_root_of_eig hf hf0 hv0 heig
      have hξ_le : ‖ξ‖ ≤ 1 := hroots ξ hfξ
      have hξ_pow : ξ ^ m1 = ν := by
        have hev : (Polynomial.X ^ m1 - Polynomial.C ν : ℂ[X]).eval ξ = 0 := by
          rw [hs, Polynomial.eval_multiset_prod]
          exact Multiset.prod_eq_zero
            (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C ξ, Multiset.mem_map.mpr ⟨ξ, hξs, rfl⟩, by simp⟩)
        simpa [sub_eq_zero] using hev
      rw [← hξ_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg ξ) hξ_le
  have hchar_bd : ∀ (m k : ℕ), ((C_f ^ m).charpoly.coeff k).natAbs ≤ 2 ^ d := by
    intro m k
    have hsp : Polynomial.Splits ((C_f ^ m).charpoly.map (algebraMap ℤ ℂ)) := IsAlgClosed.splits _
    obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
    have hlead : ((C_f ^ m).charpoly.map (algebraMap ℤ ℂ)).leadingCoeff = 1 :=
      ((Matrix.charpoly_monic _).map (algebraMap ℤ ℂ)).leadingCoeff
    rw [hlead, Polynomial.C_1, one_mul] at hs
    have hscard : s.card = d := by
      have hc := congrArg Polynomial.natDegree hs
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
        Polynomial.natDegree_multiset_prod_of_monic _
          (fun _ hm => by rcases Multiset.mem_map.mp hm with ⟨μ, _, rfl⟩; exact Polynomial.monic_X_sub_C μ),
        Multiset.map_map] at hc
      simpa [Polynomial.natDegree_X_sub_C] using hc.symm
    have hprod_le : ∀ (t : Multiset ℂ) (j : ℕ), (∀ ν ∈ t, ‖ν‖ ≤ 1) →
        ‖((t.map fun x => Polynomial.X - Polynomial.C x).prod.coeff j)‖ ≤ (t.card.choose j : ℝ) := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro j _; cases j <;> simp [Polynomial.coeff_one]
      | cons a t iht =>
        intro j ht
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
          sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have ha1 : ‖a‖ ≤ 1 := ht a (Multiset.mem_cons_self a t)
        have ht' : ∀ ν ∈ t, ‖ν‖ ≤ 1 := fun ν hν => ht ν (Multiset.mem_cons_of_mem hν)
        refine (norm_sub_le _ _).trans ?_
        cases j with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, norm_zero, zero_add, norm_mul, Nat.choose_zero_right, Nat.cast_one]
          calc
            ‖a‖ * ‖(Multiset.map (fun x => Polynomial.X - Polynomial.C x) t).prod.coeff 0‖
              ≤ 1 * ((t.card.choose 0 : ℕ) : ℝ) := mul_le_mul ha1 (iht 0 ht') (norm_nonneg _) zero_le_one
            _ = 1 := by simp
        | succ j =>
          rw [Polynomial.coeff_X_mul, norm_mul, Nat.choose_succ_succ, Nat.cast_add]
          have h1 := iht j ht'
          have h2 : ‖a‖ * ‖(Multiset.map (fun x => Polynomial.X - Polynomial.C x) t).prod.coeff (j + 1)‖ ≤
              (t.card.choose (j + 1) : ℝ) := by
            calc
              ‖a‖ * ‖(Multiset.map (fun x => Polynomial.X - Polynomial.C x) t).prod.coeff (j + 1)‖
                ≤ 1 * (t.card.choose (j + 1) : ℝ) := mul_le_mul ha1 (iht (j + 1) ht') (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
          linarith
    have hmem : ∀ ν ∈ s, ‖ν‖ ≤ 1 := fun ν hν => by
      apply hpow_roots_le m ν
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hs, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero
        (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C ν, Multiset.mem_map.mpr ⟨ν, hν, rfl⟩, by simp⟩)
    have hbd := hprod_le s k hmem
    have hce : ‖((C_f ^ m).charpoly.map (algebraMap ℤ ℂ)).coeff k‖ = (((C_f ^ m).charpoly.coeff k).natAbs : ℝ) := by
      rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← hs, hce, hscard] at hbd
    have hnat : ((C_f ^ m).charpoly.coeff k).natAbs ≤ d.choose k := by exact_mod_cast hbd
    exact hnat.trans (Nat.choose_le_two_pow d k)
  let BoundZ := { z : ℤ // z.natAbs ≤ 2 ^ d }
  haveI : Finite BoundZ := by
    let pow2d : ℕ := 2 ^ d
    refine Finite.of_injective
      (fun z : BoundZ => (⟨(z.1 + (pow2d : ℤ)).toNat, by
        have hz : z.1.natAbs ≤ pow2d := z.2
        have hle : -(pow2d : ℤ) ≤ z.1 ∧ z.1 ≤ (pow2d : ℤ) := by
          rw [← abs_le, ← Int.natCast_natAbs]; exact_mod_cast hz
        omega⟩ : Fin (2 * pow2d + 2)))
      (fun z1 z2 h => by
        apply Subtype.ext
        have h1 := congrArg Fin.val h
        dsimp only at h1
        have hz1 : z1.1.natAbs ≤ pow2d := z1.2
        have hz2 : z2.1.natAbs ≤ pow2d := z2.2
        have hle1 : -(pow2d : ℤ) ≤ z1.1 := (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hz1)).1
        have hle2 : -(pow2d : ℤ) ≤ z2.1 := (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hz2)).1
        omega)
  let BPoly := { p : ℤ[X] // p ≠ 0 ∧ p.natDegree ≤ d ∧ ∀ k, (p.coeff k).natAbs ≤ 2 ^ d }
  haveI : Finite BPoly := by
    let emb : BPoly → (Fin (d + 1) → BoundZ) := fun p k => ⟨p.1.coeff k.val, p.2.2.2 k.val⟩
    have hemb : Function.Injective emb := by
      intro p1 p2 heq
      apply Subtype.ext
      ext k
      by_cases hk : k ≤ d
      · exact congrArg Subtype.val (congrFun heq ⟨k, Nat.lt_succ_of_le hk⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := p1.2.2.1; omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by have := p2.2.2.1; omega)]
    exact Finite.of_injective emb hemb
  let RootsUnion := Σ p : BPoly, { ν : ℂ // ν ∈ (p.1.map (algebraMap ℤ ℂ)).roots }
  haveI : ∀ p : BPoly, Finite { ν : ℂ // ν ∈ (p.1.map (algebraMap ℤ ℂ)).roots } := fun p =>
    Finite.of_injective
      (fun x => (⟨x.1, Multiset.mem_toFinset.mpr x.2⟩ : (p.1.map (algebraMap ℤ ℂ)).roots.toFinset))
      (fun _ _ h => Subtype.ext (congrArg (fun z : (p.1.map (algebraMap ℤ ℂ)).roots.toFinset => z.1) h))
  haveI : Finite RootsUnion := inferInstance
  let mapM : ℕ → RootsUnion := fun m =>
    let p : BPoly := ⟨(C_f ^ m).charpoly, (Matrix.charpoly_monic _).ne_zero,
      by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin], hchar_bd m⟩
    have hne : (p.1.map (algebraMap ℤ ℂ)) ≠ 0 :=
      fun h => p.2.1 (Polynomial.map_injective _ (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)) (by simpa using h))
    have hmem : μ ^ m ∈ (p.1.map (algebraMap ℤ ℂ)).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hpow_eig m
    ⟨p, ⟨μ ^ m, hmem⟩⟩
  obtain ⟨m1, m2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite mapM
  have hpow_eq : μ ^ m1 = μ ^ m2 := congrArg (fun x : RootsUnion => x.2.1) heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨m2 - m1, by omega, ?_⟩
    have hmul : μ ^ m1 * μ ^ (m2 - m1) = μ ^ m1 * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hpow_eq]
    exact mul_left_cancel₀ (pow_ne_zero m1 hμ0) hmul
  · refine ⟨m1 - m2, by omega, ?_⟩
    have hmul : μ ^ m2 * μ ^ (m1 - m2) = μ ^ m2 * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hpow_eq.symm]
    exact mul_left_cancel₀ (pow_ne_zero m2 hμ0) hmul

/-- Kronecker-square companion matrix of a monic integer polynomial `f : ℤ[X]`. -/
def monicKronMat (f : ℤ[X]) :
    Matrix (Fin (f.natDegree * f.natDegree)) (Fin (f.natDegree * f.natDegree)) ℤ :=
  fun p q =>
    monicCompanion f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      monicCompanion f (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

def kronCharpolyWidthPoly : Polynomial ℕ :=
  charpolyWidthPoly.comp (Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X)

theorem monicKronMat_charpoly_bound {f : ℤ[X]} {D B : ℕ}
    (hdeg : f.natDegree ≤ D) (hcoeff : ∀ i, (f.coeff i).natAbs ≤ 2 ^ B) :
    (monicKronMat f).charpoly.Monic ∧
    (monicKronMat f).charpoly.natDegree ≤ D * D ∧
    ∀ i, ((monicKronMat f).charpoly.coeff i).natAbs ≤
      2 ^ (kronCharpolyWidthPoly.eval (D + B)) := by
  have hcomp_bd : ∀ i j : Fin f.natDegree, (monicCompanion f i j).natAbs ≤ 2 ^ B := by
    intro i j
    dsimp only [monicCompanion]
    split_ifs
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.zero_le _
    · rw [Int.natAbs_neg]; exact hcoeff j.val
  have hk_bd : ∀ p q, (monicKronMat f p q).natAbs ≤ 2 ^ (2 * B) := by
    intro p q
    dsimp only [monicKronMat]
    rw [Int.natAbs_mul, show 2 * B = B + B by omega, pow_add]
    exact Nat.mul_le_mul (hcomp_bd _ _) (hcomp_bd _ _)
  obtain ⟨hmon, hcd, hcb⟩ := charpoly_Z_bound (monicKronMat f) hk_bd
  refine ⟨hmon, hcd.symm ▸ Nat.mul_le_mul hdeg hdeg, fun i => ?_⟩
  refine (hcb i).trans (Nat.pow_le_pow_right (by decide) ?_)
  simp only [kronCharpolyWidthPoly, charpolyWidthPoly, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hdd : f.natDegree * f.natDegree ≤ D * D := Nat.mul_le_mul hdeg hdeg
  have hle1 : f.natDegree * f.natDegree + 2 * B ≤ (D + B) * (D + B) + 2 * (D + B) := by nlinarith
  nlinarith [hle1]

theorem monicKronMat_root_of_roots {f : ℤ[X]} (hf : f.Monic) (hf0 : 0 < f.natDegree)
    {μ₁ μ₂ : ℂ} (h1 : Polynomial.aeval μ₁ f = 0) (h2 : Polynomial.aeval μ₂ f = 0) :
    Polynomial.aeval (μ₁ * μ₂) (monicKronMat f).charpoly = 0 := by
  let d := f.natDegree
  let e : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv
  let v : Fin (d * d) → ℂ := fun q => μ₁ ^ (e.symm q).1.val * μ₂ ^ (e.symm q).2.val
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 (e (⟨0, hf0⟩, ⟨0, hf0⟩))
    dsimp only [v] at h0
    rw [e.symm_apply_apply] at h0
    simp at h0
  have hv_eig : ((monicKronMat f).map (algebraMap ℤ ℂ)) *ᵥ v = (μ₁ * μ₂) • v := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
    have hmul_sum :
        ∑ q : Fin (d * d), ((monicKronMat f p q : ℤ) : ℂ) * v q =
          (∑ i' : Fin d, ((monicCompanion f (e.symm p).1 i' : ℤ) : ℂ) * μ₁ ^ i'.val) *
            (∑ j' : Fin d, ((monicCompanion f (e.symm p).2 j' : ℤ) : ℂ) * μ₂ ^ j'.val) := by
      rw [Fintype.sum_equiv e.symm _ (fun r : Fin d × Fin d =>
          (((monicCompanion f (e.symm p).1 r.1 * monicCompanion f (e.symm p).2 r.2 : ℤ) : ℂ) *
            (μ₁ ^ r.1.val * μ₂ ^ r.2.val)))
          (fun q => by simp [monicKronMat, e, v])]
      rw [Fintype.sum_prod_type]
      simp_rw [Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
    have ha1 := congrFun (monicCompanion_eigvec hf hf0 h1) (e.symm p).1
    have ha2 := congrFun (monicCompanion_eigvec hf hf0 h2) (e.symm p).2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul] at ha1 ha2
    rw [hmul_sum, ha1, ha2]
    dsimp only [v]
    ring
  have hker : (Matrix.scalar (Fin (d * d)) (μ₁ * μ₂) - (monicKronMat f).map (algebraMap ℤ ℂ)) *ᵥ v = 0 := by
    have hsc : Matrix.scalar (Fin (d * d)) (μ₁ * μ₂) = (μ₁ * μ₂) • (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) := by
      ext i j; by_cases ij : i = j <;> simp [ij]
    rw [Matrix.sub_mulVec, hsc, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, sub_self]
  have hdet0 : (Matrix.scalar (Fin (d * d)) (μ₁ * μ₂) - (monicKronMat f).map (algebraMap ℤ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
  rw [← Matrix.eval_charpoly, Matrix.charpoly_map] at hdet0
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using hdet0

private theorem kron_subspace_eigen_factor {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℂ) (ν : ℂ)
    (hW_ne : W ≠ 0) (hW_eq : A * W * Aᵀ = ν • W) :
    ∃ μ₁ μ₂ : ℂ,
      (∃ v₁ : Fin d → ℂ, v₁ ≠ 0 ∧ A *ᵥ v₁ = μ₁ • v₁) ∧
      (∃ v₂ : Fin d → ℂ, v₂ ≠ 0 ∧ A *ᵥ v₂ = μ₂ • v₂) ∧
      ν = μ₁ * μ₂ := by
  classical
  let A_lin : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' A
  let AT_lin : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' Aᵀ
  let W_lin : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' W
  have hW_lin_ne : W_lin ≠ 0 := by
    intro h0
    apply hW_ne
    ext i j
    have h := congrFun (congrArg (fun f : Module.End ℂ (Fin d → ℂ) => f (Pi.single j 1)) h0) i
    simp only [W_lin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, LinearMap.zero_apply,
      Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro b _ hne
      simp [Pi.single_apply, hne]
    · simp
  have hlin_eq : ∀ y : Fin d → ℂ, A_lin (W_lin (AT_lin y)) = ν • W_lin y := by
    intro y
    change A *ᵥ (W *ᵥ (Aᵀ *ᵥ y)) = ν • (W *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW_eq, Matrix.smul_mulVec]
  let S : Set (Submodule ℂ (Fin d → ℂ)) :=
    { U | U ≤ LinearMap.ker W_lin ∧ ∀ x ∈ U, AT_lin x ∈ U }
  have hbot : (⊥ : Submodule ℂ (Fin d → ℂ)) ∈ S :=
    ⟨bot_le, fun x hx => by rw [Submodule.mem_bot] at hx; subst hx; simp⟩
  let ranks : Finset ℕ := (Finset.range (d + 1)).filter fun k => ∃ U ∈ S, Module.finrank ℂ U = k
  have hr_ne : ranks.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ d), ⊥, hbot, finrank_bot ℂ _⟩⟩
  let k_max := ranks.max' hr_ne
  obtain ⟨_hk_r, U, hUS, hU_rank⟩ := Finset.mem_filter.mp (Finset.max'_mem ranks hr_ne)
  have hU_ker : U ≤ LinearMap.ker W_lin := hUS.1
  have hU_inv : ∀ x ∈ U, AT_lin x ∈ U := hUS.2
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    apply hW_lin_ne
    refine LinearMap.ext fun y => ?_
    have hy : y ∈ U := htop ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp (hU_ker hy)
  haveI : Nontrivial ((Fin d → ℂ) ⧸ U) :=
    Submodule.Quotient.nontrivial_iff.mpr hU_ne_top
  let Q_lin : Module.End ℂ ((Fin d → ℂ) ⧸ U) :=
    U.mapQ U AT_lin fun x hx => hU_inv x hx
  obtain ⟨μ₂, hμ₂_eig⟩ := Module.End.exists_eigenvalue Q_lin
  obtain ⟨y_bar, hy_bar_vec⟩ := hμ₂_eig.exists_hasEigenvector
  have hy_bar_ne : y_bar ≠ 0 := hy_bar_vec.right
  have hy_bar_eq : Q_lin y_bar = μ₂ • y_bar := hy_bar_vec.apply_eq_smul
  obtain ⟨y, hy_mk⟩ := Submodule.Quotient.mk_surjective U y_bar
  subst hy_mk
  have hy_not_U : y ∉ U := by
    intro hyU
    exact hy_bar_ne ((Submodule.Quotient.mk_eq_zero U).mpr hyU)
  have hATy_sub : AT_lin y - μ₂ • y ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero U, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      sub_eq_zero]
    exact hy_bar_eq
  have hWy_ne : W_lin y ≠ 0 := by
    intro hWy0
    let U' : Submodule ℂ (Fin d → ℂ) := U ⊔ Submodule.span ℂ {y}
    have hU'_ker : U' ≤ LinearMap.ker W_lin := by
      refine sup_le hU_ker ?_
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      exact hWy0
    have hU'_inv : ∀ x ∈ U', AT_lin x ∈ U' := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_add, map_smul]
      have h1 : AT_lin u ∈ U' := Submodule.mem_sup_left (hU_inv u hu)
      have h2 : c • AT_lin y = c • (AT_lin y - μ₂ • y) + (c * μ₂) • y := by
        rw [smul_sub, smul_smul]; abel
      rw [h2]
      exact Submodule.add_mem _ h1
        (Submodule.add_mem _ (Submodule.mem_sup_left (U.smul_mem c hATy_sub))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))))
    have hU_lt : U < U' :=
      lt_of_le_of_ne le_sup_left fun h => hy_not_U (h ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y)))
    have hrank_lt : ranks.max' hr_ne < Module.finrank ℂ U' := by
      rw [← hU_rank]
      exact Submodule.finrank_lt_finrank_of_lt hU_lt
    have hrank_le_d : Module.finrank ℂ U' ≤ d := by
      have h := Submodule.finrank_le U'
      simpa [Module.finrank_fin_fun] using h
    have hmem_ranks : Module.finrank ℂ U' ∈ ranks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrank_le_d), U', ⟨hU'_ker, hU'_inv⟩, rfl⟩
    exact absurd (Finset.le_max' ranks _ hmem_ranks) (not_le_of_gt hrank_lt)
  have hWAT : W_lin (AT_lin y) = μ₂ • W_lin y := by
    have h0 : W_lin (AT_lin y - μ₂ • y) = 0 := LinearMap.mem_ker.mp (hU_ker hATy_sub)
    rw [map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  have hμ₂_AT : ∃ v : Fin d → ℂ, v ≠ 0 ∧ Aᵀ *ᵥ v = μ₂ • v := by
    by_contra hnone
    have hinj : Function.Injective (AT_lin - μ₂ • (1 : Module.End ℂ (Fin d → ℂ))) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      apply hnone
      refine ⟨v, hv0, ?_⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hv
      change Aᵀ *ᵥ v = μ₂ • v
      exact hv
    let res : Module.End ℂ U := (AT_lin - μ₂ • (1 : Module.End ℂ (Fin d → ℂ))).restrict fun x hx =>
      U.sub_mem (hU_inv x hx) (U.smul_mem μ₂ hx)
    have hres_inj : Function.Injective res := fun x1 x2 hx =>
      Subtype.ext (hinj (congrArg Subtype.val hx))
    have hres_surj : Function.Surjective res := LinearMap.injective_iff_surjective.mp hres_inj
    obtain ⟨u, hu⟩ := hres_surj ⟨AT_lin y - μ₂ • y, hATy_sub⟩
    have hu_eq : AT_lin u.1 - μ₂ • u.1 = AT_lin y - μ₂ • y := congrArg Subtype.val hu
    have hdiff0 : (AT_lin - μ₂ • (1 : Module.End ℂ (Fin d → ℂ))) (y - u.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hu_eq.symm
    have hyu : y = u.1 := sub_eq_zero.mp (hinj (hdiff0.trans (map_zero _).symm))
    exact hy_not_U (hyu ▸ u.2)
  obtain ⟨v₂, hv₂0, hv₂_eig⟩ := hμ₂_AT
  have hdet_μ₂ : (Matrix.scalar (Fin d) μ₂ - A).det = 0 := by
    have hT : (Matrix.scalar (Fin d) μ₂ - Aᵀ) = (Matrix.scalar (Fin d) μ₂ - A)ᵀ := by
      ext i j
      by_cases ij : i = j
      · subst ij; simp
      · simp [Matrix.scalar, Matrix.diagonal_apply, ij, Ne.symm ij]
    have hker2 : (Matrix.scalar (Fin d) μ₂ - Aᵀ) *ᵥ v₂ = 0 := by
      have hsc : Matrix.scalar (Fin d) μ₂ = μ₂ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases ij : i = j <;> simp [ij]
      rw [Matrix.sub_mulVec, hsc, Matrix.smul_mulVec, Matrix.one_mulVec, hv₂_eig, sub_self]
    have hdetT : (Matrix.scalar (Fin d) μ₂ - Aᵀ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₂, hv₂0, hker2⟩
    rwa [hT, Matrix.det_transpose] at hdetT
  obtain ⟨u₂, hu₂0, hu₂ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_μ₂
  have hu₂eig : A *ᵥ u₂ = μ₂ • u₂ := by
    have hsc : Matrix.scalar (Fin d) μ₂ = μ₂ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; by_cases ij : i = j <;> simp [ij]
    rw [Matrix.sub_mulVec, hsc, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu₂ker
    exact hu₂ker.symm
  by_cases hμ₂0 : μ₂ = 0
  · subst hμ₂0
    have hν0 : ν = 0 := by
      have h1 := hlin_eq y
      rw [hWAT, zero_smul, map_zero] at h1
      by_contra hνne
      apply hWy_ne
      have := congrArg (ν⁻¹ • ·) h1.symm
      simpa [smul_smul, hνne] using this
    exact ⟨0, 0, ⟨u₂, hu₂0, hu₂eig⟩, ⟨u₂, hu₂0, hu₂eig⟩, by simp [hν0]⟩
  · have hA_Wy : A_lin (W_lin y) = (ν / μ₂) • W_lin y := by
      have h1 := hlin_eq y
      rw [hWAT, map_smul] at h1
      have h2 := congrArg (μ₂⁻¹ • ·) h1
      simp only [smul_smul] at h2
      rw [inv_mul_cancel₀ hμ₂0, one_smul] at h2
      rwa [div_eq_mul_inv, mul_comm]
    have hA_eig : A *ᵥ (W_lin y) = (ν / μ₂) • W_lin y := by
      simpa [A_lin, Matrix.toLin'_apply] using hA_Wy
    exact ⟨ν / μ₂, μ₂, ⟨W_lin y, hWy_ne, hA_eig⟩, ⟨u₂, hu₂0, hu₂eig⟩, by rw [div_mul_cancel₀ _ hμ₂0]⟩

theorem monicKronMat_eigenvalue_factor {f : ℤ[X]} (hf : f.Monic) (hf0 : 0 < f.natDegree)
    {ν : ℂ} (hν : Polynomial.aeval ν (monicKronMat f).charpoly = 0) :
    ∃ μ₁ μ₂ : ℂ, Polynomial.aeval μ₁ f = 0 ∧ Polynomial.aeval μ₂ f = 0 ∧ ν = μ₁ * μ₂ := by
  let d := f.natDegree
  let e : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv
  let A : Matrix (Fin d) (Fin d) ℂ := (monicCompanion f).map (algebraMap ℤ ℂ)
  have hdet0 : (Matrix.scalar (Fin (d * d)) ν - (monicKronMat f).map (algebraMap ℤ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map]
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hν
  obtain ⟨w, hw0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hw_eig : ((monicKronMat f).map (algebraMap ℤ ℂ)) *ᵥ w = ν • w := by
    have hsc : Matrix.scalar (Fin (d * d)) ν = ν • (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) := by
      ext i j; by_cases ij : i = j <;> simp [ij]
    rw [Matrix.sub_mulVec, hsc, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  let W : Matrix (Fin d) (Fin d) ℂ := fun i j => w (e (i, j))
  have hW_ne : W ≠ 0 := by
    intro h0
    apply hw0
    ext p
    have hp := congrFun (congrFun h0 (e.symm p).1) (e.symm p).2
    simpa [W] using hp
  have hW_eq : A * W * Aᵀ = ν • W := by
    ext i j
    have hrow := congrFun hw_eig (e (i, j))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul] at hrow
    have hlhs : (A * W * Aᵀ) i j = ∑ p : Fin d × Fin d, (A i p.1 * A j p.2) * W p.1 p.2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hsub : ∀ k : Fin d, (A * W) i k * Aᵀ k j = ∑ l : Fin d, A i l * W l k * A j k := by
        intro k
        rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs, Fintype.sum_equiv e _ (fun q => ((monicKronMat f (e (i, j)) q : ℤ) : ℂ) * w q)]
    · simpa [W] using hrow
    · intro ⟨l, k⟩
      dsimp only [monicKronMat, A, W]
      rw [e.symm_apply_apply, e.symm_apply_apply]
      simp [Int.cast_mul, mul_assoc]
  obtain ⟨μ₁, μ₂, ⟨v₁, hv₁0, hv₁⟩, ⟨v₂, hv₂0, hv₂⟩, hνeq⟩ :=
    kron_subspace_eigen_factor A W ν hW_ne hW_eq
  exact ⟨μ₁, μ₂, monicCompanion_root_of_eig hf hf0 hv₁0 hv₁,
    monicCompanion_root_of_eig hf hf0 hv₂0 hv₂, hνeq⟩

/-- Spectral radius check via Kronecker-square companion matrix:
if `0 < ρ` and `f : ℤ[X]` is monic of positive degree:
- `(∀ μ : ℂ, f.aeval μ = 0 → ‖μ‖ ≤ ρ)` iff `(monicKronMat f).charpoly` has NO real root `> ρ ^ 2`, and
- `(∀ μ : ℂ, f.aeval μ = 0 → ‖μ‖ < ρ)` iff `(monicKronMat f).charpoly` has NO real root `≥ ρ ^ 2`. -/
theorem kron_norm_sq_spec {f : ℤ[X]} (hf : f.Monic) (hf0 : 0 < f.natDegree) {ρ : ℝ} (hρ : 0 < ρ) :
    ((∀ μ : ℂ, Polynomial.aeval μ f = 0 → ‖μ‖ ≤ ρ) ↔
      ∀ y : ℝ, ρ ^ 2 < y → Polynomial.aeval y (monicKronMat f).charpoly ≠ 0) ∧
    ((∀ μ : ℂ, Polynomial.aeval μ f = 0 → ‖μ‖ < ρ) ↔
      ∀ y : ℝ, ρ ^ 2 ≤ y → Polynomial.aeval y (monicKronMat f).charpoly ≠ 0) := by
  have haev_C : ∀ (y : ℝ) (p : ℤ[X]), Polynomial.aeval (y : ℂ) p = ((Polynomial.aeval y p : ℝ) : ℂ) := by
    intro y p
    rw [Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self p.natDegree),
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self p.natDegree),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_intCast, eq_intCast, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow]
  have hstar : ∀ μ : ℂ, Polynomial.aeval μ f = 0 → Polynomial.aeval (star μ) f = 0 := by
    intro μ hμ
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self f.natDegree)]
    have h0 := congrArg star hμ
    rw [star_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self f.natDegree), star_sum] at h0
    simpa [star_mul, star_pow, mul_comm, eq_intCast, star_intCast] using h0
  constructor
  · constructor
    · intro hle y hy hroot
      have hrootC : Polynomial.aeval (y : ℂ) (monicKronMat f).charpoly = 0 := by
        rw [haev_C, hroot, Complex.ofReal_zero]
      obtain ⟨μ₁, μ₂, h1, h2, hν⟩ := monicKronMat_eigenvalue_factor hf hf0 hrootC
      have hnorm : y = ‖μ₁‖ * ‖μ₂‖ := by
        have hy_pos : 0 ≤ y := (sq_nonneg ρ).trans hy.le
        have hny : ‖(y : ℂ)‖ = y := by simp [abs_of_nonneg hy_pos]
        rw [← hny, hν, norm_mul]
      have hle1 : ‖μ₁‖ ≤ ρ := hle μ₁ h1
      have hle2 : ‖μ₂‖ ≤ ρ := hle μ₂ h2
      have hmul : ‖μ₁‖ * ‖μ₂‖ ≤ ρ * ρ := mul_le_mul hle1 hle2 (norm_nonneg _) hρ.le
      linarith [show ρ * ρ = ρ ^ 2 by ring]
    · intro hno μ hμ
      by_contra hlt
      push Not at hlt
      have hrootC : Polynomial.aeval (‖μ‖ ^ 2 : ℝ) (monicKronMat f).charpoly = 0 := by
        apply Complex.ofReal_injective
        rw [← haev_C, Complex.ofReal_zero]
        have hmulC : ((‖μ‖ ^ 2 : ℝ) : ℂ) = μ * star μ := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hmulC]
        exact monicKronMat_root_of_roots hf hf0 hμ (hstar μ hμ)
      have hgt : ρ ^ 2 < ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
      exact hno (‖μ‖ ^ 2) hgt hrootC
  · constructor
    · intro hlt y hy hroot
      have hrootC : Polynomial.aeval (y : ℂ) (monicKronMat f).charpoly = 0 := by
        rw [haev_C, hroot, Complex.ofReal_zero]
      obtain ⟨μ₁, μ₂, h1, h2, hν⟩ := monicKronMat_eigenvalue_factor hf hf0 hrootC
      have hnorm : y = ‖μ₁‖ * ‖μ₂‖ := by
        have hy_pos : 0 ≤ y := (sq_nonneg ρ).trans hy
        have hny : ‖(y : ℂ)‖ = y := by simp [abs_of_nonneg hy_pos]
        rw [← hny, hν, norm_mul]
      have hlt1 : ‖μ₁‖ < ρ := hlt μ₁ h1
      have hlt2 : ‖μ₂‖ < ρ := hlt μ₂ h2
      have hmul : ‖μ₁‖ * ‖μ₂‖ < ρ * ρ := mul_lt_mul'' hlt1 hlt2 (norm_nonneg _) (norm_nonneg _)
      linarith [show ρ * ρ = ρ ^ 2 by ring]
    · intro hno μ hμ
      by_contra hle
      push Not at hle
      have hrootC : Polynomial.aeval (‖μ‖ ^ 2 : ℝ) (monicKronMat f).charpoly = 0 := by
        apply Complex.ofReal_injective
        rw [← haev_C, Complex.ofReal_zero]
        have hmulC : ((‖μ‖ ^ 2 : ℝ) : ℂ) = μ * star μ := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hmulC]
        exact monicKronMat_root_of_roots hf hf0 hμ (hstar μ hμ)
      have hge : ρ ^ 2 ≤ ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
      exact hno (‖μ‖ ^ 2) hge hrootC

/-- If a vector `v₀ ∈ ker(Φ_F(T_Q))` has a nonzero guard trajectory `g_row ⬝ᵥ T_Q^t v₀` and
`Φ_F ∣ χ_T` has no zero or root-of-unity roots in `ℂ`, then `v₀` must have a strictly growing
complex spectral component (`‖μ‖ > 1`) in `rowCoeff`. -/
theorem growing_mode_of_nonvanishing_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {Φ_F : ℤ[X]} (hΦ_monic : Φ_F.Monic) (_hΦ_dvd : Φ_F ∣ (T.map (Int.castRingHom ℤ)).charpoly)
    (hΦ_no_cyc : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (g_row v₀ : QVec n)
    (hv₀ : Polynomial.aeval (T_Q T) (Φ_F.map (algebraMap ℤ ℚ)) v₀ = 0)
    (hnz : ∃ t : ℕ, g_row ⬝ᵥ (T_Q T ^ t) v₀ ≠ 0) :
    ∃ (μ : ℂ) (k : ℕ), 1 < ‖μ‖ ∧
      SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
        (SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ)))
        (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
          (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) μ k ≠ 0 := by
  classical
  let seqQ : ℕ → ℚ := fun t => g_row ⬝ᵥ (T_Q T ^ t) v₀
  have haeval_dot : ∀ (p : ℚ[X]) (t : ℕ),
      g_row ⬝ᵥ (T_Q T ^ t) (Polynomial.aeval (T_Q T) p v₀) =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * seqQ (t + k) := by
    intro p t
    have hp : Polynomial.aeval (T_Q T) p =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (T_Q T ^ k) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self p.natDegree)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hp, LinearMap.sum_apply, map_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, map_smul, dotProduct_smul, smul_eq_mul,
      ← Module.End.mul_apply, ← pow_add]
  let I : Ideal ℚ[X] :=
    { carrier := { p | ∀ t : ℕ, g_row ⬝ᵥ (T_Q T ^ t) (Polynomial.aeval (T_Q T) p v₀) = 0 }
      zero_mem' := fun t => by simp
      add_mem' := fun {p q} hp hq t => by
        rw [map_add, LinearMap.add_apply, map_add, dotProduct_add, hp t, hq t, add_zero]
      smul_mem' := fun c {p} hp t => by
        rw [smul_eq_mul, map_mul, Module.End.mul_apply]
        have hc : Polynomial.aeval (T_Q T) c =
            ∑ k ∈ Finset.range (c.natDegree + 1), c.coeff k • (T_Q T ^ k) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self c.natDegree)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        have hcomm : Commute (T_Q T ^ t) (Polynomial.aeval (T_Q T) c) := by
          rw [show (T_Q T ^ t) = Polynomial.aeval (T_Q T) ((Polynomial.X : ℚ[X]) ^ t) by simp]
          rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
        rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hc, LinearMap.sum_apply, dotProduct_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [LinearMap.smul_apply, dotProduct_smul, smul_eq_mul, ← Module.End.mul_apply,
          ← pow_add, hp (k + t), mul_zero] }
  have hΦ_mem : Φ_F.map (algebraMap ℤ ℚ) ∈ I := fun t => by
    change g_row ⬝ᵥ (T_Q T ^ t) (Polynomial.aeval (T_Q T) (Φ_F.map (algebraMap ℤ ℚ)) v₀) = 0
    rw [hv₀, map_zero, dotProduct_zero]
  have h1_not : (1 : ℚ[X]) ∉ I := by
    intro h1
    obtain ⟨t₀, ht₀⟩ := hnz
    exact ht₀ (by simpa using h1 t₀)
  let g0 := Submodule.IsPrincipal.generator I
  have hg0_mem : g0 ∈ I := Submodule.IsPrincipal.generator_mem I
  have hI_eq : Ideal.span {g0} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg0_dvd : g0 ∣ Φ_F.map (algebraMap ℤ ℚ) := by
    rw [← Ideal.mem_span_singleton, hI_eq]
    exact hΦ_mem
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    rw [h0] at hg0_dvd
    have hΦ0 : Φ_F.map (algebraMap ℤ ℚ) = 0 := zero_dvd_iff.mp hg0_dvd
    exact (hΦ_monic.map (algebraMap ℤ ℚ)).ne_zero hΦ0
  let Ψ_Q : ℚ[X] := Polynomial.C g0.leadingCoeff⁻¹ * g0
  have hΨ_monic : Ψ_Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne)]
  have hΨ_mem : Ψ_Q ∈ I := I.mul_mem_left _ hg0_mem
  have hΨ_dvd : Ψ_Q ∣ Φ_F.map (algebraMap ℤ ℚ) := by
    rcases hg0_dvd with ⟨q, hq⟩
    refine ⟨Polynomial.C g0.leadingCoeff * q, ?_⟩
    dsimp only [Ψ_Q]
    have hmul : Polynomial.C g0.leadingCoeff⁻¹ * g0 * (Polynomial.C g0.leadingCoeff * q) =
        Polynomial.C (g0.leadingCoeff⁻¹ * g0.leadingCoeff) * (g0 * q) := by
      rw [Polynomial.C_mul]; ring
    rw [hmul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne),
      Polynomial.C_1, one_mul, hq]
  have hΨ_deg : 0 < Ψ_Q.natDegree := by
    by_contra h0
    have h0' : Ψ_Q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := Polynomial.eq_one_of_monic_natDegree_zero hΨ_monic h0'
    rw [h1] at hΨ_mem
    exact h1_not hΨ_mem
  obtain ⟨Ψ, hΨ_int_monic, hΨ_map⟩ := monic_int_of_rat_dvd hΦ_monic hΨ_monic hΨ_dvd
  let dΨ : ℕ := Ψ.natDegree
  have hdΨ_eq : dΨ = Ψ_Q.natDegree := by
    have hm := congrArg Polynomial.natDegree hΨ_map
    have hd := Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) Ψ
    omega
  have hdΨ_pos : 0 < dΨ := hdΨ_eq ▸ hΨ_deg
  let rowVec : ℕ → Fin dΨ → ℚ := fun t k => seqQ (t + k.val)
  let S_sub : Submodule ℚ (Fin dΨ → ℚ) := Submodule.span ℚ (Set.range rowVec)
  have hS_top : S_sub = ⊤ := by
    by_contra hntop
    haveI : Nontrivial ((Fin dΨ → ℚ) ⧸ S_sub) := Submodule.Quotient.nontrivial_iff.mpr hntop
    let Bq := Module.finBasis ℚ ((Fin dΨ → ℚ) ⧸ S_sub)
    have hrank_pos : 0 < Module.finrank ℚ ((Fin dΨ → ℚ) ⧸ S_sub) := Module.finrank_pos
    let φ : (Fin dΨ → ℚ) →ₗ[ℚ] ℚ :=
      (Finsupp.lapply ⟨0, hrank_pos⟩).comp (Bq.repr.toLinearMap.comp S_sub.mkQ)
    have hφ_ne : φ ≠ 0 := by
      intro h0
      let e0 := Bq ⟨0, hrank_pos⟩
      obtain ⟨v0, hv0'⟩ := Submodule.mkQ_surjective S_sub e0
      have hv0_eq : φ v0 = 1 := by
        simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv0', e0,
          Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_eq_same]
      rw [h0, LinearMap.zero_apply] at hv0_eq
      exact zero_ne_one hv0_eq
    let c : Fin dΨ → ℚ := fun k => φ (Pi.single k 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      apply LinearMap.ext
      intro w
      have hw : w = ∑ k : Fin dΨ, w k • Pi.single k (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, show φ (Pi.single k 1) = c k from rfl, hc0, Pi.zero_apply, smul_zero]
    let p : ℚ[X] := ∑ k : Fin dΨ, Polynomial.C (c k) * Polynomial.X ^ k.val
    have hp_deg : p.natDegree < dΨ := by
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_).trans_lt (Fin.isLt ⟨dΨ - 1, Nat.sub_lt hdΨ_pos Nat.one_pos⟩)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt k.isLt)
    have hp_coeff : ∀ k : ℕ, p.coeff k = if hk : k < dΨ then c ⟨k, hk⟩ else 0 := by
      intro k
      simp only [p, coeff_finset_sum]
      by_cases hk : k < dΨ
      · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hj; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hj (Fin.ext h.symm))]
        · simp
      · rw [dif_neg hk, Finset.sum_eq_zero]
        intro j _
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hk (by have := j.isLt; omega))]
    have hp_mem : p ∈ I := by
      intro t
      rw [haeval_dot]
      have hsum_eq : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * seqQ (t + k) =
          ∑ k : Fin dΨ, c k * rowVec t k := by
        have h_fin : ∑ k : Fin dΨ, c k * rowVec t k =
            ∑ k ∈ Finset.range dΨ, if hk : k < dΨ then c ⟨k, hk⟩ * seqQ (t + k) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < dΨ then c ⟨k, hk⟩ * seqQ (t + k) else 0)]
          refine Finset.sum_congr rfl fun k _ => by simp [k.isLt, rowVec]
        rw [h_fin]
        have hp_le : p.natDegree + 1 ≤ dΨ := hp_deg
        have hsplit := Finset.sum_range_add
          (fun k => if hk : k < dΨ then c ⟨k, hk⟩ * seqQ (t + k) else 0)
          (p.natDegree + 1) (dΨ - (p.natDegree + 1))
        rw [show (p.natDegree + 1) + (dΨ - (p.natDegree + 1)) = dΨ by omega] at hsplit
        rw [hsplit]
        have hzero : ∑ k ∈ Finset.range (dΨ - (p.natDegree + 1)),
            (if hk : p.natDegree + 1 + k < dΨ then c ⟨p.natDegree + 1 + k, hk⟩ * seqQ (t + (p.natDegree + 1 + k)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hlt : p.natDegree + 1 + k < dΨ := by have := Finset.mem_range.mp hk; omega
          rw [dif_pos hlt]
          have hcz : c ⟨p.natDegree + 1 + k, hlt⟩ = 0 := by
            have := hp_coeff (p.natDegree + 1 + k)
            rw [dif_pos hlt, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at this
            exact this.symm
          rw [hcz, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < dΨ := (Finset.mem_range.mp hk).trans_le hp_le
        rw [dif_pos hk', hp_coeff k, dif_pos hk']
      rw [hsum_eq]
      have hker : rowVec t ∈ S_sub := Submodule.subset_span (Set.mem_range_self t)
      have hφ0 : φ (rowVec t) = 0 := by
        simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero S_sub).mpr hker, map_zero]
      have hrw : rowVec t = ∑ k : Fin dΨ, rowVec t k • Pi.single k (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs =>
        arg 2; ext k
        rw [mul_comm]
      rw [← hφ0]
      conv_rhs => rw [hrw, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    have hp_dvd : Ψ_Q ∣ p := by
      have hg0p : g0 ∣ p := by
        rw [← Ideal.mem_span_singleton, hI_eq]
        exact hp_mem
      rcases hg0p with ⟨q, hq⟩
      refine ⟨Polynomial.C g0.leadingCoeff * q, ?_⟩
      dsimp only [Ψ_Q]
      have hmul : Polynomial.C g0.leadingCoeff⁻¹ * g0 * (Polynomial.C g0.leadingCoeff * q) =
          Polynomial.C (g0.leadingCoeff⁻¹ * g0.leadingCoeff) * (g0 * q) := by
        rw [Polynomial.C_mul]; ring
      rw [hmul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne),
        Polynomial.C_1, one_mul, hq]
    have hp0 : p = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hp_dvd hne
      omega
    apply hc_ne
    ext k
    have := hp_coeff k.val
    rw [hp0, Polynomial.coeff_zero, dif_pos k.isLt, Fin.eta] at this
    exact this.symm
  have huniq_C : ∀ x : Fin dΨ → ℂ, (∀ t : ℕ, ∑ k : Fin dΨ, (rowVec t k : ℂ) * x k = 0) → x = 0 := by
    intro x hx
    ext j
    have hj_mem : Pi.single j (1 : ℚ) ∈ S_sub := hS_top ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj_mem
    have hsum : x j = ∑ k : Fin dΨ, (((Pi.single (M := fun _ => ℚ) j (1 : ℚ)) k : ℚ) : ℂ) * x k := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    rw [hsum, ← hf]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hx t, mul_zero]
  by_contra hno_grow
  push Not at hno_grow
  let T_C' : Module.End ℂ (Fin n → ℂ) := SLC.Spectral.realMatEnd (T.map Int.cast)
  let G_C : (Fin n → ℂ) →ₗ[ℂ] ℂ := SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ))
  let v_C : Fin n → ℂ := SLC.Spectral.realVec (fun i => (v₀ i : ℝ))
  have hT_C'_eq : T_C' = Matrix.toLin' (T.map (Int.castRingHom ℂ)) := by
    ext x i
    simp [T_C', SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hseqC : ∀ m : ℕ, G_C ((T_C' ^ m) v_C) = ((seqQ m : ℚ) : ℂ) := by
    intro m
    have hpow : (T_C' ^ m) v_C = fun i => (((T_Q T ^ m) v₀ i : ℚ) : ℂ) := by
      induction m with
      | zero =>
        ext i
        simp [v_C, SLC.Spectral.realVec]
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, hT_C'_eq, pow_succ', Module.End.mul_apply]
        ext i
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, T_Q]
    rw [hpow]
    simp only [G_C, SLC.Spectral.realRowLinear, LinearMap.coe_mk, AddHom.coe_mk,
      seqQ, dotProduct, Rat.cast_sum, Rat.cast_mul, Complex.ofReal_ratCast]
  have haeval_dotC : ∀ (P : ℂ[X]) (w : Fin n → ℂ) (t : ℕ),
      G_C ((T_C' ^ t) (Polynomial.aeval T_C' P w)) =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * G_C ((T_C' ^ (t + k)) w) := by
    intro P w t
    have hP : Polynomial.aeval T_C' P =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (T_C' ^ k) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self P.natDegree)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hcomm : Commute (T_C' ^ t) (Polynomial.aeval T_C' P) := by
      rw [show T_C' ^ t = Polynomial.aeval T_C' ((Polynomial.X : ℂ[X]) ^ t) by simp]
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hP, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, ← Module.End.mul_apply, ← pow_add, add_comm k t]
  let s_supp : Finset ℂ := SLC.Spectral.primarySupport T_C' v_C
  let R1 : ℂ[X] := ∏ μ ∈ s_supp.filter (fun z => ‖z‖ ≤ 1), (Polynomial.X - Polynomial.C μ) ^ n
  have hR1_ann : ∀ t : ℕ, ∑ k ∈ Finset.range (R1.natDegree + 1),
      R1.coeff k * ((seqQ (t + k) : ℚ) : ℂ) = 0 := by
    intro t
    have hsum_v : v_C = ∑ μ ∈ s_supp, SLC.Spectral.primaryPart T_C' μ v_C :=
      (SLC.Spectral.sum_primaryPart T_C' v_C).symm
    have heq : ∑ k ∈ Finset.range (R1.natDegree + 1), R1.coeff k * ((seqQ (t + k) : ℚ) : ℂ) =
        G_C ((T_C' ^ t) (Polynomial.aeval T_C' R1 v_C)) := by
      rw [haeval_dotC R1 v_C t]
      refine Finset.sum_congr rfl fun k _ => by rw [hseqC]
    rw [heq]
    conv_lhs => rw [hsum_v, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    let u := SLC.Spectral.primaryPart T_C' μ v_C
    by_cases hμgt : 1 < ‖μ‖
    · have hrc0 : ∀ d : ℕ, G_C ((SLC.Spectral.shift T_C' μ ^ d) u) = 0 := fun d => hno_grow μ d hμgt
      change G_C ((T_C' ^ t) (Polynomial.aeval T_C' R1 u)) = 0
      rw [haeval_dotC R1 u t]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hexp : G_C ((T_C' ^ (t + k)) u) = 0 := by
        have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
        have hnil : (SLC.Spectral.shift T_C' μ ^ n) u = 0 := by
          have h := SLC.Spectral.primaryPart_shift_pow T_C' μ v_C
          rwa [hfin] at h
        have hpow_exp := SLC.Spectral.row_expansion T_C' G_C (s := {μ}) (p := fun _ => u)
          (v := u) (by simp) (fun _ h => by rw [Finset.mem_singleton.mp h]; exact hnil) (t + k)
        rw [hpow_exp, Finset.sum_singleton]
        refine Finset.sum_eq_zero fun d _ => ?_
        simp only [SLC.Spectral.jordanTerm, SLC.Spectral.rowCoeff, hrc0 d, mul_zero]
      rw [hexp, mul_zero]
    · have hle : ‖μ‖ ≤ 1 := not_lt.mp hμgt
      have hmem : μ ∈ s_supp.filter (fun z => ‖z‖ ≤ 1) := Finset.mem_filter.mpr ⟨hμ, hle⟩
      have hdvd : (Polynomial.X - Polynomial.C μ) ^ n ∣ R1 := Finset.dvd_prod_of_mem _ hmem
      rcases hdvd with ⟨Q, hQ⟩
      have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
      have hnil : (SLC.Spectral.shift T_C' μ ^ n) u = 0 := by
        have h := SLC.Spectral.primaryPart_shift_pow T_C' μ v_C
        rwa [hfin] at h
      have hshift_eq : Polynomial.aeval T_C' ((Polynomial.X - Polynomial.C μ) ^ n) =
          SLC.Spectral.shift T_C' μ ^ n := by
        rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          SLC.Spectral.shift]
      have h0 : Polynomial.aeval T_C' R1 u = 0 := by
        rw [hQ, mul_comm, map_mul, Module.End.mul_apply, hshift_eq, hnil, map_zero]
      rw [h0, map_zero, map_zero]
  let Ψ_C : ℂ[X] := Ψ.map (algebraMap ℤ ℂ)
  have hΨ_C_monic : Ψ_C.Monic := hΨ_int_monic.map (algebraMap ℤ ℂ)
  have hdegC : Ψ_C.natDegree = dΨ :=
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) Ψ
  have hΨ_annC : ∀ m : ℕ, G_C ((T_C' ^ m) (Polynomial.aeval T_C' Ψ_C v_C)) = 0 := by
    intro m
    rw [haeval_dotC Ψ_C v_C m, hdegC, hdΨ_eq]
    have hm_Q : ∀ t : ℕ, ∑ k ∈ Finset.range (Ψ_Q.natDegree + 1),
        Ψ_Q.coeff k * seqQ (t + k) = 0 := fun t => by rw [← haeval_dot]; exact hΨ_mem t
    have h0 := congrArg (algebraMap ℚ ℂ) (hm_Q m)
    rw [map_zero, map_sum] at h0
    convert h0 using 2 with k
    rw [hseqC, map_mul, hΨ_map, Polynomial.coeff_map, Polynomial.coeff_map]
    simp [eq_intCast, eq_ratCast]
  let Q_div : ℂ[X] := R1 /ₘ Ψ_C
  let Rem : ℂ[X] := R1 %ₘ Ψ_C
  have hdiv_eq : Rem + Ψ_C * Q_div = R1 := Polynomial.modByMonic_add_div R1 Ψ_C
  have hRem_ann : ∀ t : ℕ, ∑ k : Fin dΨ, (rowVec t k : ℂ) * Rem.coeff k.val = 0 := by
    intro t
    have hRem_eq : Rem = R1 - Q_div * Ψ_C := by rw [← hdiv_eq, mul_comm Q_div Ψ_C]; ring
    have hRem_deg : Rem.natDegree < dΨ := by
      have hlt := Polynomial.degree_modByMonic_lt R1 hΨ_C_monic
      by_cases hr0 : Rem = 0
      · rw [hr0, Polynomial.natDegree_zero]; exact hdΨ_pos
      · have hd1 := Polynomial.natDegree_lt_iff_degree_lt hr0 |>.mpr
          (by rwa [Polynomial.degree_eq_natDegree hΨ_C_monic.ne_zero] at hlt)
        rwa [hdegC] at hd1
    have hsum_rem : ∑ k : Fin dΨ, (rowVec t k : ℂ) * Rem.coeff k.val =
        G_C ((T_C' ^ t) (Polynomial.aeval T_C' Rem v_C)) := by
      rw [haeval_dotC Rem v_C t]
      have hle : Rem.natDegree + 1 ≤ dΨ := hRem_deg
      rw [Fin.sum_univ_eq_sum_range (fun k => ((seqQ (t + k) : ℚ) : ℂ) * Rem.coeff k)]
      rw [show dΨ = (Rem.natDegree + 1) + (dΨ - (Rem.natDegree + 1)) by omega, Finset.sum_range_add]
      have hz : ∑ k ∈ Finset.range (dΨ - (Rem.natDegree + 1)),
          ((seqQ (t + (Rem.natDegree + 1 + k)) : ℚ) : ℂ) * Rem.coeff (Rem.natDegree + 1 + k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hseqC, mul_comm]
    have hQΨ_ann : G_C ((T_C' ^ t) (Polynomial.aeval T_C' (Q_div * Ψ_C) v_C)) = 0 := by
      rw [map_mul, Module.End.mul_apply]
      have hQ_sum : Polynomial.aeval T_C' Q_div =
          ∑ m ∈ Finset.range (Q_div.natDegree + 1), Q_div.coeff m • (T_C' ^ m) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q_div.natDegree)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [hQ_sum, LinearMap.sum_apply, map_sum, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, ← Module.End.mul_apply, ← pow_add,
        hΨ_annC (t + m), mul_zero]
    have hR1_0 : G_C ((T_C' ^ t) (Polynomial.aeval T_C' R1 v_C)) = 0 := by
      rw [haeval_dotC R1 v_C t]
      simpa only [hseqC] using hR1_ann t
    rw [hsum_rem, hRem_eq, map_sub, LinearMap.sub_apply, map_sub, map_sub, hR1_0, hQΨ_ann, sub_zero]
  have hRem0 : Rem = 0 := by
    have hx0 := huniq_C (fun k => Rem.coeff k.val) hRem_ann
    apply Polynomial.ext
    intro k
    by_cases hk : k < dΨ
    · exact congrFun hx0 ⟨k, hk⟩
    · have hlt := Polynomial.degree_modByMonic_lt R1 hΨ_C_monic
      by_cases hr0 : Rem = 0
      · simp [hr0]
      · have hd1 : Rem.natDegree < dΨ :=
          Polynomial.natDegree_lt_iff_degree_lt hr0 |>.mpr
            (by rwa [Polynomial.degree_eq_natDegree hΨ_C_monic.ne_zero, hdegC] at hlt)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd1 (not_lt.mp hk)),
          Polynomial.coeff_zero]
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn'
    obtain ⟨t₀, ht₀⟩ := hnz
    exact ht₀ (by simp [dotProduct])
  have hΨ_dvd_R1 : Ψ_C ∣ R1 := ⟨Q_div, by rw [← hdiv_eq, hRem0, zero_add]⟩
  have hroots_le : ∀ μ : ℂ, Polynomial.aeval μ Ψ = 0 → ‖μ‖ ≤ 1 := by
    intro μ hμ
    have hμC : Ψ_C.eval μ = 0 := by
      simpa [Ψ_C, Polynomial.aeval_def, Polynomial.eval_map] using hμ
    have hR1_0 : R1.eval μ = 0 := by
      rcases hΨ_dvd_R1 with ⟨q, hq⟩
      rw [hq, Polynomial.eval_mul, hμC, zero_mul]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hR1_0
    obtain ⟨ν, hν_mem, hν_ev⟩ := hR1_0
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff hn_pos.ne', sub_eq_zero] at hν_ev
    rw [hν_ev]
    exact (Finset.mem_filter.mp hν_mem).2
  have hΨ_ne_one : Ψ_C.natDegree ≠ 0 := by omega
  obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root Ψ_C (fun h0 =>
    hΨ_ne_one (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
  have hμ_aeval : Polynomial.aeval μ Ψ = 0 := by
    simpa [Ψ_C, Polynomial.aeval_def, Polynomial.eval_map] using hμ_root
  have hμ_Φ : Polynomial.aeval μ Φ_F = 0 := by
    rcases hΨ_dvd with ⟨q, hq⟩
    have hqC := congrArg (Polynomial.eval μ) (congrArg (Polynomial.map (algebraMap ℚ ℂ)) hq)
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at hqC
    have hΨ_C_eq : Ψ_Q.map (algebraMap ℚ ℂ) = Ψ_C := by
      rw [hΨ_map, Polynomial.map_map]
      rfl
    have hΦ_C_eq : (Φ_F.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) = Φ_F.map (algebraMap ℤ ℂ) := by
      rw [Polynomial.map_map]
      rfl
    rw [hΦ_C_eq, hΨ_C_eq] at hqC
    have hΨ_C_ev : Polynomial.eval μ Ψ_C = 0 := by
      dsimp only [Ψ_C]
      rw [Polynomial.eval_map]
      simpa [Polynomial.aeval_def] using hμ_aeval
    rw [hΨ_C_ev, zero_mul] at hqC
    rw [Polynomial.eval_map] at hqC
    simpa [Polynomial.aeval_def] using hqC
  rcases kronecker_of_roots_le_one hΨ_int_monic hroots_le hμ_aeval with rfl | ⟨m, hm, hμm⟩
  · exact (hΦ_no_cyc 0 hμ_Φ).1 rfl
  · exact (hΦ_no_cyc μ hμ_Φ).2 m hm hμm

def sysDegPoly : Polynomial ℕ :=
  Polynomial.X + (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) * Polynomial.X

def sysBitsPoly : Polynomial ℕ :=
  Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 16

theorem system_poly_sol_bound {m_eq m_in d_V D_M B_M C_rhs : ℕ}
    {M_eq : Matrix (Fin m_eq) (Fin d_V) ℤ[X]}
    {M_in : Matrix (Fin m_in) (Fin d_V) ℤ[X]}
    (hMeq_deg : ∀ i j, (M_eq i j).natDegree ≤ D_M)
    (hMeq_coeff : ∀ i j k, ((M_eq i j).coeff k).natAbs ≤ 2 ^ B_M)
    (hMin_deg : ∀ i j, (M_in i j).natDegree ≤ D_M)
    (hMin_coeff : ∀ i j k, ((M_in i j).coeff k).natAbs ≤ 2 ^ B_M)
    {ρ : ℝ} {c : Fin d_V → ℝ}
    (hc_eq : (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ c = 0)
    (hc_in : ∀ i : Fin m_in, 1 ≤ ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c) i) :
    let L := m_eq + m_in + d_V + D_M + B_M
    ∃ (w_poly : Fin d_V → ℤ[X]) (d_poly : ℤ[X]),
      0 < Polynomial.aeval ρ d_poly ∧
      (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => Polynomial.aeval ρ (w_poly l)) = 0 ∧
      (∀ i : Fin m_in,
        (C_rhs : ℝ) * Polynomial.aeval ρ d_poly ≤
          ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => Polynomial.aeval ρ (w_poly l))) i) ∧
      d_poly.natDegree ≤ sysDegPoly.eval L ∧
      (∀ k, (d_poly.coeff k).natAbs ≤ 2 ^ (sysBitsPoly.eval L)) ∧
      (∀ l, (w_poly l).natDegree ≤ sysDegPoly.eval L) ∧
      (∀ l k, ((w_poly l).coeff k).natAbs ≤ C_rhs * 2 ^ (sysBitsPoly.eval L)) := by
  classical
  intro L
  cases m_in with
  | zero =>
    refine ⟨fun _ => 0, 1, by simp, by ext i; simp [Matrix.mulVec, dotProduct],
      fun i => Fin.elim0 i, by simp, fun k => ?_, by simp, fun _ _ => by simp⟩
    rw [Polynomial.coeff_one]
    split_ifs
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.zero_le _
  | succ m_in' =>
    let m_in1 := m_in' + 1
    let I := Fin m_eq ⊕ (Fin m_in1 ⊕ Unit)
    let J := (Fin d_V ⊕ Fin d_V) ⊕ (Unit ⊕ Fin m_in1 ⊕ Unit)
    let mat : Matrix I J ℤ[X] := fun i j =>
      match i, j with
      | .inl r0, .inl (.inl l) => M_eq r0 l
      | .inl r0, .inl (.inr l) => -M_eq r0 l
      | .inl _, .inr _ => 0
      | .inr (.inl i0), .inl (.inl l) => M_in i0 l
      | .inr (.inl i0), .inl (.inr l) => -M_in i0 l
      | .inr (.inl i0), .inr (.inr (.inl s0)) => if i0 = s0 then -1 else 0
      | .inr (.inl _), .inr (.inr (.inr ())) => -1
      | .inr (.inl _), .inr (.inl ()) => 0
      | .inr (.inr ()), .inl (.inl _) => 1
      | .inr (.inr ()), .inl (.inr _) => 1
      | .inr (.inr ()), .inr (.inl ()) => 1
      | .inr (.inr ()), .inr (.inr _) => 0
    let rhs : I → ℤ[X] := fun i => match i with | .inr (.inr ()) => 1 | _ => 0
    let cost : J → ℤ[X] := fun j => match j with | .inr (.inr (.inr ())) => 1 | _ => 0
    let P : SLC.Uniform.Program I J := ⟨mat, rhs, cost⟩
    let φ : ℤ[X] →+* ℝ := (Polynomial.aeval ρ : ℤ[X] →ₐ[ℤ] ℝ).toRingHom
    have hSized : P.Sized D_M B_M := by
      have hneg : ∀ {p : ℤ[X]}, SLC.Uniform.Size p D_M (2 ^ B_M) → SLC.Uniform.Size (-p) D_M (2 ^ B_M) := by
        intro p hp
        refine ⟨by simpa using hp.degree, fun k => ?_⟩
        rw [Polynomial.coeff_neg, abs_neg]
        exact hp.height k
      have h1 : SLC.Uniform.Size (1 : ℤ[X]) D_M (2 ^ B_M) :=
        SLC.Uniform.Size.one D_M (Nat.one_le_pow _ _ (by decide))
      have hm1 : SLC.Uniform.Size (-1 : ℤ[X]) D_M (2 ^ B_M) := hneg h1
      have hEqS : ∀ r0 l, SLC.Uniform.Size (M_eq r0 l) D_M (2 ^ B_M) := fun r0 l =>
        ⟨hMeq_deg r0 l, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hMeq_coeff r0 l k⟩
      have hInS : ∀ i0 l, SLC.Uniform.Size (M_in i0 l) D_M (2 ^ B_M) := fun i0 l =>
        ⟨hMin_deg i0 l, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hMin_coeff i0 l k⟩
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · rcases i with r0 | i0 | ⟨⟩ <;> rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
        · exact hEqS r0 l
        · exact hneg (hEqS r0 l)
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact hInS i0 l
        · exact hneg (hInS i0 l)
        · exact SLC.Uniform.Size.zero _ _
        · dsimp only [P, mat]; split_ifs <;> [exact hm1; exact SLC.Uniform.Size.zero _ _]
        · exact hm1
        · exact h1
        · exact h1
        · exact h1
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
      · rcases i with r0 | i0 | ⟨⟩
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact h1
      · rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact h1
    let i₀ : Fin m_in1 := ⟨0, Nat.succ_pos m_in'⟩
    have hdot_eq : ∀ (r0 : Fin m_eq) (x : J → ℝ),
        (φ ∘ P.mat (.inl r0)) ⬝ᵥ x =
          ∑ l : Fin d_V, φ (M_eq r0 l) * (x (.inl (.inl l)) - x (.inl (.inr l))) := by
      intro r0 x
      dsimp only [P, mat, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_zero, map_neg, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hdot_in : ∀ (i0 : Fin m_in1) (x : J → ℝ),
        (φ ∘ P.mat (.inr (.inl i0))) ⬝ᵥ x =
          (∑ l : Fin d_V, φ (M_in i0 l) * (x (.inl (.inl l)) - x (.inl (.inr l)))) -
            x (.inr (.inr (.inl i0))) - x (.inr (.inr (.inr ()))) := by
      intro i0 x
      dsimp only [P, mat, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_zero, map_neg, map_one, zero_mul, zero_add]
      have hisum : ∑ s0 : Fin m_in1, φ (if i0 = s0 then -1 else 0) * x (.inr (.inr (.inl s0))) =
          -x (.inr (.inr (.inl i0))) := by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro b _ hne; simp [hne.symm]
        · simp
      rw [hisum]
      have hsub : (∑ l : Fin d_V, φ (M_in i0 l) * x (.inl (.inl l))) +
          ∑ l : Fin d_V, -φ (M_in i0 l) * x (.inl (.inr l)) =
          ∑ l : Fin d_V, φ (M_in i0 l) * (x (.inl (.inl l)) - x (.inl (.inr l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [← hsub]
      simp only [neg_mul, one_mul]
      ring
    have hdot_sum : ∀ (x : J → ℝ),
        (φ ∘ P.mat (.inr (.inr ()))) ⬝ᵥ x =
          (∑ l : Fin d_V, x (.inl (.inl l))) + (∑ l : Fin d_V, x (.inl (.inr l))) +
            x (.inr (.inl ())) := by
      intro x
      dsimp only [P, mat, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_one, map_zero, one_mul, zero_mul, Finset.sum_const_zero,
        add_zero]
    have hdot_cost : ∀ (x : J → ℝ), (φ ∘ P.cost) ⬝ᵥ x = x (.inr (.inr (.inr ()))) := by
      intro x
      dsimp only [P, cost, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_zero, map_one, zero_mul, one_mul, Finset.sum_const_zero,
        zero_add, add_zero]
    let M_bnd : ℝ := 1 + ∑ i : Fin m_in1, ∑ l : Fin d_V, |φ (M_in i l)|
    have hM_bnd : ∀ x : J → ℝ, P.Feasible φ x → ∀ j : J, x j ≤ M_bnd := by
      intro x hx j
      have hx_nn : ∀ j', 0 ≤ x j' := hx.1
      have hsum_eq : (∑ l : Fin d_V, x (.inl (.inl l))) + (∑ l : Fin d_V, x (.inl (.inr l))) +
          x (.inr (.inl ())) = 1 := by
        have h := hx.2 (.inr (.inr ()))
        rw [hdot_sum] at h
        simpa [P, rhs, φ] using h
      have hc_le1 : ∀ l : Fin d_V, x (.inl (.inl l)) ≤ 1 ∧ x (.inl (.inr l)) ≤ 1 := fun l => by
        have h1 : x (.inl (.inl l)) ≤ ∑ l', x (.inl (.inl l')) :=
          Finset.single_le_sum (fun l' _ => hx_nn (.inl (.inl l'))) (Finset.mem_univ l)
        have h2 : x (.inl (.inr l)) ≤ ∑ l', x (.inl (.inr l')) :=
          Finset.single_le_sum (fun l' _ => hx_nn (.inl (.inr l'))) (Finset.mem_univ l)
        have hs1 : 0 ≤ ∑ l', x (.inl (.inl l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inl l'))
        have hs2 : 0 ≤ ∑ l', x (.inl (.inr l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inr l'))
        exact ⟨by linarith [hx_nn (.inr (.inl ()))], by linarith [hx_nn (.inr (.inl ()))]⟩
      have hsl_le1 : x (.inr (.inl ())) ≤ 1 := by
        have hs1 : 0 ≤ ∑ l', x (.inl (.inl l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inl l'))
        have hs2 : 0 ≤ ∑ l', x (.inl (.inr l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inr l'))
        linarith
      have hrow_in : ∀ i : Fin m_in1,
          x (.inr (.inr (.inl i))) + x (.inr (.inr (.inr ()))) ≤
            ∑ l : Fin d_V, |φ (M_in i l)| := by
        intro i
        have h := hx.2 (.inr (.inl i))
        rw [hdot_in] at h
        have h0 : (φ (P.rhs (.inr (.inl i)))) = 0 := by simp [P, rhs, φ]
        rw [h0] at h
        have hle_abs : ∑ l : Fin d_V, φ (M_in i l) * (x (.inl (.inl l)) - x (.inl (.inr l))) ≤
            ∑ l : Fin d_V, |φ (M_in i l)| := by
          refine Finset.sum_le_sum fun l _ => ?_
          calc
            φ (M_in i l) * (x (.inl (.inl l)) - x (.inl (.inr l)))
              ≤ |φ (M_in i l) * (x (.inl (.inl l)) - x (.inl (.inr l)))| := le_abs_self _
            _ = |φ (M_in i l)| * |x (.inl (.inl l)) - x (.inl (.inr l))| := abs_mul _ _
            _ ≤ |φ (M_in i l)| * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [abs_le]
                exact ⟨by linarith [(hc_le1 l).2, hx_nn (.inl (.inl l))],
                       by linarith [(hc_le1 l).1, hx_nn (.inl (.inr l))]⟩
            _ = |φ (M_in i l)| := mul_one _
        linarith
      have hs_nn : ∀ i, 0 ≤ ∑ l : Fin d_V, |φ (M_in i l)| := fun i =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h1_le_M : 1 ≤ M_bnd := by
        have : 0 ≤ ∑ i : Fin m_in1, ∑ l : Fin d_V, |φ (M_in i l)| :=
          Finset.sum_nonneg fun i _ => hs_nn i
        dsimp only [M_bnd]; linarith
      have hsum_abs_le : ∀ i : Fin m_in1, (∑ l : Fin d_V, |φ (M_in i l)|) ≤ M_bnd := fun i => by
        have := Finset.single_le_sum (f := fun k : Fin m_in1 => ∑ l : Fin d_V, |φ (M_in k l)|)
          (fun k _ => hs_nn k) (Finset.mem_univ i)
        dsimp only [M_bnd]; linarith
      rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
      · exact (hc_le1 l).1.trans h1_le_M
      · exact (hc_le1 l).2.trans h1_le_M
      · exact hsl_le1.trans h1_le_M
      · exact (by linarith [hrow_in s0, hx_nn (.inr (.inr (.inr ()))), hsum_abs_le s0])
      · exact (by linarith [hrow_in i₀, hx_nn (.inr (.inr (.inl i₀))), hsum_abs_le i₀])
    let S₀ : ℝ := 1 + ∑ l : Fin d_V, |c l|
    have hS₀_pos : 0 < S₀ := by
      have : 0 ≤ ∑ l : Fin d_V, |c l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    let x₀ : J → ℝ := fun j =>
      match j with
      | .inl (.inl l) => max (c l) 0 / S₀
      | .inl (.inr l) => max (-c l) 0 / S₀
      | .inr (.inl ()) => 1 / S₀
      | .inr (.inr (.inl i0)) => (((M_in.map φ) *ᵥ c) i0 - 1) / S₀
      | .inr (.inr (.inr ())) => 1 / S₀
    have hdiff_c : ∀ l : Fin d_V, x₀ (.inl (.inl l)) - x₀ (.inl (.inr l)) = c l / S₀ := by
      intro l
      dsimp only [x₀]
      rcases le_total (c l) 0 with hc | hc
      · rw [max_eq_right hc, max_eq_left (by linarith), zero_div, zero_sub, neg_div]
        ring
      · rw [max_eq_left hc, max_eq_right (by linarith), zero_div, sub_zero]
    have hsum_c : ∀ l : Fin d_V, x₀ (.inl (.inl l)) + x₀ (.inl (.inr l)) = |c l| / S₀ := by
      intro l
      dsimp only [x₀]
      rcases le_total (c l) 0 with hc | hc
      · rw [max_eq_right hc, max_eq_left (by linarith), zero_div, zero_add, abs_of_nonpos hc]
      · rw [max_eq_left hc, max_eq_right (by linarith), zero_div, add_zero, abs_of_nonneg hc]
    have hx₀ : P.Feasible φ x₀ := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
        · exact div_nonneg (le_max_right _ _) hS₀_pos.le
        · exact div_nonneg (le_max_right _ _) hS₀_pos.le
        · exact div_nonneg zero_le_one hS₀_pos.le
        · exact div_nonneg (sub_nonneg.mpr (hc_in s0)) hS₀_pos.le
        · exact div_nonneg zero_le_one hS₀_pos.le
      · rcases i with r0 | i0 | ⟨⟩
        · rw [hdot_eq]
          simp only [P, rhs, φ, map_zero]
          have hsum : ∑ l : Fin d_V, φ (M_eq r0 l) * (x₀ (.inl (.inl l)) - x₀ (.inl (.inr l))) =
              ((M_eq.map φ) *ᵥ c) r0 / S₀ := by
            simp_rw [hdiff_c, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ => by ring
          have heq0 := congrFun hc_eq r0
          dsimp only [φ] at hsum ⊢
          rw [hsum, show (M_eq.map (Polynomial.aeval ρ).toRingHom *ᵥ c) r0 = 0 from heq0, zero_div]
        · rw [hdot_in]
          simp only [P, rhs, φ, map_zero]
          have hsum : ∑ l : Fin d_V, φ (M_in i0 l) * (x₀ (.inl (.inl l)) - x₀ (.inl (.inr l))) =
              ((M_in.map φ) *ᵥ c) i0 / S₀ := by
            simp_rw [hdiff_c, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsum]
          dsimp only [x₀]
          ring
        · rw [hdot_sum]
          simp only [P, rhs, φ, map_one]
          rw [← Finset.sum_add_distrib]
          simp_rw [hsum_c]
          dsimp only [x₀]
          rw [← Finset.sum_div, ← add_div, add_comm _ (1 : ℝ), div_self hS₀_pos.ne']
    have hcost_x₀ : (φ ∘ P.cost) ⬝ᵥ x₀ = 1 / S₀ := by
      rw [hdot_cost]
    obtain ⟨k, hk, B, xB, hbf, hden, hmax, hval⟩ :=
      SLC.Uniform.exists_optimal_basic_feasible P φ ⟨M_bnd, hM_bnd⟩ hx₀
    have hk_le : k ≤ 2 * L + 2 := by
      have hcard : Fintype.card J = d_V + d_V + (1 + (m_in1 + 1)) := by
        simp [J, Fintype.card_sum, Fintype.card_fin]
      have : m_in1 ≤ L := by dsimp only [L, m_in1]; omega
      have : d_V ≤ L := by dsimp only [L]; omega
      omega
    have hBounds := P.bounds B hSized le_rfl
    have hpos_val : 0 < φ (P.value B) / φ (P.den B) := by
      have h1 : 0 < (φ ∘ P.cost) ⬝ᵥ x₀ := by rw [hcost_x₀]; exact div_pos zero_lt_one hS₀_pos
      exact h1.trans_le (hmax x₀ hx₀)
    let x_ext := SLC.Uniform.Program.extend B xB
    have hx_ext_feas : P.Feasible φ x_ext := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · exact Finset.sum_nonneg fun a _ => by split_ifs; exact hbf.1 a; exact le_rfl
      · rw [SLC.Uniform.Program.dot_extend]
        exact hbf.2 i
    have hx_ext_t : x_ext (.inr (.inr (.inr ()))) = φ (P.value B) / φ (P.den B) := by
      rw [← hdot_cost x_ext, SLC.Uniform.Program.dot_extend]
      exact hval
    have hxB_eq : xB = fun a => φ (P.coord B a) / φ (P.den B) :=
      ((P.feasible_iff B φ hden xB).mp hbf).1
    let sgn : ℤ := if 0 < φ (P.den B) then 1 else -1
    have hlam_pos : 0 < (sgn : ℝ) * φ (P.den B) := by
      rcases lt_or_gt_of_ne hden with hlt | hgt
      · simp only [sgn, if_neg (not_lt.mpr hlt.le), Int.cast_neg, Int.cast_one, neg_one_mul]
        exact neg_pos.mpr hlt
      · simp only [sgn, if_pos hgt, Int.cast_one, one_mul]
        exact hgt
    let d_poly : ℤ[X] := sgn • P.value B
    let w_sum (l : Fin d_V) : ℤ[X] :=
      (∑ a : Fin k, if B.col a = .inl (.inl l) then P.coord B a else 0) -
        ∑ a : Fin k, if B.col a = .inl (.inr l) then P.coord B a else 0
    let w_poly : Fin d_V → ℤ[X] := fun l => ((C_rhs : ℤ) * sgn) • w_sum l
    have hd_eval : φ d_poly = ((sgn : ℝ) * φ (P.den B)) * x_ext (.inr (.inr (.inr ()))) := by
      rw [hx_ext_t]
      dsimp only [d_poly]
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc, mul_div_cancel₀ _ hden]
    have hd_pos : 0 < φ d_poly := by
      rw [hd_eval, hx_ext_t]
      exact mul_pos hlam_pos hpos_val
    have hw_eval : ∀ l : Fin d_V,
        φ (w_poly l) = ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
          (x_ext (.inl (.inl l)) - x_ext (.inl (.inr l))) := by
      intro l
      have hext_col : ∀ j : J, φ (P.den B) * x_ext j =
          ∑ a : Fin k, if B.col a = j then φ (P.coord B a) else 0 := by
        intro j
        dsimp only [x_ext, SLC.Uniform.Program.extend]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · rw [hxB_eq, mul_div_cancel₀ _ hden]
        · rw [mul_zero]
      dsimp only [w_poly, w_sum]
      rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_mul, Int.cast_natCast, map_sub, map_sum, map_sum]
      have hs1 : (∑ a : Fin k, φ (if B.col a = .inl (.inl l) then P.coord B a else 0)) =
          φ (P.den B) * x_ext (.inl (.inl l)) := by
        rw [hext_col]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      have hs2 : (∑ a : Fin k, φ (if B.col a = .inl (.inr l) then P.coord B a else 0)) =
          φ (P.den B) * x_ext (.inl (.inr l)) := by
        rw [hext_col]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [hs1, hs2]
      ring
    have hw_eq : (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => φ (w_poly l)) = 0 := by
      ext r0
      have hrow := hx_ext_feas.2 (.inl r0)
      rw [hdot_eq] at hrow
      have h0 : φ (P.rhs (.inl r0)) = 0 := by simp [P, rhs, φ]
      rw [h0] at hrow
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      calc
        ∑ l : Fin d_V, φ (M_eq r0 l) * φ (w_poly l)
          = ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
              ∑ l : Fin d_V, φ (M_eq r0 l) * (x_ext (.inl (.inl l)) - x_ext (.inl (.inr l))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by
                rw [hw_eval]
                simp only [φ, AlgHom.coe_toRingHom]
                ring
        _ = 0 := by rw [hrow, mul_zero]
    have hw_in : ∀ i0 : Fin m_in1,
        (C_rhs : ℝ) * φ d_poly ≤
          ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => φ (w_poly l))) i0 := by
      intro i0
      have hrow := hx_ext_feas.2 (.inr (.inl i0))
      rw [hdot_in] at hrow
      have h0 : φ (P.rhs (.inr (.inl i0))) = 0 := by simp [P, rhs, φ]
      rw [h0] at hrow
      have hsum : ∑ l : Fin d_V, φ (M_in i0 l) * (x_ext (.inl (.inl l)) - x_ext (.inl (.inr l))) =
          x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ()))) := by linarith
      have hmul : ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => φ (w_poly l))) i0 =
          ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
            (x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ())))) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by
          rw [hw_eval, show (Polynomial.aeval ρ) (M_in i0 l) = φ (M_in i0 l) from rfl]
          ring
      rw [hmul, hd_eval]
      have hnn : 0 ≤ (C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B)) :=
        mul_nonneg (Nat.cast_nonneg C_rhs) hlam_pos.le
      have hle_t : x_ext (.inr (.inr (.inr ()))) ≤
          x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ()))) :=
        le_add_of_nonneg_left (hx_ext_feas.1 (.inr (.inr (.inl i0))))
      calc
        (C_rhs : ℝ) * (((sgn : ℝ) * φ (P.den B)) * x_ext (.inr (.inr (.inr ()))))
          = ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) * x_ext (.inr (.inr (.inr ()))) := by ring
        _ ≤ ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
              (x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ())))) :=
            mul_le_mul_of_nonneg_left hle_t hnn
    have hdeg_le : SLC.Uniform.Program.boundDegree k D_M ≤ sysDegPoly.eval L := by
      unfold SLC.Uniform.Program.boundDegree sysDegPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hDL : D_M ≤ L := by dsimp only [L]; omega
      nlinarith
    have hbits_le : SLC.Uniform.rowBits k D_M B_M + 2 * L + 3 ≤ sysBitsPoly.eval L := by
      unfold SLC.Uniform.rowBits SLC.Uniform.detBits sysBitsPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      have hDL : D_M ≤ L := by dsimp only [L]; omega
      have hBL : B_M ≤ L := by dsimp only [L]; omega
      nlinarith
    have hsgn_abs : sgn.natAbs = 1 := by
      dsimp only [sgn]; split_ifs <;> simp
    have h2k_le : 2 * k ≤ 2 ^ (2 * L + 3) := by
      have h1 : 2 * k ≤ 4 * L + 4 := by omega
      have h2 : 4 * L + 4 ≤ 2 ^ (L + 3) := by
        induction L with
        | zero => decide
        | succ L ih => rw [pow_succ']; omega
      exact h1.trans (h2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    refine ⟨w_poly, d_poly, hd_pos, hw_eq, hw_in,
      (Polynomial.natDegree_smul_le _ _).trans (hBounds.value.degree.trans hdeg_le),
      fun c0 => ?_, fun l => ?_, fun l c0 => ?_⟩
    · dsimp only [d_poly]
      simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id, Int.natAbs_mul,
        hsgn_abs, one_mul]
      have hht := hBounds.value.height c0
      rw [← Int.natCast_natAbs] at hht
      have hnat : ((P.value B).coeff c0).natAbs ≤ 2 ^ SLC.Uniform.rowBits k D_M B_M := by
        exact_mod_cast hht
      exact hnat.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · dsimp only [w_poly, w_sum]
      refine (Polynomial.natDegree_smul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
        split_ifs
        · exact (hBounds.coord a).degree.trans hdeg_le
        · simp
    · dsimp only [w_poly, w_sum]
      simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id, Int.natAbs_mul,
        Int.natAbs_natCast, hsgn_abs, mul_one, Polynomial.coeff_sub, coeff_finset_sum]
      refine Nat.mul_le_mul_left C_rhs ?_
      have hsum_bd : ∀ j : J, (∑ a : Fin k, (if B.col a = j then P.coord B a else 0).coeff c0).natAbs ≤
          k * 2 ^ SLC.Uniform.rowBits k D_M B_M := fun j => by
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc
          ∑ a : Fin k, ((if B.col a = j then P.coord B a else 0).coeff c0).natAbs
            ≤ ∑ _a : Fin k, 2 ^ SLC.Uniform.rowBits k D_M B_M := by
              refine Finset.sum_le_sum fun a _ => ?_
              split_ifs
              · have hht := (hBounds.coord a).height c0
                rw [← Int.natCast_natAbs] at hht
                exact_mod_cast hht
              · simp
          _ = k * 2 ^ SLC.Uniform.rowBits k D_M B_M := by simp
      calc
        ((∑ a : Fin k, (if B.col a = .inl (.inl l) then P.coord B a else 0).coeff c0) -
            ∑ a : Fin k, (if B.col a = .inl (.inr l) then P.coord B a else 0).coeff c0).natAbs
          ≤ ((∑ a : Fin k, (if B.col a = .inl (.inl l) then P.coord B a else 0).coeff c0).natAbs +
              (∑ a : Fin k, (if B.col a = .inl (.inr l) then P.coord B a else 0).coeff c0).natAbs) := by
            exact Int.natAbs_sub_le _ _
        _ ≤ k * 2 ^ SLC.Uniform.rowBits k D_M B_M + k * 2 ^ SLC.Uniform.rowBits k D_M B_M := by
            gcongr <;> exact hsum_bd _
        _ = (2 * k) * 2 ^ SLC.Uniform.rowBits k D_M B_M := by ring
        _ ≤ 2 ^ (2 * L + 3) * 2 ^ SLC.Uniform.rowBits k D_M B_M := Nat.mul_le_mul_right _ h2k_le
        _ = 2 ^ (SLC.Uniform.rowBits k D_M B_M + 2 * L + 3) := by
            rw [← pow_add, add_comm, ← add_assoc]
        _ ≤ 2 ^ (sysBitsPoly.eval L) := Nat.pow_le_pow_right (by decide) hbits_le

/-! ### Part 3: Integer Kernel Bases, Root-Separation Helpers, and `Prop68Cert` -/

def kerBasisWidthPoly : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 1) * Polynomial.X + Polynomial.X * Polynomial.X + Polynomial.C 1

/-- Any integer matrix `M : Matrix (Fin k) (Fin n) ℤ` with entries bounded by `2 ^ B`
has a basis of `ker (M.map ℚ)` consisting of `d` integer vectors (`d = Module.finrank ℚ ker`)
with coordinate magnitudes `≤ 2 ^ kerBasisWidthPoly.eval (k + n + B)`. -/
theorem int_ker_basis_bound {k n B : ℕ} (M : Matrix (Fin k) (Fin n) ℤ)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ B) :
    let K := LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))
    let d := Module.finrank ℚ K
    ∃ (v : Fin d → Fin n → ℤ),
      (∀ l, (fun j => (v l j : ℚ)) ∈ K) ∧
      LinearIndependent ℚ (fun l j => (v l j : ℚ)) ∧
      (∀ l j, (v l j).natAbs ≤ 2 ^ (kerBasisWidthPoly.eval (k + n + B))) := by
  classical
  let A : Matrix (Fin k) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
  let K := LinearMap.ker (Matrix.mulVecLin A)
  let d := Module.finrank ℚ K
  obtain ⟨rowSet, hrow_mem, hrow_card_max⟩ :=
    Finset.exists_max_image
      ((Finset.univ : Finset (Finset (Fin k))).filter
        (fun t : Finset (Fin k) => LinearIndependent ℚ (fun i : t => A i.1)))
      Finset.card
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  have hrow_max : LinearIndependent ℚ (fun i : rowSet => A i.1) ∧
      ∀ i : Fin k, A i ∈ Submodule.span ℚ (Set.range fun a : rowSet => A a.1) := by
    have hm := (Finset.mem_filter.mp hrow_mem).2
    refine ⟨hm, fun i => ?_⟩
    by_contra hnot
    let rowSet' := insert i rowSet
    have hi_not : i ∉ rowSet := fun hi => hnot (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hli' : LinearIndependent ℚ (fun a : rowSet' => A a.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      let e : Option rowSet ≃ rowSet' :=
        { toFun := fun o => o.elim ⟨i, Finset.mem_insert_self i rowSet⟩
            (fun b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
          invFun := fun b => if h : b.1 = i then none else
            some ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some b =>
              have hne : b.1 ≠ i := fun h => hi_not (h ▸ b.2)
              simp [hne]
          right_inv := fun b => by
            by_cases h : b.1 = i
            · simp only [dif_pos h, Option.elim_none]; exact Subtype.ext h.symm
            · simp only [dif_neg h, Option.elim_some] }
      have hc' : c ⟨i, Finset.mem_insert_self i rowSet⟩ • A i +
          ∑ b : rowSet, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • A b.1 = 0 := by
        have h0 := hc
        rw [← Equiv.sum_comp e (fun a : rowSet' => c a • A a.1), Fintype.sum_option] at h0
        simpa [e] using h0
      have hci : c ⟨i, Finset.mem_insert_self i rowSet⟩ = 0 := by
        by_contra hnz
        apply hnot
        have hAi : A i = ∑ b : rowSet,
            (-(c ⟨i, Finset.mem_insert_self i rowSet⟩)⁻¹ *
              c ⟨b.1, Finset.mem_insert_of_mem b.2⟩) • A b.1 := by
          have h1 : c ⟨i, Finset.mem_insert_self i rowSet⟩ • A i =
              -(∑ b : rowSet, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • A b.1) :=
            eq_neg_of_add_eq_zero_left hc'
          have h2 := congrArg ((c ⟨i, Finset.mem_insert_self i rowSet⟩)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_neg, Finset.smul_sum] at h2
          rw [h2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_smul]; simp [neg_mul]
        rw [hAi]
        exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      have hrem : ∑ b : rowSet, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • A b.1 = 0 := by
        simpa [hci] using hc'
      have hcb : ∀ b : rowSet, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ = 0 :=
        (Fintype.linearIndependent_iff.mp hm) _ hrem
      by_cases ha : a.1 = i
      · exact (congrArg c (Subtype.ext ha)).trans hci
      · exact hcb ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left ha⟩
    have hle : rowSet'.card ≤ rowSet.card :=
      hrow_card_max rowSet' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli'⟩)
    have hlt : rowSet.card < rowSet'.card := by
      rw [Finset.card_insert_of_notMem hi_not]; omega
    omega
  let r := rowSet.card
  let rEquiv : rowSet ≃ Fin r := rowSet.equivFin
  let r_idx : Fin r → Fin k := fun a => (rEquiv.symm a).1
  have hr_li : LinearIndependent ℚ (fun a : Fin r => A (r_idx a)) :=
    (linearIndependent_equiv rEquiv.symm).mpr hrow_max.1
  have hr_span : ∀ i : Fin k, A i ∈ Submodule.span ℚ (Set.range fun a : Fin r => A (r_idx a)) := by
    intro i
    have h := hrow_max.2 i
    have hrange : (Set.range fun a : rowSet => A a.1) = (Set.range fun a : Fin r => A (r_idx a)) := by
      ext x
      simp only [Set.mem_range, r_idx]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨rEquiv a, by simp⟩
      · rintro ⟨a, rfl⟩; exact ⟨rEquiv.symm a, rfl⟩
    rwa [← hrange]
  let B_Q : Matrix (Fin r) (Fin n) ℚ := fun a j => A (r_idx a) j
  obtain ⟨colSet, hcol_mem, hcol_card_max⟩ :=
    Finset.exists_max_image
      ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun t : Finset (Fin n) => LinearIndependent ℚ (fun j : t => fun a : Fin r => B_Q a j.1)))
      Finset.card
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  have hcol_max : LinearIndependent ℚ (fun j : colSet => fun a : Fin r => B_Q a j.1) ∧
      ∀ j : Fin n, (fun a : Fin r => B_Q a j) ∈
        Submodule.span ℚ (Set.range fun b : colSet => fun a : Fin r => B_Q a b.1) := by
    have hm := (Finset.mem_filter.mp hcol_mem).2
    refine ⟨hm, fun j => ?_⟩
    by_contra hnot
    let colSet' := insert j colSet
    have hj_not : j ∉ colSet := fun hj => hnot (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    have hli' : LinearIndependent ℚ (fun b : colSet' => fun a : Fin r => B_Q a b.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc b
      let e : Option colSet ≃ colSet' :=
        { toFun := fun o => o.elim ⟨j, Finset.mem_insert_self j colSet⟩
            (fun d => ⟨d.1, Finset.mem_insert_of_mem d.2⟩)
          invFun := fun d => if h : d.1 = j then none else
            some ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some d =>
              have hne : d.1 ≠ j := fun h => hj_not (h ▸ d.2)
              simp [hne]
          right_inv := fun d => by
            by_cases h : d.1 = j
            · simp only [dif_pos h, Option.elim_none]; exact Subtype.ext h.symm
            · simp only [dif_neg h, Option.elim_some] }
      have hc' : c ⟨j, Finset.mem_insert_self j colSet⟩ • (fun a : Fin r => B_Q a j) +
          ∑ d : colSet, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ • (fun a : Fin r => B_Q a d.1) = 0 := by
        have h0 := hc
        rw [← Equiv.sum_comp e (fun d : colSet' => c d • (fun a : Fin r => B_Q a d.1)),
          Fintype.sum_option] at h0
        simpa [e] using h0
      have hcj : c ⟨j, Finset.mem_insert_self j colSet⟩ = 0 := by
        by_contra hnz
        apply hnot
        have hBj : (fun a : Fin r => B_Q a j) = ∑ d : colSet,
            (-(c ⟨j, Finset.mem_insert_self j colSet⟩)⁻¹ *
              c ⟨d.1, Finset.mem_insert_of_mem d.2⟩) • (fun a : Fin r => B_Q a d.1) := by
          have h1 : c ⟨j, Finset.mem_insert_self j colSet⟩ • (fun a : Fin r => B_Q a j) =
              -(∑ d : colSet, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ • (fun a : Fin r => B_Q a d.1)) :=
            eq_neg_of_add_eq_zero_left hc'
          have h2 := congrArg ((c ⟨j, Finset.mem_insert_self j colSet⟩)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_neg, Finset.smul_sum] at h2
          rw [h2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [smul_smul]; simp [neg_mul]
        rw [hBj]
        exact Submodule.sum_mem _ fun d _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
      have hrem : ∑ d : colSet, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ • (fun a : Fin r => B_Q a d.1) = 0 := by
        simpa [hcj] using hc'
      have hcd : ∀ d : colSet, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ = 0 :=
        (Fintype.linearIndependent_iff.mp hm) _ hrem
      by_cases hb : b.1 = j
      · exact (congrArg c (Subtype.ext hb)).trans hcj
      · exact hcd ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩
    have hle : colSet'.card ≤ colSet.card :=
      hcol_card_max colSet' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli'⟩)
    have hlt : colSet.card < colSet'.card := by
      rw [Finset.card_insert_of_notMem hj_not]; omega
    omega
  have hcol_span_top : Submodule.span ℚ (Set.range fun b : colSet => fun a : Fin r => B_Q a b.1) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    by_contra hy_not
    let S := Submodule.span ℚ (Set.range fun b : colSet => fun a : Fin r => B_Q a b.1)
    have hlt_top : S < ⊤ := lt_top_iff_ne_top.mpr (fun htop => hy_not ((eq_top_iff.mp htop) trivial))
    have hfr_lt : Module.finrank ℚ S < r := by
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt_top
      rwa [finrank_top, Module.finrank_fin_fun] at h1
    let Q := (Fin r → ℚ) ⧸ S
    have hQ_pos : 0 < Module.finrank ℚ Q := by
      have hsum := S.finrank_quotient_add_finrank
      rw [Module.finrank_fin_fun] at hsum
      dsimp only [Q]
      omega
    obtain ⟨φ, hφ_ne⟩ : ∃ φ : (Fin r → ℚ) →ₗ[ℚ] ℚ, φ ≠ 0 ∧ ∀ w ∈ S, φ w = 0 := by
      let bQ := Module.finBasis ℚ Q
      have hQ_nonempty : Nonempty (Fin (Module.finrank ℚ Q)) := ⟨⟨0, hQ_pos⟩⟩
      let ψ : Q →ₗ[ℚ] ℚ := bQ.coord ⟨0, hQ_pos⟩
      refine ⟨ψ.comp S.mkQ, fun h0 => ?_, fun w hw => ?_⟩
      · have h1 := congrArg (fun f : (Fin r → ℚ) →ₗ[ℚ] ℚ => f (Quotient.out (bQ ⟨0, hQ_pos⟩))) h0
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
        have hmk : S.mkQ (Quotient.out (bQ ⟨0, hQ_pos⟩)) = bQ ⟨0, hQ_pos⟩ := Quotient.out_eq _
        rw [hmk] at h1
        simp [ψ] at h1
      · change ψ (S.mkQ w) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hw, map_zero]
    let u : Fin r → ℚ := fun a => φ (Pi.single a 1)
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hφ_ne.1
      apply LinearMap.ext
      intro x
      have hx : x = ∑ a : Fin r, x a • Pi.single a (1 : ℚ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp [map_smul, show ∀ a, φ (Pi.single a 1) = 0 from fun a => congrFun hu0 a]
    have hu_B : ∑ a : Fin r, u a • B_Q a = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hj_mem : (fun a : Fin r => B_Q a j) ∈ S := hcol_max.2 j
      have hφ0 := hφ_ne.2 _ hj_mem
      have hcol_eq : (fun a : Fin r => B_Q a j) = ∑ a : Fin r, B_Q a j • Pi.single a (1 : ℚ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hcol_eq, map_sum] at hφ0
      simpa [u, map_smul, smul_eq_mul, mul_comm] using hφ0
    exact hu_ne (funext ((Fintype.linearIndependent_iff.mp hr_li) u hu_B))
  have hcol_card : colSet.card = r := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun b : colSet => fun a : Fin r => B_Q a b.1)) = colSet.card := by
      simpa [Fintype.card_coe] using finrank_span_eq_card hcol_max.1
    rw [hcol_span_top, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let cEquiv : colSet ≃ Fin r := colSet.equivFinOfCardEq hcol_card
  let c_idx : Fin r → Fin n := fun b => (cEquiv.symm b).1
  have hc_inj : Function.Injective c_idx := fun a b h =>
    cEquiv.symm.injective (Subtype.ext h)
  let S_Z : Matrix (Fin r) (Fin r) ℤ := fun a b => M (r_idx a) (c_idx b)
  let S_Q : Matrix (Fin r) (Fin r) ℚ := S_Z.map (Int.castRingHom ℚ)
  have hSQ_li : LinearIndependent ℚ (fun b : Fin r => fun a : Fin r => S_Q a b) := by
    change LinearIndependent ℚ ((fun j : colSet => fun a : Fin r => B_Q a j.1) ∘ cEquiv.symm)
    exact (linearIndependent_equiv cEquiv.symm).mpr hcol_max.1
  have hSQ_det_ne : S_Q.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hw0
    refine funext ((Fintype.linearIndependent_iff.mp hSQ_li) w ?_)
    ext a
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw a
  have hSZ_det_ne : S_Z.det ≠ 0 := by
    intro h0
    apply hSQ_det_ne
    have hmap : S_Q.det = (S_Z.det : ℚ) := by
      change ((Int.castRingHom ℚ).mapMatrix S_Z).det = Int.castRingHom ℚ S_Z.det
      exact (RingHom.map_det (Int.castRingHom ℚ) S_Z).symm
    rw [hmap, h0, Int.cast_zero]
  let nonPiv : Finset (Fin n) := Finset.univ \ colSet
  have hnp_card : nonPiv.card = n - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcol_card]
  let rowBas := Module.Basis.span hr_li
  have hr_span_coeff : ∀ i : Fin k, ∃ c : Fin r → ℚ, A i = ∑ a : Fin r, c a • A (r_idx a) := by
    intro i
    let coeffs := rowBas.repr ⟨A i, hr_span i⟩
    refine ⟨fun a => coeffs a, ?_⟩
    have hsum := congrArg Subtype.val (rowBas.sum_repr ⟨A i, hr_span i⟩)
    rw [Submodule.coe_sum] at hsum
    simpa [rowBas, Module.Basis.span_apply, Submodule.coe_smul] using hsum.symm
  have hd_eq : d = n - r := by
    have hrk : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin A)) + d = n := by
      simpa [d, K] using LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
    have hr_rng : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin A)) = r := by
      let evR : (Fin k → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
        { toFun := fun y a => y (r_idx a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hev_inj : Set.InjOn evR (LinearMap.range (Matrix.mulVecLin A)) := by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
        ext i
        obtain ⟨c, hc⟩ := hr_span_coeff i
        have hc' := congrFun hc
        have hx_i : (Matrix.mulVecLin A x) i = ∑ a : Fin r, c a * (Matrix.mulVecLin A x) (r_idx a) := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          have : ∀ j, A i j = ∑ a : Fin r, c a * A (r_idx a) j := fun j => by
            simpa [Finset.sum_apply, smul_eq_mul] using hc' j
          simp_rw [this, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hy_i : (Matrix.mulVecLin A y) i = ∑ a : Fin r, c a * (Matrix.mulVecLin A y) (r_idx a) := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          have : ∀ j, A i j = ∑ a : Fin r, c a * A (r_idx a) j := fun j => by
            simpa [Finset.sum_apply, smul_eq_mul] using hc' j
          simp_rw [this, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hx_i, hy_i]
        refine Finset.sum_congr rfl fun a _ => congrArg (c a * ·) (congrFun hxy a)
      have hsurj : Function.Surjective (evR.comp (Matrix.mulVecLin A)) := by
        intro w
        let v_r : Fin r → ℚ := S_Q⁻¹ *ᵥ w
        let x : Fin n → ℚ := fun j => if h : j ∈ colSet then v_r (cEquiv ⟨j, h⟩) else 0
        refine ⟨x, funext fun a => ?_⟩
        simp only [LinearMap.comp_apply, evR, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        have hsum_c : ∑ j : Fin n, A (r_idx a) j * x j =
            ∑ b : Fin r, S_Q a b * v_r b := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ colSet)]
          have h0 : ∑ j ∈ Finset.univ.filter (· ∉ colSet), A (r_idx a) j * x j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj' := (Finset.mem_filter.mp hj).2
            simp [x, hj']
          rw [h0, add_zero]
          refine Finset.sum_bij (fun j hj => cEquiv ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ h => by
              have h' := cEquiv.injective h
              exact congrArg Subtype.val h')
            (fun b _ => ⟨c_idx b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cEquiv.symm b).2⟩,
              by simp [c_idx]⟩)
            (fun j hj => by
              have hj' := (Finset.mem_filter.mp hj).2
              simp [x, hj', S_Q, S_Z, A, c_idx])
        rw [hsum_c]
        have hinv : (S_Q *ᵥ v_r) a = w a := by
          have : S_Q *ᵥ (S_Q⁻¹ *ᵥ w) = w := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hSQ_det_ne),
              Matrix.one_mulVec]
          exact congrFun this a
        exact hinv
      have hinj_range : Function.Injective (evR.domRestrict (LinearMap.range (Matrix.mulVecLin A))) :=
        fun x y hxy => Subtype.ext (hev_inj x.2 y.2 hxy)
      have hsurj_range : Function.Surjective (evR.domRestrict (LinearMap.range (Matrix.mulVecLin A))) := by
        intro w
        obtain ⟨x, hx⟩ := hsurj w
        exact ⟨⟨Matrix.mulVecLin A x, x, rfl⟩, hx⟩
      have heq := LinearEquiv.ofBijective _ ⟨hinj_range, hsurj_range⟩
      simpa [Module.finrank_fin_fun] using heq.finrank_eq
    omega
  let npEquiv : Fin d ≃ nonPiv := (nonPiv.equivFinOfCardEq (by omega : nonPiv.card = d)).symm
  let np_idx : Fin d → Fin n := fun l => (npEquiv l).1
  have hnp_not : ∀ l : Fin d, np_idx l ∉ colSet := fun l => by
    have hmem := (npEquiv l).2
    exact (Finset.mem_sdiff.mp hmem).2
  have hnp_inj : Function.Injective np_idx := fun l₁ l₂ h =>
    npEquiv.injective (Subtype.ext h)
  let v : Fin d → Fin n → ℤ := fun l j =>
    if h : j ∈ colSet then
      -(S_Z.adjugate *ᵥ (fun a : Fin r => M (r_idx a) (np_idx l))) (cEquiv ⟨j, h⟩)
    else if j = np_idx l then S_Z.det else 0
  have hv_ker : ∀ l, (fun j => (v l j : ℚ)) ∈ K := by
    intro l
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, Pi.zero_apply]
    obtain ⟨c, hc⟩ := hr_span_coeff i
    have hc' := congrFun hc
    have hrow_r : ∀ a : Fin r, ∑ j : Fin n, A (r_idx a) j * (v l j : ℚ) = 0 := by
      intro a
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ colSet)]
      have hcol_sum : ∑ j ∈ Finset.univ.filter (· ∈ colSet), A (r_idx a) j * (v l j : ℚ) =
          -((S_Z *ᵥ (S_Z.adjugate *ᵥ (fun b : Fin r => M (r_idx b) (np_idx l)))) a : ℚ) := by
        have hb : ∑ j ∈ Finset.univ.filter (· ∈ colSet), A (r_idx a) j * (v l j : ℚ) =
            ∑ b : Fin r, -((S_Z a b : ℚ) *
              ((S_Z.adjugate *ᵥ (fun x : Fin r => M (r_idx x) (np_idx l))) b : ℚ)) := by
          refine Finset.sum_bij (fun j hj => cEquiv ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => congrArg Subtype.val (cEquiv.injective h))
            (fun b _ => ⟨c_idx b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cEquiv.symm b).2⟩,
              by simp [c_idx]⟩)
            (fun j hj => by
              have hj' := (Finset.mem_filter.mp hj).2
              simp [v, hj', S_Z, A, c_idx, mul_neg])
        rw [hb, Finset.sum_neg_distrib]
        simp [Matrix.mulVec, dotProduct]
      have hnp_sum : ∑ j ∈ Finset.univ.filter (· ∉ colSet), A (r_idx a) j * (v l j : ℚ) =
          ((S_Z.det * M (r_idx a) (np_idx l) : ℤ) : ℚ) := by
        rw [Finset.sum_eq_single (np_idx l)]
        · have hnot := hnp_not l
          simp [v, hnot, A, mul_comm]
        · intro j hj hne
          have hj' := (Finset.mem_filter.mp hj).2
          simp [v, hj', hne]
        · intro hmem
          exfalso
          apply hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp_not l⟩
      rw [hcol_sum, hnp_sum, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        neg_add_cancel]
    have hi_eq : (A *ᵥ fun j => (v l j : ℚ)) i =
        ∑ a : Fin r, c a * ∑ j : Fin n, A (r_idx a) j * (v l j : ℚ) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, A i j = ∑ a : Fin r, c a * A (r_idx a) j := fun j => by
        simpa [Finset.sum_apply, smul_eq_mul] using hc' j
      simp_rw [this, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hi_eq]
    refine Finset.sum_eq_zero fun a _ => by rw [hrow_r a, mul_zero]
  have hv_li : LinearIndependent ℚ (fun l j => (v l j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have h0 := congrFun hc (np_idx l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single l] at h0
    · have hnot := hnp_not l
      simp only [v, dif_neg hnot, if_pos rfl] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Int.cast_ne_zero.mpr hSZ_det_ne)
    · intro l' _ hne
      have hnot' := hnp_not l
      have hne_idx : np_idx l ≠ np_idx l' := fun h => hne (hnp_inj h).symm
      simp [v, hnot', hne_idx]
    · simp
  have hr_le_k : r ≤ k := by
    calc r = rowSet.card := rfl
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hr_le_n : r ≤ n := by
    calc r = colSet.card := hcol_card.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  let L := k + n + B
  have hSZ_bd : SLC.Uniform.Heights ((S_Z.map Polynomial.C)) (2 ^ B) := fun a b c0 => by
    rw [Matrix.map_apply, Polynomial.coeff_C]
    split_ifs with h0
    · rw [← Int.natCast_natAbs]; exact_mod_cast hM (r_idx a) (c_idx b)
    · simp
  have hSZ_deg : SLC.Uniform.Degrees ((S_Z.map Polynomial.C)) 0 :=
    fun _ _ => (Polynomial.natDegree_C _).le
  have hdet_bd : |S_Z.det| ≤ (SLC.Uniform.detHeight r 0 (2 ^ B) : ℤ) := by
    have hd0 := hSZ_bd.det hSZ_deg 0
    have hmap : (S_Z.map Polynomial.C).det = Polynomial.C S_Z.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rwa [hmap, Polynomial.coeff_C_zero] at hd0
  have hadj_bd : ∀ a b : Fin r, |S_Z.adjugate a b| ≤ (SLC.Uniform.detHeight (r - 1) 0 (2 ^ B) : ℤ) := by
    intro a b
    have ha0 := hSZ_bd.adj hSZ_deg a b 0
    have hmap : (S_Z.map Polynomial.C).adjugate = S_Z.adjugate.map Polynomial.C := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rwa [hmap, Matrix.map_apply, Polynomial.coeff_C_zero] at ha0
  have hdetH_le : r * (SLC.Uniform.detHeight (r - 1) 0 (2 ^ B) * 2 ^ B) + SLC.Uniform.detHeight r 0 (2 ^ B) ≤
      2 ^ (kerBasisWidthPoly.eval L) := by
    unfold SLC.Uniform.detHeight
    have hterm1 : r * (SLC.Uniform.detHeight (r - 1) 0 (2 ^ B) * 2 ^ B) + SLC.Uniform.detHeight r 0 (2 ^ B) ≤
        2 ^ (r + 1 + r * r + B * r) := by
      cases r with
      | zero =>
        simp [SLC.Uniform.detHeight]
      | succ r' =>
        unfold SLC.Uniform.detHeight
        have hfac1' : r'.factorial ≤ (r' + 1).factorial := Nat.factorial_le (Nat.le_succ _)
        have hfac_r' : (r' + 1).factorial ≤ 2 ^ ((r' + 1) * (r' + 1)) :=
          (Nat.factorial_le_pow (r' + 1)).trans
            ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le (r' + 1)).trans_eq
              (pow_mul 2 (r' + 1) (r' + 1)).symm)
        have hpowB1 : ((0 + 1) * 2 ^ B) ^ r' * 2 ^ B = 2 ^ (B * (r' + 1)) := by
          rw [zero_add, one_mul, ← pow_mul, ← pow_add, mul_add, mul_one]
        have hpowBr : ((0 + 1) * 2 ^ B) ^ (r' + 1) = 2 ^ (B * (r' + 1)) := by
          rw [zero_add, one_mul, ← pow_mul, mul_comm]
        have hr_plus_1 : (r' + 1) + 1 ≤ 2 ^ ((r' + 1) + 1) := Nat.lt_two_pow_self.le
        have hm1 : (r' + 1) * (r'.factorial * ((0 + 1) * 2 ^ B) ^ r' * 2 ^ B) ≤
            (r' + 1) * (2 ^ ((r' + 1) * (r' + 1)) * 2 ^ (B * (r' + 1))) := by
          refine Nat.mul_le_mul_left (r' + 1) ?_
          rw [mul_assoc, hpowB1]
          exact Nat.mul_le_mul_right _ (hfac1'.trans hfac_r')
        have hm2 : (r' + 1).factorial * ((0 + 1) * 2 ^ B) ^ (r' + 1) ≤
            2 ^ ((r' + 1) * (r' + 1)) * 2 ^ (B * (r' + 1)) := by
          rw [hpowBr]
          exact Nat.mul_le_mul_right _ hfac_r'
        calc
          (r' + 1) * (r'.factorial * ((0 + 1) * 2 ^ B) ^ r' * 2 ^ B) +
              (r' + 1).factorial * ((0 + 1) * 2 ^ B) ^ (r' + 1)
            ≤ (r' + 1) * (2 ^ ((r' + 1) * (r' + 1)) * 2 ^ (B * (r' + 1))) +
                2 ^ ((r' + 1) * (r' + 1)) * 2 ^ (B * (r' + 1)) := Nat.add_le_add hm1 hm2
          _ = ((r' + 1) + 1) * (2 ^ ((r' + 1) * (r' + 1)) * 2 ^ (B * (r' + 1))) := by ring
          _ ≤ 2 ^ ((r' + 1) + 1) * (2 ^ ((r' + 1) * (r' + 1)) * 2 ^ (B * (r' + 1))) :=
              Nat.mul_le_mul_right _ hr_plus_1
          _ = 2 ^ ((r' + 1) + 1 + (r' + 1) * (r' + 1) + B * (r' + 1)) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
    refine hterm1.trans (Nat.pow_le_pow_right (by decide) ?_)
    simp only [kerBasisWidthPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, L]
    have hrL : r ≤ k + n + B := by omega
    have hBL : B ≤ k + n + B := by omega
    nlinarith
  refine ⟨v, hv_ker, hv_li, fun l j => ?_⟩
  dsimp only [v]
  split_ifs with hjcol hjeq
  · rw [Int.natAbs_neg, Matrix.mulVec, dotProduct]
    refine (Int.natAbs_sum_le _ _).trans (le_trans ?_ hdetH_le)
    calc
      ∑ b : Fin r, (S_Z.adjugate (cEquiv ⟨j, hjcol⟩) b * M (r_idx b) (np_idx l)).natAbs
        = ∑ b : Fin r, (S_Z.adjugate (cEquiv ⟨j, hjcol⟩) b).natAbs * (M (r_idx b) (np_idx l)).natAbs := by
          refine Finset.sum_congr rfl fun b _ => Int.natAbs_mul _ _
      _ ≤ ∑ _b : Fin r, SLC.Uniform.detHeight (r - 1) 0 (2 ^ B) * 2 ^ B := by
          refine Finset.sum_le_sum fun b _ => Nat.mul_le_mul ?_ (hM _ _)
          rw [← Int.ofNat_le, Int.natCast_natAbs]; exact hadj_bd _ _
      _ = r * (SLC.Uniform.detHeight (r - 1) 0 (2 ^ B) * 2 ^ B) := by simp
      _ ≤ r * (SLC.Uniform.detHeight (r - 1) 0 (2 ^ B) * 2 ^ B) + SLC.Uniform.detHeight r 0 (2 ^ B) :=
          Nat.le_add_right _ _
  · refine le_trans ?_ hdetH_le
    calc S_Z.det.natAbs ≤ SLC.Uniform.detHeight r 0 (2 ^ B) := by
          rw [← Int.ofNat_le, Int.natCast_natAbs]; exact hdet_bd
      _ ≤ _ := Nat.le_add_left _ _
  · simp

private lemma coeff_comp_neg_X (f : ℤ[X]) (m : ℕ) :
    (f.comp (-Polynomial.X)).coeff m = (-1 : ℤ) ^ m * f.coeff m := by
  have hsub : -Polynomial.X = Polynomial.C (-1 : ℤ) * Polynomial.X := by simp
  rw [hsub]
  clear hsub
  induction f using Polynomial.induction_on' with
  | add g h hg hh => simp only [Polynomial.add_comp, Polynomial.coeff_add, hg, hh]; ring
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← mul_assoc, mul_comm (Polynomial.X ^ k), ← map_pow, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

/-- Polynomial `Q_ev(Y)` satisfying `Q_ev(x^2) = Q(x) * Q(-x)`. -/
def evenSquarePoly (Q : ℤ[X]) : ℤ[X] :=
  let P := Q * Q.comp (-Polynomial.X)
  ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C (P.coeff (2 * k)) * Polynomial.X ^ k

theorem evenSquarePoly_eval (Q : ℤ[X]) (x : ℝ) :
    Polynomial.aeval (x ^ 2) (evenSquarePoly Q) =
      Polynomial.aeval x Q * Polynomial.aeval (-x) Q := by
  let P := Q * Q.comp (-Polynomial.X)
  have hP_even : P.comp (-Polynomial.X) = P := by
    dsimp only [P]
    rw [Polynomial.mul_comp, Polynomial.comp_assoc]
    simp [mul_comm]
  have hodd : ∀ m : ℕ, Odd m → P.coeff m = 0 := by
    intro m hm
    have hc := congrArg (fun p : ℤ[X] => p.coeff m) hP_even
    rw [coeff_comp_neg_X, hm.neg_one_pow] at hc
    omega
  have hP_deg : P.natDegree ≤ 2 * Q.natDegree := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hcomp : (Q.comp (-Polynomial.X)).natDegree ≤ Q.natDegree :=
      Polynomial.natDegree_comp_le.trans (by simp)
    omega
  have hP_eq : (evenSquarePoly Q).comp (Polynomial.X ^ 2) = P := by
    ext m
    rw [evenSquarePoly, Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm
    · rw [show k + k = 2 * k by omega]
      by_cases hk : k < Q.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp [P]
        · intro b _ hne; exact if_neg (by omega)
        · simp [hk]
      · rw [Finset.sum_eq_zero (fun b hb => if_neg (by
          have hb' := Finset.mem_range.mp hb
          omega))]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rw [hodd m hm]
      refine Finset.sum_eq_zero fun b _ => if_neg ?_
      intro heq
      rw [heq] at hm
      exact absurd (by simp : Even (2 * b)) (Nat.not_even_iff_odd.mpr hm)
  have hev := congrArg (Polynomial.aeval x) hP_eq
  rw [Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hev
  rw [← Polynomial.aeval_def] at hev
  rw [hev]
  dsimp only [P]
  simp only [map_mul, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]

theorem evenSquarePoly_ne_zero {Q : ℤ[X]} (hQ : Q ≠ 0) : evenSquarePoly Q ≠ 0 := by
  intro h0
  have heval_nz : ∃ x : ℝ, Polynomial.aeval (x ^ 2) (evenSquarePoly Q) ≠ 0 := by
    have hQr : (Q.map (algebraMap ℤ ℝ)) ≠ 0 :=
      fun h => hQ (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
      ((Q.map (algebraMap ℤ ℝ)).roots.toFinset ∪
        ((Q.map (algebraMap ℤ ℝ)).roots.map Neg.neg).toFinset)
    refine ⟨x, ?_⟩
    rw [evenSquarePoly_eval]
    have hx1 : Polynomial.aeval x Q ≠ 0 := by
      intro h
      apply hx
      rw [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hQr,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact Or.inl h
    have hx2 : Polynomial.aeval (-x) Q ≠ 0 := by
      intro h
      apply hx
      rw [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset, Multiset.mem_map]
      refine Or.inr ⟨-x, (Polynomial.mem_roots hQr).mpr ?_, by simp⟩
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact h
    exact mul_ne_zero hx1 hx2
  obtain ⟨x, hx⟩ := heval_nz
  apply hx
  rw [h0, map_zero]

theorem evenSquarePoly_bounds {Q : ℤ[X]} {D B : ℕ}
    (hdeg : Q.natDegree ≤ D) (hcoeff : ∀ i, (Q.coeff i).natAbs ≤ 2 ^ B) :
    (evenSquarePoly Q).natDegree ≤ D ∧
    ∀ i, ((evenSquarePoly Q).coeff i).natAbs ≤ (D + 1) * 2 ^ (2 * B) := by
  refine ⟨?_, fun i => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hdeg)
  · dsimp only [evenSquarePoly]
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < Q.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, Polynomial.coeff_mul]
        refine (Int.natAbs_sum_le _ _).trans ?_
        have hcomp_bd : ∀ b, ((Q.comp (-Polynomial.X)).coeff b).natAbs ≤ 2 ^ B := fun b => by
          rw [coeff_comp_neg_X, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 from rfl,
            one_pow, one_mul]
          exact hcoeff b
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Q.coeff a * (Q.comp (-Polynomial.X)).coeff b).natAbs)]
        have hsub_s : (Finset.range (2 * i + 1)).filter (fun a => a ≤ Q.natDegree) ⊆ Finset.range (D + 1) := by
          intro a ha
          rw [Finset.mem_filter] at ha
          exact Finset.mem_range.mpr (by omega)
        calc
          ∑ a ∈ Finset.range (2 * i + 1), (Q.coeff a * (Q.comp (-Polynomial.X)).coeff (2 * i - a)).natAbs
            = ∑ a ∈ (Finset.range (2 * i + 1)).filter (· ≤ Q.natDegree),
                (Q.coeff a).natAbs * ((Q.comp (-Polynomial.X)).coeff (2 * i - a)).natAbs := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * i + 1)) (· ≤ Q.natDegree)]
              have h0 : ∑ a ∈ (Finset.range (2 * i + 1)).filter (¬ · ≤ Q.natDegree),
                  (Q.coeff a * (Q.comp (-Polynomial.X)).coeff (2 * i - a)).natAbs = 0 := by
                refine Finset.sum_eq_zero fun a ha => ?_
                have ha' := (Finset.mem_filter.mp ha).2
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Int.natAbs_zero]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun a _ => Int.natAbs_mul _ _
          _ ≤ ∑ _a ∈ (Finset.range (2 * i + 1)).filter (· ≤ Q.natDegree), 2 ^ B * 2 ^ B :=
              Finset.sum_le_sum fun a _ => Nat.mul_le_mul (hcoeff a) (hcomp_bd _)
          _ ≤ (D + 1) * 2 ^ (2 * B) := by
              rw [Finset.sum_const, smul_eq_mul,
                show 2 ^ B * 2 ^ B = 2 ^ (2 * B) from by rw [← pow_add, show B + B = 2 * B by omega]]
              exact Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_s).trans (by simp))
      · intro b _ hne; exact if_neg hne.symm
      · simp [hi]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega)), Int.natAbs_zero]
      exact Nat.zero_le _

/-- Transform `f(X)` of degree `≤ D` to `((q_a * q_b)^D) * f(a + (b - a) * X)` in `ℤ[X]`. -/
def shiftUnitPoly (D : ℕ) (f : ℤ[X]) (a b : ℚ) : ℤ[X] :=
  let den_ab : ℕ := a.den * b.den
  let num_a : ℤ := a.num * (b.den : ℤ)
  let num_diff : ℤ := b.num * (a.den : ℤ) - a.num * (b.den : ℤ)
  let lin : ℤ[X] := Polynomial.C num_a + Polynomial.C num_diff * Polynomial.X
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (f.coeff k * (den_ab : ℤ) ^ (D - k)) * lin ^ k

theorem shiftUnitPoly_eval {D : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ D) (a b t : ℚ) :
    Polynomial.aeval (t : ℝ) (shiftUnitPoly D f a b) =
      (((a.den : ℕ) * b.den : ℝ) ^ D) *
        Polynomial.aeval ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) f := by
  let den_ab : ℕ := a.den * b.den
  have ha_pos : (0 : ℝ) < a.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero a.den_nz)
  have hb_pos : (0 : ℝ) < b.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero b.den_nz)
  have hden_pos : (0 : ℝ) < (den_ab : ℝ) := by dsimp [den_ab]; positivity
  let num_a : ℤ := a.num * (b.den : ℤ)
  let num_diff : ℤ := b.num * (a.den : ℤ) - a.num * (b.den : ℤ)
  have ha' : (num_a : ℝ) = (den_ab : ℝ) * (a : ℝ) := by
    have hq : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := by rw [Rat.cast_def]
    dsimp [num_a, den_ab]
    rw [hq]; push_cast; field_simp
  have hd' : (num_diff : ℝ) = (den_ab : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have hqa : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := by rw [Rat.cast_def]
    have hqb : (b : ℝ) = (b.num : ℝ) / (b.den : ℝ) := by rw [Rat.cast_def]
    dsimp [num_diff, den_ab]
    rw [hqa, hqb]; push_cast; field_simp
  let lin : ℤ[X] := Polynomial.C num_a + Polynomial.C num_diff * Polynomial.X
  have hlin : Polynomial.aeval (t : ℝ) lin =
      (den_ab : ℝ) * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) := by
    dsimp only [lin]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast]
    rw [ha', hd']
    ring
  dsimp only [shiftUnitPoly]
  conv_rhs => rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change Polynomial.aeval (t : ℝ) (Polynomial.C (f.coeff k * (den_ab : ℤ) ^ (D - k)) * lin ^ k) =
    ((a.den : ℝ) * (b.den : ℝ)) ^ D *
      (Int.castRingHom ℝ (f.coeff k) * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) ^ k)
  rw [map_mul, map_pow, Polynomial.aeval_C, hlin, mul_pow]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hpow : (den_ab : ℝ) ^ (D - k) * (den_ab : ℝ) ^ k = (den_ab : ℝ) ^ D := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc
    (f.coeff k : ℝ) * (den_ab : ℝ) ^ (D - k) *
        ((den_ab : ℝ) ^ k * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) ^ k)
      = (den_ab : ℝ) ^ D * ((f.coeff k : ℝ) * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) ^ k) := by
          rw [← hpow]; ring
    _ = ((a.den : ℝ) * (b.den : ℝ)) ^ D *
          ((f.coeff k : ℝ) * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) ^ k) := by
          simp [den_ab]

/-- Transform `f(X)` of degree `≤ D` to `((q_r)^D) * X^D * f(r / X)` in `ℤ[X]` for `r : ℚ`. -/
def invRayPoly (D : ℕ) (f : ℤ[X]) (r : ℚ) : ℤ[X] :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (f.coeff k * r.num ^ k * (r.den : ℤ) ^ (D - k)) * Polynomial.X ^ (D - k)

theorem invRayPoly_eval {D : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ D) (r : ℚ) {t : ℝ} (ht : t ≠ 0) :
    Polynomial.aeval t (invRayPoly D f r) =
      ((r.den : ℝ) ^ D * t ^ D) * Polynomial.aeval ((r : ℝ) / t) f := by
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)
  have hr_eq : (r.num : ℝ) = (r.den : ℝ) * (r : ℝ) := by
    have hq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by rw [Rat.cast_def]
    rw [hq]
    field_simp
  dsimp only [invRayPoly]
  conv_rhs => rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hr_eq, mul_pow, div_pow]
  have hden : (r.den : ℝ) ^ k * (r.den : ℝ) ^ (D - k) = (r.den : ℝ) ^ D := by
    rw [← pow_add, Nat.add_sub_cancel' hk_le]
  have htD : t ^ D = t ^ (D - k) * t ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [htD]
  have htk : t ^ k ≠ 0 := pow_ne_zero k ht
  field_simp [htk]
  rw [← hden]
  ring

/-! ### Part 4: Spectral Factorization, Kernel Projectors, Multi-Bezout, and Sign-Box Helpers -/

section CertAlgebraHelpers

/-- Soundness of cyclotomic factor witnesses for `Φ_A`: if `Φ_A = ∏ i, cycFacs i` and each
`cycFacs i` divides `X` (when `cycDegs i = 0`) or `X ^ (cycDegs i) - 1` (`1 ≤ cycDegs i ≤ max 1 (2*n^2)`),
then every complex root of `Φ_A` is `0` or a root of unity of order dividing `universalPeriod n`. -/
theorem roots_of_cycFacs_witness {n : ℕ} {Φ_A : ℤ[X]}
    (_hΦ_monic : Φ_A.Monic)
    (cycDegs : Fin n → ℕ) (cycFacs : Fin n → ℤ[X])
    (hprod : ∏ i : Fin n, (cycFacs i).map (algebraMap ℤ ℚ) = Φ_A.map (algebraMap ℤ ℚ))
    (hcyc : ∀ i : Fin n,
      if cycDegs i = 0 then (cycFacs i).map (algebraMap ℤ ℚ) ∣ Polynomial.X
      else 1 ≤ cycDegs i ∧ cycDegs i ≤ max 1 (2 * n ^ 2) ∧
        (cycFacs i).map (algebraMap ℤ ℚ) ∣ Polynomial.X ^ (cycDegs i) - 1)
    {μ : ℂ} (hμ : Polynomial.aeval μ Φ_A = 0) :
    μ = 0 ∨ μ ^ universalPeriod n = 1 := by
  have hprodC : ∏ i : Fin n, (cycFacs i).map (algebraMap ℤ ℂ) = Φ_A.map (algebraMap ℤ ℂ) := by
    have hcomp : algebraMap ℤ ℂ = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) := by ext; simp
    have hm := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hprod
    rw [Polynomial.map_prod] at hm
    simpa only [Polynomial.map_map, ← hcomp] using hm
  have hprod_eval : (∏ i : Fin n, Polynomial.aeval μ (cycFacs i)) = 0 := by
    have h1 := congrArg (Polynomial.eval μ) hprodC
    rw [Polynomial.eval_prod] at h1
    have h2 : (Φ_A.map (algebraMap ℤ ℂ)).eval μ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ
    rw [h2] at h1
    rw [← h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod_eval
  have hi_eval : ((cycFacs i).map (algebraMap ℤ ℚ)).eval₂ (algebraMap ℚ ℂ) μ = 0 := by
    rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap]
    exact hi0
  rcases hci : cycDegs i with _ | m
  · have hdvd := hcyc i
    rw [hci, if_pos rfl] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) μ) hq
    rw [Polynomial.eval₂_X, Polynomial.eval₂_mul, hi_eval, zero_mul] at h0
    exact Or.inl h0
  · have hdvd := hcyc i
    rw [hci, if_neg (Nat.succ_ne_zero m)] at hdvd
    obtain ⟨_, hm_le, hdvd'⟩ := hdvd
    rcases hdvd' with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) μ) hq
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, hi_eval, zero_mul] at h0
    have hpow : μ ^ (m + 1) = 1 := sub_eq_zero.mp h0
    right
    have hm1 : 0 < m + 1 := Nat.succ_pos m
    have hfin : IsOfFinOrder μ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m + 1, hm1, hpow⟩
    let m₀ := orderOf μ
    have hm₀_pos : 0 < m₀ := orderOf_pos_iff.mpr hfin
    have hord_dvd : m₀ ∣ m + 1 := orderOf_dvd_of_pow_eq_one hpow
    have hm₀_le : m₀ ≤ max 1 (2 * n ^ 2) := (Nat.le_of_dvd hm1 hord_dvd).trans hm_le
    have hm₀_dvd_p : m₀ ∣ universalPeriod n :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm₀_pos, hm₀_le⟩)
    obtain ⟨k, hk⟩ := hm₀_dvd_p
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]

lemma monic_rat_factor_list_aux (d : ℕ) :
    ∀ p : ℚ[X], p.Monic → p.natDegree ≤ d →
      ∃ L : List ℚ[X], (∀ q ∈ L, q.Monic ∧ Irreducible q) ∧ L.prod = p := by
  induction d with
  | zero =>
    intro p hp hd
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    exact ⟨[], fun q hq => by simp at hq, (Polynomial.eq_one_of_monic_natDegree_zero hp h0).symm⟩
  | succ d ih =>
    intro p hp hd
    by_cases hp_deg : p.natDegree ≤ d
    · exact ih p hp hp_deg
    · have hp_pos : 0 < p.natDegree := by omega
      have hnu : ¬ IsUnit p := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      by_cases hirr : Irreducible p
      · exact ⟨[p], fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hp, hirr⟩, by simp⟩
      · have hne0 : p ≠ 0 := hp.ne_zero
        have hred : ∃ a b : ℚ[X], p = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
          by_contra hnot
          apply hirr
          refine ⟨hnu, fun a b hab => ?_⟩
          by_contra hboth
          rw [not_or] at hboth
          exact hnot ⟨a, b, hab, hboth.1, hboth.2⟩
        obtain ⟨a, b, hab, hau, hbu⟩ := hred
        have ha0 : a ≠ 0 := fun h => hne0 (by simp [hab, h])
        have hb0 : b ≠ 0 := fun h => hne0 (by simp [hab, h])
        let a' : ℚ[X] := Polynomial.C a.leadingCoeff⁻¹ * a
        let b' : ℚ[X] := Polynomial.C b.leadingCoeff⁻¹ * b
        have ha'_m : a'.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0)]
        have hb'_m : b'.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb0)]
        have hlc_prod : a.leadingCoeff * b.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hab
          rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff] at this
          exact this.symm
        have hab' : a' * b' = p := by
          dsimp only [a', b']
          rw [show Polynomial.C a.leadingCoeff⁻¹ * a * (Polynomial.C b.leadingCoeff⁻¹ * b) =
              Polynomial.C (a.leadingCoeff * b.leadingCoeff)⁻¹ * (a * b) by
              rw [mul_inv, Polynomial.C_mul]; ring]
          rw [hlc_prod, inv_one, Polynomial.C_1, one_mul, ← hab]
        have ha_pos : 0 < a'.natDegree := by
          by_contra h0
          have ha'1 := Polynomial.eq_one_of_monic_natDegree_zero ha'_m (Nat.eq_zero_of_not_pos h0)
          apply hau
          rw [show a = Polynomial.C a.leadingCoeff * a' by
            dsimp only [a']; rw [← mul_assoc, ← Polynomial.C_mul,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), Polynomial.C_1, one_mul], ha'1, mul_one]
          exact isUnit_C.mpr (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr ha0))
        have hb_pos : 0 < b'.natDegree := by
          by_contra h0
          have hb'1 := Polynomial.eq_one_of_monic_natDegree_zero hb'_m (Nat.eq_zero_of_not_pos h0)
          apply hbu
          rw [show b = Polynomial.C b.leadingCoeff * b' by
            dsimp only [b']; rw [← mul_assoc, ← Polynomial.C_mul,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb0), Polynomial.C_1, one_mul], hb'1, mul_one]
          exact isUnit_C.mpr (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr hb0))
        have hdeg_sum : a'.natDegree + b'.natDegree = p.natDegree := by
          rw [← hab', Polynomial.natDegree_mul ha'_m.ne_zero hb'_m.ne_zero]
        obtain ⟨La, hLa_m, hLa_p⟩ := ih a' ha'_m (by omega)
        obtain ⟨Lb, hLb_m, hLb_p⟩ := ih b' hb'_m (by omega)
        refine ⟨La ++ Lb, fun q hq => ?_, by rw [List.prod_append, hLa_p, hLb_p, hab']⟩
        rcases List.mem_append.mp hq with h | h
        · exact hLa_m q h
        · exact hLb_m q h

/-- Completeness of cyclotomic factor witnesses for the cyclotomic/zero factor `Φ_A` of `χ_T`:
splits `χ_T.map ℂ` into roots `(μ = 0 ∨ ∃ k > 0, μ^k = 1)` vs non-cyclotomic roots, producing
monic `Φ_A, Φ_F : ℤ[X]` with `Φ_A * Φ_F = χ_T` and up to `n` monic integer cyclotomic factors
`cycFacs i` of `Φ_A` with bounded coefficients. -/
theorem exists_cyclotomic_decomposition {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {B_chi : ℕ} (hχ_bd : ∀ k, ((T.charpoly).coeff k).natAbs ≤ 2 ^ B_chi) :
    let χ := T.charpoly
    ∃ (Φ_A Φ_F : ℤ[X]) (cycDegs : Fin n → ℕ) (cycFacs : Fin n → ℤ[X]),
      Φ_A.Monic ∧ Φ_F.Monic ∧
      Φ_A.natDegree + Φ_F.natDegree = n ∧
      Φ_A * Φ_F = χ ∧
      Φ_F.coeff 0 ≠ 0 ∧
      (∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) ∧
      (∀ i : Fin n, (cycFacs i).Monic ∧ (cycFacs i).natDegree ≤ n ∧
        (cycFacs i).natDegree + 0 ≤ n ∧
        (∀ c, ((cycFacs i).coeff c).natAbs ≤ 2 ^ (n * (B_chi + 2) + n)) ∧
        (cycDegs i = 0 → (cycFacs i).map (algebraMap ℤ ℚ) ∣ Polynomial.X) ∧
        (cycDegs i ≠ 0 → 1 ≤ cycDegs i ∧ cycDegs i ≤ max 1 (2 * n ^ 2) ∧
          (cycFacs i).map (algebraMap ℤ ℚ) ∣ Polynomial.X ^ (cycDegs i) - 1)) ∧
      ∏ i : Fin n, cycFacs i = Φ_A := by
  classical
  let χ := T.charpoly
  have hχ_monic : χ.Monic := T.charpoly_monic
  have hχ_deg : χ.natDegree = n := by simp [χ, Matrix.charpoly_natDegree_eq_dim]
  let χQ : ℚ[X] := χ.map (algebraMap ℤ ℚ)
  have hχQ_monic : χQ.Monic := hχ_monic.map _
  have hχQ_ne : χQ ≠ 0 := hχQ_monic.ne_zero
  let isCyc : ℂ → Prop := fun μ => μ = 0 ∨ ∃ m : ℕ, 0 < m ∧ μ ^ m = 1
  let hasCycRoot : ℚ[X] → Prop := fun q => ∃ μ : ℂ, Polynomial.aeval μ q = 0 ∧ isCyc μ
  obtain ⟨facs, hfac_norm, hχQ_prod⟩ := monic_rat_factor_list_aux χQ.natDegree χQ hχQ_monic le_rfl
  let facsA : Multiset ℚ[X] := (facs : Multiset ℚ[X]).filter hasCycRoot
  let facsF : Multiset ℚ[X] := (facs : Multiset ℚ[X]).filter (fun q => ¬ hasCycRoot q)
  have hfac_norm_ms : ∀ q ∈ (facs : Multiset ℚ[X]), q.Monic ∧ Irreducible q := fun q hq =>
    hfac_norm q (Multiset.mem_coe.mp hq)
  have hχQ_prod_ms : (facs : Multiset ℚ[X]).prod = χQ := by
    simpa [Multiset.prod_coe] using hχQ_prod
  have hsplit_fac : facsA + facsF = (facs : Multiset ℚ[X]) :=
    Multiset.filter_add_not hasCycRoot (facs : Multiset ℚ[X])
  let Φ_A_Q : ℚ[X] := facsA.prod
  let Φ_F_Q : ℚ[X] := facsF.prod
  have hΦAQ_monic : Φ_A_Q.Monic := by
    dsimp only [Φ_A_Q]
    rw [← Multiset.map_id facsA]
    exact Polynomial.monic_multiset_prod_of_monic _ _ (fun q hq => (hfac_norm_ms q (Multiset.mem_of_mem_filter hq)).1)
  have hΦFQ_monic : Φ_F_Q.Monic := by
    dsimp only [Φ_F_Q]
    rw [← Multiset.map_id facsF]
    exact Polynomial.monic_multiset_prod_of_monic _ _ (fun q hq => (hfac_norm_ms q (Multiset.mem_of_mem_filter hq)).1)
  have hprod_Q : Φ_A_Q * Φ_F_Q = χQ := by
    rw [← Multiset.prod_add, hsplit_fac, hχQ_prod_ms]
  obtain ⟨Φ_A, hΦA_monic, hΦA_map⟩ := monic_int_of_rat_dvd hχ_monic hΦAQ_monic ⟨Φ_F_Q, hprod_Q.symm⟩
  obtain ⟨Φ_F, hΦF_monic, hΦF_map⟩ := monic_int_of_rat_dvd hχ_monic hΦFQ_monic
    ⟨Φ_A_Q, hprod_Q.symm.trans (mul_comm Φ_A_Q Φ_F_Q)⟩
  have hprod_Z : Φ_A * Φ_F = χ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [Polynomial.map_mul, ← hΦA_map, ← hΦF_map, hprod_Q]
  have hdeg_sum : Φ_A.natDegree + Φ_F.natDegree = n := by
    rw [← hχ_deg, ← hprod_Z, Polynomial.natDegree_mul' (by
      rw [hΦA_monic.leadingCoeff, hΦF_monic.leadingCoeff, one_mul]; exact one_ne_zero)]
  have hq_cyc : ∀ q ∈ facsA, ∃ (d_q : ℕ) (f_q : ℤ[X]),
      f_q.Monic ∧ f_q.map (algebraMap ℤ ℚ) = q ∧ f_q ∣ Φ_A ∧
      (d_q = 0 → q ∣ Polynomial.X) ∧
      (d_q ≠ 0 → 1 ≤ d_q ∧ d_q ≤ max 1 (2 * n ^ 2) ∧ q ∣ Polynomial.X ^ d_q - 1) := by
    intro q hq
    have hmem : q ∈ (facs : Multiset ℚ[X]) := Multiset.mem_of_mem_filter hq
    have ⟨hq_monic, hq_irr⟩ := hfac_norm_ms q hmem
    have hq_dvd_A : q ∣ Φ_A_Q := Multiset.dvd_prod hq
    have hq_dvd_χ : q ∣ χQ := hq_dvd_A.trans ⟨Φ_F_Q, hprod_Q.symm⟩
    obtain ⟨f_q, hf_monic, hf_map⟩ := monic_int_of_rat_dvd hΦA_monic hq_monic (hΦA_map ▸ hq_dvd_A)
    have hf_dvd : f_q ∣ Φ_A := by
      rcases hq_dvd_A with ⟨r, hr⟩
      have hr_m : Φ_A.map (algebraMap ℤ ℚ) = f_q.map (algebraMap ℤ ℚ) * r := by
        rw [← hΦA_map, ← hf_map]; exact hr
      have hrm_monic : r.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hr_m
        rw [Polynomial.leadingCoeff_mul, (hΦA_monic.map (algebraMap ℤ ℚ)).leadingCoeff,
          (hf_monic.map (algebraMap ℤ ℚ)).leadingCoeff, one_mul] at hlc
        exact hlc.symm
      obtain ⟨r_Z, hrZ_monic, hrZ_map⟩ := monic_int_of_rat_dvd hΦA_monic hrm_monic
        ⟨f_q.map (algebraMap ℤ ℚ), hr_m.trans (mul_comm _ _)⟩
      refine ⟨r_Z, ?_⟩
      apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
      rw [Polynomial.map_mul, hr_m]
      congr 1
    obtain ⟨μ, hμ_root, hμ_cyc⟩ := (Multiset.mem_filter.mp hq).2
    have hμ_int : IsIntegral ℚ μ := ⟨χQ, hχQ_monic, by
      rcases hq_dvd_χ with ⟨s, hs⟩
      have hs0 := congrArg (Polynomial.aeval μ) hs
      rw [map_mul, hμ_root, zero_mul] at hs0
      exact hs0⟩
    have hmin_eq : minpoly ℚ μ = q := by
      have hmin_dvd : minpoly ℚ μ ∣ q := minpoly.dvd ℚ μ hμ_root
      rcases hmin_dvd with ⟨r, hr⟩
      have hru : IsUnit r := (hq_irr.isUnit_or_isUnit hr).resolve_left (minpoly.irreducible hμ_int).not_isUnit
      obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hru
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hq_monic.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hμ_int).leadingCoeff,
        one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
      rw [hr, ← hc, ← hlc, Polynomial.C_1, mul_one]
    rcases hμ_cyc with rfl | ⟨m, hm_pos, hμm⟩
    · refine ⟨0, f_q, hf_monic, hf_map.symm, hf_dvd, fun _ => ?_, fun h => (h rfl).elim⟩
      rw [← hmin_eq]
      exact minpoly.dvd ℚ (0 : ℂ) (by simp)
    · have hfin : IsOfFinOrder μ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, hμm⟩
      let m₀ := orderOf μ
      have hm₀_pos : 0 < m₀ := orderOf_pos_iff.mpr hfin
      have hprim : IsPrimitiveRoot μ m₀ := IsPrimitiveRoot.orderOf μ
      have hmin_cyc : Polynomial.cyclotomic m₀ ℚ = q := by
        rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hm₀_pos, hmin_eq]
      have hq_deg : q.natDegree ≤ n := by
        rw [← hχ_deg, ← hχ_monic.natDegree_map (algebraMap ℤ ℚ)]
        exact Polynomial.natDegree_le_of_dvd hq_dvd_χ hχQ_ne
      have hphi_le : Nat.totient m₀ ≤ n := by
        rwa [← Polynomial.natDegree_cyclotomic m₀ ℚ, hmin_cyc]
      have hm₀_le : m₀ ≤ max 1 (2 * n ^ 2) :=
        ((totient_sq_bound m₀).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hphi_le 2))).trans
          (le_max_right 1 (2 * n ^ 2))
      refine ⟨m₀, f_q, hf_monic, hf_map.symm, hf_dvd, fun h => (hm₀_pos.ne' h).elim, fun _ => ?_⟩
      refine ⟨hm₀_pos, hm₀_le, ?_⟩
      rw [← hmin_eq]
      exact minpoly.dvd ℚ μ (by rw [map_sub, map_pow, Polynomial.aeval_X, map_one, pow_orderOf_eq_one, sub_self])
  have hfacsA_deg_pos : ∀ q ∈ facsA, 1 ≤ q.natDegree := by
    intro q hq
    have ⟨hq_monic, hq_irr⟩ := hfac_norm_ms q (Multiset.mem_of_mem_filter hq)
    by_contra h0
    have h0' : q.natDegree = 0 := by omega
    have h1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic h0'
    subst h1
    exact hq_irr.not_isUnit isUnit_one
  have hprod_natDeg : ∀ (s : Multiset ℚ[X]), (∀ q ∈ s, q.Monic) →
      s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons q s ih =>
      have hq_m : q.Monic := hs q (Multiset.mem_cons_self q s)
      have hs_m : ∀ r ∈ s, r.Monic := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have hs_mon : s.prod.Monic := by
        rw [← Multiset.map_id s]
        exact Polynomial.monic_multiset_prod_of_monic s id hs_m
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Polynomial.natDegree_mul' (by rw [hq_m.leadingCoeff, hs_mon.leadingCoeff, one_mul]; exact one_ne_zero),
        ih hs_m]
  have hfacsA_deg_sum : (facsA.map Polynomial.natDegree).sum = Φ_A.natDegree := by
    have hp := congrArg Polynomial.natDegree hΦA_map
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hp
    rw [← hp]
    exact (hprod_natDeg facsA (fun q hq => (hfac_norm_ms q (Multiset.mem_of_mem_filter hq)).1)).symm
  have hfacsA_card : facsA.card ≤ n := by
    have hsum_le_deg : ∀ s : Multiset ℚ[X], (∀ q ∈ s, 1 ≤ q.natDegree) →
        (s.map (fun _ => (1 : ℕ))).sum ≤ (s.map Polynomial.natDegree).sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons q s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact Nat.add_le_add (hs q (Multiset.mem_cons_self q s))
          (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)))
    have h1 : facsA.card ≤ (facsA.map Polynomial.natDegree).sum := by
      simpa using hsum_le_deg facsA hfacsA_deg_pos
    exact h1.trans (hfacsA_deg_sum ▸ by omega)
  have hchoose : ∀ q : { q // q ∈ facsA }, ∃ (d_q : ℕ) (f_q : ℤ[X]),
      f_q.Monic ∧ f_q.map (algebraMap ℤ ℚ) = q.1 ∧ f_q ∣ Φ_A ∧
      (d_q = 0 → q.1 ∣ Polynomial.X) ∧
      (d_q ≠ 0 → 1 ≤ d_q ∧ d_q ≤ max 1 (2 * n ^ 2) ∧ q.1 ∣ Polynomial.X ^ d_q - 1) :=
    fun q => hq_cyc q.1 q.2
  choose d_sub f_sub hf_sub using hchoose
  let L_facs := facsA.toList
  have hL_len : L_facs.length = facsA.card := Multiset.length_toList facsA
  have hL_prod : L_facs.prod = Φ_A_Q := by
    change facsA.toList.prod = facsA.prod
    exact Multiset.prod_toList facsA
  let cycDegs : Fin n → ℕ := fun i =>
    if hi : i.val < L_facs.length then d_sub ⟨L_facs[i.val], Multiset.mem_toList.mp (List.getElem_mem hi)⟩ else 1
  let cycFacs : Fin n → ℤ[X] := fun i =>
    if hi : i.val < L_facs.length then f_sub ⟨L_facs[i.val], Multiset.mem_toList.mp (List.getElem_mem hi)⟩ else 1
  have hΦF_no_cyc : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1 := by
    intro μ hμ
    have hμQ : (Φ_F_Q).eval₂ (algebraMap ℚ ℂ) μ = 0 := by
      have hcomp : algebraMap ℤ ℂ = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) := by ext; simp
      have h1 : (Φ_F.map (algebraMap ℤ ℚ)).eval₂ (algebraMap ℚ ℂ) μ = 0 := by
        simpa [Polynomial.aeval_def, hcomp, Polynomial.eval₂_map] using hμ
      rwa [← hΦF_map] at h1
    have hprod_ev : (facsF.map (Polynomial.eval₂ (algebraMap ℚ ℂ) μ)).prod = 0 := by
      simpa [Φ_F_Q, Polynomial.eval₂_multiset_prod] using hμQ
    obtain ⟨q, hqF, hq0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_ev)
    have hnot : ¬ hasCycRoot q := (Multiset.mem_filter.mp hqF).2
    have hμq : Polynomial.aeval μ q = 0 := hq0
    exact ⟨fun h0 => hnot ⟨μ, hμq, Or.inl h0⟩, fun m hm hpow => hnot ⟨μ, hμq, Or.inr ⟨m, hm, hpow⟩⟩⟩
  have hΦF_c0 : Φ_F.coeff 0 ≠ 0 := by
    intro h0
    have haev0 : Polynomial.aeval (0 : ℂ) Φ_F = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, h0, map_zero]
    exact (hΦF_no_cyc 0 haev0).1 rfl
  refine ⟨Φ_A, Φ_F, cycDegs, cycFacs, hΦA_monic, hΦF_monic, hdeg_sum, hprod_Z, hΦF_c0, hΦF_no_cyc, ?_, ?_⟩
  · intro i
    dsimp only [cycDegs, cycFacs]
    by_cases hi : i.val < L_facs.length
    · rw [dif_pos hi, dif_pos hi]
      obtain ⟨hf_m, hf_map, hf_dvd_A, h0, hne⟩ := hf_sub ⟨L_facs[i.val], Multiset.mem_toList.mp (List.getElem_mem hi)⟩
      have hf_dvd_χ : f_sub ⟨L_facs[i.val], _⟩ ∣ χ := hf_dvd_A.trans ⟨Φ_F, hprod_Z.symm⟩
      have hf_deg : (f_sub ⟨L_facs[i.val], _⟩).natDegree ≤ n :=
        hχ_deg ▸ Polynomial.natDegree_le_of_dvd hf_dvd_χ hχ_monic.ne_zero
      have hf_bd := vieta_monic_factor_bound hχ_monic.ne_zero (le_of_eq hχ_deg) hχ_bd hf_m
        (Polynomial.map_dvd (algebraMap ℤ ℚ) hf_dvd_χ)
      refine ⟨hf_m, hf_deg, by omega, hf_bd.2, fun hd0 => ?_, fun hdne => ?_⟩
      · rw [hf_map]; exact h0 hd0
      · have hres := hne hdne
        rw [hf_map]; exact hres
    · rw [dif_neg hi, dif_neg hi]
      refine ⟨Polynomial.monic_one, by simp, by simp, fun c => ?_,
        fun h => absurd h one_ne_zero, fun _ => ⟨le_rfl, le_max_left _ _, by simp⟩⟩
      rw [Polynomial.coeff_one]
      split_ifs
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
  · apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [Polynomial.map_prod, ← hΦA_map, ← hL_prod]
    have hfin_len : L_facs.length ≤ n := hL_len ▸ hfacsA_card
    let fQ : Fin n → ℚ[X] := fun i => (cycFacs i).map (algebraMap ℤ ℚ)
    have hfQ_val : ∀ i : Fin n, fQ i =
        if hi : i.val < L_facs.length then L_facs[i.val] else 1 := by
      intro i
      dsimp only [fQ, cycFacs]
      split_ifs with hi
      · exact (hf_sub ⟨L_facs[i.val], _⟩).2.1
      · simp
    calc
      ∏ i : Fin n, (cycFacs i).map (algebraMap ℤ ℚ)
        = ∏ i : Fin n, if hi : i.val < L_facs.length then L_facs[i.val] else 1 := by
            refine Finset.prod_congr rfl fun i _ => hfQ_val i
      _ = ∏ i : Fin L_facs.length, L_facs[i.val] := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.val < L_facs.length)]
            have hones : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < L_facs.length),
                (if hi : i.val < L_facs.length then L_facs[i.val] else 1) = 1 := by
              refine Finset.prod_eq_one fun i hi => ?_
              rw [dif_neg (Finset.mem_filter.mp hi).2]
            rw [hones, mul_one]
            refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L_facs.length → ℕ) h))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hfin_len⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
              (fun i hi => by rw [dif_pos (Finset.mem_filter.mp hi).2])
      _ = L_facs.prod := (List.prod_ofFn (f := fun i : Fin L_facs.length => L_facs[i.val])).symm.trans (by
            congr 1
            apply List.ext_getElem <;> simp)

/-- From `Φ_A * Φ_F = T.charpoly`, Bezout `Φ_A * U + Φ_F * V = c_A` (`0 < c_A`),
cyclotomic/zero roots of `Φ_A`, and non-cyclotomic/nonzero roots of `Φ_F`:
`ker (Φ_A(T_Q)) = subspaceA T` and `ker (Φ_F(T_Q)) = subspaceF T`. -/
theorem ker_phi_eq_subspaceA_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {Φ_A Φ_F U V : ℤ[X]} {c_A : ℕ} (hc_pos : 0 < c_A)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic)
    (hprod : Φ_A * Φ_F = T.charpoly)
    (hbez : Φ_A * U + Φ_F * V = Polynomial.C (c_A : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) :
    LinearMap.ker (Polynomial.aeval (T_Q T) (Φ_A.map (algebraMap ℤ ℚ))) = subspaceA T ∧
    LinearMap.ker (Polynomial.aeval (T_Q T) (Φ_F.map (algebraMap ℤ ℚ))) = subspaceF T := by
  let Φ_AQ := Φ_A.map (algebraMap ℤ ℚ)
  let Φ_FQ := Φ_F.map (algebraMap ℤ ℚ)
  let KA := LinearMap.ker (Polynomial.aeval (T_Q T) Φ_AQ)
  let KF := LinearMap.ker (Polynomial.aeval (T_Q T) Φ_FQ)
  have hKA_le : KA ≤ subspaceA T := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    -- Show `M_A T v = 0` by checking complexified primary components
    let fℂ := T_C T
    have hsp : Polynomial.Splits (Φ_A.map (algebraMap ℤ ℂ)) := IsAlgClosed.splits _
    have hprod_C : Φ_A.map (algebraMap ℤ ℂ) =
        ((Φ_A.map (algebraMap ℤ ℂ)).roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod :=
      hsp.eq_prod_roots_of_monic (hΦA_m.map _)
    have hcard : (Φ_A.map (algebraMap ℤ ℂ)).roots.card ≤ n := by
      rw [← hsp.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective
        (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ))]
      have hdeg := congrArg Polynomial.natDegree hprod
      rw [Polynomial.natDegree_mul' (by rw [hΦA_m.leadingCoeff, hΦF_m.leadingCoeff]; exact one_ne_zero),
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
      omega
    have hdvd : Φ_A.map (algebraMap ℤ ℂ) ∣
        ((Polynomial.X : ℂ[X]) ^ universalPeriod n - 1) ^ n * (Polynomial.X : ℂ[X]) ^ n := by
      rw [hprod_C]
      have hd1 : (((Φ_A.map (algebraMap ℤ ℂ)).roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod) ∣
          ((Polynomial.X : ℂ[X]) ^ universalPeriod n - 1) ^ (Φ_A.map (algebraMap ℤ ℂ)).roots.card *
            (Polynomial.X : ℂ[X]) ^ (Φ_A.map (algebraMap ℤ ℂ)).roots.card := by
        have hroots_all : ∀ μ ∈ (Φ_A.map (algebraMap ℤ ℂ)).roots, Polynomial.aeval μ Φ_A = 0 := by
          intro μ hμ
          have hm := (Polynomial.mem_roots ((hΦA_m.map (algebraMap ℤ ℂ)).ne_zero)).mp hμ
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hm
        clear hv hprod_C
        suffices hgen : ∀ r : Multiset ℂ, r.card ≤ n → (∀ μ ∈ r, Polynomial.aeval μ Φ_A = 0) →
            (r.map (fun μ => Polynomial.X - Polynomial.C μ)).prod ∣
              ((Polynomial.X : ℂ[X]) ^ universalPeriod n - 1) ^ r.card * (Polynomial.X : ℂ[X]) ^ r.card from
          hgen _ hcard hroots_all
        intro r
        induction r using Multiset.induction_on with
        | empty => intro _ _; simp
        | @cons μ s ih =>
          intro hr_card hr_roots
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', pow_succ']
          have hμ_r := hr_roots μ (Multiset.mem_cons_self μ s)
          have ih' := ih (le_trans (Nat.le_succ s.card) (by simpa using hr_card))
            (fun y hy => hr_roots y (Multiset.mem_cons_of_mem hy))
          have hsplit1 : (Polynomial.X ^ universalPeriod n - 1) * (Polynomial.X ^ universalPeriod n - 1) ^ s.card *
              ((Polynomial.X : ℂ[X]) * (Polynomial.X : ℂ[X]) ^ s.card) =
              ((Polynomial.X ^ universalPeriod n - 1) * Polynomial.X) *
                ((Polynomial.X ^ universalPeriod n - 1) ^ s.card * (Polynomial.X : ℂ[X]) ^ s.card) := by ring
          rw [hsplit1]
          refine mul_dvd_mul ?_ ih'
          rcases hA_roots μ hμ_r with rfl | hμp
          · exact dvd_mul_of_dvd_right (by simp) _
          · exact dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr (by simp [hμp])) _
      exact hd1.trans (mul_dvd_mul (pow_dvd_pow _ hcard) (pow_dvd_pow _ hcard))
    rcases hdvd with ⟨Q, hQ⟩
    let vℂ : Fin n → ℂ := fun i => (v i : ℂ)
    have hpow_C : ∀ k (x : QVec n) (j : Fin n),
        ((fℂ ^ k) (fun a => (x a : ℂ))) j = (((T_Q T ^ k) x j : ℚ) : ℂ) := by
      intro k x
      induction k with
      | zero => intro j; simp
      | succ k ihk =>
        intro j
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change (∑ a, (T j a : ℂ) * ((fℂ ^ k) (fun b => (x b : ℂ)) a)) = _
        have heq : ∑ a, (T j a : ℂ) * ((fℂ ^ k) (fun b => (x b : ℂ)) a) =
            ∑ a, ((T j a : ℚ) : ℂ) * (((T_Q T ^ k) x a : ℚ) : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [ihk a, Rat.cast_intCast]
        rw [heq]
        change (∑ a, ((T j a : ℚ) : ℂ) * (((T_Q T ^ k) x a : ℚ) : ℂ)) =
          ((((∑ a, (T j a : ℚ) * (T_Q T ^ k) x a : ℚ)) : ℂ))
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
    have haev_vℂ : Polynomial.aeval fℂ (Φ_A.map (algebraMap ℤ ℂ)) vℂ = 0 := by
      have h1 : ∀ i, (Polynomial.aeval fℂ (Φ_A.map (algebraMap ℤ ℂ)) vℂ) i =
          ((Polynomial.aeval (T_Q T) Φ_AQ v i : ℚ) : ℂ) := by
        intro i
        have hdeg_eq : (Φ_A.map (algebraMap ℤ ℂ)).natDegree = Φ_AQ.natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
            Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
          Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, Module.End.one_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
        rw [hdeg_eq, Rat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := hpow_C k v i
        change (Φ_A.map (algebraMap ℤ ℂ)).coeff k * ((fℂ ^ k) vℂ i) =
          ((Φ_AQ.coeff k * (T_Q T ^ k) v i : ℚ) : ℂ)
        rw [hk, Polynomial.coeff_map, Polynomial.coeff_map]
        change (Φ_A.coeff k : ℂ) * (((T_Q T ^ k) v i : ℚ) : ℂ) =
          (((Φ_A.coeff k : ℚ) * (T_Q T ^ k) v i : ℚ) : ℂ)
        rw [Rat.cast_mul, Rat.cast_intCast]
      ext i
      rw [h1 i, hv, Pi.zero_apply, Rat.cast_zero, Pi.zero_apply]
    have hMA_C : ((fℂ ^ universalPeriod n - (1 : Module.End ℂ (Fin n → ℂ))) ^ n * fℂ ^ n) vℂ = 0 := by
      rw [mul_comm (Φ_A.map (algebraMap ℤ ℂ)) Q] at hQ
      have h1 := congrArg (Polynomial.aeval fℂ) hQ
      rw [map_mul, map_mul] at h1
      have h2 := congrArg (fun g : Module.End ℂ (Fin n → ℂ) => g vℂ) h1
      rw [Module.End.mul_apply, Module.End.mul_apply] at h2
      have hrhs0 : (Polynomial.aeval fℂ Q) ((Polynomial.aeval fℂ (Φ_A.map (algebraMap ℤ ℂ))) vℂ) = 0 := by
        rw [haev_vℂ, map_zero]
      rw [hrhs0] at h2
      rw [Module.End.mul_apply]
      simpa only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X, Module.End.mul_apply] using h2
    change M_A T v = 0
    ext i
    have hsub : ∀ p k (w : QVec n) (i : Fin n),
        ((((T_Q T ^ p - (1 : Module.End ℚ (QVec n))) ^ k) w i : ℚ) : ℂ) =
        (((fℂ ^ p - (1 : Module.End ℂ (Fin n → ℂ))) ^ k) (fun j => (w j : ℂ))) i := by
      intro p k
      induction k with
      | zero => intro w i; simp
      | succ k ihk =>
        intro w i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
          LinearMap.sub_apply, Module.End.one_apply, LinearMap.sub_apply, Module.End.one_apply,
          Pi.sub_apply, Pi.sub_apply, Rat.cast_sub, ihk w i]
        congr 1
        rw [← hpow_C p (((T_Q T ^ p - (1 : Module.End ℚ (QVec n))) ^ k) w) i]
        have heq_w : (fun j => ((((T_Q T ^ p - (1 : Module.End ℚ (QVec n))) ^ k) w j : ℚ) : ℂ)) =
            ((fℂ ^ p - (1 : Module.End ℂ (Fin n → ℂ))) ^ k) (fun j => (w j : ℂ)) := by
          ext j; exact ihk w j
        rw [heq_w]
    apply Rat.cast_injective (α := ℂ)
    have hfin_MA : ((M_A T v i : ℚ) : ℂ) = (((fℂ ^ universalPeriod n - (1 : Module.End ℂ (Fin n → ℂ))) ^ n * fℂ ^ n) vℂ) i := by
      rw [M_A, Module.End.mul_apply, Module.End.mul_apply, hsub]
      have hfn : (fun j => (((T_Q T ^ n) v j : ℚ) : ℂ)) = (fℂ ^ n) vℂ :=
        funext fun j => (hpow_C n v j).symm
      rw [hfn]
    have hMA_i := congrFun hMA_C i
    simpa [Pi.zero_apply] using hfin_MA.trans hMA_i
  have hKF_le : KF ≤ subspaceF T := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    -- Over `ℚ[X]`, `Φ_FQ` is coprime to `P_A := (X^p - 1)^n * X^n` since they share no complex root!
    let P_AQ : ℚ[X] := (Polynomial.X ^ universalPeriod n - 1) ^ n * Polynomial.X ^ n
    have hcop : IsCoprime Φ_FQ P_AQ := by
      let g := EuclideanDomain.gcd Φ_FQ P_AQ
      have hg_ne : g ≠ 0 := fun hg0 => by
        have := (EuclideanDomain.gcd_eq_zero_iff (a := Φ_FQ) (b := P_AQ)).mp hg0
        exact hΦF_m.ne_zero (Polynomial.map_injective (algebraMap ℤ ℚ)
          (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa [Φ_FQ] using this.1))
      have hg_deg : g.natDegree = 0 := by
        by_contra hpos
        have hg_pos : 0 < (g.map (algebraMap ℚ ℂ)).natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℂ)]
          exact Nat.pos_of_ne_zero hpos
        have hg_deg_ne : (g.map (algebraMap ℚ ℂ)).degree ≠ 0 := fun h0 => by
          have h1 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
          omega
        obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℚ ℂ)) hg_deg_ne
        have hμ_g : Polynomial.aeval μ g = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ
        have hμ_F : Polynomial.aeval μ Φ_F = 0 := by
          obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left Φ_FQ P_AQ
          have h1 := congrArg (Polynomial.aeval μ) hq
          simp only [map_mul] at h1
          rw [show Polynomial.aeval μ (EuclideanDomain.gcd Φ_FQ P_AQ) = 0 from hμ_g, zero_mul] at h1
          have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
          have h1' : Φ_F.eval₂ ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) μ = 0 := by
            simpa [Φ_FQ, Polynomial.aeval_def, Polynomial.eval₂_map] using h1
          rw [Polynomial.aeval_def, ← hcomp]
          exact h1'
        have hμ_P : Polynomial.aeval μ P_AQ = 0 := by
          obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right Φ_FQ P_AQ
          have h1 := congrArg (Polynomial.aeval μ) hq
          simp only [map_mul] at h1
          rw [show Polynomial.aeval μ (EuclideanDomain.gcd Φ_FQ P_AQ) = 0 from hμ_g, zero_mul] at h1
          simpa [map_mul] using h1
        have ⟨h0, hcyc⟩ := hF_roots μ hμ_F
        simp only [P_AQ, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
          mul_eq_zero] at hμ_P
        rcases hμ_P with h1 | h2
        · have hsub0 : μ ^ universalPeriod n - 1 = 0 := eq_zero_of_pow_eq_zero h1
          exact hcyc (universalPeriod n) (universalPeriod_pos n) (sub_eq_zero.mp hsub0)
        · exact h0 (eq_zero_of_pow_eq_zero h2)
      have hg_unit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg_ne, hg_deg]; rfl)
      exact EuclideanDomain.gcd_isUnit_iff.mp hg_unit
    obtain ⟨A_p, B_p, hAB⟩ := hcop
    have h1 := congrArg (Polynomial.aeval (T_Q T)) hAB
    rw [map_add, map_mul, map_mul, map_one] at h1
    have h2 := congrArg (fun g : Module.End ℚ (QVec n) => g v) h1
    simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply, hv, map_zero,
      zero_add] at h2
    have hcomm_BP : Polynomial.aeval (T_Q T) B_p * Polynomial.aeval (T_Q T) P_AQ =
        Polynomial.aeval (T_Q T) P_AQ * Polynomial.aeval (T_Q T) B_p := by
      rw [← map_mul, ← map_mul, mul_comm]
    have h2' : (Polynomial.aeval (T_Q T) P_AQ) (Polynomial.aeval (T_Q T) B_p v) = v := by
      rw [← Module.End.mul_apply, ← hcomm_BP, Module.End.mul_apply]
      exact h2
    have hMA_eq : Polynomial.aeval (T_Q T) P_AQ = M_A T := by
      ext w i; simp [P_AQ, M_A, Algebra.algebraMap_eq_smul_one]
    rw [hMA_eq] at h2'
    exact ⟨Polynomial.aeval (T_Q T) B_p v, h2'⟩
  have hsup : KA ⊔ KF = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbezQ := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eq_intCast] at hbezQ
    have hc_inv_ne : (c_A : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hc_pos.ne')
    have hch_prod : Polynomial.aeval (T_Q T) ((Φ_A * Φ_F).map (algebraMap ℤ ℚ)) = 0 := by
      rw [hprod]
      have hch0 := Matrix.aeval_self_charpoly (T.map (Int.castRingHom ℚ))
      have hmap : T.charpoly.map (algebraMap ℤ ℚ) = (T.map (Int.castRingHom ℚ)).charpoly := by
        rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
          Matrix.charmatrix_map]
        rfl
      rw [hmap]
      have hto : T_Q T = Matrix.toLin' (T.map (Int.castRingHom ℚ)) := rfl
      rw [hto]
      have h_lin : Polynomial.aeval (Matrix.toLin' (T.map (Int.castRingHom ℚ)))
          ((T.map (Int.castRingHom ℚ)).charpoly) =
          Matrix.toLin' (Polynomial.aeval (T.map (Int.castRingHom ℚ))
            (T.map (Int.castRingHom ℚ)).charpoly) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul]
        congr 1
        clear hKA_le hKF_le hbezQ hmap hch0
        induction k with
        | zero => simp only [pow_zero, Matrix.toLin'_one]; rfl
        | succ k ihk =>
          have hk' : k ∈ Finset.range ((T.map (Int.castRingHom ℚ)).charpoly.natDegree + 1) :=
            Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp ‹_›))
          rw [pow_succ', pow_succ', Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ihk hk']
      rw [h_lin, hch0, map_zero]
    have h1 : (c_A : ℚ)⁻¹ • Polynomial.aeval (T_Q T) (Φ_FQ * V.map (algebraMap ℤ ℚ)) v ∈ KA := by
      rw [LinearMap.mem_ker, map_smul, smul_eq_zero]
      right
      rw [← Module.End.mul_apply, ← map_mul,
        show Φ_AQ * (Φ_FQ * V.map (algebraMap ℤ ℚ)) =
          ((Φ_A * Φ_F).map (algebraMap ℤ ℚ)) * V.map (algebraMap ℤ ℚ) by
          simp only [Φ_AQ, Φ_FQ, Polynomial.map_mul]; ring,
        map_mul, hch_prod, zero_mul, LinearMap.zero_apply]
    have h2 : (c_A : ℚ)⁻¹ • Polynomial.aeval (T_Q T) (Φ_AQ * U.map (algebraMap ℤ ℚ)) v ∈ KF := by
      rw [LinearMap.mem_ker, map_smul, smul_eq_zero]
      right
      rw [← Module.End.mul_apply, ← map_mul,
        show Φ_FQ * (Φ_AQ * U.map (algebraMap ℤ ℚ)) =
          ((Φ_A * Φ_F).map (algebraMap ℤ ℚ)) * U.map (algebraMap ℤ ℚ) by
          simp only [Φ_AQ, Φ_FQ, Polynomial.map_mul]; ring,
        map_mul, hch_prod, zero_mul, LinearMap.zero_apply]
    have hsum_v : ((c_A : ℚ)⁻¹ • Polynomial.aeval (T_Q T) (Φ_FQ * V.map (algebraMap ℤ ℚ)) v) +
        ((c_A : ℚ)⁻¹ • Polynomial.aeval (T_Q T) (Φ_AQ * U.map (algebraMap ℤ ℚ)) v) = v := by
      rw [← smul_add, add_comm, ← LinearMap.add_apply, ← map_add]
      have hcomm : Φ_AQ * U.map (algebraMap ℤ ℚ) + Φ_FQ * V.map (algebraMap ℤ ℚ) =
          Polynomial.C (c_A : ℚ) := by
        simpa [Φ_AQ, Φ_FQ] using hbezQ
      rw [hcomm, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc_pos.ne'), one_smul]
    rw [← hsum_v]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have hcomp := isCompl_A_F T
  constructor
  · refine le_antisymm hKA_le fun x hx => ?_
    have hxt : x ∈ KA ⊔ KF := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.mp hxt
    have hfA : f ∈ subspaceA T := by
      have : f = (a + f) - a := by abel
      rw [this]
      exact Submodule.sub_mem _ hx (hKA_le ha)
    have hf0 : f = 0 := (Submodule.disjoint_def.mp hcomp.disjoint) f hfA (hKF_le hf)
    rw [hf0, add_zero]
    exact ha
  · refine le_antisymm hKF_le fun x hx => ?_
    have hxt : x ∈ KA ⊔ KF := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.mp hxt
    have haF : a ∈ subspaceF T := by
      have : a = (a + f) - f := by abel
      rw [this]
      exact Submodule.sub_mem _ hx (hKF_le hf)
    have ha0 : a = 0 := (Submodule.disjoint_def.mp hcomp.disjoint) a (hKA_le ha) haF
    rw [ha0, zero_add]
    exact hf

/-- Multi-polynomial Bezout bound for `G = gcd(f_0, ..., f_k)` via `int_ker_basis_bound`:
if `f_0` is monic of degree `≤ n`, `G ∈ ℤ[X]` is a monic factor of `f_0` dividing all `f_l`
in `ℚ[X]`, and `(f_l).coeff j` are bounded by `2 ^ B`, then there exist `U_l ∈ ℤ[X]` (`deg ≤ n`)
and `0 < c_g` bounded by `2 ^ kerBasisWidthPoly.eval (...)` with `∑ U_l * f_l = C c_g * G`. -/
theorem multi_bezout_int_bound {n k B : ℕ} (f : Fin (k + 1) → ℤ[X])
    (hf0_m : (f 0).Monic) (hf_deg : ∀ l, (f l).natDegree ≤ n)
    (hf_bd : ∀ l c, ((f l).coeff c).natAbs ≤ 2 ^ B)
    (G : ℤ[X]) (hG_m : G.Monic) (hG_dvd : G ∣ f 0) (hG_bd : ∀ c, (G.coeff c).natAbs ≤ 2 ^ B)
    (hG_ideal : ∃ U0 : Fin (k + 1) → ℚ[X],
      ∑ l : Fin (k + 1), U0 l * (f l).map (algebraMap ℤ ℚ) = G.map (algebraMap ℤ ℚ)) :
    ∃ (U : Fin (k + 1) → ℤ[X]) (c_g : ℕ),
      0 < c_g ∧
      (∀ l, (U l).natDegree ≤ n) ∧
      (∀ l c, ((U l).coeff c).natAbs ≤ 2 ^ kerBasisWidthPoly.eval ((2 * n + 1) + ((k + 1) * (n + 1) + 1) + B)) ∧
      c_g ≤ 2 ^ kerBasisWidthPoly.eval ((2 * n + 1) + ((k + 1) * (n + 1) + 1) + B) ∧
      ∑ l : Fin (k + 1), U l * f l = Polynomial.C (c_g : ℤ) * G := by
  classical
  by_cases hf0_deg0 : (f 0).natDegree = 0
  · have hf0_1 : f 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf0_m hf0_deg0
    have hG_deg0 : G.natDegree = 0 := by
      have hd := Polynomial.natDegree_le_of_dvd hG_dvd hf0_m.ne_zero
      omega
    have hG_1 : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG_m hG_deg0
    refine ⟨fun l => if l = 0 then 1 else 0, 1, one_pos, fun l => by by_cases hl : l = 0 <;> simp [hl],
      fun l c => by
        dsimp only
        by_cases hl : l = 0
        · rw [if_pos hl, Polynomial.coeff_one]
          by_cases hc : c = 0 <;> simp [hc, Nat.one_le_pow]
        · simp [hl],
      Nat.one_le_pow _ _ (by decide), ?_⟩
    · rw [Finset.sum_eq_single 0]
      · simp [hf0_1, hG_1]
      · intro l _ hl; simp [hl]
      · simp
  obtain ⟨U0, hU0⟩ := hG_ideal
  let f0Q := (f 0).map (algebraMap ℤ ℚ)
  have hf0Q_m : f0Q.Monic := hf0_m.map _
  have hf0Q_deg_pos : 0 < f0Q.natDegree := by
    rwa [show f0Q.natDegree = (f 0).natDegree from hf0_m.natDegree_map _, Nat.pos_iff_ne_zero]
  let U1 : Fin (k + 1) → ℚ[X] := fun l =>
    if l = 0 then U0 0 + ∑ l' ∈ Finset.univ.erase 0, (U0 l' /ₘ f0Q) * (f l').map (algebraMap ℤ ℚ)
    else U0 l %ₘ f0Q
  have hU1_sum : ∑ l : Fin (k + 1), U1 l * (f l).map (algebraMap ℤ ℚ) = G.map (algebraMap ℤ ℚ) := by
    have hmod : ∀ l' : Fin (k + 1), U0 l' = U0 l' %ₘ f0Q + f0Q * (U0 l' /ₘ f0Q) := fun l' =>
      (Polynomial.modByMonic_add_div (U0 l') f0Q).symm
    have hsp := Finset.add_sum_erase Finset.univ (fun l => U1 l * (f l).map (algebraMap ℤ ℚ)) (Finset.mem_univ 0)
    have hsp0 := Finset.add_sum_erase Finset.univ (fun l => U0 l * (f l).map (algebraMap ℤ ℚ)) (Finset.mem_univ 0)
    rw [← hU0, ← hsp, ← hsp0]
    simp only [U1, if_pos rfl]
    rw [add_mul, add_assoc]
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    have hne : l' ≠ 0 := (Finset.mem_erase.mp hl').1
    simp only [if_neg hne]
    calc (U0 l' /ₘ f0Q) * (f l').map (algebraMap ℤ ℚ) * f0Q +
          (U0 l' %ₘ f0Q) * (f l').map (algebraMap ℤ ℚ)
        = (U0 l' %ₘ f0Q + f0Q * (U0 l' /ₘ f0Q)) * (f l').map (algebraMap ℤ ℚ) := by ring
      _ = U0 l' * (f l').map (algebraMap ℤ ℚ) := by rw [← hmod]
  have hU1_ne0_deg : ∀ l : Fin (k + 1), l ≠ 0 → (U1 l).natDegree < f0Q.natDegree := by
    intro l hl
    simp only [U1, if_neg hl]
    exact Polynomial.natDegree_modByMonic_lt (U0 l) hf0Q_m
      (fun h1 => by rw [h1, Polynomial.natDegree_one] at hf0Q_deg_pos; exact Nat.lt_irrefl 0 hf0Q_deg_pos)
  have hG_deg : G.natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd hG_dvd hf0_m.ne_zero).trans (hf_deg 0)
  have hU1_deg : ∀ l : Fin (k + 1), (U1 l).natDegree ≤ n := by
    intro l
    by_cases hl : l = 0
    · subst hl
      by_cases hz : U1 0 = 0
      · simp [hz]
      · have heq : U1 0 * f0Q = G.map (algebraMap ℤ ℚ) -
            ∑ l' ∈ Finset.univ.erase 0, U1 l' * (f l').map (algebraMap ℤ ℚ) := by
          have hsp := Finset.add_sum_erase Finset.univ (fun l => U1 l * (f l).map (algebraMap ℤ ℚ)) (Finset.mem_univ 0)
          rw [hU1_sum] at hsp
          exact eq_sub_of_add_eq hsp
        have hrhs_deg : (G.map (algebraMap ℤ ℚ) -
            ∑ l' ∈ Finset.univ.erase 0, U1 l' * (f l').map (algebraMap ℤ ℚ)).natDegree ≤
            f0Q.natDegree + n - 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · have : (G.map (algebraMap ℤ ℚ)).natDegree ≤ n := Polynomial.natDegree_map_le.trans hG_deg
            omega
          · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l' hl' => ?_
            have hne : l' ≠ 0 := (Finset.mem_erase.mp hl').1
            have h1 : (U1 l').natDegree ≤ f0Q.natDegree - 1 := Nat.le_pred_of_lt (hU1_ne0_deg l' hne)
            have h2 : ((f l').map (algebraMap ℤ ℚ)).natDegree ≤ n :=
              Polynomial.natDegree_map_le.trans (hf_deg l')
            exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)).trans (by omega)
        have hmul_deg : (U1 0 * f0Q).natDegree = (U1 0).natDegree + f0Q.natDegree :=
          Polynomial.natDegree_mul hz hf0Q_m.ne_zero
        rw [heq] at hmul_deg
        omega
    · have h1 := hU1_ne0_deg l hl
      have h2 : f0Q.natDegree ≤ n := Polynomial.natDegree_map_le.trans (hf_deg 0)
      omega
  -- Build matrix `A_syl : Matrix (Fin (2 * n + 1)) (Fin ((k + 1) * (n + 1) + 1)) ℤ`
  let mCols := (k + 1) * (n + 1) + 1
  let A_syl : Matrix (Fin (2 * n + 1)) (Fin mCols) ℤ := fun row col =>
    if hlt : col.val < (k + 1) * (n + 1) then
      let l : Fin (k + 1) := ⟨col.val / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hlt⟩
      let j : ℕ := col.val % (n + 1)
      if j ≤ row.val then (f l).coeff (row.val - j) else 0
    else -(G.coeff row.val)
  have hA_bd : ∀ row col, (A_syl row col).natAbs ≤ 2 ^ B := by
    intro row col
    dsimp only [A_syl]
    split_ifs with hlt hle
    · exact hf_bd _ _
    · simp
    · rw [Int.natAbs_neg]; exact hG_bd _
  -- Witness `v_Q ∈ ker (A_syl.map ℚ)` from `(U1, 1)`
  let v_Q : Fin mCols → ℚ := fun col =>
    if hlt : col.val < (k + 1) * (n + 1) then
      let l : Fin (k + 1) := ⟨col.val / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hlt⟩
      let j : ℕ := col.val % (n + 1)
      (U1 l).coeff j
    else 1
  have hvQ_ker : (A_syl.map (Int.castRingHom ℚ)) *ᵥ v_Q = 0 := by
    ext row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply]
    have hsplit : ∑ col : Fin mCols, (A_syl row col : ℚ) * v_Q col =
        (∑ idx : Fin (k + 1) × Fin (n + 1),
          (if idx.2.val ≤ row.val then ((f idx.1).coeff (row.val - idx.2.val) : ℚ) else 0) *
            (U1 idx.1).coeff idx.2.val) + (-(G.coeff row.val : ℚ)) := by
      let e : Fin (k + 1) × Fin (n + 1) ⊕ Unit ≃ Fin mCols :=
        { toFun := fun s => match s with
            | .inl (l, j) => ⟨l.val * (n + 1) + j.val, by
                have h1 : l.val * (n + 1) + j.val < (k + 1) * (n + 1) := by
                  have := Nat.add_lt_add_left j.isLt (l.val * (n + 1))
                  have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
                    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
                  omega
                omega⟩
            | .inr () => ⟨(k + 1) * (n + 1), by omega⟩
          invFun := fun col =>
            if hlt : col.val < (k + 1) * (n + 1) then
              .inl (⟨col.val / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hlt⟩,
                ⟨col.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
            else .inr ()
          left_inv := fun s => by
            rcases s with ⟨l, j⟩ | ⟨⟩
            · have hlt : l.val * (n + 1) + j.val < (k + 1) * (n + 1) := by
                have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
                  simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
                omega
              have hdiv : (l.val * (n + 1) + j.val) / (n + 1) = l.val := by
                rw [mul_comm l.val (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, add_zero]
              have hmod : (l.val * (n + 1) + j.val) % (n + 1) = j.val := by
                rw [mul_comm l.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              simp only [dif_pos hlt]
              congr 1; exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
            · simp [mCols]
          right_inv := fun col => by
            by_cases hlt : col.val < (k + 1) * (n + 1)
            · simp only [dif_pos hlt]
              ext; exact (Nat.div_add_mod' col.val (n + 1))
            · have heq : col.val = (k + 1) * (n + 1) := by have := col.isLt; omega
              simp [dif_neg hlt, Fin.ext_iff, heq] }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      congr 1
      · refine Finset.sum_congr rfl fun ⟨l, j⟩ _ => ?_
        have hlt : l.val * (n + 1) + j.val < (k + 1) * (n + 1) := by
          have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
          omega
        have hdiv : (l.val * (n + 1) + j.val) / (n + 1) = l.val := by
          rw [mul_comm l.val (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : (l.val * (n + 1) + j.val) % (n + 1) = j.val := by
          rw [mul_comm l.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        dsimp only [e, Equiv.coe_fn_mk, A_syl, v_Q]
        rw [dif_pos hlt, dif_pos hlt]
        simp only [Fin.mk.injEq, hdiv, hmod]
        split_ifs <;> simp
      · simp [e, A_syl, v_Q]
    rw [hsplit, Fintype.sum_prod_type]
    have hcoeff_sum : ∑ l : Fin (k + 1), ∑ j : Fin (n + 1),
        (if j.val ≤ row.val then ((f l).coeff (row.val - j.val) : ℚ) else 0) * (U1 l).coeff j.val =
        (∑ l : Fin (k + 1), U1 l * (f l).map (algebraMap ℤ ℚ)).coeff row.val := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (U1 l).coeff a * ((f l).map (algebraMap ℤ ℚ)).coeff b)]
      have hsub : ∑ j ∈ Finset.range (n + 1),
          (if j ≤ row.val then ((f l).coeff (row.val - j) : ℚ) else 0) * (U1 l).coeff j =
          ∑ j ∈ Finset.range (row.val + 1), (U1 l).coeff j * ((f l).map (algebraMap ℤ ℚ)).coeff (row.val - j) := by
        have hr1 : ∑ j ∈ Finset.range (n + 1),
            (if j ≤ row.val then ((f l).coeff (row.val - j) : ℚ) else 0) * (U1 l).coeff j =
            ∑ j ∈ Finset.range (max n row.val + 1),
              (if j ≤ row.val then (U1 l).coeff j * ((f l).coeff (row.val - j) : ℚ) else 0) := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ max n row.val + 1))]
          · refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> [ring; simp]
          · intro j hj1 hj2
            rw [Finset.mem_range] at hj1 hj2
            have hdeg_j : (U1 l).natDegree < j := lt_of_le_of_lt (hU1_deg l) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_j, zero_mul, ite_self]
        have hr2 : ∑ j ∈ Finset.range (row.val + 1), (U1 l).coeff j * ((f l).map (algebraMap ℤ ℚ)).coeff (row.val - j) =
            ∑ j ∈ Finset.range (max n row.val + 1),
              (if j ≤ row.val then (U1 l).coeff j * ((f l).coeff (row.val - j) : ℚ) else 0) := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : row.val + 1 ≤ max n row.val + 1))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hle : j ≤ row.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [if_pos hle, Polynomial.coeff_map, eq_intCast]
          · intro j hj1 hj2
            rw [Finset.mem_range] at hj1 hj2
            rw [if_neg (by omega)]
        rw [hr1, ← hr2]
      rw [← hsub, Finset.sum_range]
    rw [hcoeff_sum, hU1_sum, Polynomial.coeff_map, eq_intCast, add_neg_cancel]
  obtain ⟨v_bas, hv_ker, hv_li, hv_bd⟩ := int_ker_basis_bound A_syl hA_bd
  have hlast_nz : ∃ idx, v_bas idx ⟨(k + 1) * (n + 1), by omega⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    -- If all basis vectors have last coord `0`, `v_Q` could not be in their span (wait: show `v_bas` spans `ker` by finrank!)
    let K := LinearMap.ker (Matrix.mulVecLin (A_syl.map (Int.castRingHom ℚ)))
    let bK := Module.Basis.span hv_li
    have hsp_eq : Submodule.span ℚ (Set.range fun l j => (v_bas l j : ℚ)) = K := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        exact hv_ker l
      · rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    have hvQ_mem : v_Q ∈ Submodule.span ℚ (Set.range fun l j => (v_bas l j : ℚ)) := by
      rw [hsp_eq]; exact hvQ_ker
    have hsum := congrArg Subtype.val (bK.sum_repr ⟨v_Q, hsp_eq ▸ hvQ_mem⟩)
    rw [Submodule.coe_sum] at hsum
    have hlast : v_Q ⟨(k + 1) * (n + 1), by omega⟩ =
        ∑ l, (bK.repr ⟨v_Q, hsp_eq ▸ hvQ_mem⟩ l) * (v_bas l ⟨(k + 1) * (n + 1), by omega⟩ : ℚ) := by
      have h1 := congrFun hsum ⟨(k + 1) * (n + 1), by omega⟩
      simpa [bK, Module.Basis.span_apply, Submodule.coe_smul, Finset.sum_apply, smul_eq_mul] using h1.symm
    have hvQ1 : v_Q ⟨(k + 1) * (n + 1), by omega⟩ = 1 := by simp [v_Q]
    simp_rw [hall, Int.cast_zero, mul_zero, Finset.sum_const_zero] at hlast
    rw [hvQ1] at hlast
    exact one_ne_zero hlast
  obtain ⟨idx, hidx_nz⟩ := hlast_nz
  let lastInt : ℤ := v_bas idx ⟨(k + 1) * (n + 1), by omega⟩
  let sgn : ℤ := if 0 < lastInt then 1 else -1
  let c_g : ℕ := lastInt.natAbs
  have hc_pos : 0 < c_g := Int.natAbs_pos.mpr hidx_nz
  have hlast_eq : sgn * lastInt = (c_g : ℤ) := by
    dsimp only [sgn, c_g]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h.le]
    · have hle : lastInt < 0 := lt_of_le_of_ne (not_lt.mp h) hidx_nz
      rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hle.le]
  let U : Fin (k + 1) → ℤ[X] := fun l =>
    ∑ j : Fin (n + 1), Polynomial.C (sgn * v_bas idx ⟨l.val * (n + 1) + j.val, by
      have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
      omega⟩) * Polynomial.X ^ j.val
  have hU_deg : ∀ l, (U l).natDegree ≤ n := fun l =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  have hU_coeff : ∀ (l : Fin (k + 1)) (j : Fin (n + 1)), (U l).coeff j.val =
      sgn * v_bas idx ⟨l.val * (n + 1) + j.val, by
        have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
        omega⟩ := by
    intro l j
    simp only [U, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j' _ hj'; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hj' (Fin.ext h.symm))]
    · simp
  have hU_bd : ∀ l c, ((U l).coeff c).natAbs ≤
      2 ^ kerBasisWidthPoly.eval ((2 * n + 1) + ((k + 1) * (n + 1) + 1) + B) := by
    intro l c
    by_cases hc : c < n + 1
    · rw [hU_coeff l ⟨c, hc⟩, Int.natAbs_mul]
      have hsgn : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> rfl
      rw [hsgn, one_mul]
      exact hv_bd idx _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hU_deg l) (by omega)),
        Int.natAbs_zero]
      exact Nat.zero_le _
  have hcg_bd : c_g ≤ 2 ^ kerBasisWidthPoly.eval ((2 * n + 1) + ((k + 1) * (n + 1) + 1) + B) :=
    hv_bd idx _
  refine ⟨U, c_g, hc_pos, hU_deg, hU_bd, hcg_bd, ?_⟩
  -- Check `∑ l, U l * f l = C c_g * G` degree by degree (`≤ 2 * n`)
  have hsum_deg : (∑ l : Fin (k + 1), U l * f l).natDegree ≤ 2 * n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
      Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hU_deg l) (hf_deg l)).trans (by omega))
  have hrhs_deg : (Polynomial.C (c_g : ℤ) * G).natDegree ≤ 2 * n :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hG_deg.trans (by omega))
  apply Polynomial.ext
  intro rowVal
  by_cases hrow : rowVal < 2 * n + 1
  · have hker_row := congrFun (hv_ker idx) ⟨rowVal, hrow⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      eq_intCast, Pi.zero_apply] at hker_row
    have hker_Z : ∑ col : Fin mCols, A_syl ⟨rowVal, hrow⟩ col * v_bas idx col = 0 :=
      Int.cast_injective (α := ℚ) (by simpa using hker_row)
    have hker_sgn : sgn * (∑ col : Fin mCols, A_syl ⟨rowVal, hrow⟩ col * v_bas idx col) = 0 := by
      rw [hker_Z, mul_zero]
    rw [Finset.mul_sum] at hker_sgn
    -- Split `mCols` as before
    let e : Fin (k + 1) × Fin (n + 1) ⊕ Unit ≃ Fin mCols :=
      { toFun := fun s => match s with
          | .inl (l, j) => ⟨l.val * (n + 1) + j.val, by
              have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
              omega⟩
          | .inr () => ⟨(k + 1) * (n + 1), by omega⟩
        invFun := fun col =>
          if hlt : col.val < (k + 1) * (n + 1) then
            .inl (⟨col.val / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hlt⟩,
              ⟨col.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
          else .inr ()
        left_inv := fun s => by
          rcases s with ⟨l, j⟩ | ⟨⟩
          · have hlt : l.val * (n + 1) + j.val < (k + 1) * (n + 1) := by
              have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
              omega
            have hdiv : (l.val * (n + 1) + j.val) / (n + 1) = l.val := by
              rw [mul_comm l.val (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, add_zero]
            have hmod : (l.val * (n + 1) + j.val) % (n + 1) = j.val := by
              rw [mul_comm l.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            simp only [dif_pos hlt]
            congr 1; exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
          · simp [mCols]
        right_inv := fun col => by
          by_cases hlt : col.val < (k + 1) * (n + 1)
          · simp only [dif_pos hlt]; ext; exact (Nat.div_add_mod' col.val (n + 1))
          · have heq : col.val = (k + 1) * (n + 1) := by have := col.isLt; omega
            simp [dif_neg hlt, Fin.ext_iff, heq] }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hker_sgn
    have hcoeff_lhs : (∑ l : Fin (k + 1), U l * f l).coeff rowVal =
        ∑ x : Fin (k + 1) × Fin (n + 1),
          sgn * (A_syl ⟨rowVal, hrow⟩ (e (.inl x)) * v_bas idx (e (.inl x))) := by
      rw [Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (U l).coeff a * (f l).coeff b)]
      have h1 : ∑ j : Fin (n + 1), sgn * (A_syl ⟨rowVal, hrow⟩ (e (.inl (l, j))) * v_bas idx (e (.inl (l, j)))) =
          ∑ j ∈ Finset.range (n + 1),
            (if j ≤ rowVal then (U l).coeff j * (f l).coeff (rowVal - j) else 0) := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : l.val * (n + 1) + j.val < (k + 1) * (n + 1) := by
          have hmul : l.val * (n + 1) + (n + 1) ≤ (k + 1) * (n + 1) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) l.isLt
          omega
        have hdiv : (l.val * (n + 1) + j.val) / (n + 1) = l.val := by
          rw [mul_comm l.val (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : (l.val * (n + 1) + j.val) % (n + 1) = j.val := by
          rw [mul_comm l.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        dsimp only [e, Equiv.coe_fn_mk, A_syl]
        rw [dif_pos hlt]
        simp only [Fin.mk.injEq, hdiv, hmod]
        split_ifs with hj
        · have hfl : (⟨l.val, l.isLt⟩ : Fin (k + 1)) = l := Fin.eta l _
          rw [hfl, mul_left_comm, ← hU_coeff l j, mul_comm]
        · simp
      rw [h1]
      have hr1 : ∑ j ∈ Finset.range (n + 1),
          (if j ≤ rowVal then (U l).coeff j * (f l).coeff (rowVal - j) else 0) =
          ∑ j ∈ Finset.range (max n rowVal + 1),
            (if j ≤ rowVal then (U l).coeff j * (f l).coeff (rowVal - j) else 0) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ max n rowVal + 1))]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1 hj2
        have hdeg_j : (U l).natDegree < j := lt_of_le_of_lt (hU_deg l) (by omega)
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_j]
      have hr2 : ∑ j ∈ Finset.range (rowVal + 1), (U l).coeff j * (f l).coeff (rowVal - j) =
          ∑ j ∈ Finset.range (max n rowVal + 1),
            (if j ≤ rowVal then (U l).coeff j * (f l).coeff (rowVal - j) else 0) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : rowVal + 1 ≤ max n rowVal + 1))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        · intro j hj1 hj2
          rw [Finset.mem_range] at hj1 hj2
          rw [if_neg (by omega)]
      rw [hr1, ← hr2]
    have hrhs_term : sgn * (A_syl ⟨rowVal, hrow⟩ (e (.inr ())) * v_bas idx (e (.inr ()))) =
        -(Polynomial.C (c_g : ℤ) * G).coeff rowVal := by
      simp only [e, Equiv.coe_fn_mk, A_syl, dif_neg (lt_irrefl _), Polynomial.coeff_C_mul]
      change sgn * (-G.coeff rowVal * lastInt) = -((c_g : ℤ) * G.coeff rowVal)
      calc sgn * (-G.coeff rowVal * lastInt) = -(sgn * lastInt * G.coeff rowVal) := by ring
        _ = -((c_g : ℤ) * G.coeff rowVal) := by rw [hlast_eq, mul_comm (c_g : ℤ)]
    rw [← hcoeff_lhs, hrhs_term] at hker_sgn
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hker_sgn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hsum_deg (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrhs_deg (by omega))]

/-- Basis completion for `ℚ^n`: given linearly independent integer vectors `v_A : Fin d_A → Fin n → ℤ`
in `subspaceA T`, `v_V : Fin d_V → Fin n → ℤ` in `V`, and `v_F : Fin d_F → Fin n → ℤ` spanning
`subspaceF T`, all bounded by `2 ^ B`, extract `m = n - d_A - d_V` vectors from `v_F` to build
`C_bas, C_inv : Matrix (Fin n) (Fin n) ℤ` and `0 < c_C` with `C_bas * C_inv = c_C • 1`. -/
theorem basis_complement_from_gens {n d_A d_V d_F B : ℕ}
    (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n)) (hVF : V ≤ subspaceF T)
    (v_A : Fin d_A → Fin n → ℤ) (hvA_mem : ∀ i, (fun j => (v_A i j : ℚ)) ∈ subspaceA T)
    (hvA_li : LinearIndependent ℚ (fun i j => (v_A i j : ℚ)))
    (hvA_span : Submodule.span ℚ (Set.range fun i j => (v_A i j : ℚ)) = subspaceA T)
    (v_V : Fin d_V → Fin n → ℤ) (hvV_mem : ∀ i, (fun j => (v_V i j : ℚ)) ∈ V)
    (hvV_li : LinearIndependent ℚ (fun i j => (v_V i j : ℚ)))
    (hvV_span : Submodule.span ℚ (Set.range fun i j => (v_V i j : ℚ)) = V)
    (v_F : Fin d_F → Fin n → ℤ) (hvF_mem : ∀ i, (fun j => (v_F i j : ℚ)) ∈ subspaceF T)
    (hvF_span : Submodule.span ℚ (Set.range fun i j => (v_F i j : ℚ)) = subspaceF T)
    (hbdA : ∀ i j, (v_A i j).natAbs ≤ 2 ^ B)
    (hbdV : ∀ i j, (v_V i j).natAbs ≤ 2 ^ B)
    (hbdF : ∀ i j, (v_F i j).natAbs ≤ 2 ^ B) :
    d_A + d_V ≤ n ∧
    ∃ (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ),
      0 < c_C ∧
      C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ (k : Fin n) (hk : k.val < d_A), (fun i => (C_bas i k : ℚ)) = fun i => (v_A ⟨k.val, hk⟩ i : ℚ)) ∧
      (∀ (k : Fin n) (hk1 : d_A ≤ k.val) (hk2 : k.val < d_A + d_V),
        (fun i => (C_bas i k : ℚ)) = fun i => (v_V ⟨k.val - d_A, by omega⟩ i : ℚ)) ∧
      (∀ k : Fin n, d_A ≤ k.val → (fun i => (C_bas i k : ℚ)) ∈ subspaceF T) ∧
      (∀ i j, (C_bas i j).natAbs ≤ 2 ^ B) ∧
      c_C ≤ 2 ^ (n * (n + B) + 1) ∧
      (∀ i j, (C_inv i j).natAbs ≤ 2 ^ (n * (n + B) + 1)) := by
  classical
  let wA : Fin d_A → QVec n := fun i j => (v_A i j : ℚ)
  let wV : Fin d_V → QVec n := fun i j => (v_V i j : ℚ)
  let wF : Fin d_F → QVec n := fun i j => (v_F i j : ℚ)
  have hcomp := isCompl_A_F T
  have hAV_li : LinearIndependent ℚ (Sum.elim wA wV) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hsplit : ∑ i : Fin d_A, c (.inl i) • wA i + ∑ i : Fin d_V, c (.inr i) • wV i = 0 := by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hc
    have hmemA : ∑ i : Fin d_A, c (.inl i) • wA i ∈ subspaceA T :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvA_mem i)
    have hmemF : ∑ i : Fin d_V, c (.inr i) • wV i ∈ subspaceF T :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hVF (hvV_mem i))
    have hA0 : ∑ i : Fin d_A, c (.inl i) • wA i = 0 := by
      have hsub : ∑ i : Fin d_A, c (.inl i) • wA i = -(∑ i : Fin d_V, c (.inr i) • wV i) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hmemF' : ∑ i : Fin d_A, c (.inl i) • wA i ∈ subspaceF T :=
        hsub ▸ Submodule.neg_mem _ hmemF
      exact (Submodule.disjoint_def.mp hcomp.disjoint) _ hmemA hmemF'
    have hV0 : ∑ i : Fin d_V, c (.inr i) • wV i = 0 := by
      rwa [hA0, zero_add] at hsplit
    rcases s with i | i
    · exact (Fintype.linearIndependent_iff.mp hvA_li) (fun a => c (.inl a)) hA0 i
    · exact (Fintype.linearIndependent_iff.mp hvV_li) (fun a => c (.inr a)) hV0 i
  have hd_le : d_A + d_V ≤ n := by
    have h1 := hAV_li.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1
  -- Pick maximal subset `S ⊆ Finset.univ : Finset (Fin d_F)` keeping `Sum.elim (Sum.elim wA wV) (fun i : S => wF i.1)` linearly independent
  let valid : Finset (Fin d_F) → Prop := fun S =>
    LinearIndependent ℚ (Sum.elim (Sum.elim wA wV) (fun i : S => wF i.1))
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin d_F)).powerset.filter valid) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      dsimp only [valid]
      rw [Fintype.linearIndependent_iff]
      intro c hc s
      rcases s with s0 | ⟨s1, hs1⟩
      · have hc' : ∑ x : Fin d_A ⊕ Fin d_V, c (.inl x) • Sum.elim wA wV x = 0 := by
          simpa [Fintype.sum_sum_type] using hc
        exact (Fintype.linearIndependent_iff.mp hAV_li) (fun x => c (.inl x)) hc' s0
      · exact False.elim (Finset.notMem_empty s1 hs1)⟩⟩
  have hS_li : valid S := (Finset.mem_filter.mp hS_mem).2
  have hS_full : Submodule.span ℚ (Set.range (Sum.elim (Sum.elim wA wV) (fun i : S => wF i.1))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_top : v ∈ subspaceA T ⊔ subspaceF T := hcomp.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.mp hv_top
    refine Submodule.add_mem _ ?_ ?_
    · rw [← hvA_span] at ha
      exact Submodule.span_mono (by rintro y ⟨i, rfl⟩; exact ⟨.inl (.inl i), rfl⟩) ha
    · have hf_F : ∀ i : Fin d_F, wF i ∈ Submodule.span ℚ
          (Set.range (Sum.elim (Sum.elim wA wV) (fun j : S => wF j.1))) := by
        intro i
        by_contra hnot
        have hi_not : i ∉ S := fun hi => hnot (Submodule.subset_span ⟨.inr ⟨i, hi⟩, rfl⟩)
        let S' := insert i S
        have hS'_li : valid S' := by
          dsimp only [valid]
          rw [Fintype.linearIndependent_iff]
          intro c hc s
          let e' : Option S ≃ S' :=
            { toFun := fun o => o.elim ⟨i, Finset.mem_insert_self i S⟩ (fun b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
              invFun := fun b => if h : b.1 = i then none else some ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left h⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some v =>
                  have hne : v.1 ≠ i := fun h => hi_not (h ▸ v.2)
                  simp [hne]
              right_inv := fun b => by by_cases h : b.1 = i <;> simp [h, Subtype.ext_iff] }
          let e : ((Fin d_A ⊕ Fin d_V) ⊕ Option S) ≃ ((Fin d_A ⊕ Fin d_V) ⊕ S') := Equiv.sumCongr (Equiv.refl _) e'
          rw [← Equiv.sum_comp e] at hc
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
          have h_none : c (.inr ⟨i, Finset.mem_insert_self i S⟩) = 0 := by
            by_contra hne
            have hspan : wF i ∈ Submodule.span ℚ (Set.range (Sum.elim (Sum.elim wA wV) (fun j : S => wF j.1))) := by
              have hsum' : wF i = -(c (.inr ⟨i, Finset.mem_insert_self i S⟩))⁻¹ •
                  (∑ x, c (.inl x) • Sum.elim wA wV x + ∑ x : S, c (.inr ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • wF x.1) := by
                have hc' : c (.inr ⟨i, Finset.mem_insert_self i S⟩) • wF i =
                    -(∑ x, c (.inl x) • Sum.elim wA wV x + ∑ x : S, c (.inr ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • wF x.1) := by
                  have h1 : ∀ a₁, c (e (.inl (.inl a₁))) • (wA ⊕ᵥ wV ⊕ᵥ fun j => wF j.1) (e (.inl (.inl a₁))) =
                      c (.inl (.inl a₁)) • wA a₁ := fun _ => rfl
                  have h2 : ∀ a₂, c (e (.inl (.inr a₂))) • (wA ⊕ᵥ wV ⊕ᵥ fun j => wF j.1) (e (.inl (.inr a₂))) =
                      c (.inl (.inr a₂)) • wV a₂ := fun _ => rfl
                  have h3 : c (e (.inr none)) • (wA ⊕ᵥ wV ⊕ᵥ fun j => wF j.1) (e (.inr none)) =
                      c (.inr ⟨i, Finset.mem_insert_self i S⟩) • wF i := rfl
                  have h4 : ∀ b : S, c (e (.inr (some b))) • (wA ⊕ᵥ wV ⊕ᵥ fun j => wF j.1) (e (.inr (some b))) =
                      c (.inr ⟨b.1, Finset.mem_insert_of_mem b.2⟩) • wF b.1 := fun _ => rfl
                  rw [Fintype.sum_option] at hc
                  simp_rw [h1, h2, h3, h4] at hc
                  apply eq_neg_of_add_eq_zero_left
                  rw [← hc]
                  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_attach]
                  abel_nf
                have hsm := congrArg ((c (.inr ⟨i, Finset.mem_insert_self i S⟩))⁻¹ • ·) hc'
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, ← neg_smul] at hsm
                exact hsm
              rw [hsum']
              refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sum_mem _ fun x _ => ?_) (Submodule.sum_mem _ fun x _ => ?_))
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl x, rfl⟩)
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr x, rfl⟩)
            exact hnot hspan
          have hc0 : ∑ x, c (.inl x) • Sum.elim wA wV x + ∑ x : S, c (.inr ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • wF x.1 = 0 := by
            rw [Fintype.sum_option] at hc
            simpa [e, e', h_none] using hc
          have hzero := (Fintype.linearIndependent_iff.mp hS_li)
            (Sum.elim (fun x => c (.inl x)) (fun x => c (.inr ⟨x.1, Finset.mem_insert_of_mem x.2⟩)))
            (by simpa [Fintype.sum_sum_type] using hc0)
          rcases s with s0 | ⟨s1, hs1⟩
          · exact hzero (.inl s0)
          · by_cases hsi : s1 = i
            · subst hsi; exact h_none
            · exact hzero (.inr ⟨s1, (Finset.mem_insert.mp hs1).resolve_left hsi⟩)
        have hlt := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS'_li⟩)
        have hc_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hi_not
        omega
      rw [← hvF_span] at hf
      refine Submodule.span_le.mpr ?_ hf
      rintro _ ⟨i, rfl⟩
      exact hf_F i
  have hS_card : d_A + d_V + S.card = n := by
    have h1 := finrank_span_eq_card hS_li
    rw [hS_full, finrank_top, Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  let sEquiv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let C_bas : Matrix (Fin n) (Fin n) ℤ := fun i k =>
    if hkA : k.val < d_A then v_A ⟨k.val, hkA⟩ i
    else if hkV : k.val < d_A + d_V then v_V ⟨k.val - d_A, by omega⟩ i
    else v_F (sEquiv ⟨k.val - (d_A + d_V), by omega⟩).1 i
  have hC_li : LinearIndependent ℚ (fun k i => (C_bas i k : ℚ)) := by
    let e : ((Fin d_A ⊕ Fin d_V) ⊕ S) ≃ Fin n :=
      { toFun := fun s => match s with
          | .inl (.inl a) => ⟨a.val, by omega⟩
          | .inl (.inr b) => ⟨d_A + b.val, by omega⟩
          | .inr c => ⟨d_A + d_V + (sEquiv.symm c).val, by omega⟩
        invFun := fun k =>
          if hkA : k.val < d_A then .inl (.inl ⟨k.val, hkA⟩)
          else if hkV : k.val < d_A + d_V then .inl (.inr ⟨k.val - d_A, by omega⟩)
          else .inr (sEquiv ⟨k.val - (d_A + d_V), by omega⟩)
        left_inv := fun s => by
          rcases s with (a | b) | c
          · simp [a.isLt]
          · simp [show ¬ (d_A + b.val < d_A) by omega, show d_A + b.val < d_A + d_V by omega]
          · have h1 : ¬ (d_A + d_V + (sEquiv.symm c).val < d_A) := by omega
            have h2 : ¬ (d_A + d_V + (sEquiv.symm c).val < d_A + d_V) := by omega
            simp [h1, h2]
        right_inv := fun k => by
          by_cases hkA : k.val < d_A
          · simp [hkA]
          · by_cases hkV : k.val < d_A + d_V
            · simp only [dif_neg hkA, dif_pos hkV]; ext; simp only [Fin.val_mk]; omega
            · simp only [dif_neg hkA, dif_neg hkV]
              ext; simp only [Fin.val_mk, Equiv.symm_apply_apply]; omega }
    have hmatch : (fun k i => (C_bas i k : ℚ)) ∘ e = Sum.elim (Sum.elim wA wV) (fun i : S => wF i.1) := by
      funext s i
      rcases s with (a | b) | c
      · simp [e, C_bas, a.isLt, wA]
      · simp [e, C_bas, show ¬ (d_A + b.val < d_A) by omega, show d_A + b.val < d_A + d_V by omega, wV]
      · have h1 : ¬ (d_A + d_V + (sEquiv.symm c).val < d_A) := by omega
        have h2 : ¬ (d_A + d_V + (sEquiv.symm c).val < d_A + d_V) := by omega
        simp [e, C_bas, h1, h2, wF]
    exact (linearIndependent_equiv e).mp (hmatch ▸ hS_li)
  have hC_det_ne : C_bas.det ≠ 0 := by
    intro h0
    have hdetQ : (C_bas.map (Int.castRingHom ℚ)).det = 0 := by
      have hm : (C_bas.map (Int.castRingHom ℚ)).det = (C_bas.det : ℚ) :=
        (RingHom.map_det (Int.castRingHom ℚ) C_bas).symm
      rw [hm, h0, Int.cast_zero]
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    apply hw0
    refine funext ((Fintype.linearIndependent_iff.mp hC_li) w ?_)
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw i
  let c_C : ℕ := C_bas.det.natAbs
  have hc_pos : 0 < c_C := Int.natAbs_pos.mpr hC_det_ne
  let sgn : ℤ := if 0 < C_bas.det then 1 else -1
  let C_inv : Matrix (Fin n) (Fin n) ℤ := sgn • C_bas.adjugate
  have hmul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [C_inv, c_C, sgn]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h.le]
    · have hle : C_bas.det < 0 := lt_of_le_of_ne (not_lt.mp h) hC_det_ne
      rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hle.le]
  have hbd_C : ∀ i j, (C_bas i j).natAbs ≤ 2 ^ B := by
    intro i j
    dsimp only [C_bas]
    split_ifs
    · exact hbdA _ _
    · exact hbdV _ _
    · exact hbdF _ _
  have hfac_le_pow : ∀ k : ℕ, k.factorial ≤ k ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.factorial_succ]
      have hle : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
      calc (k + 1) * k.factorial ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left (k + 1) ihk
        _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 1) hle
        _ = (k + 1) ^ (k + 1) := by rw [pow_succ']
  have hdet_bd : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ),
      (∀ i j, (M i j).natAbs ≤ 2 ^ B) → M.det.natAbs ≤ 2 ^ (m * (m + B)) := by
    intro m M hM
    rw [Matrix.det_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i).natAbs
        ≤ ∑ _σ : Equiv.Perm (Fin m), (2 ^ B) ^ m := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hsign : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i).natAbs =
                ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, M (σ i) i).natAbs := rfl
            rw [hsmul, Int.natAbs_mul, hsign, one_mul, Int.natAbs_prod]
            calc
              ∏ i : Fin m, (M (σ i) i).natAbs
                ≤ ∏ _i : Fin m, 2 ^ B := Finset.prod_le_prod' fun i _ => hM _ _
              _ = (2 ^ B) ^ m := by simp
      _ = m.factorial * (2 ^ B) ^ m := by simp [Fintype.card_perm]
      _ ≤ 2 ^ (m * m) * 2 ^ (m * B) := by
            refine Nat.mul_le_mul ?_ (by rw [← pow_mul, mul_comm])
            calc m.factorial ≤ m ^ m := hfac_le_pow m
              _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
              _ = 2 ^ (m * m) := by rw [← pow_mul]
      _ = 2 ^ (m * (m + B)) := by rw [← pow_add, mul_add]
  have hc_bd : c_C ≤ 2 ^ (n * (n + B) + 1) :=
    (hdet_bd C_bas hbd_C).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hCinv_bd : ∀ i j, (C_inv i j).natAbs ≤ 2 ^ (n * (n + B) + 1) := by
    intro i j
    dsimp only [C_inv]
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul]
    have hsgn : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> rfl
    rw [hsgn, one_mul, Matrix.adjugate_apply]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hdet_cof : (C_bas.updateRow j (Pi.single i (1 : ℤ))).det.natAbs ≤ 2 ^ ((m + 1) * (m + 1 + B)) := by
        rw [Matrix.det_apply]
        refine (Int.natAbs_sum_le _ _).trans ?_
        have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign σ • ∏ a : Fin (m + 1), (C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs ≤
              (2 ^ B) ^ m := by
          intro σ
          have hsign : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have hsmul : (Equiv.Perm.sign σ • ∏ a : Fin (m + 1), (C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs =
              ((Equiv.Perm.sign σ : ℤ) * ∏ a : Fin (m + 1), (C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs := rfl
          rw [hsmul, Int.natAbs_mul, hsign, one_mul, Int.natAbs_prod]
          let a0 := σ.symm j
          have ha0 : σ a0 = j := σ.apply_symm_apply j
          have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1)))
            (fun a => ((C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs)
            (Finset.mem_univ a0)
          rw [← hprod]
          have ha0_le : ((C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a0) a0).natAbs ≤ 1 := by
            rw [ha0, Matrix.updateRow_self, Pi.single_apply]
            split_ifs <;> simp
          have hrest : ∏ a ∈ Finset.univ.erase a0, ((C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs ≤ (2 ^ B) ^ m := by
            calc ∏ a ∈ Finset.univ.erase a0, ((C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs
                ≤ ∏ _a ∈ Finset.univ.erase a0, 2 ^ B := by
                  refine Finset.prod_le_prod' fun a ha => ?_
                  have hne : σ a ≠ j := fun heq =>
                    (Finset.mem_erase.mp ha).1 (σ.injective (heq.trans ha0.symm))
                  rw [Matrix.updateRow_ne hne]
                  exact hbd_C (σ a) a
              _ = (2 ^ B) ^ m := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_fin]
                  simp
          calc ((C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a0) a0).natAbs *
                ∏ a ∈ Finset.univ.erase a0, ((C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs
              ≤ 1 * (2 ^ B) ^ m := Nat.mul_le_mul ha0_le hrest
            _ = (2 ^ B) ^ m := one_mul _
        calc ∑ σ : Equiv.Perm (Fin (m + 1)),
              (Equiv.Perm.sign σ • ∏ a : Fin (m + 1), (C_bas.updateRow j (Pi.single i (1 : ℤ))) (σ a) a).natAbs
            ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), (2 ^ B) ^ m := Finset.sum_le_sum fun σ _ => hterm σ
          _ = (m + 1).factorial * (2 ^ B) ^ m := by simp [Fintype.card_perm]
          _ ≤ 2 ^ ((m + 1) * (m + 1)) * 2 ^ (m * B) := by
              refine Nat.mul_le_mul ?_ (by rw [← pow_mul, mul_comm])
              calc (m + 1).factorial ≤ (m + 1) ^ (m + 1) := hfac_le_pow (m + 1)
                _ ≤ (2 ^ (m + 1)) ^ (m + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le (m + 1)
                _ = 2 ^ ((m + 1) * (m + 1)) := by rw [← pow_mul]
          _ = 2 ^ ((m + 1) * (m + 1) + m * B) := by rw [← pow_add]
          _ ≤ 2 ^ ((m + 1) * (m + 1 + B)) := by
              apply Nat.pow_le_pow_right (by decide)
              nlinarith
      exact hdet_cof.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  refine ⟨hd_le, C_bas, C_inv, c_C, hc_pos, hmul, ?_, ?_, ?_, hbd_C, hc_bd, hCinv_bd⟩
  · intro k hk
    ext i
    simp [C_bas, hk]
  · intro k hk1 hk2
    ext i
    have hnot : ¬ k.val < d_A := by omega
    simp [C_bas, hnot, hk2]
  · intro k hk
    by_cases hkV : k.val < d_A + d_V
    · have hnot : ¬ k.val < d_A := by omega
      have hcol : (fun i => (C_bas i k : ℚ)) = fun i => (v_V ⟨k.val - d_A, by omega⟩ i : ℚ) := by
        ext i; simp [C_bas, hnot, hkV]
      rw [hcol]
      exact hVF (hvV_mem _)
    · have hnotA : ¬ k.val < d_A := by omega
      have hcol : (fun i => (C_bas i k : ℚ)) = fun i => (v_F (sEquiv ⟨k.val - (d_A + d_V), by omega⟩).1 i : ℚ) := by
        ext i; simp [C_bas, hnotA, hkV]
      rw [hcol]
      exact hvF_mem _

/-- If an integer polynomial `ψ` annihilates `t ↦ g_row ⬝ᵥ T_Q^t v₀` (i.e. `∀ t, g_row ⬝ᵥ T_Q^t (ψ(T_Q) v₀) = 0`),
then every nonzero complex Jordan coefficient `rowCoeff ... μ l v₀ ≠ 0` (`l < n`) satisfies
`(X - C μ) ^ (l + 1) ∣ ψ.map ℂ`. -/
theorem rowCoeff_eq_zero_of_ann {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (g_row v₀ : QVec n)
    (ψ : ℤ[X]) (hψ : ∀ t : ℕ, g_row ⬝ᵥ (T_Q T ^ t) (Polynomial.aeval (T_Q T) (ψ.map (algebraMap ℤ ℚ)) v₀) = 0) :
    let fℂ := SLC.Spectral.realMatEnd (T.map Int.cast)
    let gℂ := SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ))
    let pℂ := fun z => SLC.Spectral.primaryPart fℂ z (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))
    ∀ (μ : ℂ) (l : ℕ), l < n →
      SLC.Spectral.rowCoeff fℂ gℂ pℂ μ l ≠ 0 →
      (Polynomial.X - Polynomial.C μ) ^ (l + 1) ∣ ψ.map (algebraMap ℤ ℂ) := by
  classical
  intro fℂ gℂ pℂ μ l hl hnz
  let vℂ : Fin n → ℂ := SLC.Spectral.realVec (fun i => (v₀ i : ℝ))
  let ψℂ : ℂ[X] := ψ.map (algebraMap ℤ ℂ)
  let wℂ : Fin n → ℂ := Polynomial.aeval fℂ ψℂ vℂ
  have hwℂ_eq : wℂ = fun i => ((Polynomial.aeval (T_Q T) (ψ.map (algebraMap ℤ ℚ)) v₀ i : ℚ) : ℂ) := by
    have hpow : ∀ k, ((fℂ ^ k) vℂ) = fun i => (((T_Q T ^ k) v₀ i : ℚ) : ℂ) := by
      intro k
      induction k with
      | zero => ext i; simp [vℂ, SLC.Spectral.realVec]
      | succ k ih =>
        ext i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
        change (∑ j, (T i j : ℂ) * (((T_Q T ^ k) v₀ j : ℚ) : ℂ)) =
          ((((∑ j, (T i j : ℚ) * (T_Q T ^ k) v₀ j : ℚ)) : ℂ))
        simp [fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hdeg_ψ : ψℂ.natDegree = (ψ.map (algebraMap ℤ ℚ)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
        Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    ext i
    simp only [wℂ, ψℂ, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      Module.End.one_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
    rw [hdeg_ψ, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun (hpow k) i
    change ψℂ.coeff k * ((fℂ ^ k) vℂ i) = (((ψ.map (algebraMap ℤ ℚ)).coeff k * (T_Q T ^ k) v₀ i : ℚ) : ℂ)
    rw [hk, Polynomial.coeff_map, Polynomial.coeff_map]
    change (ψ.coeff k : ℂ) * (((T_Q T ^ k) v₀ i : ℚ) : ℂ) = (((ψ.coeff k : ℚ) * (T_Q T ^ k) v₀ i : ℚ) : ℂ)
    rw [Rat.cast_mul, Rat.cast_intCast]
  have hw_zero_t : ∀ t : ℕ, gℂ ((fℂ ^ t) wℂ) = 0 := by
    intro t
    have hpow_w : ∀ k, ((fℂ ^ k) wℂ) = fun i =>
        (((T_Q T ^ k) (Polynomial.aeval (T_Q T) (ψ.map (algebraMap ℤ ℚ)) v₀) i : ℚ) : ℂ) := by
      intro k
      induction k with
      | zero => simpa using hwℂ_eq
      | succ k ih =>
        ext i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
        change (∑ j, (T i j : ℂ) * (((T_Q T ^ k) _ j : ℚ) : ℂ)) =
          ((((∑ j, (T i j : ℚ) * (T_Q T ^ k) _ j : ℚ)) : ℂ))
        simp [fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [hpow_w t]
    have hdot := congrArg (Rat.cast : ℚ → ℂ) (hψ t)
    simpa [gℂ, SLC.Spectral.realRowLinear, dotProduct] using hdot
  have hprim_ψ : ∀ z : ℂ, SLC.Spectral.primaryPart fℂ z wℂ = Polynomial.aeval fℂ ψℂ (pℂ z) := by
    have hsum : wℂ = ∑ z ∈ SLC.Spectral.primarySupport fℂ vℂ, Polynomial.aeval fℂ ψℂ (pℂ z) := by
      dsimp only [wℂ]
      conv_lhs => rw [← SLC.Spectral.sum_primaryPart fℂ vℂ, map_sum]
    have hmem : ∀ z ∈ SLC.Spectral.primarySupport fℂ vℂ,
        Polynomial.aeval fℂ ψℂ (pℂ z) ∈ fℂ.maxGenEigenspace z := by
      intro z _
      have hcomm : Commute (SLC.Spectral.shift fℂ z ^ Module.finrank ℂ (Fin n → ℂ)) (Polynomial.aeval fℂ ψℂ) := by
        rw [show SLC.Spectral.shift fℂ z = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C z) by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], ← map_pow, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
      rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow, ← Module.End.mul_apply, hcomm.eq,
        Module.End.mul_apply, SLC.Spectral.primaryPart_shift_pow, map_zero]
    intro z
    have hsum2 : ∑ y ∈ SLC.Spectral.primarySupport fℂ wℂ ∪ SLC.Spectral.primarySupport fℂ vℂ,
        SLC.Spectral.primaryPart fℂ y wℂ =
        ∑ y ∈ SLC.Spectral.primarySupport fℂ wℂ ∪ SLC.Spectral.primarySupport fℂ vℂ,
          Polynomial.aeval fℂ ψℂ (pℂ y) := by
      have s1 : ∑ y ∈ SLC.Spectral.primarySupport fℂ wℂ ∪ SLC.Spectral.primarySupport fℂ vℂ,
          SLC.Spectral.primaryPart fℂ y wℂ = wℂ := by
        rw [← Finset.sum_subset Finset.subset_union_left, SLC.Spectral.sum_primaryPart]
        intro y _ hy
        exact SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hy
      have s2 : ∑ y ∈ SLC.Spectral.primarySupport fℂ wℂ ∪ SLC.Spectral.primarySupport fℂ vℂ,
          Polynomial.aeval fℂ ψℂ (pℂ y) = wℂ := by
        rw [← Finset.sum_subset Finset.subset_union_right, ← hsum]
        intro y _ hy
        rw [show pℂ y = 0 from SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hy, map_zero]
      rw [s1, s2]
    have hind := (iSupIndep_iff_finsetSum_eq_imp_eq fℂ.maxGenEigenspace).mp
      fℂ.independent_maxGenEigenspace
      (SLC.Spectral.primarySupport fℂ wℂ ∪ SLC.Spectral.primarySupport fℂ vℂ)
      (fun y => SLC.Spectral.primaryPart fℂ y wℂ)
      (fun y => Polynomial.aeval fℂ ψℂ (pℂ y))
      (fun y _ => ⟨SLC.Spectral.primaryPart_mem fℂ y wℂ, by
        by_cases hy : y ∈ SLC.Spectral.primarySupport fℂ vℂ
        · exact hmem y hy
        · rw [show pℂ y = 0 from SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hy, map_zero]
          exact Submodule.zero_mem _⟩)
      hsum2
    by_cases hz : z ∈ SLC.Spectral.primarySupport fℂ wℂ ∪ SLC.Spectral.primarySupport fℂ vℂ
    · exact hind z hz
    · have hz1 : z ∉ SLC.Spectral.primarySupport fℂ wℂ := fun h => hz (Finset.mem_union_left _ h)
      have hz2 : z ∉ SLC.Spectral.primarySupport fℂ vℂ := fun h => hz (Finset.mem_union_right _ h)
      rw [SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hz1,
        show pℂ z = 0 from SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hz2, map_zero]
  have h_aeval_zero : ∀ Q : ℂ[X], gℂ (Polynomial.aeval fℂ Q wℂ) = 0 := by
    intro Q
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      map_smul, smul_eq_mul, hw_zero_t t, mul_zero]
  have hrc_w_zero : ∀ (z : ℂ) (d : ℕ), SLC.Spectral.rowCoeff fℂ gℂ (fun y => SLC.Spectral.primaryPart fℂ y wℂ) z d = 0 := by
    intro z d
    let s := SLC.Spectral.primarySupport fℂ wℂ
    by_cases hz : z ∈ s
    · let P_other : ℂ[X] := ∏ y ∈ s.erase z, (Polynomial.X - Polynomial.C y) ^ n
      have hne_z : P_other.eval z ≠ 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
        have hy_ne : z ≠ y := (Finset.mem_erase.mp hy).1.symm
        simp [sub_ne_zero.mpr hy_ne]
      have hndvd : ¬ (Polynomial.X - Polynomial.C z ∣ P_other) := fun hdvd =>
        hne_z (Polynomial.dvd_iff_isRoot.mp hdvd)
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C z) ^ n) P_other :=
        ((Polynomial.irreducible_X_sub_C z).coprime_iff_not_dvd.mpr hndvd).pow_left
      obtain ⟨A_p, B_p, hAB⟩ := hcop
      have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
      have hshift_X : Polynomial.aeval fℂ (Polynomial.X - Polynomial.C z) = SLC.Spectral.shift fℂ z := by
        simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one]
      have hkill_z : (Polynomial.aeval fℂ ((Polynomial.X - Polynomial.C z) ^ n))
          (SLC.Spectral.primaryPart fℂ z wℂ) = 0 := by
        rw [map_pow, hshift_X, show SLC.Spectral.shift fℂ z ^ n =
          SLC.Spectral.shift fℂ z ^ Module.finrank ℂ (Fin n → ℂ) by rw [hfin]]
        exact SLC.Spectral.primaryPart_shift_pow fℂ z wℂ
      have hkill_other : ∀ y ∈ s.erase z,
          Polynomial.aeval fℂ P_other (SLC.Spectral.primaryPart fℂ y wℂ) = 0 := by
        intro y hy
        have hdvd_y : (Polynomial.X - Polynomial.C y) ^ n ∣ P_other :=
          Finset.dvd_prod_of_mem _ hy
        rcases hdvd_y with ⟨Q_y, hQy⟩
        have hcom : P_other = Q_y * (Polynomial.X - Polynomial.C y) ^ n := by rw [hQy, mul_comm]
        rw [hcom, map_mul, Module.End.mul_apply, map_pow, show Polynomial.aeval fℂ (Polynomial.X - Polynomial.C y) =
          SLC.Spectral.shift fℂ y by simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one],
          show SLC.Spectral.shift fℂ y ^ n =
            SLC.Spectral.shift fℂ y ^ Module.finrank ℂ (Fin n → ℂ) by rw [hfin],
          SLC.Spectral.primaryPart_shift_pow, map_zero]
      have hBP_eq : Polynomial.aeval fℂ (B_p * P_other) wℂ = SLC.Spectral.primaryPart fℂ z wℂ := by
        have hsum_w := (SLC.Spectral.sum_primaryPart fℂ wℂ).symm
        conv_lhs => rw [hsum_w, map_sum]
        rw [← Finset.add_sum_erase s _ hz, Finset.sum_eq_zero (fun y hy => by
          rw [map_mul, Module.End.mul_apply, hkill_other y hy, map_zero]), add_zero]
        have h1 := congrArg (fun g => g (SLC.Spectral.primaryPart fℂ z wℂ)) (congrArg (Polynomial.aeval fℂ) hAB)
        rw [map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hkill_z, map_zero, zero_add,
          map_one, Module.End.one_apply] at h1
        exact h1
      rw [SLC.Spectral.rowCoeff, ← hBP_eq, ← hshift_X, ← map_pow, ← Module.End.mul_apply, ← map_mul]
      exact h_aeval_zero _
    · rw [SLC.Spectral.rowCoeff, SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hz, map_zero, map_zero]
  by_contra hndvd
  let S_l : Finset ℕ := (Finset.range n).filter (fun d => SLC.Spectral.rowCoeff fℂ gℂ pℂ μ d ≠ 0)
  have hl_mem : l ∈ S_l := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hnz⟩
  let l_max := S_l.max' ⟨l, hl_mem⟩
  have hl_max_mem : l_max ∈ S_l := Finset.max'_mem S_l ⟨l, hl_mem⟩
  have hl_le : l ≤ l_max := Finset.le_max' S_l l hl_mem
  have hl_max_lt : l_max < n := Finset.mem_range.mp (Finset.mem_filter.mp hl_max_mem).1
  have hl_max_nz : SLC.Spectral.rowCoeff fℂ gℂ pℂ μ l_max ≠ 0 := (Finset.mem_filter.mp hl_max_mem).2
  have h_above_zero : ∀ d, l_max < d → SLC.Spectral.rowCoeff fℂ gℂ pℂ μ d = 0 := by
    intro d hd
    by_cases hdn : d < n
    · by_contra hd_nz
      have hd_mem : d ∈ S_l := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdn, hd_nz⟩
      exact absurd (Finset.le_max' S_l d hd_mem) (not_le_of_gt hd)
    · rw [SLC.Spectral.rowCoeff, Module.End.pow_map_zero_of_le (by rw [Module.finrank_fin_fun]; omega)
        (SLC.Spectral.primaryPart_shift_pow fℂ μ vℂ), map_zero]
  have hψ_ne : ψℂ ≠ 0 := fun h0 => hndvd (by change _ ∣ ψℂ; rw [h0]; exact dvd_zero _)
  let m := ψℂ.rootMultiplicity μ
  have hm_lt : m < l + 1 := by
    by_contra hm_ge
    apply hndvd
    exact (pow_dvd_pow _ (by omega : l + 1 ≤ m)).trans (Polynomial.pow_rootMultiplicity_dvd ψℂ μ)
  have hm_le : m ≤ l_max := by omega
  obtain ⟨R, hψ_fac, hR_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ψℂ hψ_ne μ
  have hR_eval : R.eval μ ≠ 0 := fun h0 => hR_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  obtain ⟨R1, hR_taylor⟩ : ∃ R1 : ℂ[X], R = Polynomial.C (R.eval μ) + (Polynomial.X - Polynomial.C μ) * R1 := by
    have hdvd : Polynomial.X - Polynomial.C μ ∣ R - Polynomial.C (R.eval μ) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    rcases hdvd with ⟨R1, hR1⟩
    exact ⟨R1, eq_add_of_sub_eq' hR1⟩
  have hshift_eq : (SLC.Spectral.shift fℂ μ ^ (l_max - m)) (Polynomial.aeval fℂ ψℂ (pℂ μ)) =
      R.eval μ • ((SLC.Spectral.shift fℂ μ ^ l_max) (pℂ μ)) +
      Polynomial.aeval fℂ (R1 * (Polynomial.X - Polynomial.C μ) ^ (l_max + 1)) (pℂ μ) := by
    have hs_aeval : SLC.Spectral.shift fℂ μ = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) := by
      simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one]
    have hml : (l_max - m) + m = l_max := Nat.sub_add_cancel hm_le
    have hpoly_eq : (Polynomial.X - Polynomial.C μ) ^ (l_max - m) * ψℂ =
        Polynomial.C (R.eval μ) * (Polynomial.X - Polynomial.C μ) ^ l_max +
        R1 * (Polynomial.X - Polynomial.C μ) ^ (l_max + 1) := by
      conv_lhs => rw [hψ_fac, hR_taylor, ← mul_assoc, ← pow_add, hml, mul_add, ← mul_assoc]
      rw [pow_succ]
      ring
    have hae := congrArg (fun p => Polynomial.aeval fℂ p (pℂ μ)) hpoly_eq
    rw [map_mul, Module.End.mul_apply, map_pow, ← hs_aeval] at hae
    rw [hae, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, map_pow, ← hs_aeval,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  have hR1_zero : gℂ (Polynomial.aeval fℂ (R1 * (Polynomial.X - Polynomial.C μ) ^ (l_max + 1)) (pℂ μ)) = 0 := by
    have hs_aeval : SLC.Spectral.shift fℂ μ = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) := by
      simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one]
    rw [map_mul, Module.End.mul_apply, map_pow, ← hs_aeval]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      map_smul, smul_eq_mul]
    have hcoeff_sum_0 : (Polynomial.X : ℂ[X]) ^ j = ((Polynomial.X - Polynomial.C μ) + Polynomial.C μ) ^ j := by simp
    have hbin : fℂ ^ j = ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℂ) • (μ ^ (j - i) • (SLC.Spectral.shift fℂ μ ^ i)) := by
      have hpoly_b := add_pow (Polynomial.X - Polynomial.C μ) (Polynomial.C μ) j
      rw [← hcoeff_sum_0] at hpoly_b
      have hae := congrArg (Polynomial.aeval fℂ) hpoly_b
      rw [map_pow, Polynomial.aeval_X, map_sum] at hae
      rw [hae]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, ← hs_aeval, _root_.smul_pow, one_pow]
      rw [show ((j.choose i : ℕ) : Module.End ℂ (Fin n → ℂ)) =
          (j.choose i : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)) from by
        rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul ℂ]]
      rw [Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, mul_one]
    have hg_fj : gℂ ((fℂ ^ j) ((SLC.Spectral.shift fℂ μ ^ (l_max + 1)) (pℂ μ))) = 0 := by
      rw [hbin, LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← Module.End.mul_apply, ← pow_add]
      have hab : SLC.Spectral.rowCoeff fℂ gℂ pℂ μ (i + (l_max + 1)) = 0 :=
        h_above_zero (i + (l_max + 1)) (by omega)
      change (j.choose i : ℂ) * (μ ^ (j - i) * SLC.Spectral.rowCoeff fℂ gℂ pℂ μ (i + (l_max + 1))) = 0
      rw [hab, mul_zero, mul_zero]
    rw [hg_fj, mul_zero]
  have hzero_lhs : gℂ ((SLC.Spectral.shift fℂ μ ^ (l_max - m)) (Polynomial.aeval fℂ ψℂ (pℂ μ))) = 0 := by
    rw [← hprim_ψ μ]
    exact hrc_w_zero μ (l_max - m)
  have hrhs_eq := congrArg gℂ hshift_eq
  rw [hzero_lhs, map_add, map_smul, smul_eq_mul, hR1_zero, add_zero] at hrhs_eq
  change 0 = R.eval μ * SLC.Spectral.rowCoeff fℂ gℂ pℂ μ l_max at hrhs_eq
  exact mul_ne_zero hR_eval hl_max_nz hrhs_eq.symm

private lemma mat_surj_ker_dim_one_rat {N : ℕ} (M_mat : Matrix (Fin N) (Fin (N + 1)) ℤ)
    (hli : LinearIndependent ℚ (fun k j => (M_mat k j : ℚ))) :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M_mat.map (Int.castRingHom ℚ)))) = 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (M_mat.map (Int.castRingHom ℚ)))
  rw [Module.finrank_fin_fun] at hrk
  have hsurj : LinearMap.range (Matrix.mulVecLin (M_mat.map (Int.castRingHom ℚ))) = ⊤ := by
    rw [eq_top_iff]; intro w _
    by_contra hnot
    let R_rng := LinearMap.range (Matrix.mulVecLin (M_mat.map (Int.castRingHom ℚ)))
    have hlt : R_rng < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hnot (by change w ∈ R_rng; rw [h]; exact Submodule.mem_top)
    have hQ_pos : 0 < Module.finrank ℚ ((Fin N → ℚ) ⧸ R_rng) := by
      have hs := R_rng.finrank_quotient_add_finrank
      have hf := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_top] at hf
      omega
    let bQ := Module.finBasis ℚ ((Fin N → ℚ) ⧸ R_rng)
    let φ := (bQ.coord ⟨0, hQ_pos⟩).comp R_rng.mkQ
    have hφ_ne : φ ≠ 0 := fun h0 => by
      have h1 := congrArg (· (Quotient.out (bQ ⟨0, hQ_pos⟩))) h0
      simp [φ, Quotient.out_eq] at h1
    have hφ_ker : ∀ v, φ (Matrix.mulVecLin (M_mat.map (Int.castRingHom ℚ)) v) = 0 := fun v => by
      change bQ.coord ⟨0, hQ_pos⟩ (R_rng.mkQ _) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R_rng).mpr ⟨v, rfl⟩, map_zero]
    let u : Fin N → ℚ := fun k => φ (Pi.single k 1)
    have hu_ne : u ≠ 0 := fun h0 => hφ_ne (LinearMap.ext fun y => by
      have hy : y = ∑ k, y k • Pi.single k (1 : ℚ) := by ext a; simp [Finset.sum_apply, Pi.single_apply]
      have h0k : ∀ k, φ (Pi.single k 1) = 0 := fun k => congrFun h0 k
      rw [hy, map_sum, LinearMap.zero_apply]
      simp only [map_smul, h0k, smul_zero, Finset.sum_const_zero])
    have hu_sum : ∑ k : Fin N, u k • (fun j => (M_mat k j : ℚ)) = 0 := by
      ext j
      have h1 := hφ_ker (Pi.single j 1)
      have hcol : Matrix.mulVecLin (M_mat.map (Int.castRingHom ℚ)) (Pi.single j 1) =
          ∑ k : Fin N, (M_mat k j : ℚ) • Pi.single k (1 : ℚ) := by
        ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, map_sum] at h1
      have h1' : ∑ k : Fin N, (M_mat k j : ℚ) * φ (Pi.single k 1) = 0 := by
        simpa only [map_smul, smul_eq_mul] using h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa only [u, mul_comm] using h1'
    exact hu_ne (funext ((Fintype.linearIndependent_iff.mp hli) u hu_sum))
  rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrk
  omega

private lemma mat_surj_ker_dim_one_real {N : ℕ} (R_mat : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (hli : LinearIndependent ℝ R_mat) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin R_mat)) = 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin R_mat)
  rw [Module.finrank_fin_fun] at hrk
  have hsurj : LinearMap.range (Matrix.mulVecLin R_mat) = ⊤ := by
    rw [eq_top_iff]; intro w _
    by_contra hnot
    let R_rng := LinearMap.range (Matrix.mulVecLin R_mat)
    have hlt : R_rng < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hnot (by change w ∈ R_rng; rw [h]; exact Submodule.mem_top)
    have hQ_pos : 0 < Module.finrank ℝ ((Fin N → ℝ) ⧸ R_rng) := by
      have hs := R_rng.finrank_quotient_add_finrank
      have hf := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_top] at hf
      omega
    let bQ := Module.finBasis ℝ ((Fin N → ℝ) ⧸ R_rng)
    let φ := (bQ.coord ⟨0, hQ_pos⟩).comp R_rng.mkQ
    have hφ_ne : φ ≠ 0 := fun h0 => by
      have h1 := congrArg (· (Quotient.out (bQ ⟨0, hQ_pos⟩))) h0
      simp [φ, Quotient.out_eq] at h1
    have hφ_ker : ∀ v, φ (Matrix.mulVecLin R_mat v) = 0 := fun v => by
      change bQ.coord ⟨0, hQ_pos⟩ (R_rng.mkQ _) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R_rng).mpr ⟨v, rfl⟩, map_zero]
    let u : Fin N → ℝ := fun k => φ (Pi.single k 1)
    have hu_ne : u ≠ 0 := fun h0 => hφ_ne (LinearMap.ext fun y => by
      have hy : y = ∑ k, y k • Pi.single k (1 : ℝ) := by ext a; simp [Finset.sum_apply, Pi.single_apply]
      have h0k : ∀ k, φ (Pi.single k 1) = 0 := fun k => congrFun h0 k
      rw [hy, map_sum, LinearMap.zero_apply]
      simp only [map_smul, h0k, smul_zero, Finset.sum_const_zero])
    have hu_sum : ∑ k : Fin N, u k • R_mat k = 0 := by
      ext j
      have h1 := hφ_ker (Pi.single j 1)
      have hcol : Matrix.mulVecLin R_mat (Pi.single j 1) =
          ∑ k : Fin N, R_mat k j • Pi.single k (1 : ℝ) := by
        ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, map_sum] at h1
      have h1' : ∑ k : Fin N, R_mat k j * φ (Pi.single k 1) = 0 := by
        simpa only [map_smul, smul_eq_mul] using h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa only [u, mul_comm] using h1'
    exact hu_ne (funext ((Fintype.linearIndependent_iff.mp hli) u hu_sum))
  rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrk
  omega

private def polyH {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (sgn : Fin N → ℤ) : Matrix (Fin (M + N + 1)) (Fin (N + 1)) ℤ := fun i j =>
  if hiM : i.val < M then
    if hjN : j.val < N then A ⟨i.val, hiM⟩ ⟨j.val, hjN⟩ else -b ⟨i.val, hiM⟩
  else if hiN : i.val < M + N then
    if j.val = i.val - M then sgn ⟨i.val - M, by omega⟩ else 0
  else if j.val = N then 1 else 0

set_option maxHeartbeats 600000 in
/-- Small integer solution for an integer polyhedron `{ y : Fin N → ℤ | ∀ i, b i ≤ (A *ᵥ y) i }`:
any feasible integer polyhedron with entries bounded by `2 ^ B` contains an integer solution `y`
bounded by `2 ^ (kerBasisWidthPoly.eval (N + (N + 1) + B) + (N + 1))`. -/
theorem int_polyhedron_small_sol {M N B : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ B) (hb : ∀ i, (b i).natAbs ≤ 2 ^ B)
    (x : Fin N → ℤ) (hx : ∀ i, b i ≤ ∑ j, A i j * x j) :
    ∃ y : Fin N → ℤ,
      (∀ j, (y j).natAbs ≤ 2 ^ (kerBasisWidthPoly.eval (N + (N + 1) + B) + (N + 1))) ∧
      (∀ i, b i ≤ ∑ j, A i j * y j) := by
  classical
  let sgn : Fin N → ℤ := fun j => if 0 ≤ x j then 1 else -1
  let M_tot := M + N + 1
  let H : Matrix (Fin M_tot) (Fin (N + 1)) ℤ := polyH A b sgn
  have hH_bd : ∀ i j, (H i j).natAbs ≤ 2 ^ B := by
    intro i j
    dsimp only [H, polyH]
    split_ifs with hiM hjN hiN hj1 hj2
    · exact hA _ _
    · rw [Int.natAbs_neg]; exact hb _
    · dsimp only [sgn]; split_ifs <;> exact Nat.one_le_pow _ _ (by decide)
    · simp
    · exact Nat.one_le_pow _ _ (by decide)
    · simp
  let HR : Matrix (Fin M_tot) (Fin (N + 1)) ℝ := H.map Int.cast
  have hHR_inj : ∀ z : Fin (N + 1) → ℝ, HR *ᵥ z = 0 → z = 0 := by
    intro z hz
    ext j
    by_cases hj : j.val < N
    · have hrow := congrFun hz ⟨M + j.val, by omega⟩
      simp only [Matrix.mulVec, dotProduct, HR, Matrix.map_apply, Pi.zero_apply] at hrow
      have hsingle : ∑ k : Fin (N + 1), (H ⟨M + j.val, by omega⟩ k : ℝ) * z k =
          (sgn ⟨j.val, hj⟩ : ℝ) * z j := by
        rw [Finset.sum_eq_single j
          (fun k _ hk => by
            have hnot : ¬ (M + j.val < M) := by omega
            have hlt : M + j.val < M + N := by omega
            have hne : k.val ≠ (⟨M + j.val, by omega⟩ : Fin M_tot).val - M := by
              intro heq; apply hk; ext; dsimp at heq; omega
            dsimp only [H, polyH]
            rw [dif_neg hnot, dif_pos hlt, if_neg hne]
            simp)
          (fun hm => absurd (Finset.mem_univ j) hm)]
        have hnot : ¬ (M + j.val < M) := by omega
        have hlt : M + j.val < M + N := by omega
        dsimp only [H, polyH]
        rw [dif_neg hnot, dif_pos hlt]
        have hval : (⟨M + j.val, by omega⟩ : Fin M_tot).val - M = j.val := by dsimp; omega
        rw [if_pos hval.symm]
        have hidx : (⟨(⟨M + j.val, by omega⟩ : Fin M_tot).val - M, by omega⟩ : Fin N) = ⟨j.val, hj⟩ :=
          Fin.ext hval
        rw [hidx]
      rw [hsingle, mul_eq_zero] at hrow
      rcases hrow with hs0 | hz0
      · dsimp only [sgn] at hs0
        split_ifs at hs0 <;> norm_num at hs0
      · exact hz0
    · have hjN : j.val = N := by omega
      have hrow := congrFun hz ⟨M + N, by omega⟩
      simp only [Matrix.mulVec, dotProduct, HR, Matrix.map_apply, Pi.zero_apply] at hrow
      have hsingle : ∑ k : Fin (N + 1), (H ⟨M + N, by omega⟩ k : ℝ) * z k = z j := by
        rw [Finset.sum_eq_single j]
        · have hnot1 : ¬ (M + N < M) := by omega
          have hnot2 : ¬ (M + N < M + N) := by omega
          simp [H, polyH, hnot1, hnot2, hjN]
        · intro k _ hk
          have hnot1 : ¬ (M + N < M) := by omega
          have hnot2 : ¬ (M + N < M + N) := by omega
          have hne : k.val ≠ N := fun heq => hk (Fin.ext (by omega))
          simp [H, polyH, hnot1, hnot2, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rwa [hsingle] at hrow
  let InCone (z : Fin (N + 1) → ℝ) : Prop := ∀ i : Fin M_tot, 0 ≤ (HR *ᵥ z) i
  let TightSet (z : Fin (N + 1) → ℝ) : Finset (Fin M_tot) :=
    Finset.univ.filter (fun i => (HR *ᵥ z) i = 0)
  let PosSet (z : Fin (N + 1) → ℝ) : Finset (Fin M_tot) :=
    Finset.univ.filter (fun i => 0 < (HR *ᵥ z) i)
  let IsExtreme (e : Fin (N + 1) → ℝ) : Prop :=
    InCone e ∧ e ≠ 0 ∧
    N ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : TightSet e => HR i.1)))
  -- Any nonzero `z ∈ InCone` decomposes as a nonnegative finite combination of extreme rays
  have hdecomp : ∀ (m : ℕ) (z : Fin (N + 1) → ℝ),
      (PosSet z).card ≤ m → InCone z → z ≠ 0 →
      ∃ (L : List (ℝ × (Fin (N + 1) → ℝ))),
        (∀ p ∈ L, 0 < p.1 ∧ IsExtreme p.2) ∧
        z = (L.map (fun p => p.1 • p.2)).sum := by
    intro m
    induction m with
    | zero =>
      intro z hm_le hz_cone hz_ne
      exfalso
      have hpos0 : PosSet z = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm_le)
      have hz0 : HR *ᵥ z = 0 := by
        ext i
        have hge := hz_cone i
        have hnot : i ∉ PosSet z := hpos0 ▸ Finset.notMem_empty i
        rw [Finset.mem_filter] at hnot
        have hle : (HR *ᵥ z) i ≤ 0 := by
          by_contra hlt
          exact hnot ⟨Finset.mem_univ i, not_le.mp hlt⟩
        exact le_antisymm hle hge
      exact hz_ne (hHR_inj z hz0)
    | succ m ih =>
      intro z hm_le hz_cone hz_ne
      by_cases hex : N ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : TightSet z => HR i.1)))
      · exact ⟨[(1, z)], fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨zero_lt_one, hz_cone, hz_ne, hex⟩, by simp⟩
      · have hfr_lt : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : TightSet z => HR i.1))) < N :=
          not_le.mp hex
        let kerT := LinearMap.ker (Matrix.mulVecLin (fun i : TightSet z => HR i.1))
        have hz_kerT : z ∈ kerT := by
          rw [LinearMap.mem_ker]
          ext i
          exact (Finset.mem_filter.mp i.2).2
        have hker_ge2 : 2 ≤ Module.finrank ℝ kerT := by
          let ev : (Fin (N + 1) → ℝ) →ₗ[ℝ]
              (Module.Dual ℝ (Submodule.span ℝ (Set.range (fun i : TightSet z => HR i.1)))) :=
            { toFun := fun v =>
                { toFun := fun u => u.1 ⬝ᵥ v
                  map_add' := fun u₁ u₂ => by simp [add_dotProduct]
                  map_smul' := fun c u => by simp [smul_dotProduct] }
              map_add' := fun v₁ v₂ => by ext u; simp [dotProduct_add]
              map_smul' := fun c v => by ext u; simp [dotProduct_smul] }
          have hker_eq : LinearMap.ker ev ≤ kerT := by
            intro v hv
            rw [LinearMap.mem_ker] at hv ⊢
            ext i
            have h1 := congrFun (congrArg DFunLike.coe hv)
              ⟨HR i.1, Submodule.subset_span ⟨i, rfl⟩⟩
            simpa [ev, Matrix.mulVecLin_apply, Matrix.mulVec] using h1
          have hfr1 := LinearMap.finrank_range_add_finrank_ker ev
          rw [Module.finrank_fin_fun] at hfr1
          have hfr_ker : Module.finrank ℝ (LinearMap.ker ev) ≤ Module.finrank ℝ kerT :=
            Submodule.finrank_mono hker_eq
          have hfr_rng : Module.finrank ℝ (LinearMap.range ev) ≤
              Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : TightSet z => HR i.1))) := by
            have hdu := Submodule.finrank_le (LinearMap.range ev)
            rwa [Subspace.dual_finrank_eq] at hdu
          omega
        have hnot_sub : ¬ (kerT ≤ Submodule.span ℝ {z}) := by
          intro hle
          have h1 := Submodule.finrank_mono hle
          have h2 : Module.finrank ℝ (Submodule.span ℝ {z}) ≤ 1 := finrank_span_singleton hz_ne |>.le
          omega
        obtain ⟨w, hw_ker, hw_not⟩ := SetLike.not_le_iff_exists.mp hnot_sub
        have hS_ne : (PosSet z).Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          have hz0 : HR *ᵥ z = 0 := by
            ext i
            have hge := hz_cone i
            have hnot : i ∉ PosSet z := h0 ▸ Finset.notMem_empty i
            rw [Finset.mem_filter] at hnot
            exact le_antisymm (by by_contra hlt; exact hnot ⟨Finset.mem_univ i, not_le.mp hlt⟩) hge
          exact hz_ne (hHR_inj z hz0)
        let ratios : Finset ℝ := (PosSet z).image (fun i => (HR *ᵥ w) i / (HR *ᵥ z) i)
        have hrat_ne : ratios.Nonempty := hS_ne.image _
        let r_min := ratios.min' hrat_ne
        let r_max := ratios.max' hrat_ne
        have hmin_lt_max : r_min < r_max := by
          by_contra hle
          have hle' : r_max ≤ r_min := not_lt.mp hle
          have hge' : r_min ≤ r_max := Finset.min'_le _ _ (Finset.max'_mem _ _)
          have heq : r_min = r_max := le_antisymm hge' hle'
          have hall_eq : ∀ i ∈ PosSet z, (HR *ᵥ w) i = r_min * (HR *ᵥ z) i := by
            intro i hi
            have hmem : (HR *ᵥ w) i / (HR *ᵥ z) i ∈ ratios := Finset.mem_image_of_mem _ hi
            have h1 : r_min ≤ (HR *ᵥ w) i / (HR *ᵥ z) i := Finset.min'_le _ _ hmem
            have h2 : (HR *ᵥ w) i / (HR *ᵥ z) i ≤ r_max := Finset.le_max' _ _ hmem
            have heq_i : (HR *ᵥ w) i / (HR *ᵥ z) i = r_min := by linarith
            have hz_pos : (HR *ᵥ z) i ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi).2
            exact (div_eq_iff hz_pos).mp heq_i
          have hw_eq : HR *ᵥ (w - r_min • z) = 0 := by
            ext i
            simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply]
            by_cases hi : i ∈ PosSet z
            · rw [hall_eq i hi, sub_self]
            · have hi_T : i ∈ TightSet z := by
                rw [Finset.mem_filter] at hi ⊢
                refine ⟨Finset.mem_univ i, le_antisymm ?_ (hz_cone i)⟩
                by_contra hlt; exact hi ⟨Finset.mem_univ i, not_le.mp hlt⟩
              have hwi : (HR *ᵥ w) i = 0 := congrFun ((LinearMap.mem_ker.mp hw_ker)) ⟨i, hi_T⟩
              have hzi : (HR *ᵥ z) i = 0 := (Finset.mem_filter.mp hi_T).2
              rw [hwi, hzi, mul_zero, sub_zero]
          have hsub0 := hHR_inj _ hw_eq
          have hw_span : w ∈ Submodule.span ℝ {z} := by
            rw [Submodule.mem_span_singleton]
            exact ⟨r_min, (sub_eq_zero.mp hsub0).symm⟩
          exact hw_not hw_span
        let α := (r_min + r_max) / 2
        let w' := w - α • z
        have hw'_T : ∀ i ∈ TightSet z, (HR *ᵥ w') i = 0 := by
          intro i hi
          have hwi : (HR *ᵥ w) i = 0 := congrFun ((LinearMap.mem_ker.mp hw_ker)) ⟨i, hi⟩
          have hzi : (HR *ᵥ z) i = 0 := (Finset.mem_filter.mp hi).2
          simp [w', Matrix.mulVec_sub, Matrix.mulVec_smul, hwi, hzi]
        obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hrat_ne)
        obtain ⟨i_max, hi_max_mem, hi_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ratios hrat_ne)
        have hi_min_pos : 0 < (HR *ᵥ z) i_min := (Finset.mem_filter.mp hi_min_mem).2
        have hi_max_pos : 0 < (HR *ᵥ z) i_max := (Finset.mem_filter.mp hi_max_mem).2
        have hw'_min : (HR *ᵥ w') i_min < 0 := by
          have h1 : (HR *ᵥ w) i_min = r_min * (HR *ᵥ z) i_min := (div_eq_iff hi_min_pos.ne').mp hi_min_eq
          simp only [w', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1, ← sub_mul]
          exact mul_neg_of_neg_of_pos (by dsimp [α]; linarith) hi_min_pos
        have hw'_max : 0 < (HR *ᵥ w') i_max := by
          have h1 : (HR *ᵥ w) i_max = r_max * (HR *ᵥ z) i_max := (div_eq_iff hi_max_pos.ne').mp hi_max_eq
          simp only [w', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1, ← sub_mul]
          exact mul_pos (by dsimp [α]; linarith) hi_max_pos
        let S_pos := (PosSet z).filter (fun i => 0 < (HR *ᵥ w') i)
        let S_neg := (PosSet z).filter (fun i => (HR *ᵥ w') i < 0)
        have hSp_ne : S_pos.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_max_mem, hw'_max⟩⟩
        have hSn_ne : S_neg.Nonempty := ⟨i_min, Finset.mem_filter.mpr ⟨hi_min_mem, hw'_min⟩⟩
        let t1_set := S_pos.image (fun i => (HR *ᵥ z) i / (HR *ᵥ w') i)
        let t2_set := S_neg.image (fun i => (HR *ᵥ z) i / (-(HR *ᵥ w') i))
        let t1 := t1_set.min' (hSp_ne.image _)
        let t2 := t2_set.min' (hSn_ne.image _)
        obtain ⟨i1, hi1_mem, hi1_eq⟩ := Finset.mem_image.mp (Finset.min'_mem t1_set (hSp_ne.image _))
        obtain ⟨i2, hi2_mem, hi2_eq⟩ := Finset.mem_image.mp (Finset.min'_mem t2_set (hSn_ne.image _))
        have hi1_S : i1 ∈ PosSet z := (Finset.mem_filter.mp hi1_mem).1
        have hi1_w : 0 < (HR *ᵥ w') i1 := (Finset.mem_filter.mp hi1_mem).2
        have hi1_z : 0 < (HR *ᵥ z) i1 := (Finset.mem_filter.mp hi1_S).2
        have ht1_pos : 0 < t1 := by rw [show t1 = (HR *ᵥ z) i1 / (HR *ᵥ w') i1 from hi1_eq.symm]; exact div_pos hi1_z hi1_w
        have hi2_S : i2 ∈ PosSet z := (Finset.mem_filter.mp hi2_mem).1
        have hi2_w : (HR *ᵥ w') i2 < 0 := (Finset.mem_filter.mp hi2_mem).2
        have hi2_z : 0 < (HR *ᵥ z) i2 := (Finset.mem_filter.mp hi2_S).2
        have ht2_pos : 0 < t2 := by rw [show t2 = (HR *ᵥ z) i2 / (-(HR *ᵥ w') i2) from hi2_eq.symm]; exact div_pos hi2_z (neg_pos.mpr hi2_w)
        let z1 := z - t1 • w'
        let z2 := z + t2 • w'
        have hz1_cone : InCone z1 := by
          intro i
          simp only [z1, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hiS : i ∈ PosSet z
          · have hzi : 0 < (HR *ᵥ z) i := (Finset.mem_filter.mp hiS).2
            by_cases hwi : 0 < (HR *ᵥ w') i
            · have hmem : i ∈ S_pos := Finset.mem_filter.mpr ⟨hiS, hwi⟩
              have ht1_le : t1 ≤ (HR *ᵥ z) i / (HR *ᵥ w') i :=
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
              have hmul_le : t1 * (HR *ᵥ w') i ≤ (HR *ᵥ z) i := (le_div_iff₀ hwi).mp ht1_le
              linarith
            · have hwi' : (HR *ᵥ w') i ≤ 0 := not_lt.mp hwi
              nlinarith
          · have hi_T : i ∈ TightSet z := by
              rw [Finset.mem_filter] at hiS ⊢
              refine ⟨Finset.mem_univ i, le_antisymm ?_ (hz_cone i)⟩
              by_contra hlt; exact hiS ⟨Finset.mem_univ i, not_le.mp hlt⟩
            rw [(Finset.mem_filter.mp hi_T).2, hw'_T i hi_T, mul_zero, sub_zero]
        have hz2_cone : InCone z2 := by
          intro i
          simp only [z2, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hiS : i ∈ PosSet z
          · have hzi : 0 < (HR *ᵥ z) i := (Finset.mem_filter.mp hiS).2
            by_cases hwi : (HR *ᵥ w') i < 0
            · have hmem : i ∈ S_neg := Finset.mem_filter.mpr ⟨hiS, hwi⟩
              have ht2_le : t2 ≤ (HR *ᵥ z) i / (-(HR *ᵥ w') i) :=
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
              have hmul_le : t2 * (-(HR *ᵥ w') i) ≤ (HR *ᵥ z) i :=
                (le_div_iff₀ (neg_pos.mpr hwi)).mp ht2_le
              linarith
            · have hwi' : 0 ≤ (HR *ᵥ w') i := not_lt.mp hwi
              nlinarith
          · have hi_T : i ∈ TightSet z := by
              rw [Finset.mem_filter] at hiS ⊢
              refine ⟨Finset.mem_univ i, le_antisymm ?_ (hz_cone i)⟩
              by_contra hlt; exact hiS ⟨Finset.mem_univ i, not_le.mp hlt⟩
            rw [(Finset.mem_filter.mp hi_T).2, hw'_T i hi_T, mul_zero, add_zero]
        have hz1_pos_sub : PosSet z1 ⊆ (PosSet z).erase i1 := by
          intro i hi
          have hzi1 : 0 < (HR *ᵥ z1) i := (Finset.mem_filter.mp hi).2
          have hne : i ≠ i1 := by
            intro heq; subst heq
            have h0 : (HR *ᵥ z1) i = 0 := by
              simp only [z1, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul, show t1 = (HR *ᵥ z) i / (HR *ᵥ w') i from hi1_eq.symm]
              rw [div_mul_cancel₀ _ hi1_w.ne', sub_self]
            linarith
          refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
          by_contra hle
          have hi_T : i ∈ TightSet z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm (not_lt.mp hle) (hz_cone i)⟩
          have h0 : (HR *ᵥ z1) i = 0 := by
            simp [z1, Matrix.mulVec_sub, Matrix.mulVec_smul, (Finset.mem_filter.mp hi_T).2, hw'_T i hi_T]
          linarith
        have hz2_pos_sub : PosSet z2 ⊆ (PosSet z).erase i2 := by
          intro i hi
          have hzi2 : 0 < (HR *ᵥ z2) i := (Finset.mem_filter.mp hi).2
          have hne : i ≠ i2 := by
            intro heq; subst heq
            have h0 : (HR *ᵥ z2) i = 0 := by
              simp only [z2, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, show t2 = (HR *ᵥ z) i / (-(HR *ᵥ w') i) from hi2_eq.symm]
              have hdiv : (HR *ᵥ z) i / (-(HR *ᵥ w') i) * (HR *ᵥ w') i = -((HR *ᵥ z) i) := by
                field_simp [hi2_w.ne]
              linarith
            linarith
          refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
          by_contra hle
          have hi_T : i ∈ TightSet z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm (not_lt.mp hle) (hz_cone i)⟩
          have h0 : (HR *ᵥ z2) i = 0 := by
            simp [z2, Matrix.mulVec_add, Matrix.mulVec_smul, (Finset.mem_filter.mp hi_T).2, hw'_T i hi_T]
          linarith
        have hz1_card : (PosSet z1).card ≤ m := by
          have := (Finset.card_le_card hz1_pos_sub).trans_eq (Finset.card_erase_of_mem hi1_S)
          omega
        have hz2_card : (PosSet z2).card ≤ m := by
          have := (Finset.card_le_card hz2_pos_sub).trans_eq (Finset.card_erase_of_mem hi2_S)
          omega
        have hz1_ne : z1 ≠ 0 := by
          intro h0
          have hzw : z = t1 • w' := sub_eq_zero.mp h0
          have h1 : (HR *ᵥ z) i_min = t1 * (HR *ᵥ w') i_min := by
            simpa [Matrix.mulVec_smul] using congrFun (congrArg (HR *ᵥ ·) hzw) i_min
          have hneg : t1 * (HR *ᵥ w') i_min < 0 := mul_neg_of_pos_of_neg ht1_pos hw'_min
          linarith
        have hz2_ne : z2 ≠ 0 := by
          intro h0
          have hzw : z = (-t2) • w' := by
            have : z + t2 • w' = 0 := h0
            calc z = -(t2 • w') := eq_neg_of_add_eq_zero_left this
              _ = (-t2) • w' := by rw [neg_smul]
          have h1 : (HR *ᵥ z) i_max = (-t2) * (HR *ᵥ w') i_max := by
            have h2 := congrFun (congrArg (HR *ᵥ ·) hzw) i_max
            rwa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
          have hneg : (-t2) * (HR *ᵥ w') i_max < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht2_pos) hw'_max
          linarith
        obtain ⟨L1, hL1_prop, hL1_sum⟩ := ih z1 hz1_card hz1_cone hz1_ne
        obtain ⟨L2, hL2_prop, hL2_sum⟩ := ih z2 hz2_card hz2_cone hz2_ne
        let lam1 := t2 / (t1 + t2)
        let lam2 := t1 / (t1 + t2)
        have hl1_pos : 0 < lam1 := div_pos ht2_pos (add_pos ht1_pos ht2_pos)
        have hl2_pos : 0 < lam2 := div_pos ht1_pos (add_pos ht1_pos ht2_pos)
        refine ⟨L1.map (fun p => (lam1 * p.1, p.2)) ++ L2.map (fun p => (lam2 * p.1, p.2)), ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            exact ⟨mul_pos hl1_pos (hL1_prop q hq).1, (hL1_prop q hq).2⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            exact ⟨mul_pos hl2_pos (hL2_prop q hq).1, (hL2_prop q hq).2⟩
        · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
          have hs1 : (L1.map ((fun p : ℝ × (Fin (N + 1) → ℝ) => p.1 • p.2) ∘
              fun p => (lam1 * p.1, p.2))).sum = lam1 • (L1.map (fun p => p.1 • p.2)).sum := by
            clear hL1_prop hL2_prop hL1_sum hL2_sum
            induction L1 with
            | nil => simp
            | cons q qs ihs => simp [Function.comp, smul_add, smul_smul, ihs]
          have hs2 : (L2.map ((fun p : ℝ × (Fin (N + 1) → ℝ) => p.1 • p.2) ∘
              fun p => (lam2 * p.1, p.2))).sum = lam2 • (L2.map (fun p => p.1 • p.2)).sum := by
            clear hL1_prop hL2_prop hL1_sum hL2_sum
            induction L2 with
            | nil => simp
            | cons q qs ihs => simp [Function.comp, smul_add, smul_smul, ihs]
          rw [hs1, hs2, ← hL1_sum, ← hL2_sum]
          have hsum_lam : lam1 + lam2 = 1 := by
            dsimp [lam1, lam2]; field_simp [(add_pos ht1_pos ht2_pos).ne']; ring
          have hkill_w : lam1 * (-t1) + lam2 * t2 = 0 := by
            dsimp [lam1, lam2]; field_simp [(add_pos ht1_pos ht2_pos).ne']; ring
          ext j
          simp only [z1, z2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          calc z j = (lam1 + lam2) * z j := by rw [hsum_lam, one_mul]
            _ = lam1 * (z j - t1 * w' j) + lam2 * (z j + t2 * w' j) := by
                have := congrArg (· * w' j) hkill_w
                linarith
  -- Apply decomposition to `z₀ := (x, 1)`
  let z0 : Fin (N + 1) → ℝ := fun j => if hj : j.val < N then (x ⟨j.val, hj⟩ : ℝ) else 1
  have hz0_cone : InCone z0 := by
    intro i
    simp only [HR, Matrix.mulVec, dotProduct, Matrix.map_apply]
    by_cases hiM : i.val < M
    · have hsplit : ∑ j : Fin (N + 1), (H i j : ℝ) * z0 j =
          ∑ j : Fin N, (A ⟨i.val, hiM⟩ j : ℝ) * (x j : ℝ) + (-(b ⟨i.val, hiM⟩ : ℝ)) * 1 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [H, polyH, hiM, j.isLt, z0]
        · simp [H, polyH, hiM, z0]
      have hx_i : (b ⟨i.val, hiM⟩ : ℝ) ≤ ∑ j : Fin N, (A ⟨i.val, hiM⟩ j : ℝ) * (x j : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr (hx ⟨i.val, hiM⟩)
        simpa [Int.cast_sum, Int.cast_mul] using this
      rw [hsplit]
      linarith
    · by_cases hiN : i.val < M + N
      · rw [Finset.sum_eq_single ⟨i.val - M, by omega⟩]
        · have hlt : i.val - M < N := by omega
          dsimp only [H, polyH, z0, sgn]
          rw [dif_neg hiM, dif_pos hiN, if_pos rfl, dif_pos hlt]
          by_cases h : 0 ≤ x ⟨i.val - M, hlt⟩
          · rw [if_pos h, Int.cast_one, one_mul]
            exact Int.cast_nonneg h
          · rw [if_neg h, Int.cast_neg, Int.cast_one]
            have hlt0 : (x ⟨i.val - M, hlt⟩ : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp h)
            linarith
        · intro j _ hj
          have hne : j.val ≠ i.val - M := fun heq => hj (Fin.ext heq)
          simp [H, polyH, hiM, hiN, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩]
        · have hnot : ¬ (N < N) := lt_irrefl N
          simp [H, polyH, hiM, hiN, z0, hnot]
        · intro j _ hj
          have hne : j.val ≠ N := fun heq => hj (Fin.ext heq)
          simp [H, polyH, hiM, hiN, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
  have hz0_ne : z0 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨N, Nat.lt_succ_self N⟩
    simp [z0] at h1
  obtain ⟨L0, hL0_prop, hL0_sum⟩ := hdecomp M_tot z0
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M_tot)) hz0_cone hz0_ne
  -- Carathéodory reduction on `L0`: any minimal-length list representing `z0` has length `≤ N + 1`
  -- Wait: use strong induction on `L.length` to reduce linearly dependent lists!
  have hcara : ∀ (k : ℕ) (L : List (ℝ × (Fin (N + 1) → ℝ))), L.length ≤ k →
      (∀ p ∈ L, 0 < p.1 ∧ IsExtreme p.2) →
      z0 = (L.map (fun p => p.1 • p.2)).sum →
      ∃ L' : List (ℝ × (Fin (N + 1) → ℝ)), L'.length ≤ N + 1 ∧
        (∀ p ∈ L', 0 < p.1 ∧ IsExtreme p.2) ∧
        z0 = (L'.map (fun p => p.1 • p.2)).sum := by
    intro k
    induction k with
    | zero =>
      intro L hL hp hs
      exact ⟨L, by omega, hp, hs⟩
    | succ k ih =>
      intro L hL hp hs
      by_cases hlen : L.length ≤ N + 1
      · exact ⟨L, hlen, hp, hs⟩
      · have hgt : N + 1 < L.length := not_le.mp hlen
        have hnot_li : ¬ LinearIndependent ℝ (fun idx : Fin L.length => (L[idx]).2) := by
          intro hli
          have := hli.fintype_card_le_finrank
          simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
          omega
        rw [Fintype.linearIndependent_iff] at hnot_li
        push Not at hnot_li
        obtain ⟨α, hα_sum, idx0, hα_nz⟩ := hnot_li
        -- Flip sign of `α` so at least one `α idx > 0`
        let sgnα : ℝ := if 0 < α idx0 then 1 else -1
        let β : Fin L.length → ℝ := fun idx => sgnα * α idx
        have hβ_sum : ∑ idx : Fin L.length, β idx • (L[idx]).2 = 0 := by
          have := congrArg (sgnα • ·) hα_sum
          rw [smul_zero, Finset.smul_sum] at this
          simpa [β, smul_smul] using this
        have hβ_pos_ne : (Finset.univ.filter (fun idx : Fin L.length => 0 < β idx)).Nonempty := by
          refine ⟨idx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp only [β, sgnα]
          split_ifs with h
          · simpa using h
          · have : α idx0 < 0 := lt_of_le_of_ne (not_lt.mp h) hα_nz
            linarith
        let P_pos := Finset.univ.filter (fun idx : Fin L.length => 0 < β idx)
        let r_set := P_pos.image (fun idx => (L[idx]).1 / β idx)
        let t_min := r_set.min' (hβ_pos_ne.image _)
        obtain ⟨idx_min, hidx_mem, hidx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem r_set (hβ_pos_ne.image _))
        have hβ_min_pos : 0 < β idx_min := (Finset.mem_filter.mp hidx_mem).2
        have hL_min_pos : 0 < (L[idx_min]).1 := (hp _ (List.getElem_mem idx_min.isLt)).1
        have ht_pos : 0 < t_min := by
          rw [show t_min = (L[idx_min]).1 / β idx_min from hidx_eq.symm]
          exact div_pos hL_min_pos hβ_min_pos
        let c_new : Fin L.length → ℝ := fun idx => (L[idx]).1 - t_min * β idx
        have hc_nonneg : ∀ idx, 0 ≤ c_new idx := by
          intro idx
          by_cases hpos : 0 < β idx
          · have hmem : idx ∈ P_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
            have hle : t_min ≤ (L[idx]).1 / β idx := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
            have hmul : t_min * β idx ≤ (L[idx]).1 := (le_div_iff₀ hpos).mp hle
            dsimp only [c_new]
            simp only [Fin.getElem_fin] at hmul ⊢
            linarith
          · have hle : β idx ≤ 0 := not_lt.mp hpos
            have hLp : 0 < (L[idx]).1 := (hp _ (List.getElem_mem idx.isLt)).1
            have hmul_le : t_min * β idx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
            dsimp only [c_new]
            simp only [Fin.getElem_fin] at hLp ⊢
            linarith
        have hc_min0 : c_new idx_min = 0 := by
          dsimp only [c_new]
          have htmin_eq : t_min = (L[idx_min]).1 / β idx_min := hidx_eq.symm
          simp only [Fin.getElem_fin] at htmin_eq ⊢
          rw [htmin_eq, div_mul_cancel₀ _ hβ_min_pos.ne', sub_self]
        let S_pos' := Finset.univ.filter (fun idx : Fin L.length => 0 < c_new idx)
        let L_fin := S_pos'.toList.map (fun idx => (c_new idx, (L[idx]).2))
        have hLfin_len : L_fin.length ≤ k := by
          have hnot_mem : idx_min ∉ S_pos' := by simp [S_pos', hc_min0]
          have hss : S_pos' ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq => hnot_mem (heq ▸ Finset.mem_univ _)⟩
          have hcard_lt : S_pos'.card < (Finset.univ : Finset (Fin L.length)).card := Finset.card_lt_card hss
          rw [Finset.card_univ, Fintype.card_fin] at hcard_lt
          rw [List.length_map, Finset.length_toList]
          omega
        have hLfin_prop : ∀ p ∈ L_fin, 0 < p.1 ∧ IsExtreme p.2 := by
          intro p hp'
          obtain ⟨idx, hidx_list, rfl⟩ := List.mem_map.mp hp'
          exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hidx_list)).2,
            (hp _ (List.getElem_mem idx.isLt)).2⟩
        have hLfin_sum : z0 = (L_fin.map (fun p => p.1 • p.2)).sum := by
          have hlist_sum : ∀ (l : List (Fin L.length)), l.Nodup →
              (l.map (fun idx => c_new idx • (L[idx]).2)).sum =
                ∑ idx ∈ l.toFinset, c_new idx • (L[idx]).2 := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a as iha =>
              intro hnd
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                Finset.sum_insert (mt List.mem_toFinset.mp hnd.1), iha hnd.2]
          have hsum_list : (L_fin.map (fun p => p.1 • p.2)).sum =
              ∑ idx ∈ S_pos', c_new idx • (L[idx]).2 := by
            dsimp only [L_fin]
            rw [List.map_map]
            have h1 := hlist_sum S_pos'.toList (Finset.nodup_toList _)
            have htf : S_pos'.toList.toFinset = S_pos' :=
              Finset.ext fun a => List.mem_toFinset.trans Finset.mem_toList
            rw [htf] at h1
            exact h1
          rw [hsum_list]
          have hsum_all : ∑ idx ∈ S_pos', c_new idx • (L[idx]).2 =
              ∑ idx : Fin L.length, c_new idx • (L[idx]).2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin L.length => 0 < c_new idx)]
            have h0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin L.length => ¬ 0 < c_new idx),
                c_new idx • (L[idx]).2 = 0 := by
              refine Finset.sum_eq_zero fun idx hi => ?_
              have hle0 : c_new idx ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
              have hge0 : 0 ≤ c_new idx := hc_nonneg idx
              rw [le_antisymm hle0 hge0, zero_smul]
            rw [h0, add_zero]
          rw [hsum_all]
          have hsum_split : ∑ idx : Fin L.length, c_new idx • (L[idx]).2 =
              (∑ idx : Fin L.length, (L[idx]).1 • (L[idx]).2) -
              t_min • ∑ idx : Fin L.length, β idx • (L[idx]).2 := by
            dsimp only [c_new]
            simp_rw [sub_smul, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun idx _ => (smul_smul _ _ _).symm
          rw [hsum_split, hβ_sum, smul_zero, sub_zero, hs]
          rw [← List.sum_ofFn (f := fun idx : Fin L.length => (L[idx]).1 • (L[idx]).2)]
          congr 1
          apply List.ext_getElem
          · simp
          · intro m hm1 hm2; simp
        exact ih L_fin hLfin_len hLfin_prop hLfin_sum
  obtain ⟨L', hL'_len, hL'_prop, hL'_sum⟩ := hcara L0.length L0 le_rfl hL0_prop hL0_sum
  -- Extreme ray integrality + width bound via `int_ker_basis_bound`
  let W := kerBasisWidthPoly.eval (N + (N + 1) + B)
  have hextreme_int : ∀ e : Fin (N + 1) → ℝ, IsExtreme e →
      ∃ (e_int : Fin (N + 1) → ℤ) (α : ℝ),
        0 < α ∧ e = α • (fun j => (e_int j : ℝ)) ∧
        InCone (fun j => (e_int j : ℝ)) ∧ e_int ≠ 0 ∧
        (∀ j, (e_int j).natAbs ≤ 2 ^ W) := by
    intro e ⟨he_cone, he_ne, he_rank⟩
    let Te := TightSet e
    obtain ⟨S_row, hS_mem, hS_max⟩ := Finset.exists_max_image
      ((Finset.univ : Finset (Fin M_tot)).powerset.filter
        (fun S => S ⊆ Te ∧ LinearIndependent ℝ (fun i : S => HR i.1)))
      Finset.card
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.empty_subset _, linearIndependent_empty_type⟩⟩
    have hS_sub : S_row ⊆ Te := (Finset.mem_filter.mp hS_mem).2.1
    have hS_li : LinearIndependent ℝ (fun i : S_row => HR i.1) := (Finset.mem_filter.mp hS_mem).2.2
    have hS_span : Submodule.span ℝ (Set.range (fun i : S_row => HR i.1)) =
        Submodule.span ℝ (Set.range (fun i : Te => HR i.1)) := by
      refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, hS_sub i.2⟩, rfl⟩)) ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_contra hnot
      have hi_not : i.1 ∉ S_row := fun hi => hnot (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
      let S' := insert i.1 S_row
      have hS'_sub : S' ⊆ Te := Finset.insert_subset_iff.mpr ⟨i.2, hS_sub⟩
      have hS'_li : LinearIndependent ℝ (fun a : S' => HR a.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc a
        let e' : Option S_row ≃ S' :=
          { toFun := fun o => o.elim ⟨i.1, Finset.mem_insert_self i.1 S_row⟩
              (fun b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
            invFun := fun b => if h : b.1 = i.1 then none else some ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some b =>
                have hne : b.1 ≠ i.1 := fun h => hi_not (h ▸ b.2)
                simp [hne]
            right_inv := fun b => by by_cases h : b.1 = i.1 <;> simp [h, Subtype.ext_iff] }
        rw [← Equiv.sum_comp e', Fintype.sum_option] at hc
        have hci : c ⟨i.1, Finset.mem_insert_self i.1 S_row⟩ = 0 := by
          by_contra hnz
          have h1 : HR i.1 = -(c ⟨i.1, Finset.mem_insert_self i.1 S_row⟩)⁻¹ •
              ∑ d : S_row, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ • HR d.1 := by
            have hc0 : c ⟨i.1, Finset.mem_insert_self i.1 S_row⟩ • HR i.1 +
                ∑ d : S_row, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ • HR d.1 = 0 := by
              simpa [e'] using hc
            have hsub := eq_neg_of_add_eq_zero_left hc0
            have hsm := congrArg ((c ⟨i.1, Finset.mem_insert_self i.1 S_row⟩)⁻¹ • ·) hsub
            rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_neg, ← neg_smul] at hsm
            exact hsm
          have hmem : HR i.1 ∈ Submodule.span ℝ (Set.range (fun d : S_row => HR d.1)) := by
            rw [h1]
            exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))
          exact hnot hmem
        have hrem : ∑ d : S_row, c ⟨d.1, Finset.mem_insert_of_mem d.2⟩ • HR d.1 = 0 := by
          simpa [e', hci] using hc
        have hcd := (Fintype.linearIndependent_iff.mp hS_li) _ hrem
        by_cases ha : a.1 = i.1
        · exact (congrArg c (Subtype.ext ha)).trans hci
        · exact hcd ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left ha⟩
      have hle := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS'_sub, hS'_li⟩)
      have hlt : S_row.card < S'.card := by rw [Finset.card_insert_of_notMem hi_not]; omega
      omega
    have hS_ge_N : N ≤ S_row.card := by
      have hfr := finrank_span_eq_card hS_li
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : Te => HR i.1))) = S_row.card := by
        rw [← hS_span, hfr, Fintype.card_coe]
      have he_rank' : N ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : Te => HR i.1))) := he_rank
      omega
    have hS_le_N : S_row.card ≤ N := by
      let φe : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => v ⬝ᵥ e
          map_add' := fun _ _ => add_dotProduct _ _ _
          map_smul' := fun _ _ => smul_dotProduct _ _ _ }
      have hφ_ne : φe ≠ 0 := by
        intro h0
        have he2 := congrArg (· e) h0
        simp only [φe, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at he2
        have hsq : ∑ j, e j * e j = 0 := he2
        have h0j : ∀ j, e j = 0 := fun j => by
          have := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (e k)) |>.mp hsq j (Finset.mem_univ j)
          exact mul_self_eq_zero.mp this
        exact he_ne (funext h0j)
      have hle_ker : Submodule.span ℝ (Set.range (fun i : S_row => HR i.1)) ≤ LinearMap.ker φe := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change φe (HR i.1) = 0
        exact (Finset.mem_filter.mp (hS_sub i.2)).2
      have hfr1 := Submodule.finrank_mono hle_ker
      have hfr_ker : Module.finrank ℝ (LinearMap.ker φe) = N := by
        have hrk := LinearMap.finrank_range_add_finrank_ker φe
        rw [Module.finrank_fin_fun] at hrk
        have hrng : LinearMap.range φe = ⊤ := by
          rw [eq_top_iff]
          intro r _
          obtain ⟨v, hv⟩ : ∃ v, φe v ≠ 0 := by
            by_contra h; push Not at h; exact hφ_ne (LinearMap.ext h)
          exact ⟨(r / φe v) • v, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
        rw [hrng, finrank_top, Module.finrank_self] at hrk
        omega
      rw [finrank_span_eq_card hS_li, Fintype.card_coe] at hfr1
      omega
    have hS_card : S_row.card = N := le_antisymm hS_le_N hS_ge_N
    let rEquiv : S_row ≃ Fin N := S_row.equivFinOfCardEq hS_card
    let rowIdx : Fin N → Fin M_tot := fun k => (rEquiv.symm k).1
    have hrow_li_R : LinearIndependent ℝ (fun k => HR (rowIdx k)) := by
      change LinearIndependent ℝ ((fun i : S_row => HR i.1) ∘ rEquiv.symm)
      exact (linearIndependent_equiv rEquiv.symm).mpr hS_li
    let M_sub : Matrix (Fin N) (Fin (N + 1)) ℤ := fun k j => H (rowIdx k) j
    have hM_bd : ∀ k j, (M_sub k j).natAbs ≤ 2 ^ B := fun k j => hH_bd (rowIdx k) j
    have hM_li_Q : LinearIndependent ℚ (fun k j => (M_sub k j : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hcR : ∑ a : Fin N, (c a : ℝ) • HR (rowIdx a) = 0 := by
        ext j
        have h1 := congrArg (Rat.cast : ℚ → ℝ) (congrFun hc j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] at h1 ⊢
        simpa only [HR, M_sub, Matrix.map_apply, Rat.cast_intCast] using h1
      exact Rat.cast_injective ((Fintype.linearIndependent_iff.mp hrow_li_R) (fun a => (c a : ℝ)) hcR k)
    obtain ⟨v_bas, hv_ker, hv_li, hv_bd⟩ := int_ker_basis_bound M_sub hM_bd
    have hK_dim : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M_sub.map (Int.castRingHom ℚ)))) = 1 :=
      mat_surj_ker_dim_one_rat M_sub hM_li_Q
    have hd1 : 0 < Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M_sub.map (Int.castRingHom ℚ)))) := by
      omega
    let v0 : Fin (N + 1) → ℤ := v_bas ⟨0, hd1⟩
    have hv0_ne : v0 ≠ 0 := fun h0 => by
      let c0 : Fin (Module.finrank ℚ
          (LinearMap.ker (Matrix.mulVecLin (M_sub.map (Int.castRingHom ℚ))))) → ℚ :=
        fun l => if l.val = 0 then 1 else 0
      have hsum0 : ∑ l, c0 l • (fun j => (v_bas l j : ℚ)) = 0 := by
        rw [Finset.sum_eq_single ⟨0, hd1⟩]
        · ext j
          have hvj : v_bas ⟨0, hd1⟩ j = 0 := congrFun h0 j
          simp [hvj]
        · intro l _ hl
          have hne0 : l.val ≠ 0 := fun heq => hl (Fin.ext heq)
          simp [c0, hne0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hli0 := (Fintype.linearIndependent_iff.mp hv_li) c0 hsum0 ⟨0, hd1⟩
      simp [c0] at hli0
    have hv0_kerR : (fun k => HR (rowIdx k)) *ᵥ (fun j => (v0 j : ℝ)) = 0 := by
      ext k
      have hkQ := congrFun (LinearMap.mem_ker.mp (hv_ker ⟨0, hd1⟩)) k
      have hkR := congrArg (Rat.cast : ℚ → ℝ) hkQ
      simpa only [HR, M_sub, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        eq_intCast, v0, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero,
        Pi.zero_apply] using hkR
    have he_kerR : (fun k => HR (rowIdx k)) *ᵥ e = 0 := by
      ext k
      exact (Finset.mem_filter.mp (hS_sub (rEquiv.symm k).2)).2
    have hkerR_dim : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (fun k => HR (rowIdx k)))) = 1 :=
      mat_surj_ker_dim_one_real (fun k => HR (rowIdx k)) hrow_li_R
    have hv0_R_ne : (fun j => (v0 j : ℝ)) ≠ 0 := fun h0 =>
      hv0_ne (funext fun j => Int.cast_injective (α := ℝ) (congrFun h0 j))
    have hdep : ¬ LinearIndependent ℝ (![e, fun j => (v0 j : ℝ)]) := by
      intro hli
      let S2 := Submodule.span ℝ (Set.range (![e, fun j => (v0 j : ℝ)]))
      have hle : S2 ≤ LinearMap.ker (Matrix.mulVecLin (fun k => HR (rowIdx k))) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact he_kerR
        · exact hv0_kerR
      have hfr1 := Submodule.finrank_mono hle
      have hfr2 : Module.finrank ℝ S2 = 2 := by simpa using finrank_span_eq_card hli
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc_sum, i0, hi0_ne⟩ := hdep
    have hc_eq : c 0 • e + c 1 • (fun j => (v0 j : ℝ)) = 0 := by
      simpa [Fin.sum_univ_two] using hc_sum
    have hc0_ne : c 0 ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc_eq
      rcases hc_eq with hc1 | hv00
      · fin_cases i0
        · exact hi0_ne hc0
        · exact hi0_ne hc1
      · exact hv0_R_ne hv00
    let β : ℝ := -(c 1 / c 0)
    have he_eq : e = β • (fun j => (v0 j : ℝ)) := by
      have h1 : c 0 • e = (-c 1) • (fun j => (v0 j : ℝ)) := by
        have := eq_neg_of_add_eq_zero_left hc_eq
        rwa [← neg_smul] at this
      have h2 := congrArg ((c 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc0_ne, one_smul, smul_smul] at h2
      simpa [β, neg_div, div_eq_inv_mul, mul_neg] using h2
    have hβ_ne : β ≠ 0 := fun h0 => he_ne (by rw [he_eq, h0, zero_smul])
    let sgnβ : ℤ := if 0 < β then 1 else -1
    let e_int : Fin (N + 1) → ℤ := fun j => sgnβ * v0 j
    let α : ℝ := |β|
    have hα_pos : 0 < α := abs_pos.mpr hβ_ne
    have he_scaled : e = α • (fun j => (e_int j : ℝ)) := by
      ext j
      rw [he_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [α, e_int, sgnβ]
      rw [Int.cast_mul]
      split_ifs with h
      · rw [abs_of_pos h, Int.cast_one, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hβ_ne), Int.cast_neg, Int.cast_one]; ring
    have he_cone : InCone (fun j => (e_int j : ℝ)) := by
      intro i
      have h1 := he_cone i
      rw [he_scaled, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 hα_pos
    have he_int_ne : e_int ≠ 0 := fun h0 => he_ne (by
      rw [he_scaled]; ext j; simp [congrFun h0 j])
    have he_bd : ∀ j, (e_int j).natAbs ≤ 2 ^ W := fun j => by
      dsimp only [e_int, sgnβ]
      rw [Int.natAbs_mul]
      have hs : (if 0 < β then (1 : ℤ) else -1).natAbs = 1 := by split_ifs <;> rfl
      rw [hs, one_mul]
      exact hv_bd ⟨0, hd1⟩ j
    exact ⟨e_int, α, hα_pos, he_scaled, he_cone, he_int_ne, he_bd⟩
  -- Build integer ray/vertex list `L_int`
  have hL'_choose : ∀ idx : Fin L'.length,
      ∃ (e_int : Fin (N + 1) → ℤ) (α : ℝ),
        0 < α ∧ (L'[idx]).2 = α • (fun j => (e_int j : ℝ)) ∧
        InCone (fun j => (e_int j : ℝ)) ∧ e_int ≠ 0 ∧ (∀ j, (e_int j).natAbs ≤ 2 ^ W) :=
    fun idx => hextreme_int (L'[idx]).2 (hL'_prop _ (List.getElem_mem idx.isLt)).2
  choose e_int α hα_pos he_eq he_cone he_ne he_bd using hL'_choose
  let L_int : List (ℝ × (Fin (N + 1) → ℤ)) :=
    List.ofFn (fun idx : Fin L'.length => ((L'[idx]).1 * α idx, e_int idx))
  have hL_int_len : L_int.length ≤ N + 1 := by simp [L_int, hL'_len]
  have hL_int_prop : ∀ q ∈ L_int,
      0 < q.1 ∧ InCone (fun j => (q.2 j : ℝ)) ∧ q.2 ≠ 0 ∧ (∀ j, (q.2 j).natAbs ≤ 2 ^ W) := by
    intro q hq
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨mul_pos (hL'_prop _ (List.getElem_mem idx.isLt)).1 (hα_pos idx),
      he_cone idx, he_ne idx, he_bd idx⟩
  have hL_int_sum : z0 = (L_int.map (fun q => q.1 • (fun j => (q.2 j : ℝ)))).sum := by
    rw [hL'_sum]
    have hmap : L_int.map (fun q => q.1 • (fun j => (q.2 j : ℝ))) =
        List.ofFn (fun idx : Fin L'.length => (L'[idx]).1 • (L'[idx]).2) := by
      simp only [L_int, List.map_ofFn]
      congr 1; funext idx
      dsimp [Function.comp]
      have heq := he_eq idx
      rw [mul_smul]; exact congrArg (_ • ·) heq.symm
    rw [hmap, List.sum_ofFn, ← List.sum_ofFn (f := fun idx : Fin L'.length => (L'[idx]).1 • (L'[idx]).2)]
    congr 1
    apply List.ext_getElem <;> simp
  -- Split `L_int` into `L1` (`e_{N} > 0`) and `L0` (`e_{N} = 0`)
  have hlast_nonneg : ∀ q ∈ L_int, 0 ≤ q.2 ⟨N, Nat.lt_succ_self N⟩ := by
    intro q hq
    have hc := (hL_int_prop q hq).2.1 ⟨M + N, by omega⟩
    simp only [HR, Matrix.mulVec, dotProduct, Matrix.map_apply] at hc
    have hsingle : ∑ j : Fin (N + 1), (H ⟨M + N, by omega⟩ j : ℝ) * (q.2 j : ℝ) =
        (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ) := by
      rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩]
      · have hnot1 : ¬ (M + N < M) := by omega
        have hnot2 : ¬ (M + N < M + N) := by omega
        simp [H, polyH, hnot1, hnot2]
      · intro j _ hj
        have hnot1 : ¬ (M + N < M) := by omega
        have hnot2 : ¬ (M + N < M + N) := by omega
        have hne : j.val ≠ N := fun heq => hj (Fin.ext heq)
        simp [H, polyH, hnot1, hnot2, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsingle] at hc
    exact_mod_cast hc
  let L1 := L_int.filter (fun q => decide (0 < q.2 ⟨N, Nat.lt_succ_self N⟩))
  let L0 := L_int.filter (fun q => decide (q.2 ⟨N, Nat.lt_succ_self N⟩ = 0))
  have hsplit_filter : ∀ (L : List (ℝ × (Fin (N + 1) → ℤ)))
      (hnn : ∀ q ∈ L, 0 ≤ q.2 ⟨N, Nat.lt_succ_self N⟩)
      (f : (ℝ × (Fin (N + 1) → ℤ)) → ℝ),
      (L.map f).sum = ((L.filter (fun q => decide (0 < q.2 ⟨N, Nat.lt_succ_self N⟩))).map f).sum +
        ((L.filter (fun q => decide (q.2 ⟨N, Nat.lt_succ_self N⟩ = 0))).map f).sum := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons q qs ih =>
      intro hnn f
      have hq_ge : 0 ≤ q.2 ⟨N, Nat.lt_succ_self N⟩ := hnn q List.mem_cons_self
      have ih' := ih (fun r hr => hnn r (List.mem_cons_of_mem q hr)) f
      by_cases hpos : 0 < q.2 ⟨N, Nat.lt_succ_self N⟩
      · have hne0 : q.2 ⟨N, Nat.lt_succ_self N⟩ ≠ 0 := hpos.ne'
        simp [List.filter_cons, hpos, hne0, ih', add_assoc]
      · have heq0 : q.2 ⟨N, Nat.lt_succ_self N⟩ = 0 := le_antisymm (not_lt.mp hpos) hq_ge
        simp [List.filter_cons, hpos, heq0, ih', add_left_comm, add_assoc]
  have hsum_split_L : ∀ (f : (ℝ × (Fin (N + 1) → ℤ)) → ℝ),
      (L_int.map f).sum = (L1.map f).sum + (L0.map f).sum := fun f =>
    hsplit_filter L_int hlast_nonneg f
  have hsum_last : (L1.map (fun q => q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ))).sum = 1 := by
    have h1 := congrFun hL_int_sum ⟨N, Nat.lt_succ_self N⟩
    have hlist_eval : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
        (L.map (fun q => q.1 • (fun j => (q.2 j : ℝ)))).sum ⟨N, Nat.lt_succ_self N⟩ =
        (L.map (fun q => q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ))).sum := by
      intro L; induction L with | nil => simp | cons q qs ih => simp [ih]
    have hL0_zero : (L0.map (fun q => q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ))).sum = 0 := by
      apply List.sum_eq_zero
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have heq0 : q.2 ⟨N, Nat.lt_succ_self N⟩ = 0 := of_decide_eq_true (List.mem_filter.mp hq).2
      simp [heq0]
    have hspl := hsum_split_L (fun q => q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ))
    rw [hlist_eval, hspl, hL0_zero, add_zero] at h1
    simpa [z0] using h1.symm
  have hL1_ne : L1 ≠ [] := by
    intro h0
    rw [h0, List.map_nil, List.sum_nil] at hsum_last
    exact zero_ne_one hsum_last
  have hL0_len : L0.length ≤ N := by
    have hsum_len_aux : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
        (∀ q ∈ L, 0 ≤ q.2 ⟨N, Nat.lt_succ_self N⟩) →
        (L.filter (fun q => decide (0 < q.2 ⟨N, Nat.lt_succ_self N⟩))).length +
          (L.filter (fun q => decide (q.2 ⟨N, Nat.lt_succ_self N⟩ = 0))).length = L.length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons q qs ih =>
        intro hnn
        have hq_ge := hnn q List.mem_cons_self
        have ih' := ih (fun r hr => hnn r (List.mem_cons_of_mem q hr))
        by_cases hpos : 0 < q.2 ⟨N, Nat.lt_succ_self N⟩
        · have hne0 : q.2 ⟨N, Nat.lt_succ_self N⟩ ≠ 0 := hpos.ne'
          have hd1 : decide (0 < q.2 ⟨N, Nat.lt_succ_self N⟩) = true := decide_eq_true hpos
          have hd2 : decide (q.2 ⟨N, Nat.lt_succ_self N⟩ = 0) = false := decide_eq_false hne0
          simp only [List.filter_cons, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have heq0 : q.2 ⟨N, Nat.lt_succ_self N⟩ = 0 := le_antisymm (not_lt.mp hpos) hq_ge
          have hd1 : decide (0 < q.2 ⟨N, Nat.lt_succ_self N⟩) = false := decide_eq_false hpos
          have hd2 : decide (q.2 ⟨N, Nat.lt_succ_self N⟩ = 0) = true := decide_eq_true heq0
          simp only [List.filter_cons, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    have hsum_len : L1.length + L0.length = L_int.length := hsum_len_aux L_int hlast_nonneg
    have h1 : 1 ≤ L1.length := List.length_pos_iff_ne_nil.mpr hL1_ne
    omega
  let v_vert : Fin N → ℝ := fun j =>
    (L1.map (fun q => q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum
  have hv_ineq : ∀ i : Fin M, (b i : ℝ) ≤ ∑ j : Fin N, (A i j : ℝ) * v_vert j := by
    intro i
    have hterm : ∀ q ∈ L1,
        (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ) ≤
        ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)) := by
      intro q hq
      have hq_mem : q ∈ L_int := (List.mem_filter.mp hq).1
      have hq_cone := (hL_int_prop q hq_mem).2.1 ⟨i.val, by omega⟩
      have hq_pos := (hL_int_prop q hq_mem).1
      simp only [HR, Matrix.mulVec, dotProduct, Matrix.map_apply] at hq_cone
      rw [Fin.sum_univ_castSucc] at hq_cone
      have hsplit : ∑ j : Fin N, (H ⟨i.val, by omega⟩ j.castSucc : ℝ) * (q.2 j.castSucc : ℝ) +
          (H ⟨i.val, by omega⟩ (Fin.last N) : ℝ) * (q.2 (Fin.last N) : ℝ) =
          ∑ j : Fin N, (A i j : ℝ) * (q.2 ⟨j.val, by omega⟩ : ℝ) -
            (b i : ℝ) * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ) := by
        have hlast_idx : Fin.last N = ⟨N, Nat.lt_succ_self N⟩ := rfl
        have hcast : ∀ j : Fin N, j.castSucc = ⟨j.val, by omega⟩ := fun _ => rfl
        have hH_entry : ∀ j : Fin N, H ⟨i.val, by omega⟩ j.castSucc = A i j := fun j => by
          dsimp only [H, polyH]
          rw [dif_pos i.isLt, dif_pos (show (j.castSucc : Fin (N + 1)).val < N from j.isLt)]
          rfl
        have hH_last : H ⟨i.val, by omega⟩ (Fin.last N) = -b i := by
          dsimp only [H, polyH]
          rw [dif_pos i.isLt, dif_neg (show ¬ ((Fin.last N : Fin (N + 1)).val < N) from lt_irrefl N)]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hH_entry j, hcast j]
        · rw [hH_last, hlast_idx, Int.cast_neg]; ring
      rw [hsplit, sub_nonneg] at hq_cone
      have hmul := mul_le_mul_of_nonneg_left hq_cone hq_pos.le
      rw [Finset.mul_sum] at hmul
      calc (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ)
          = q.1 * ((b i : ℝ) * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) := by ring
        _ ≤ ∑ j : Fin N, q.1 * ((A i j : ℝ) * (q.2 ⟨j.val, by omega⟩ : ℝ)) := hmul
        _ = ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_ineq : (L1.map (fun q => (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ))).sum ≤
        (L1.map (fun q => ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)))).sum := by
      have hgen : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
          (∀ q ∈ L, (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ) ≤
            ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))) →
          (L.map (fun q => (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ))).sum ≤
            (L.map (fun q => ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)))).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons q qs ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hL q List.mem_cons_self) (ih fun r hr => hL r (List.mem_cons_of_mem q hr))
      exact hgen L1 hterm
    have hlhs_eq : (L1.map (fun q => (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ))).sum = (b i : ℝ) := by
      have hmul_sum : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
          (L.map (fun q => (q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ)) * (b i : ℝ))).sum =
          (L.map (fun q => q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ))).sum * (b i : ℝ) := by
        intro L; induction L with | nil => simp | cons q qs ih => simp [ih, add_mul]
      rw [hmul_sum, hsum_last, one_mul]
    have hrhs_eq : (L1.map (fun q => ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)))).sum =
        ∑ j : Fin N, (A i j : ℝ) * v_vert j := by
      have hgen : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
          (L.map (fun q => ∑ j : Fin N, (A i j : ℝ) * (q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)))).sum =
          ∑ j : Fin N, (A i j : ℝ) * (L.map (fun q => q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
      exact hgen L1
    rw [hlhs_eq, hrhs_eq] at hsum_ineq
    exact hsum_ineq
  have hv_abs : ∀ j : Fin N, |v_vert j| ≤ (2 ^ W : ℝ) := by
    intro j
    dsimp only [v_vert]
    have htri : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
        (∀ q ∈ L, 0 < q.1 ∧ 0 < q.2 ⟨N, Nat.lt_succ_self N⟩ ∧ (q.2 ⟨j.val, by omega⟩).natAbs ≤ 2 ^ W) →
        |(L.map (fun q => q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum| ≤
        (L.map (fun q => q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ))).sum * (2 ^ W : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have hq := hL q List.mem_cons_self
        have hq_abs : |q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ)| ≤
            q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ) * (2 ^ W : ℝ) := by
          rw [abs_mul, abs_of_pos hq.1]
          have h1 : |(q.2 ⟨j.val, by omega⟩ : ℝ)| ≤ (2 ^ W : ℝ) := by
            rw [← Int.cast_abs]
            exact_mod_cast (by rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr hq.2.2 : |q.2 ⟨j.val, by omega⟩| ≤ (2 ^ W : ℤ))
          have h2 : (1 : ℝ) ≤ (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ) := by exact_mod_cast hq.2.1
          calc q.1 * |(q.2 ⟨j.val, by omega⟩ : ℝ)|
              ≤ q.1 * (2 ^ W : ℝ) := mul_le_mul_of_nonneg_left h1 hq.1.le
            _ = q.1 * 1 * (2 ^ W : ℝ) := by ring
            _ ≤ q.1 * (q.2 ⟨N, Nat.lt_succ_self N⟩ : ℝ) * (2 ^ W : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hq.1.le) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add hq_abs (ih fun r hr => hL r (List.mem_cons_of_mem q hr)))
    have h1 := htri L1 fun q hq =>
      ⟨(hL_int_prop q (List.mem_filter.mp hq).1).1,
       of_decide_eq_true (List.mem_filter.mp hq).2,
       (hL_int_prop q (List.mem_filter.mp hq).1).2.2.2 _⟩
    rwa [hsum_last, one_mul] at h1
  have hL0_ray : ∀ q ∈ L0, ∀ i : Fin M, 0 ≤ ∑ j : Fin N, A i j * q.2 ⟨j.val, by omega⟩ := by
    intro q hq i
    have hq_mem := (List.mem_filter.mp hq).1
    have heq0 : q.2 ⟨N, Nat.lt_succ_self N⟩ = 0 := of_decide_eq_true (List.mem_filter.mp hq).2
    have hc := (hL_int_prop q hq_mem).2.1 ⟨i.val, by omega⟩
    simp only [HR, Matrix.mulVec, dotProduct, Matrix.map_apply] at hc
    rw [Fin.sum_univ_castSucc] at hc
    have hsplit : ∑ j : Fin N, (H ⟨i.val, by omega⟩ j.castSucc : ℝ) * (q.2 j.castSucc : ℝ) +
        (H ⟨i.val, by omega⟩ (Fin.last N) : ℝ) * (q.2 (Fin.last N) : ℝ) =
        ((∑ j : Fin N, A i j * q.2 ⟨j.val, by omega⟩ : ℤ) : ℝ) := by
      have hlast : q.2 (Fin.last N) = 0 := heq0
      have hcast : ∀ j : Fin N, j.castSucc = ⟨j.val, by omega⟩ := fun _ => rfl
      have hH_entry : ∀ j : Fin N, H ⟨i.val, by omega⟩ j.castSucc = A i j := fun j => by
        dsimp only [H, polyH]
        rw [dif_pos i.isLt, dif_pos (show (j.castSucc : Fin (N + 1)).val < N from j.isLt)]
        rfl
      rw [hlast, Int.cast_zero, mul_zero, add_zero, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH_entry j, hcast j, Int.cast_mul]
    rw [hsplit] at hc
    exact_mod_cast hc
  let y : Fin N → ℤ := fun j => x j - (L0.map (fun q => ⌊q.1⌋ * q.2 ⟨j.val, by omega⟩)).sum
  have hy_eq : ∀ j : Fin N, (y j : ℝ) =
      v_vert j + (L0.map (fun q => (q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
    intro j
    have hx_split : (x j : ℝ) = v_vert j + (L0.map (fun q => q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
      have h1 := congrFun hL_int_sum ⟨j.val, by omega⟩
      have hlist_eval : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
          (L.map (fun q => q.1 • (fun k => (q.2 k : ℝ)))).sum ⟨j.val, by omega⟩ =
          (L.map (fun q => q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
        intro L; induction L with | nil => simp | cons q qs ih => simp [ih]
      rw [hlist_eval, hsum_split_L] at h1
      simpa [z0, j.isLt, v_vert] using h1
    have hy_cast : ((L0.map (fun q => ⌊q.1⌋ * q.2 ⟨j.val, by omega⟩)).sum : ℝ) =
        (L0.map (fun q => (⌊q.1⌋ : ℝ) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
      clear hsum_last hL0_len hL1_ne hL_int_sum hL_int_len
      induction L0 with | nil => simp | cons q qs ih => simp [ih]
    dsimp only [y]
    rw [Int.cast_sub, hy_cast, hx_split]
    have hdiff : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
        (L.map (fun q => q.1 * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum -
        (L.map (fun q => (⌊q.1⌋ : ℝ) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum =
        (L.map (fun q => (q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
    linarith [hdiff L0]
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hy_abs : |(y j : ℝ)| ≤ (N + 1 : ℝ) * (2 ^ W : ℝ) := by
      rw [hy_eq j]
      let s0 := (L0.map (fun q => (q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum
      let vv := v_vert j
      have hL0_abs : |s0| ≤ (L0.length : ℝ) * (2 ^ W : ℝ) := by
        have htri : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
            (∀ q ∈ L, (q.2 ⟨j.val, by omega⟩).natAbs ≤ 2 ^ W) →
            |(L.map (fun q => (q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum| ≤
            (L.length : ℝ) * (2 ^ W : ℝ) := by
          intro L hL
          induction L with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            have hfrac : |q.1 - (⌊q.1⌋ : ℝ)| ≤ 1 := by
              have h1 := Int.floor_le q.1
              have h2 := Int.lt_floor_add_one q.1
              rw [abs_le]; constructor <;> linarith
            have hq_bd : |(q.2 ⟨j.val, by omega⟩ : ℝ)| ≤ (2 ^ W : ℝ) := by
              rw [← Int.cast_abs]
              exact_mod_cast (by rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr (hL q List.mem_cons_self) :
                |q.2 ⟨j.val, by omega⟩| ≤ (2 ^ W : ℤ))
            have hterm : |(q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ)| ≤ (2 ^ W : ℝ) := by
              rw [abs_mul]
              calc |q.1 - (⌊q.1⌋ : ℝ)| * |(q.2 ⟨j.val, by omega⟩ : ℝ)|
                  ≤ 1 * (2 ^ W : ℝ) := mul_le_mul hfrac hq_bd (abs_nonneg _) zero_le_one
                _ = (2 ^ W : ℝ) := one_mul _
            rw [add_comm ((qs.length : ℝ) * (2 ^ W : ℝ)) (2 ^ W : ℝ)]
            exact (abs_add_le _ _).trans (add_le_add hterm (ih fun r hr => hL r (List.mem_cons_of_mem q hr)))
        exact htri L0 fun q hq => (hL_int_prop q (List.mem_filter.mp hq).1).2.2.2 _
      have hlen_le : (L0.length : ℝ) ≤ N := by exact_mod_cast hL0_len
      have h2W : (0 : ℝ) ≤ 2 ^ W := by positivity
      calc |vv + s0|
          ≤ |vv| + |s0| := abs_add_le _ _
        _ ≤ (2 ^ W : ℝ) + (L0.length : ℝ) * (2 ^ W : ℝ) := add_le_add (hv_abs j) hL0_abs
        _ ≤ (2 ^ W : ℝ) + (N : ℝ) * (2 ^ W : ℝ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen_le h2W)
        _ = (N + 1 : ℝ) * (2 ^ W : ℝ) := by ring
    have hpow_le : (N + 1 : ℝ) ≤ (2 ^ (N + 1) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self (n := N + 1).le
    have h2 : |(y j : ℝ)| ≤ (2 ^ (W + (N + 1)) : ℝ) := by
      calc |(y j : ℝ)| ≤ (N + 1 : ℝ) * (2 ^ W : ℝ) := hy_abs
        _ ≤ (2 ^ (N + 1) : ℝ) * (2 ^ W : ℝ) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (2 ^ (W + (N + 1)) : ℝ) := by rw [← pow_add, add_comm]
    have hnat : ((y j).natAbs : ℝ) ≤ ((2 ^ (W + (N + 1)) : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs] at h2
      exact_mod_cast h2
    exact Nat.cast_le.mp hnat
  · intro i
    apply Int.cast_le (R := ℝ).mp
    rw [Int.cast_sum]
    simp_rw [Int.cast_mul, hy_eq, mul_add, Finset.sum_add_distrib]
    have hL0_sum_nonneg : 0 ≤ ∑ j : Fin N, (A i j : ℝ) *
        (L0.map (fun q => (q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
      have hcomm : ∀ L : List (ℝ × (Fin (N + 1) → ℤ)),
          (∀ q ∈ L, ∀ i : Fin M, 0 ≤ ∑ j : Fin N, A i j * q.2 ⟨j.val, by omega⟩) →
          0 ≤ ∑ j : Fin N, (A i j : ℝ) *
            (L.map (fun q => (q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ))).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
          have hq_ge : 0 ≤ ∑ j : Fin N, (A i j : ℝ) * ((q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ)) := by
            have h1 : ∑ j : Fin N, (A i j : ℝ) * ((q.1 - (⌊q.1⌋ : ℝ)) * (q.2 ⟨j.val, by omega⟩ : ℝ)) =
                (q.1 - (⌊q.1⌋ : ℝ)) * ((∑ j : Fin N, A i j * q.2 ⟨j.val, by omega⟩ : ℤ) : ℝ) := by
              rw [Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul]; ring
            rw [h1]
            exact mul_nonneg (sub_nonneg.mpr (Int.floor_le q.1))
              (Int.cast_nonneg (hL q List.mem_cons_self i))
          exact add_nonneg hq_ge (ih fun r hr i' => hL r (List.mem_cons_of_mem q hr) i')
      exact hcomm L0 hL0_ray
    linarith [hv_ineq i]

/-- Sign-and-box bounded integer solution for linear inequalities with real thresholds `r i`:
reduces real thresholds `r i` (`|r i| ≤ 2 ^ B`) via `⌈r i⌉` to `int_polyhedron_small_sol`. -/
theorem sign_box_real_thresholds {M N B : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (r : Fin M → ℝ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ B) (hr : ∀ i, |r i| ≤ (2 ^ B : ℝ))
    (x : Fin N → ℤ) (hx : ∀ i, r i ≤ ∑ j, (A i j : ℝ) * (x j : ℝ)) :
    ∃ y : Fin N → ℤ,
      (∀ j, (y j).natAbs ≤ 2 ^ (kerBasisWidthPoly.eval (N + (N + 1) + B) + (N + 1))) ∧
      (∀ i, r i ≤ ∑ j, (A i j : ℝ) * (y j : ℝ)) := by
  let b : Fin M → ℤ := fun i => ⌈r i⌉
  have hb_bd : ∀ i, (b i).natAbs ≤ 2 ^ B := by
    intro i
    have h1 := abs_le.mp (hr i)
    have hle : b i ≤ (2 ^ B : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h1.2)
    have hge : -(2 ^ B : ℤ) ≤ b i := by
      have hneg : (-(2 ^ B : ℤ) : ℝ) ≤ r i := by exact_mod_cast h1.1
      exact Int.le_trans (le_of_eq (Int.ceil_intCast _).symm) (Int.ceil_mono hneg)
    have h2pow : ((2 ^ B : ℕ) : ℤ) = (2 ^ B : ℤ) := by push_cast; rfl
    rcases Int.natAbs_eq (b i) with hpos | hneg
    · exact Int.ofNat_le.mp (by rw [← hpos, h2pow]; exact hle)
    · exact Int.ofNat_le.mp (by rw [h2pow]; linarith)
  have hx_int : ∀ i, b i ≤ ∑ j, A i j * x j := fun i => by
    apply Int.ceil_le.mpr
    simpa [Int.cast_sum, Int.cast_mul] using hx i
  obtain ⟨y, hy_bd, hy_ineq⟩ := int_polyhedron_small_sol A b hA hb_bd x hx_int
  refine ⟨y, hy_bd, fun i => ?_⟩
  have h1 : r i ≤ (b i : ℝ) := Int.le_ceil (r i)
  have h2 : (b i : ℝ) ≤ ((∑ j, A i j * y j : ℤ) : ℝ) := Int.cast_le.mpr (hy_ineq i)
  simpa [Int.cast_sum, Int.cast_mul] using h1.trans h2

end CertAlgebraHelpers

section SturmWitness

/-- Sign-change count on a list of rationals. -/
def countSignChangesQ : List ℚ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a * b < 0 then 1 else 0) + countSignChangesQ (b :: rest)

/-- Sign-change count on a list of reals. -/
noncomputable def countSignChangesR : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a * b < 0 then 1 else 0) + countSignChangesR (b :: rest)

private theorem countSignChangesQ_eq_R (l : List ℚ) :
    countSignChangesQ l = countSignChangesR (l.map (Rat.cast : ℚ → ℝ)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b t =>
      simp only [countSignChangesQ, countSignChangesR, List.map_cons]
      have hiff : a * b < 0 ↔ (a : ℝ) * (b : ℝ) < 0 := by exact_mod_cast Iff.rfl
      simp only [hiff, ih, List.map_cons]

/-- Rational Sturm variation count of a polynomial sequence at `x : ℚ`. -/
def sturmVarQ {m : ℕ} (S : Fin (m + 2) → ℤ[X]) (x : ℚ) : ℕ :=
  countSignChangesQ ((List.ofFn fun i : Fin (m + 2) => Polynomial.aeval x (S i)).filter (· ≠ 0))

/-- Real Sturm variation count of a polynomial sequence at `x : ℝ`. -/
noncomputable def sturmVarR {m : ℕ} (S : Fin (m + 2) → ℤ[X]) (x : ℝ) : ℕ :=
  countSignChangesR ((List.ofFn fun i : Fin (m + 2) => Polynomial.aeval x (S i)).filter (· ≠ 0))

/-- Real Sturm variation count of a sequence of real polynomials at `x : ℝ`. -/
noncomputable def sturmVarPolyR {m : ℕ} (S : Fin (m + 2) → ℝ[X]) (x : ℝ) : ℕ :=
  countSignChangesR ((List.ofFn fun i : Fin (m + 2) => (S i).eval x).filter (· ≠ 0))

theorem sturmVarQ_eq_sturmVarR {m : ℕ} (S : Fin (m + 2) → ℤ[X]) (x : ℚ) :
    sturmVarQ S x = sturmVarR S (x : ℝ) := by
  unfold sturmVarQ sturmVarR
  rw [countSignChangesQ_eq_R]
  congr 1
  have hmap : List.map (Rat.cast : ℚ → ℝ) (List.ofFn fun i : Fin (m + 2) => Polynomial.aeval x (S i)) =
      List.ofFn fun i : Fin (m + 2) => Polynomial.aeval (x : ℝ) (S i) := by
    rw [List.map_ofFn]
    congr 1; funext i
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
  rw [← hmap, List.filter_map]
  congr 2; funext y; simp

private theorem countSignChangesR_scale (c : ℝ) (hc : c ≠ 0) (l : List ℝ) :
    countSignChangesR ((l.map (c * ·)).filter (· ≠ 0)) = countSignChangesR (l.filter (· ≠ 0)) := by
  have hmul : (l.map (c * ·)).filter (· ≠ 0) = (l.filter (· ≠ 0)).map (c * ·) := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : a = 0
      · subst ha
        rw [List.map_cons, mul_zero, List.filter_cons_of_neg (by simp),
          List.filter_cons_of_neg (by simp), ih]
      · have hca : c * a ≠ 0 := mul_ne_zero hc ha
        rw [List.map_cons, List.filter_cons_of_pos (by simp [hca]),
          List.filter_cons_of_pos (by simp [ha]), List.map_cons, ih]
  rw [hmul]
  generalize l.filter (· ≠ 0) = L
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b t =>
      simp only [List.map_cons, countSignChangesR]
      have hiff : (c * a) * (c * b) < 0 ↔ a * b < 0 := by
        rw [show (c * a) * (c * b) = (c * c) * (a * b) by ring]
        exact mul_neg_iff.trans (by
          have hcc : 0 < c * c := mul_self_pos.mpr hc
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h
            · linarith
          · intro h; exact Or.inl ⟨hcc, h⟩)
      simp only [List.map_cons] at ih
      simp only [hiff, ih]

private theorem countSignChangesR_mid_opp {a u b : ℝ} (hab : a * b < 0) (hu : u ≠ 0) (t : List ℝ) :
    countSignChangesR (a :: u :: b :: t) = 1 + countSignChangesR (b :: t) := by
  simp only [countSignChangesR]
  rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
  · rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab.ne) with ha_neg | ha_pos
    · have hb_pos : 0 < b := pos_of_mul_neg_right hab ha_neg.le
      have hau : ¬ a * u < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha_neg.le hu_neg.le)
      have hub : u * b < 0 := mul_neg_of_neg_of_pos hu_neg hb_pos
      simp [hau, hub, add_assoc]
    · have hb_neg : b < 0 := neg_of_mul_neg_right hab ha_pos.le
      have hau : a * u < 0 := mul_neg_of_pos_of_neg ha_pos hu_neg
      have hub : ¬ u * b < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hu_neg.le hb_neg.le)
      simp [hau, hub, add_assoc]
  · rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab.ne) with ha_neg | ha_pos
    · have hb_pos : 0 < b := pos_of_mul_neg_right hab ha_neg.le
      have hau : a * u < 0 := mul_neg_of_neg_of_pos ha_neg hu_pos
      have hub : ¬ u * b < 0 := not_lt.mpr (mul_nonneg hu_pos.le hb_pos.le)
      simp [hau, hub, add_assoc]
    · have hb_neg : b < 0 := neg_of_mul_neg_right hab ha_pos.le
      have hau : ¬ a * u < 0 := not_lt.mpr (mul_nonneg ha_pos.le hu_pos.le)
      have hub : u * b < 0 := mul_neg_of_pos_of_neg hu_pos hb_neg
      simp [hau, hub, add_assoc]

private lemma ofFn_getElem! {n : ℕ} (f : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  simp [List.getElem!_eq_getElem?_getD, hi]

private theorem countSignChangesR_zero_match (n : ℕ) :
    ∀ (l₁ l₂ : List ℝ), l₁.length = n → l₂.length = n →
      (∀ y ∈ l₂, y ≠ 0) →
      (0 < n → 0 < l₁.headI * l₂.headI) →
      (∀ i (_hi : i < n), 0 < l₁[i]! * l₂[i]! ∨
        (l₁[i]! = 0 ∧ 0 < i ∧ i + 1 < n ∧ l₁[i - 1]! * l₁[i + 1]! < 0)) →
      countSignChangesR (l₁.filter (· ≠ 0)) = countSignChangesR l₂ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l₁ l₂ hlen1 hlen2 hnz hhead hcond
    cases l₁ with
    | nil =>
      simp only [List.length_nil] at hlen1
      have : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; rfl
    | cons a t₁ =>
      cases l₂ with
      | nil => simp only [List.length_cons, List.length_nil] at hlen1 hlen2; omega
      | cons a' t₂ =>
        simp only [List.length_cons] at hlen1 hlen2
        have ha_head : 0 < a * a' := by
          have := hhead (by omega)
          simpa using this
        have ha_ne : a ≠ 0 := left_ne_zero_of_mul ha_head.ne'
        cases t₁ with
        | nil =>
          simp only [List.length_nil] at hlen1
          have ht2 : t₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ht2
          rw [List.filter_cons_of_pos (by simp [ha_ne]), List.filter_nil]
          rfl
        | cons b r₁ =>
          cases t₂ with
          | nil => simp only [List.length_cons, List.length_nil] at hlen1 hlen2; omega
          | cons b' r₂ =>
            simp only [List.length_cons] at hlen1 hlen2
            rcases hcond 1 (by omega) with hbb' | ⟨hb0, _, h2lt, hac⟩
            · have hbb'_val : 0 < b * b' := by simpa using hbb'
              have hb_ne : b ≠ 0 := left_ne_zero_of_mul hbb'_val.ne'
              have hfilt : (a :: b :: r₁).filter (· ≠ 0) = a :: ((b :: r₁).filter (· ≠ 0)) := by
                rw [List.filter_cons_of_pos (by simp [ha_ne])]
              have hrest : countSignChangesR ((b :: r₁).filter (· ≠ 0)) = countSignChangesR (b' :: r₂) := by
                apply ih (n - 1) (by omega) (b :: r₁) (b' :: r₂)
                  (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
                  (fun y hy => hnz y (List.mem_cons_of_mem _ hy))
                  (fun _ => hbb')
                intro i hi
                have hc := hcond (i + 1) (by omega)
                rcases hc with hpos | ⟨hi0, _, hi_lt, hopp⟩
                · exact Or.inl (by simpa using hpos)
                · refine Or.inr ⟨by simpa using hi0, ?_, by omega, ?_⟩
                  · by_contra hi_0
                    have heq0 : i = 0 := by omega
                    subst heq0
                    exact hb_ne (by simpa using hi0)
                  · have hi_ne0 : i ≠ 0 := by
                      intro heq0; subst heq0; exact hb_ne (by simpa using hi0)
                    simpa [show i + 1 - 1 = (i - 1) + 1 by omega] using hopp
              have hab_iff : a * b < 0 ↔ a' * b' < 0 := by
                have h1 : (a * b) * (a' * b') = (a * a') * (b * b') := by ring
                have hpos : 0 < (a * a') * (b * b') := mul_pos ha_head hbb'_val
                rw [← h1] at hpos
                exact ⟨fun h => neg_of_mul_pos_right hpos h.le, fun h => neg_of_mul_pos_left hpos h.le⟩
              have hcons' : ∀ {x : ℝ} {xs : List ℝ},
                  countSignChangesR (x :: (xs.filter (· ≠ 0))) =
                    (if x * (xs.filter (· ≠ 0)).headI < 0 then 1 else 0) +
                      countSignChangesR (xs.filter (· ≠ 0)) := by
                intro x xs
                cases hxs : xs.filter (· ≠ 0) with
                | nil =>
                  simp only [countSignChangesR, List.headI_nil, show (default : ℝ) = 0 from rfl,
                    mul_zero, lt_self_iff_false, ↓reduceIte]
                | cons y ys => rfl
              rw [hfilt, hcons', show ((b :: r₁).filter (· ≠ 0)).headI = b from by
                rw [List.filter_cons_of_pos (by simp [hb_ne])]; rfl, hrest, countSignChangesR]
              simp only [hab_iff]
            · have hb0_val : b = 0 := by simpa using hb0
              cases r₁ with
              | nil => simp only [List.length_nil] at hlen1; omega
              | cons c t₁ =>
                cases r₂ with
                | nil => simp only [List.length_nil] at hlen2; omega
                | cons c' t₂ =>
                  simp only [List.length_cons] at hlen1 hlen2
                  have hac_val : a * c < 0 := by simpa using hac
                  have hc_ne : c ≠ 0 := right_ne_zero_of_mul hac_val.ne
                  have hc'_ne : c' ≠ 0 := hnz c' (by simp)
                  have hb'_ne : b' ≠ 0 := hnz b' (by simp)
                  have hcc' : 0 < c * c' := by
                    rcases hcond 2 (by omega) with h | ⟨hc0, _⟩
                    · exact h
                    · exact absurd (by simpa using hc0) hc_ne
                  have hcc'_val : 0 < c * c' := by simpa using hcc'
                  have ha'c' : a' * c' < 0 := by
                    have h1 : (a * c) * (a' * c') = (a * a') * (c * c') := by ring
                    have hpos : 0 < (a * a') * (c * c') := mul_pos ha_head hcc'_val
                    rw [← h1] at hpos
                    exact neg_of_mul_pos_right hpos hac_val.le
                  have hfilt : (a :: b :: c :: t₁).filter (· ≠ 0) =
                      a :: c :: (t₁.filter (· ≠ 0)) := by
                    rw [List.filter_cons_of_pos (by simp [ha_ne]),
                      List.filter_cons_of_neg (by simp [hb0_val]),
                      List.filter_cons_of_pos (by simp [hc_ne])]
                  have hfilt' : (c :: t₁).filter (· ≠ 0) = c :: (t₁.filter (· ≠ 0)) := by
                    rw [List.filter_cons_of_pos (by simp [hc_ne])]
                  have hrest : countSignChangesR ((c :: t₁).filter (· ≠ 0)) = countSignChangesR (c' :: t₂) := by
                    apply ih (n - 2) (by omega) (c :: t₁) (c' :: t₂)
                      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
                      (fun y hy => hnz y (by simp at hy ⊢; tauto))
                      (fun _ => hcc')
                    intro i hi
                    have hc' := hcond (i + 2) (by omega)
                    rcases hc' with hpos | ⟨hi0, _, hi_lt, hopp⟩
                    · exact Or.inl (by simpa using hpos)
                    · refine Or.inr ⟨by simpa using hi0, ?_, by omega, ?_⟩
                      · by_contra hi_not
                        have hi_eq : i = 0 := by omega
                        subst hi_eq
                        exact hc_ne (by simpa using hi0)
                      · have : i ≠ 0 := by
                          intro heq; subst heq; exact hc_ne (by simpa using hi0)
                        simpa [show i + 2 - 1 = (i - 1) + 2 by omega] using hopp
                  rw [hfilt, countSignChangesR, if_pos hac_val, ← hfilt', hrest,
                    countSignChangesR_mid_opp ha'c' hb'_ne]

private theorem poly_mul_deriv_sign_near_root (P : ℝ[X]) (hP : P ≠ 0) {x : ℝ} (hx : P.eval x = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y, x - δ < y → y < x → P.eval y * P.derivative.eval y < 0) ∧
      (∀ y, x < y → y < x + δ → 0 < P.eval y * P.derivative.eval y) := by
  let k := P.rootMultiplicity x
  have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hP).mpr hx
  obtain ⟨Q, hQ_fac, hQ_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x
  have hQx : Q.eval x ≠ 0 := fun h0 => hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let R : ℝ[X] := (k : ℝ) • Q + (Polynomial.X - Polynomial.C x) * Q.derivative
  have hRx : R.eval x = (k : ℝ) * Q.eval x := by
    simp [R]
  have hQR_pos : 0 < Q.eval x * R.eval x := by
    rw [hRx, show Q.eval x * ((k : ℝ) * Q.eval x) = (k : ℝ) * (Q.eval x * Q.eval x) by ring]
    exact mul_pos (Nat.cast_pos.mpr hk_pos) (mul_self_pos.mpr hQx)
  have hcont : Continuous fun y : ℝ => Q.eval y * R.eval y :=
    Q.continuous.mul R.continuous
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    ((Q.eval x * R.eval x) / 2) (half_pos hQR_pos)
  refine ⟨δ, hδ_pos, fun y hy1 hy2 => ?_, fun y hy1 hy2 => ?_⟩
  · have hQR_y : 0 < Q.eval y * R.eval y := by
      have hdist := hδ_ball (show dist y x < δ by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hmul : P.eval y * P.derivative.eval y =
        (y - x) ^ (2 * k - 1) * (Q.eval y * R.eval y) := by
      have hQ_fac' : P = (Polynomial.X - Polynomial.C x) ^ k * Q := hQ_fac
      have hder : P.derivative = (Polynomial.X - Polynomial.C x) ^ (k - 1) * R := by
        rw [hQ_fac', Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        have hk1 : (Polynomial.X - Polynomial.C x) ^ k =
            (Polynomial.X - Polynomial.C x) ^ (k - 1) * (Polynomial.X - Polynomial.C x) := by
          rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        dsimp only [R]
        have hsmul : (k : ℝ) • Q = Polynomial.C (k : ℝ) * Q := by
          ext j; simp [smul_eq_mul]
        rw [hk1, hsmul]
        ring
      rw [hder]
      nth_rw 1 [hQ_fac']
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have hpow : (y - x) ^ k * (y - x) ^ (k - 1) = (y - x) ^ (2 * k - 1) := by
        rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
      rw [← hpow]; ring
    rw [hmul]
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    have hpow_neg : (y - x) ^ (2 * k - 1) < 0 := hodd.pow_neg_iff.mpr (by linarith)
    exact mul_neg_of_neg_of_pos hpow_neg hQR_y
  · have hQR_y : 0 < Q.eval y * R.eval y := by
      have hdist := hδ_ball (show dist y x < δ by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hmul : P.eval y * P.derivative.eval y =
        (y - x) ^ (2 * k - 1) * (Q.eval y * R.eval y) := by
      have hQ_fac' : P = (Polynomial.X - Polynomial.C x) ^ k * Q := hQ_fac
      have hder : P.derivative = (Polynomial.X - Polynomial.C x) ^ (k - 1) * R := by
        rw [hQ_fac', Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        have hk1 : (Polynomial.X - Polynomial.C x) ^ k =
            (Polynomial.X - Polynomial.C x) ^ (k - 1) * (Polynomial.X - Polynomial.C x) := by
          rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        dsimp only [R]
        have hsmul : (k : ℝ) • Q = Polynomial.C (k : ℝ) * Q := by
          ext j; simp [smul_eq_mul]
        rw [hk1, hsmul]
        ring
      rw [hder]
      nth_rw 1 [hQ_fac']
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have hpow : (y - x) ^ k * (y - x) ^ (k - 1) = (y - x) ^ (2 * k - 1) := by
        rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
      rw [← hpow]; ring
    rw [hmul]
    exact mul_pos (pow_pos (by linarith) _) hQR_y

/-- Sturm chain witness for `P : ℤ[X]` of length `m + 2` (ending at GCD `S (m + 1)`). -/
structure SturmChain (P : ℤ[X]) (m : ℕ) where
  S : Fin (m + 2) → ℤ[X]
  Q : Fin m → ℤ[X]
  α : Fin m → ℕ
  β : Fin m → ℕ
  U : ℤ[X]
  V : ℤ[X]
  c : ℕ
  P_cof0 : ℤ[X]
  P_cof1 : ℤ[X]
  c_div : ℕ

def SturmChain.Valid {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) : Prop :=
  W.S 0 = P ∧
  W.S 1 = P.derivative ∧
  0 < W.c ∧
  0 < W.c_div ∧
  (∀ i : Fin (m + 2), W.S i ≠ 0) ∧
  Polynomial.C (W.c_div : ℤ) * P = W.S (Fin.last (m + 1)) * W.P_cof0 ∧
  Polynomial.C (W.c_div : ℤ) * P.derivative = W.S (Fin.last (m + 1)) * W.P_cof1 ∧
  W.U * W.S 0 + W.V * W.S 1 = Polynomial.C (W.c : ℤ) * W.S (Fin.last (m + 1)) ∧
  ∀ k : Fin m,
    0 < W.α k ∧ 0 < W.β k ∧
    Polynomial.C (W.α k : ℤ) * W.S ⟨k.val, by omega⟩ =
      W.Q k * W.S ⟨k.val + 1, by omega⟩ - Polynomial.C (W.β k : ℤ) * W.S ⟨k.val + 2, by omega⟩

private theorem sturm_roots_card_aux {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (hW : W.Valid)
    (S_tilde : Fin (m + 2) → ℝ[X])
    (hS_tilde : ∀ i : Fin (m + 2), (W.S i).map (algebraMap ℤ ℝ) =
      (W.S (Fin.last (m + 1))).map (algebraMap ℤ ℝ) * S_tilde i)
    {a b : ℚ} (hab : a < b) (ha : Polynomial.aeval (a : ℝ) P ≠ 0) (hb : Polynomial.aeval (b : ℝ) P ≠ 0) :
    sturmVarQ W.S a = sturmVarQ W.S b +
      ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card := by
  classical
  obtain ⟨hS0, hS1, hc_pos, hcd_pos, hS_ne, hdiv0, hdiv1, hbez, hrec⟩ := hW
  let PR : ℝ[X] := P.map (algebraMap ℤ ℝ)
  have hPR_ne : PR ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval (a : ℝ)) h0
    rw [Polynomial.eval_zero] at this
    exact ha (by simpa [PR, Polynomial.aeval_def, Polynomial.eval_map] using this)
  let gR : ℝ[X] := (W.S (Fin.last (m + 1))).map (algebraMap ℤ ℝ)
  have hgR_ne : gR ≠ 0 := fun h0 => hS_ne (Fin.last (m + 1))
    (Polynomial.map_injective _ (Int.cast_injective : Function.Injective (algebraMap ℤ ℝ)) (by simpa [gR] using h0))
  have hS_tilde_ne : ∀ i : Fin (m + 2), S_tilde i ≠ 0 := by
    intro i h0
    have h1 := hS_tilde i
    rw [h0, mul_zero] at h1
    exact hS_ne i (Polynomial.map_injective _ (Int.cast_injective : Function.Injective (algebraMap ℤ ℝ))
      (by simpa using h1))
  have hS_tilde_last : S_tilde (Fin.last (m + 1)) = 1 := by
    have h1 := hS_tilde (Fin.last (m + 1))
    change gR = gR * S_tilde (Fin.last (m + 1)) at h1
    exact mul_left_cancel₀ hgR_ne (h1.symm.trans (mul_one gR).symm)
  have htilde_bez : (W.U.map (algebraMap ℤ ℝ)) * S_tilde 0 +
      (W.V.map (algebraMap ℤ ℝ)) * S_tilde 1 = Polynomial.C (W.c : ℝ) := by
    have h1 := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h1
    rw [hS_tilde 0, hS_tilde 1, show (W.S (Fin.last (m + 1))).map (algebraMap ℤ ℝ) = gR from rfl] at h1
    have h1' : W.U.map (algebraMap ℤ ℝ) * (gR * S_tilde 0) +
        W.V.map (algebraMap ℤ ℝ) * (gR * S_tilde 1) = Polynomial.C (W.c : ℝ) * gR := by
      simpa using h1
    apply mul_left_cancel₀ hgR_ne
    calc
      gR * ((W.U.map (algebraMap ℤ ℝ)) * S_tilde 0 + (W.V.map (algebraMap ℤ ℝ)) * S_tilde 1)
        = W.U.map (algebraMap ℤ ℝ) * (gR * S_tilde 0) + W.V.map (algebraMap ℤ ℝ) * (gR * S_tilde 1) := by ring
      _ = Polynomial.C (W.c : ℝ) * gR := h1'
      _ = gR * Polynomial.C (W.c : ℝ) := by ring
  have htilde_rec : ∀ k : Fin m,
      Polynomial.C (W.α k : ℝ) * S_tilde ⟨k.val, by omega⟩ =
        (W.Q k).map (algebraMap ℤ ℝ) * S_tilde ⟨k.val + 1, by omega⟩ -
          Polynomial.C (W.β k : ℝ) * S_tilde ⟨k.val + 2, by omega⟩ := by
    intro k
    obtain ⟨_, _, hstep⟩ := hrec k
    have h1 := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hstep
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C] at h1
    rw [hS_tilde ⟨k.val, by omega⟩, hS_tilde ⟨k.val + 1, by omega⟩, hS_tilde ⟨k.val + 2, by omega⟩] at h1
    have h1' : Polynomial.C (W.α k : ℝ) * (gR * S_tilde ⟨k.val, by omega⟩) =
        (W.Q k).map (algebraMap ℤ ℝ) * (gR * S_tilde ⟨k.val + 1, by omega⟩) -
          Polynomial.C (W.β k : ℝ) * (gR * S_tilde ⟨k.val + 2, by omega⟩) := by
      simpa [gR] using h1
    apply mul_left_cancel₀ hgR_ne
    calc
      gR * (Polynomial.C (W.α k : ℝ) * S_tilde ⟨k.val, by omega⟩)
        = Polynomial.C (W.α k : ℝ) * (gR * S_tilde ⟨k.val, by omega⟩) := by ring
      _ = (W.Q k).map (algebraMap ℤ ℝ) * (gR * S_tilde ⟨k.val + 1, by omega⟩) -
            Polynomial.C (W.β k : ℝ) * (gR * S_tilde ⟨k.val + 2, by omega⟩) := h1'
      _ = gR * ((W.Q k).map (algebraMap ℤ ℝ) * S_tilde ⟨k.val + 1, by omega⟩ -
            Polynomial.C (W.β k : ℝ) * S_tilde ⟨k.val + 2, by omega⟩) := by ring
  have hnot_both : ∀ k : Fin (m + 1), ∀ x : ℝ,
      ¬ ((S_tilde k.castSucc).eval x = 0 ∧ (S_tilde k.succ).eval x = 0) := by
    intro k x ⟨hk0, hk1⟩
    have hfrom : ∀ j : ℕ, (hj : j < m + 2) → k.val ≤ j → (S_tilde ⟨j, hj⟩).eval x = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj hkj
        by_cases heq0 : j = k.val
        · subst heq0; exact hk0
        · by_cases heq1 : j = k.val + 1
          · subst heq1; exact hk1
          · have hj_ge : k.val + 2 ≤ j := by omega
            let k0 : Fin m := ⟨j - 2, by omega⟩
            have hstep := congrArg (Polynomial.eval x) (htilde_rec k0)
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C] at hstep
            have hprev1 := ih (j - 2) (by omega) (by omega) (by omega)
            have hprev2 := ih (j - 1) (by omega) (by omega) (by omega)
            have hk0_eq : (⟨k0.val, k0.isLt.trans (by omega)⟩ : Fin (m + 2)) = ⟨j - 2, by omega⟩ :=
              Fin.ext rfl
            have hk1_eq : (⟨k0.val + 1, Nat.lt_trans k0.isLt (by omega) |> Nat.succ_lt_succ⟩ : Fin (m + 2)) =
                ⟨j - 1, by omega⟩ :=
              Fin.ext (by change (j - 2) + 1 = j - 1; omega)
            have hk2_eq : (⟨k0.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ k0.isLt)⟩ : Fin (m + 2)) =
                ⟨j, hj⟩ :=
              Fin.ext (by change (j - 2) + 2 = j; omega)
            rw [hk0_eq, hk1_eq, hk2_eq, hprev1, hprev2, mul_zero, mul_zero, zero_sub] at hstep
            have hβ0 : (W.β k0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hrec k0).2.1.ne'
            have hmul0 : (W.β k0 : ℝ) * (S_tilde ⟨j, hj⟩).eval x = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).resolve_left hβ0
    have h1 := hfrom (m + 1) (by omega) (by omega)
    have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    rw [hlast, hS_tilde_last, Polynomial.eval_one] at h1
    exact one_ne_zero h1
  have hopp_at_zero : ∀ (i : Fin m) (x : ℝ), (S_tilde ⟨i.val + 1, by omega⟩).eval x = 0 →
      (S_tilde ⟨i.val, by omega⟩).eval x * (S_tilde ⟨i.val + 2, by omega⟩).eval x < 0 := by
    intro i x hi0
    have hprev_ne : (S_tilde ⟨i.val, by omega⟩).eval x ≠ 0 := fun h0 =>
      hnot_both ⟨i.val, by omega⟩ x ⟨h0, hi0⟩
    have hstep := congrArg (Polynomial.eval x) (htilde_rec i)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C] at hstep
    rw [show (S_tilde ⟨i.val + 1, by omega⟩).eval x = 0 from hi0, mul_zero, zero_sub] at hstep
    have hα_pos : (0 : ℝ) < W.α i := Nat.cast_pos.mpr (hrec i).1
    have hβ_pos : (0 : ℝ) < W.β i := Nat.cast_pos.mpr (hrec i).2.1
    have heq2 : (S_tilde ⟨i.val + 2, by omega⟩).eval x =
        -((W.α i : ℝ) / (W.β i : ℝ)) * (S_tilde ⟨i.val, by omega⟩).eval x := by
      have h1 : (W.β i : ℝ) * (S_tilde ⟨i.val + 2, by omega⟩).eval x =
          -(W.α i : ℝ) * (S_tilde ⟨i.val, by omega⟩).eval x := by linarith
      field_simp [hβ_pos.ne']
      linarith
    rw [heq2, show (S_tilde ⟨i.val, by omega⟩).eval x *
        (-((W.α i : ℝ) / (W.β i : ℝ)) * (S_tilde ⟨i.val, by omega⟩).eval x) =
        -((W.α i : ℝ) / (W.β i : ℝ)) * ((S_tilde ⟨i.val, by omega⟩).eval x *
          (S_tilde ⟨i.val, by omega⟩).eval x) by ring]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hα_pos hβ_pos)) (mul_self_pos.mpr hprev_ne)
  have hPR_eq : PR = gR * S_tilde 0 := by
    have h1 := hS_tilde 0
    rw [hS0] at h1
    exact h1
  have hPR_deriv_eq : PR.derivative = gR * S_tilde 1 := by
    have h1 := hS_tilde 1
    rw [hS1] at h1
    simpa [PR, gR, Polynomial.derivative_map] using h1
  have hS0_root_iff : ∀ x : ℝ, PR.eval x = 0 ↔ (S_tilde 0).eval x = 0 := by
    intro x
    constructor
    · intro hx
      let k := PR.rootMultiplicity x
      have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hPR_ne).mpr hx
      obtain ⟨Q, hQ_fac, hQ_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd PR hPR_ne x
      have hQ_fac' : PR = (Polynomial.X - Polynomial.C x) ^ k * Q := hQ_fac
      have hQx : Q.eval x ≠ 0 := fun h0 => hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
      have hk_ndvd_deriv : ¬ (Polynomial.X - Polynomial.C x) ^ k ∣ PR.derivative := by
        intro hdvd
        have hder : PR.derivative = (Polynomial.X - Polynomial.C x) ^ (k - 1) *
            ((k : ℝ) • Q + (Polynomial.X - Polynomial.C x) * Q.derivative) := by
          rw [hQ_fac', Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
          have hk1 : (Polynomial.X - Polynomial.C x) ^ k =
              (Polynomial.X - Polynomial.C x) ^ (k - 1) * (Polynomial.X - Polynomial.C x) := by
            rw [← pow_succ, Nat.sub_add_cancel hk_pos]
          rw [hk1]
          have hsmul : (k : ℝ) • Q = Polynomial.C (k : ℝ) * Q := by
            ext j; simp [smul_eq_mul]
          rw [hsmul]
          ring
        rw [hder] at hdvd
        have hkpow : (Polynomial.X - Polynomial.C x) ^ k =
            (Polynomial.X - Polynomial.C x) ^ (k - 1) * (Polynomial.X - Polynomial.C x) := by
          rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        rw [hkpow] at hdvd
        have hne_pow : (Polynomial.X - Polynomial.C x) ^ (k - 1) ≠ 0 :=
          pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x)
        have hdvd1 : (Polynomial.X - Polynomial.C x) ∣
            ((k : ℝ) • Q + (Polynomial.X - Polynomial.C x) * Q.derivative) :=
          (mul_dvd_mul_iff_left hne_pow).mp hdvd
        have hev := congrArg (Polynomial.eval x) hdvd1.choose_spec
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_smul] at hev
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        exact hQx ((mul_eq_zero.mp (by simpa [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hev.symm)).resolve_left hk0)
      have hg_lt : gR.rootMultiplicity x < k := by
        by_contra hge
        have hge' : k ≤ gR.rootMultiplicity x := not_lt.mp hge
        have hdvd_g : (Polynomial.X - Polynomial.C x) ^ k ∣ gR :=
          (pow_dvd_pow _ hge').trans (Polynomial.pow_rootMultiplicity_dvd gR x)
        exact hk_ndvd_deriv (hdvd_g.trans ⟨S_tilde 1, hPR_deriv_eq⟩)
      have hmult : k = gR.rootMultiplicity x + (S_tilde 0).rootMultiplicity x := by
        dsimp only [k]
        rw [hPR_eq]
        exact Polynomial.rootMultiplicity_mul (mul_ne_zero hgR_ne (hS_tilde_ne 0))
      have hS0_pos : 0 < (S_tilde 0).rootMultiplicity x := by omega
      exact (Polynomial.rootMultiplicity_pos (hS_tilde_ne 0)).mp hS0_pos
    · intro h0
      rw [hPR_eq, Polynomial.eval_mul, h0, mul_zero]
  have hS1_of_S0 : ∀ x : ℝ, (S_tilde 0).eval x = 0 → (S_tilde 1).eval x ≠ 0 := by
    intro x h0 h1
    exact hnot_both 0 x ⟨h0, h1⟩
  have hvar_eq_poly : ∀ x : ℝ, gR.eval x ≠ 0 → sturmVarR W.S x = sturmVarPolyR S_tilde x := by
    intro x hgx
    unfold sturmVarR sturmVarPolyR
    have hmap : (List.ofFn fun i : Fin (m + 2) => Polynomial.aeval x (W.S i)) =
        (List.ofFn fun i : Fin (m + 2) => (S_tilde i).eval x).map (gR.eval x * ·) := by
      rw [List.map_ofFn]
      congr 1; funext i
      have hi := congrArg (Polynomial.eval x) (hS_tilde i)
      simp only [Polynomial.eval_mul, Polynomial.eval_map] at hi
      simpa [Polynomial.aeval_def, Polynomial.eval_map, gR] using hi
    rw [hmap, countSignChangesR_scale (gR.eval x) hgx]
  have ha_g : gR.eval (a : ℝ) ≠ 0 := fun hg0 => ha (by
    have h1 := congrArg (Polynomial.eval (a : ℝ)) (hS_tilde 0)
    rw [hS0] at h1
    have h1' : (P.map (algebraMap ℤ ℝ)).eval (a : ℝ) = gR.eval (a : ℝ) * (S_tilde 0).eval (a : ℝ) := by
      simpa [gR] using h1
    rw [hg0, zero_mul] at h1'
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using h1')
  have hb_g : gR.eval (b : ℝ) ≠ 0 := fun hg0 => hb (by
    have h1 := congrArg (Polynomial.eval (b : ℝ)) (hS_tilde 0)
    rw [hS0] at h1
    have h1' : (P.map (algebraMap ℤ ℝ)).eval (b : ℝ) = gR.eval (b : ℝ) * (S_tilde 0).eval (b : ℝ) := by
      simpa [gR] using h1
    rw [hg0, zero_mul] at h1'
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using h1')
  have ha_S0 : (S_tilde 0).eval (a : ℝ) ≠ 0 := fun h0 => ha (by
    have h1 := (hS0_root_iff (a : ℝ)).mpr h0
    simpa [PR, Polynomial.aeval_def, Polynomial.eval_map] using h1)
  have hb_S0 : (S_tilde 0).eval (b : ℝ) ≠ 0 := fun h0 => hb (by
    have h1 := (hS0_root_iff (b : ℝ)).mpr h0
    simpa [PR, Polynomial.aeval_def, Polynomial.eval_map] using h1)
  have h_iv_const : ∀ (p : ℝ[X]) {u v : ℝ}, u ≤ v →
      (∀ z, u ≤ z → z ≤ v → p.eval z ≠ 0) → 0 < p.eval u * p.eval v := by
    intro p u v huv hne
    by_contra hle
    have hle0 : p.eval u * p.eval v ≤ 0 := not_lt.mp hle
    rcases le_total (p.eval u) 0 with hu | hu
    · have hv : 0 ≤ p.eval v := by
        by_contra hvn
        have h1 : 0 < p.eval u * p.eval v := mul_pos_of_neg_of_neg
          (lt_of_le_of_ne hu (hne u le_rfl huv)) (not_le.mp hvn)
        linarith
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc huv p.continuous.continuousOn ⟨hu, hv⟩
      exact hne z hz.1 hz.2 hz0
    · have hv : p.eval v ≤ 0 := by
        by_contra hvp
        have h1 : 0 < p.eval u * p.eval v := mul_pos
          (lt_of_le_of_ne hu (hne u le_rfl huv).symm) (not_le.mp hvp)
        linarith
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' huv p.continuous.continuousOn ⟨hv, hu⟩
      exact hne z hz.1 hz.2 hz0
  let badSet : Finset ℝ :=
    gR.roots.toFinset ∪ (Finset.univ.biUnion fun i : Fin (m + 2) => (S_tilde i).roots.toFinset)
  let pts_set : Finset ℝ := badSet.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)
  let xs : List ℝ := pts_set.sort (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) := by
    have hle : xs.Pairwise (· ≤ ·) := pts_set.pairwise_sort (· ≤ ·)
    have hnd : xs.Nodup := pts_set.sort_nodup (· ≤ ·)
    generalize xs = xs0 at hle hnd ⊢
    induction xs0 with
    | nil => exact List.Pairwise.nil
    | cons x t ih =>
      rw [List.pairwise_cons] at hle ⊢
      rw [List.nodup_cons] at hnd
      exact ⟨fun y hy => lt_of_le_of_ne (hle.1 y hy) (fun h => hnd.1 (h ▸ hy)), ih hle.2 hnd.2⟩
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ badSet ∧ (a : ℝ) < x ∧ x < (b : ℝ) := by
    intro x
    rw [Finset.mem_sort, Finset.mem_filter]
  have ha_lt_b : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hnot_bad_eval : ∀ {y : ℝ}, (a : ℝ) < y → y < (b : ℝ) → y ∉ xs →
      gR.eval y ≠ 0 ∧ ∀ i : Fin (m + 2), (S_tilde i).eval y ≠ 0 := by
    intro y hya hyb hy_nmem
    refine ⟨fun hg0 => hy_nmem ((hxs_mem y).mpr ⟨Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgR_ne).mpr hg0)), hya, hyb⟩), ?_⟩
    intro i hi0
    exact hy_nmem ((hxs_mem y).mpr ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne i)).mpr hi0)⟩), hya, hyb⟩)
  have hmatch_pt : ∀ (x y : ℝ), (a : ℝ) ≤ x → x ≤ (b : ℝ) → (a : ℝ) < y → y < (b : ℝ) →
      (S_tilde 0).eval x ≠ 0 → y ∉ xs →
      (∀ z ∈ xs, ¬ (min x y < z ∧ z < max x y)) →
      sturmVarPolyR S_tilde x = sturmVarPolyR S_tilde y := by
    intro x y hax hxb hay hyb hx0 hy_nmem hno_z
    have hy_eval := (hnot_bad_eval hay hyb hy_nmem).2
    have hno_between : ∀ i : Fin (m + 2), ∀ z, min x y ≤ z → z ≤ max x y → z ≠ x →
        (S_tilde i).eval z ≠ 0 := by
      intro i z hz1 hz2 hzx hiz
      by_cases hzy : z = y
      · subst hzy; exact hy_eval i hiz
      · have hz_lt1 : min x y < z := lt_of_le_of_ne hz1 (by
          by_cases hxy : x ≤ y
          · rw [min_eq_left hxy]; exact Ne.symm hzx
          · rw [min_eq_right (le_of_not_ge hxy)]; exact Ne.symm hzy)
        have hz_lt2 : z < max x y := lt_of_le_of_ne hz2 (by
          by_cases hxy : x ≤ y
          · rw [max_eq_right hxy]; exact hzy
          · rw [max_eq_left (le_of_not_ge hxy)]; exact hzx)
        have hmem : z ∈ badSet := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne i)).mpr hiz)⟩)
        have haz : (a : ℝ) < z := by
          by_cases hxy : x ≤ y
          · rw [min_eq_left hxy] at hz_lt1; linarith
          · rw [min_eq_right (le_of_not_ge hxy)] at hz_lt1; linarith
        have hzb : z < (b : ℝ) := by
          by_cases hxy : x ≤ y
          · rw [max_eq_right hxy] at hz_lt2; linarith
          · rw [max_eq_left (le_of_not_ge hxy)] at hz_lt2; linarith
        exact hno_z z ((hxs_mem z).mpr ⟨hmem, haz, hzb⟩) ⟨hz_lt1, hz_lt2⟩
    have hpair_pos : ∀ i : Fin (m + 2), (S_tilde i).eval x ≠ 0 →
        0 < (S_tilde i).eval x * (S_tilde i).eval y := by
      intro i hix
      have hne_all : ∀ z, min x y ≤ z → z ≤ max x y → (S_tilde i).eval z ≠ 0 := by
        intro z hz1 hz2
        by_cases hzx : z = x
        · subst hzx; exact hix
        · exact hno_between i z hz1 hz2 hzx
      have hiv := h_iv_const (S_tilde i) min_le_max hne_all
      rcases le_total x y with hxy | hyx
      · simpa [min_eq_left hxy, max_eq_right hxy] using hiv
      · simpa [min_eq_right hyx, max_eq_left hyx, mul_comm] using hiv
    unfold sturmVarPolyR
    conv_rhs =>
      rw [List.filter_eq_self.mpr (fun v hv => by
        simp only [List.mem_ofFn] at hv
        rcases hv with ⟨i, rfl⟩
        exact decide_eq_true (hy_eval i))]
    refine countSignChangesR_zero_match (m + 2)
      (List.ofFn fun i : Fin (m + 2) => (S_tilde i).eval x)
      (List.ofFn fun i : Fin (m + 2) => (S_tilde i).eval y)
      (by simp) (by simp) ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_ofFn] at hv
      rcases hv with ⟨i, rfl⟩
      exact hy_eval i
    · intro _
      rw [List.ofFn_succ, List.headI_cons, List.ofFn_succ, List.headI_cons]
      exact hpair_pos 0 hx0
    · intro i hi
      rw [ofFn_getElem! _ hi, ofFn_getElem! _ hi]
      by_cases hi0 : (S_tilde ⟨i, hi⟩).eval x = 0
      · right
        have hi_pos : 0 < i := by
          by_contra h0
          have : i = 0 := by omega
          subst this; exact hx0 hi0
        have hi_lt : i + 1 < m + 2 := by
          by_contra hge
          have heq : (⟨i, hi⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
            Fin.ext (by change i = m + 1; omega)
          rw [heq, hS_tilde_last, Polynomial.eval_one] at hi0
          exact one_ne_zero hi0
        refine ⟨hi0, hi_pos, hi_lt, ?_⟩
        rw [ofFn_getElem! _ (show i - 1 < m + 2 by omega), ofFn_getElem! _ hi_lt]
        let j0 : Fin m := ⟨i - 1, by omega⟩
        have hopp := hopp_at_zero j0 x
          (by simpa [j0, Fin.mk.injEq, show i - 1 + 1 = i by omega] using hi0)
        have heq1 : (⟨i - 1, by omega⟩ : Fin (m + 2)) = ⟨j0.val, j0.isLt.trans (by omega)⟩ :=
          Fin.ext rfl
        have heq2 : (⟨i + 1, hi_lt⟩ : Fin (m + 2)) =
            ⟨j0.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ j0.isLt)⟩ :=
          Fin.ext (by change i + 1 = (i - 1) + 2; omega)
        rwa [heq1, heq2]
      · left
        exact hpair_pos ⟨i, hi⟩ hi0
  have hmatch_tail_at_root : ∀ (z y : ℝ), (a : ℝ) < z → z < (b : ℝ) → (a : ℝ) < y → y < (b : ℝ) →
      PR.eval z = 0 → y ∉ xs → (∀ w ∈ xs, ¬ (min z y < w ∧ w < max z y)) →
      countSignChangesR ((List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval z).filter (· ≠ 0)) =
        countSignChangesR (List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval y) := by
    intro z y haz hzb hay hyb hzPR hy_nmem hno_w
    have hzS0 : (S_tilde 0).eval z = 0 := (hS0_root_iff z).mp hzPR
    have hzS1 : (S_tilde 1).eval z ≠ 0 := hS1_of_S0 z hzS0
    have hy_eval := (hnot_bad_eval hay hyb hy_nmem).2
    have hno_between : ∀ i : Fin (m + 2), ∀ w, min z y ≤ w → w ≤ max z y → w ≠ z →
        (S_tilde i).eval w ≠ 0 := by
      intro i w hw1 hw2 hwz hiw
      by_cases hwy : w = y
      · subst hwy; exact hy_eval i hiw
      · have hw_lt1 : min z y < w := lt_of_le_of_ne hw1 (by
          by_cases hzy : z ≤ y
          · rw [min_eq_left hzy]; exact Ne.symm hwz
          · rw [min_eq_right (le_of_not_ge hzy)]; exact Ne.symm hwy)
        have hw_lt2 : w < max z y := lt_of_le_of_ne hw2 (by
          by_cases hzy : z ≤ y
          · rw [max_eq_right hzy]; exact hwy
          · rw [max_eq_left (le_of_not_ge hzy)]; exact hwz)
        have hmem : w ∈ badSet := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne i)).mpr hiw)⟩)
        exact hno_w w ((hxs_mem w).mpr ⟨hmem, by linarith [lt_min haz hay], by linarith [max_le hzb.le hyb.le]⟩)
          ⟨hw_lt1, hw_lt2⟩
    have hpair_pos : ∀ i : Fin (m + 1), (S_tilde i.succ).eval z ≠ 0 →
        0 < (S_tilde i.succ).eval z * (S_tilde i.succ).eval y := by
      intro i hiz
      have hne_all : ∀ w, min z y ≤ w → w ≤ max z y → (S_tilde i.succ).eval w ≠ 0 := by
        intro w hw1 hw2
        by_cases hwz : w = z
        · subst hwz; exact hiz
        · exact hno_between i.succ w hw1 hw2 hwz
      have hiv := h_iv_const (S_tilde i.succ) min_le_max hne_all
      rcases le_total z y with hzy | hyz
      · simpa [min_eq_left hzy, max_eq_right hzy] using hiv
      · simpa [min_eq_right hyz, max_eq_left hyz, mul_comm] using hiv
    refine countSignChangesR_zero_match (m + 1)
      (List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval z)
      (List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval y)
      (by simp) (by simp) ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_ofFn] at hv
      rcases hv with ⟨i, rfl⟩
      exact hy_eval i.succ
    · intro _
      rw [List.ofFn_succ, List.ofFn_succ, List.headI_cons, List.headI_cons, Fin.succ_zero_eq_one]
      exact hpair_pos 0 hzS1
    · intro i hi
      rw [ofFn_getElem! _ hi, ofFn_getElem! _ hi]
      by_cases hi0 : (S_tilde (⟨i, hi⟩ : Fin (m + 1)).succ).eval z = 0
      · right
        have hi_pos : 0 < i := by
          by_contra h0
          have : i = 0 := by omega
          subst this
          exact hzS1 (by simpa [Fin.succ_zero_eq_one] using hi0)
        have hi_lt : i + 1 < m + 1 := by
          by_contra hge
          have heq : (⟨i, hi⟩ : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp; omega
          rw [heq, hS_tilde_last, Polynomial.eval_one] at hi0
          exact one_ne_zero hi0
        refine ⟨hi0, hi_pos, hi_lt, ?_⟩
        rw [ofFn_getElem! _ (show i - 1 < m + 1 by omega), ofFn_getElem! _ hi_lt]
        have hopp := hopp_at_zero ⟨i, by omega⟩ z (by simpa [Fin.succ_mk] using hi0)
        have heq1 : (⟨i - 1, by omega⟩ : Fin (m + 1)).succ = ⟨(⟨i, by omega⟩ : Fin m).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨i + 1, hi_lt⟩ : Fin (m + 1)).succ = ⟨(⟨i, by omega⟩ : Fin m).val + 2, by omega⟩ := rfl
        rwa [heq1, heq2]
      · left
        exact hpair_pos ⟨i, hi⟩ hi0
  have hstep_across : ∀ (z y_L y_R : ℝ), (a : ℝ) < y_L → y_L < z → z < y_R → y_R < (b : ℝ) →
      y_L ∉ xs → y_R ∉ xs →
      (∀ w ∈ xs, ¬ (y_L < w ∧ w < z)) → (∀ w ∈ xs, ¬ (z < w ∧ w < y_R)) →
      sturmVarPolyR S_tilde y_L = sturmVarPolyR S_tilde y_R + (if PR.eval z = 0 then 1 else 0) := by
    intro z y_L y_R hayL hyLz hzyR hyRb hyL_nmem hyR_nmem hno_L hno_R
    by_cases hzPR : PR.eval z = 0
    · rw [if_pos hzPR]
      have htailL := hmatch_tail_at_root z y_L (by linarith) (by linarith) hayL (by linarith) hzPR hyL_nmem
        (by simpa [min_eq_right hyLz.le, max_eq_left hyLz.le] using hno_L)
      have htailR := hmatch_tail_at_root z y_R (by linarith) (by linarith) (by linarith) hyRb hzPR hyR_nmem
        (by simpa [min_eq_left hzyR.le, max_eq_right hzyR.le] using hno_R)
      have htail_eq : countSignChangesR (List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval y_L) =
          countSignChangesR (List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval y_R) :=
        htailL.symm.trans htailR
      obtain ⟨δ, hδ_pos, hδ_neg, hδ_pos_r⟩ := poly_mul_deriv_sign_near_root PR hPR_ne hzPR
      have hprod_L : (S_tilde 0).eval y_L * (S_tilde 1).eval y_L < 0 := by
        let y' := max y_L (z - δ / 2)
        have hy'L : y_L ≤ y' := le_max_left _ _
        have hy'z : y' < z := max_lt hyLz (by linarith)
        have hy'_gt : z - δ < y' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hPR'_neg : PR.eval y' * PR.derivative.eval y' < 0 := hδ_neg y' hy'_gt hy'z
        have hg_y' : gR.eval y' ≠ 0 := fun hg0 => by
          by_cases h1 : y_L < z - δ / 2
          · exact hno_L y' ((hxs_mem y').mpr ⟨Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgR_ne).mpr hg0)),
              by linarith, by linarith⟩) ⟨lt_of_lt_of_le h1 (le_max_right _ _), hy'z⟩
          · have hy'eq : y' = y_L := max_eq_left (not_lt.mp h1)
            rw [hy'eq] at hg0
            exact (hnot_bad_eval hayL (by linarith) hyL_nmem).1 hg0
        have hS01_y' : (S_tilde 0).eval y' * (S_tilde 1).eval y' < 0 := by
          have hmul : PR.eval y' * PR.derivative.eval y' =
              ((S_tilde 0).eval y' * (S_tilde 1).eval y') * (gR.eval y' * gR.eval y') := by
            rw [hPR_deriv_eq]; nth_rw 1 [hPR_eq]
            simp only [Polynomial.eval_mul]; ring
          rw [hmul] at hPR'_neg
          exact neg_of_mul_neg_left hPR'_neg (mul_self_pos.mpr hg_y').le
        have hconst01 : 0 < ((S_tilde 0).eval y_L * (S_tilde 1).eval y_L) *
            ((S_tilde 0).eval y' * (S_tilde 1).eval y') := by
          have hno0 : ∀ w, y_L ≤ w → w ≤ y' → (S_tilde 0).eval w ≠ 0 := fun w hw1 hw2 h0 => by
            by_cases hwyL : w = y_L
            · subst hwyL; exact (hnot_bad_eval hayL (by linarith) hyL_nmem).2 0 h0
            · exact hno_L w ((hxs_mem w).mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨0, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne 0)).mpr h0)⟩),
                by linarith, by linarith⟩) ⟨lt_of_le_of_ne hw1 (Ne.symm hwyL), by linarith⟩
          have hno1 : ∀ w, y_L ≤ w → w ≤ y' → (S_tilde 1).eval w ≠ 0 := fun w hw1 hw2 h0 => by
            by_cases hwyL : w = y_L
            · subst hwyL; exact (hnot_bad_eval hayL (by linarith) hyL_nmem).2 1 h0
            · exact hno_L w ((hxs_mem w).mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨1, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne 1)).mpr h0)⟩),
                by linarith, by linarith⟩) ⟨lt_of_le_of_ne hw1 (Ne.symm hwyL), by linarith⟩
          have hc0 := h_iv_const (S_tilde 0) hy'L hno0
          have hc1 := h_iv_const (S_tilde 1) hy'L hno1
          rw [show ((S_tilde 0).eval y_L * (S_tilde 1).eval y_L) * ((S_tilde 0).eval y' * (S_tilde 1).eval y') =
              ((S_tilde 0).eval y_L * (S_tilde 0).eval y') * ((S_tilde 1).eval y_L * (S_tilde 1).eval y') by ring]
          exact mul_pos hc0 hc1
        exact neg_of_mul_pos_left hconst01 hS01_y'.le
      have hprod_R : 0 < (S_tilde 0).eval y_R * (S_tilde 1).eval y_R := by
        let y' := min y_R (z + δ / 2)
        have hy'R : y' ≤ y_R := min_le_left _ _
        have hzy' : z < y' := lt_min hzyR (by linarith)
        have hy'_lt : y' < z + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hPR'_pos : 0 < PR.eval y' * PR.derivative.eval y' := hδ_pos_r y' hzy' hy'_lt
        have hg_y' : gR.eval y' ≠ 0 := fun hg0 => by
          by_cases h1 : y_R ≤ z + δ / 2
          · have hy'eq : y' = y_R := min_eq_left h1
            rw [hy'eq] at hg0
            exact (hnot_bad_eval (by linarith) hyRb hyR_nmem).1 hg0
          · exact hno_R y' ((hxs_mem y').mpr ⟨Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgR_ne).mpr hg0)),
              by linarith, by linarith⟩) ⟨hzy', lt_of_le_of_ne hy'R (by
                intro heq; exact h1 (by rw [← heq]; exact min_le_right _ _))⟩
        have hS01_y' : 0 < (S_tilde 0).eval y' * (S_tilde 1).eval y' := by
          have hmul : PR.eval y' * PR.derivative.eval y' =
              (gR.eval y' * gR.eval y') * ((S_tilde 0).eval y' * (S_tilde 1).eval y') := by
            rw [hPR_deriv_eq]; nth_rw 1 [hPR_eq]
            simp only [Polynomial.eval_mul]; ring
          rw [hmul] at hPR'_pos
          exact pos_of_mul_pos_right hPR'_pos (mul_self_pos.mpr hg_y').le
        have hconst01 : 0 < ((S_tilde 0).eval y' * (S_tilde 1).eval y') *
            ((S_tilde 0).eval y_R * (S_tilde 1).eval y_R) := by
          have hno0 : ∀ w, y' ≤ w → w ≤ y_R → (S_tilde 0).eval w ≠ 0 := fun w hw1 hw2 h0 => by
            by_cases hwyR : w = y_R
            · subst hwyR; exact (hnot_bad_eval (by linarith) hyRb hyR_nmem).2 0 h0
            · exact hno_R w ((hxs_mem w).mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨0, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne 0)).mpr h0)⟩),
                by linarith, by linarith⟩) ⟨by linarith, lt_of_le_of_ne hw2 hwyR⟩
          have hno1 : ∀ w, y' ≤ w → w ≤ y_R → (S_tilde 1).eval w ≠ 0 := fun w hw1 hw2 h0 => by
            by_cases hwyR : w = y_R
            · subst hwyR; exact (hnot_bad_eval (by linarith) hyRb hyR_nmem).2 1 h0
            · exact hno_R w ((hxs_mem w).mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨1, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hS_tilde_ne 1)).mpr h0)⟩),
                by linarith, by linarith⟩) ⟨by linarith, lt_of_le_of_ne hw2 hwyR⟩
          have hc0 := h_iv_const (S_tilde 0) hy'R hno0
          have hc1 := h_iv_const (S_tilde 1) hy'R hno1
          rw [show ((S_tilde 0).eval y' * (S_tilde 1).eval y') * ((S_tilde 0).eval y_R * (S_tilde 1).eval y_R) =
              ((S_tilde 0).eval y' * (S_tilde 0).eval y_R) * ((S_tilde 1).eval y' * (S_tilde 1).eval y_R) by ring]
          exact mul_pos hc0 hc1
        exact pos_of_mul_pos_right hconst01 hS01_y'.le
      have hsplit : ∀ y : ℝ, (∀ i : Fin (m + 2), (S_tilde i).eval y ≠ 0) →
          sturmVarPolyR S_tilde y =
            (if (S_tilde 0).eval y * (S_tilde 1).eval y < 0 then 1 else 0) +
              countSignChangesR (List.ofFn fun i : Fin (m + 1) => (S_tilde i.succ).eval y) := by
        intro y hy
        unfold sturmVarPolyR
        have hfilt : (List.ofFn fun i : Fin (m + 2) => (S_tilde i).eval y).filter (· ≠ 0) =
            List.ofFn fun i : Fin (m + 2) => (S_tilde i).eval y :=
          List.filter_eq_self.mpr (by
            intro v hv
            simp only [List.mem_ofFn] at hv
            rcases hv with ⟨i, rfl⟩
            exact decide_eq_true (hy i))
        rw [hfilt, List.ofFn_succ, List.ofFn_succ]
        simp only [Fin.succ_zero_eq_one, countSignChangesR, Fin.succ_mk]
      rw [hsplit y_L (hnot_bad_eval hayL (by linarith) hyL_nmem).2,
        hsplit y_R (hnot_bad_eval (by linarith) hyRb hyR_nmem).2,
        if_pos hprod_L, if_neg (not_lt.mpr hprod_R.le), htail_eq]
      ring
    · rw [if_neg hzPR, add_zero]
      have hzS0 : (S_tilde 0).eval z ≠ 0 := fun h0 => hzPR ((hS0_root_iff z).mpr h0)
      have hmL := hmatch_pt z y_L (by linarith) (by linarith) hayL (by linarith) hzS0 hyL_nmem
        (by simpa [min_eq_right hyLz.le, max_eq_left hyLz.le] using hno_L)
      have hmR := hmatch_pt z y_R (by linarith) (by linarith) (by linarith) hyRb hzS0 hyR_nmem
        (by simpa [min_eq_left hzyR.le, max_eq_right hzyR.le] using hno_R)
      exact hmL.symm.trans hmR
  have hwalk : ∀ (l : List ℝ) (y_L : ℝ),
      (a : ℝ) < y_L → y_L < (b : ℝ) → y_L ∉ xs →
      l.Pairwise (· < ·) →
      (∀ z ∈ l, y_L < z ∧ z < (b : ℝ) ∧ z ∈ xs) →
      (∀ z ∈ xs, y_L ≤ z → z < (b : ℝ) → z ∈ l) →
      sturmVarPolyR S_tilde y_L = sturmVarPolyR S_tilde (b : ℝ) +
        (l.filter (fun z => PR.eval z = 0)).length := by
    intro l
    induction l with
    | nil =>
      intro y_L hayL hyLb hyL_nmem _ _ hcov
      simp only [List.filter_nil, List.length_nil, add_zero]
      have hno_right : ∀ z ∈ xs, ¬ (min (b : ℝ) y_L < z ∧ z < max (b : ℝ) y_L) := by
        intro z hzx ⟨hz1, hz2⟩
        rw [min_eq_right hyLb.le] at hz1
        rw [max_eq_left hyLb.le] at hz2
        exact List.not_mem_nil (hcov z hzx hz1.le hz2)
      exact (hmatch_pt (b : ℝ) y_L ha_lt_b.le le_rfl hayL hyLb hb_S0 hyL_nmem hno_right).symm
    | cons z t ih =>
      intro y_L hayL hyLb hyL_nmem hpair hmem hcov
      have hmem_z := hmem z List.mem_cons_self
      have hyLz : y_L < z := hmem_z.1
      have hzb : z < (b : ℝ) := hmem_z.2.1
      have hpair_t : t.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hrel_z : ∀ w ∈ t, z < w := (List.pairwise_cons.mp hpair).1
      obtain ⟨ub, hzub, hubb, ht_ge_ub⟩ :
          ∃ ub : ℝ, z < ub ∧ ub ≤ (b : ℝ) ∧ ∀ w ∈ t, ub ≤ w := by
        cases ht : t with
        | nil => exact ⟨(b : ℝ), hzb, le_rfl, fun _ hw => by simp at hw⟩
        | cons w0 r =>
          refine ⟨w0, hrel_z w0 (by rw [ht]; simp), (hmem w0 (by rw [ht]; simp)).2.1.le, fun w hw => ?_⟩
          have hp2 : (w0 :: r).Pairwise (· < ·) := ht ▸ hpair_t
          rcases List.mem_cons.mp hw with rfl | hwr
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hp2).1 w hwr).le
      let y_R := (z + ub) / 2
      have hzyR : z < y_R := by dsimp only [y_R]; linarith
      have hyRub : y_R < ub := by dsimp only [y_R]; linarith
      have hyRb : y_R < (b : ℝ) := lt_of_lt_of_le hyRub hubb
      have hno_L : ∀ w ∈ xs, ¬ (y_L < w ∧ w < z) := by
        intro w hwx ⟨hw1, hw2⟩
        have hwin := hcov w hwx hw1.le (by linarith)
        rcases List.mem_cons.mp hwin with rfl | hwt
        · linarith
        · exact absurd (hrel_z w hwt) (not_lt.mpr hw2.le)
      have hno_z_ub : ∀ w ∈ xs, ¬ (z < w ∧ w < ub) := by
        intro w hwx ⟨hw1, hw2⟩
        have hwin := hcov w hwx (by linarith) (by linarith)
        rcases List.mem_cons.mp hwin with rfl | hwt
        · linarith
        · exact absurd (ht_ge_ub w hwt) (not_le.mpr hw2)
      have hyR_nmem : y_R ∉ xs := fun hm => hno_z_ub y_R hm ⟨hzyR, hyRub⟩
      have hno_R : ∀ w ∈ xs, ¬ (z < w ∧ w < y_R) := fun w hwx ⟨h1, h2⟩ =>
        hno_z_ub w hwx ⟨h1, by linarith⟩
      have hstep := hstep_across z y_L y_R hayL hyLz hzyR hyRb hyL_nmem hyR_nmem hno_L hno_R
      have hih := ih y_R (by linarith) hyRb hyR_nmem hpair_t
        (fun w hw => ⟨by linarith [ht_ge_ub w hw], (hmem w (List.mem_cons_of_mem _ hw)).2⟩)
        (fun w hwx h1 h2 => by
          rcases List.mem_cons.mp (hcov w hwx (by linarith) h2) with rfl | hwt
          · linarith
          · exact hwt)
      rw [hstep, hih]
      by_cases hzPR : PR.eval z = 0
      · simp [hzPR]; omega
      · simp [hzPR]
  obtain ⟨ub0, ha_ub0, hub0_b, hxs_ge_ub0⟩ :
      ∃ ub0 : ℝ, (a : ℝ) < ub0 ∧ ub0 ≤ (b : ℝ) ∧ ∀ w ∈ xs, ub0 ≤ w := by
    cases hxs : xs with
    | nil => exact ⟨(b : ℝ), ha_lt_b, le_rfl, fun _ hw => by simp at hw⟩
    | cons z0 r =>
      refine ⟨z0, ((hxs_mem z0).mp (by rw [hxs]; simp)).2.1,
        ((hxs_mem z0).mp (by rw [hxs]; simp)).2.2.le, fun w hw => ?_⟩
      have hp : (z0 :: r).Pairwise (· < ·) := hxs ▸ hxs_sorted
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hp).1 w hwr).le
  let y0 := ((a : ℝ) + ub0) / 2
  have hay0 : (a : ℝ) < y0 := by dsimp only [y0]; linarith
  have hy0ub : y0 < ub0 := by dsimp only [y0]; linarith
  have hy0b : y0 < (b : ℝ) := lt_of_lt_of_le hy0ub hub0_b
  have hno_a_ub0 : ∀ w ∈ xs, ¬ ((a : ℝ) < w ∧ w < ub0) := fun w hwx ⟨_, hw2⟩ =>
    absurd (hxs_ge_ub0 w hwx) (not_le.mpr hw2)
  have hy0_nmem : y0 ∉ xs := fun hm => hno_a_ub0 y0 hm ⟨hay0, hy0ub⟩
  have hno_a_y0 : ∀ w ∈ xs, ¬ (min (a : ℝ) y0 < w ∧ w < max (a : ℝ) y0) := by
    rw [min_eq_left hay0.le, max_eq_right hay0.le]
    intro w hwx ⟨h1, h2⟩; exact hno_a_ub0 w hwx ⟨h1, by linarith⟩
  have ha_eq_y0 := hmatch_pt (a : ℝ) y0 le_rfl ha_lt_b.le hay0 hy0b ha_S0 hy0_nmem hno_a_y0
  have hwalk0 := hwalk xs y0 hay0 hy0b hy0_nmem hxs_sorted
    (fun z hz => ⟨by linarith [hxs_ge_ub0 z hz], ((hxs_mem z).mp hz).2.2, hz⟩)
    (fun z hz _ _ => hz)
  have hcard_eq : (xs.filter (fun z => PR.eval z = 0)).length =
      (PR.roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card := by
    have hnodup : (xs.filter (fun z => PR.eval z = 0)).Nodup :=
      hxs_sorted.imp (fun h => h.ne) |>.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne, Polynomial.IsRoot]
    constructor
    · rintro ⟨hx, hxPR⟩
      exact ⟨hxPR, ((hxs_mem x).mp hx).2⟩
    · rintro ⟨hxPR, hxa, hxb⟩
      have hxS0 : (S_tilde 0).eval x = 0 := (hS0_root_iff x).mp hxPR
      have hxbad : x ∈ badSet := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨0, Finset.mem_univ _, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hS_tilde_ne 0)).mpr hxS0)⟩)
      exact ⟨(hxs_mem x).mpr ⟨hxbad, hxa, hxb⟩, hxPR⟩
  rw [sturmVarQ_eq_sturmVarR, sturmVarQ_eq_sturmVarR, hvar_eq_poly (a : ℝ) ha_g,
    hvar_eq_poly (b : ℝ) hb_g, ha_eq_y0, hwalk0, hcard_eq]

theorem sturm_roots_card_eq {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (hW : W.Valid)
    {a b : ℚ} (hab : a < b) (ha : Polynomial.aeval (a : ℝ) P ≠ 0) (hb : Polynomial.aeval (b : ℝ) P ≠ 0) :
    sturmVarQ W.S a = sturmVarQ W.S b +
      ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card := by
  classical
  have hS0 := hW.1
  have hS1 := hW.2.1
  have hcd_pos := hW.2.2.2.1
  have hdiv0 := hW.2.2.2.2.2.1
  have hdiv1 := hW.2.2.2.2.2.2.1
  have hrec := hW.2.2.2.2.2.2.2.2
  let gR : ℝ[X] := (W.S (Fin.last (m + 1))).map (algebraMap ℤ ℝ)
  have hg_dvd : ∀ i : Fin (m + 2), gR ∣ (W.S i).map (algebraMap ℤ ℝ) := by
    have hd0 : gR ∣ (W.S 0).map (algebraMap ℤ ℝ) := by
      have h1 := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hdiv0
      simp only [Polynomial.map_mul, Polynomial.map_C] at h1
      have h1' : Polynomial.C (W.c_div : ℝ) * P.map (algebraMap ℤ ℝ) =
          gR * W.P_cof0.map (algebraMap ℤ ℝ) := by
        simpa [gR] using h1
      refine ⟨Polynomial.C ((W.c_div : ℝ)⁻¹) * W.P_cof0.map (algebraMap ℤ ℝ), ?_⟩
      rw [hS0]
      have hc0 : (W.c_div : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcd_pos.ne'
      calc
        P.map (algebraMap ℤ ℝ)
          = Polynomial.C ((W.c_div : ℝ)⁻¹) * (Polynomial.C (W.c_div : ℝ) * P.map (algebraMap ℤ ℝ)) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_mul]
        _ = Polynomial.C ((W.c_div : ℝ)⁻¹) * (gR * W.P_cof0.map (algebraMap ℤ ℝ)) := by rw [h1']
        _ = gR * (Polynomial.C ((W.c_div : ℝ)⁻¹) * W.P_cof0.map (algebraMap ℤ ℝ)) := by ring
    have hd1 : gR ∣ (W.S 1).map (algebraMap ℤ ℝ) := by
      have h1 := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hdiv1
      simp only [Polynomial.map_mul, Polynomial.map_C] at h1
      have h1' : Polynomial.C (W.c_div : ℝ) * P.derivative.map (algebraMap ℤ ℝ) =
          gR * W.P_cof1.map (algebraMap ℤ ℝ) := by
        simpa [gR] using h1
      refine ⟨Polynomial.C ((W.c_div : ℝ)⁻¹) * W.P_cof1.map (algebraMap ℤ ℝ), ?_⟩
      rw [hS1]
      have hc0 : (W.c_div : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcd_pos.ne'
      calc
        P.derivative.map (algebraMap ℤ ℝ)
          = Polynomial.C ((W.c_div : ℝ)⁻¹) * (Polynomial.C (W.c_div : ℝ) * P.derivative.map (algebraMap ℤ ℝ)) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_mul]
        _ = Polynomial.C ((W.c_div : ℝ)⁻¹) * (gR * W.P_cof1.map (algebraMap ℤ ℝ)) := by rw [h1']
        _ = gR * (Polynomial.C ((W.c_div : ℝ)⁻¹) * W.P_cof1.map (algebraMap ℤ ℝ)) := by ring
    have hind : ∀ k : ℕ, (hk : k < m + 2) → gR ∣ (W.S ⟨k, hk⟩).map (algebraMap ℤ ℝ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rcases k with _ | _ | k'
        · exact hd0
        · exact hd1
        · have hk'_lt : k' < m := by omega
          obtain ⟨hα, hβ, hstep⟩ := hrec ⟨k', hk'_lt⟩
          have h1 := ih k' (by omega) (by omega)
          have h2 := ih (k' + 1) (by omega) (by omega)
          have hm := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hstep
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C] at hm
          have hm' : Polynomial.C (W.α ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k', by omega⟩).map (algebraMap ℤ ℝ) =
              (W.Q ⟨k', hk'_lt⟩).map (algebraMap ℤ ℝ) * (W.S ⟨k' + 1, by omega⟩).map (algebraMap ℤ ℝ) -
                Polynomial.C (W.β ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ) := by
            simpa using hm
          rcases h1 with ⟨c1, hc1⟩
          rcases h2 with ⟨c2, hc2⟩
          have hβ0 : (W.β ⟨k', hk'_lt⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
          refine ⟨Polynomial.C ((W.β ⟨k', hk'_lt⟩ : ℝ)⁻¹) *
              ((W.Q ⟨k', hk'_lt⟩).map (algebraMap ℤ ℝ) * c2 - Polynomial.C (W.α ⟨k', hk'_lt⟩ : ℝ) * c1), ?_⟩
          have hS2 : Polynomial.C (W.β ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ) =
              gR * ((W.Q ⟨k', hk'_lt⟩).map (algebraMap ℤ ℝ) * c2 - Polynomial.C (W.α ⟨k', hk'_lt⟩ : ℝ) * c1) := by
            have hsub : Polynomial.C (W.β ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ) =
                (W.Q ⟨k', hk'_lt⟩).map (algebraMap ℤ ℝ) * (W.S ⟨k' + 1, by omega⟩).map (algebraMap ℤ ℝ) -
                  Polynomial.C (W.α ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k', by omega⟩).map (algebraMap ℤ ℝ) := by
              calc
                Polynomial.C (W.β ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ)
                  = (W.Q ⟨k', hk'_lt⟩).map (algebraMap ℤ ℝ) * (W.S ⟨k' + 1, by omega⟩).map (algebraMap ℤ ℝ) -
                      ((W.Q ⟨k', hk'_lt⟩).map (algebraMap ℤ ℝ) * (W.S ⟨k' + 1, by omega⟩).map (algebraMap ℤ ℝ) -
                        Polynomial.C (W.β ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ)) := by ring
                _ = _ := by rw [hm']
            rw [hsub, hc1, hc2]; ring
          calc
            (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ)
              = Polynomial.C ((W.β ⟨k', hk'_lt⟩ : ℝ)⁻¹) *
                  (Polynomial.C (W.β ⟨k', hk'_lt⟩ : ℝ) * (W.S ⟨k' + 2, hk⟩).map (algebraMap ℤ ℝ)) := by
                rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hβ0, Polynomial.C_1, one_mul]
            _ = _ := by rw [hS2]; ring
    exact fun i => hind i.val i.isLt
  choose S_tilde hS_tilde using hg_dvd
  exact sturm_roots_card_aux W hW S_tilde hS_tilde hab ha hb

theorem sturm_no_roots_of_eq {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (hW : W.Valid)
    {a b : ℚ} (hab : a < b) (ha : Polynomial.aeval (a : ℝ) P ≠ 0) (hb : Polynomial.aeval (b : ℝ) P ≠ 0)
    (heq : sturmVarQ W.S a = sturmVarQ W.S b) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → Polynomial.aeval x P ≠ 0 := by
  have hcard := sturm_roots_card_eq W hW hab ha hb
  rw [heq] at hcard
  have hzero : ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card = 0 := by
    omega
  have hP_ne : P.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval (a : ℝ)) h0
    rw [Polynomial.eval_zero] at this
    exact ha (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using this)
  intro x hax hxb hx0
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · exact ha hx0
  rcases eq_or_lt_of_le hxb with rfl | hxb_lt
  · exact hb hx0
  have hx_mem : x ∈ (P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun y => (a : ℝ) < y ∧ y < (b : ℝ) := by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    exact ⟨by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0, hax_lt, hxb_lt⟩
  exact Finset.card_ne_zero_of_mem hx_mem hzero

theorem sturm_pos_on_of_no_roots {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (hW : W.Valid)
    {a b : ℚ} (hab : a < b) (ha : 0 < Polynomial.aeval (a : ℝ) P) (hb : Polynomial.aeval (b : ℝ) P ≠ 0)
    (heq : sturmVarQ W.S a = sturmVarQ W.S b) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → 0 < Polynomial.aeval x P := by
  have hno := sturm_no_roots_of_eq W hW hab ha.ne' hb heq
  intro x hax hxb
  by_contra hle
  have hle0 : (P.map (algebraMap ℤ ℝ)).eval x ≤ 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using not_lt.mp hle
  have ha0 : 0 ≤ (P.map (algebraMap ℤ ℝ)).eval (a : ℝ) := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using ha.le
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hax (P.map (algebraMap ℤ ℝ)).continuous.continuousOn ⟨hle0, ha0⟩
  exact hno z hz.1 (hz.2.trans hxb) (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz0)

theorem sturm_at_most_one_root {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (hW : W.Valid)
    {a b : ℚ} (hab : a < b) (ha : Polynomial.aeval (a : ℝ) P ≠ 0) (hb : Polynomial.aeval (b : ℝ) P ≠ 0)
    (hle : sturmVarQ W.S a ≤ sturmVarQ W.S b + 1) :
    ∀ x₁ x₂ : ℝ, (a : ℝ) ≤ x₁ → x₁ ≤ (b : ℝ) → (a : ℝ) ≤ x₂ → x₂ ≤ (b : ℝ) →
      Polynomial.aeval x₁ P = 0 → Polynomial.aeval x₂ P = 0 → x₁ = x₂ := by
  have hcard := sturm_roots_card_eq W hW hab ha hb
  have hle1 : ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card ≤ 1 := by
    omega
  have hP_ne : P.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval (a : ℝ)) h0
    rw [Polynomial.eval_zero] at this
    exact ha (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using this)
  intro x₁ x₂ h1a h1b h2a h2b hx1 hx2
  have hm1 : x₁ ∈ (P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun y => (a : ℝ) < y ∧ y < (b : ℝ) := by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    refine ⟨by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx1,
      lt_of_le_of_ne h1a (fun h => ha (h ▸ hx1)), lt_of_le_of_ne h1b (fun h => hb (h.symm ▸ hx1))⟩
  have hm2 : x₂ ∈ (P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun y => (a : ℝ) < y ∧ y < (b : ℝ) := by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    refine ⟨by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx2,
      lt_of_le_of_ne h2a (fun h => ha (h ▸ hx2)), lt_of_le_of_ne h2b (fun h => hb (h.symm ▸ hx2))⟩
  exact Finset.card_le_one.mp hle1 x₁ hm1 x₂ hm2

theorem sturm_unique_root_of_opp {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (hW : W.Valid)
    {a b : ℚ} (hab : a < b)
    (hopp : Polynomial.aeval (a : ℝ) P * Polynomial.aeval (b : ℝ) P < 0)
    (heq : sturmVarQ W.S a = sturmVarQ W.S b + 1) :
    ∃! x : ℝ, (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) ∧ Polynomial.aeval x P = 0 := by
  have ha : Polynomial.aeval (a : ℝ) P ≠ 0 := left_ne_zero_of_mul hopp.ne
  have hb : Polynomial.aeval (b : ℝ) P ≠ 0 := right_ne_zero_of_mul hopp.ne
  have hu := sturm_at_most_one_root W hW hab ha hb heq.le
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hb_pos : 0 < (P.map (algebraMap ℤ ℝ)).eval (b : ℝ) := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using pos_of_mul_neg_right hopp ha_neg.le
    have ha_le : (P.map (algebraMap ℤ ℝ)).eval (a : ℝ) ≤ 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using ha_neg.le
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc habR (P.map (algebraMap ℤ ℝ)).continuous.continuousOn
      ⟨ha_le, hb_pos.le⟩
    exact ⟨x, ⟨hx.1, hx.2, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0⟩,
      fun y hy => hu y x hy.1 hy.2.1 hx.1 hx.2 hy.2.2 (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0)⟩
  · have hb_neg : (P.map (algebraMap ℤ ℝ)).eval (b : ℝ) < 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using neg_of_mul_neg_right hopp ha_pos.le
    have ha_ge : 0 ≤ (P.map (algebraMap ℤ ℝ)).eval (a : ℝ) := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using ha_pos.le
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' habR (P.map (algebraMap ℤ ℝ)).continuous.continuousOn
      ⟨hb_neg.le, ha_ge⟩
    exact ⟨x, ⟨hx.1, hx.2, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0⟩,
      fun y hy => hu y x hy.1 hy.2.1 hx.1 hx.2 hy.2.2 (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0)⟩

private theorem int_ker_one_dim_multiple {k n B : ℕ} (M : Matrix (Fin k) (Fin n) ℤ)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ B)
    (w₀ : Fin n → ℚ) (hw₀_ne : w₀ ≠ 0) (hw₀_ker : M.map (Int.castRingHom ℚ) *ᵥ w₀ = 0)
    (huniq : ∀ w : Fin n → ℚ, M.map (Int.castRingHom ℚ) *ᵥ w = 0 → ∃ c : ℚ, w = c • w₀) :
    ∃ (z : Fin n → ℤ) (c : ℚ), 0 < c ∧ (∀ j, (z j : ℚ) = c * w₀ j) ∧
      (∀ j, (z j).natAbs ≤ 2 ^ kerBasisWidthPoly.eval (k + n + B)) := by
  let A : Matrix (Fin k) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
  let K := LinearMap.ker (Matrix.mulVecLin A)
  have hK_eq : K = Submodule.span ℚ {w₀} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := huniq w (by simpa [K, A] using hw)
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton w₀))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hw₀_ker
  have hd_eq : Module.finrank ℚ K = 1 := by
    rw [hK_eq, finrank_span_singleton hw₀_ne]
  obtain ⟨v, hv_ker, hv_li, hv_bd⟩ := int_ker_basis_bound M hM
  have hv0_ker : A *ᵥ (fun j => (v ⟨0, by rw [hd_eq]; omega⟩ j : ℚ)) = 0 :=
    hv_ker ⟨0, by rw [hd_eq]; omega⟩
  have hv0_ne : (fun j => (v ⟨0, by rw [hd_eq]; omega⟩ j : ℚ)) ≠ 0 :=
    hv_li.ne_zero ⟨0, by rw [hd_eq]; omega⟩
  obtain ⟨c, hc⟩ := huniq _ hv0_ker
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hv0_ne
    rw [hc, h0, zero_smul]
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · refine ⟨fun j => -v ⟨0, by rw [hd_eq]; omega⟩ j, -c, neg_pos.mpr hc_neg, fun j => ?_, fun j => ?_⟩
    · have hj := congrFun hc j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      push_cast; linarith
    · rw [Int.natAbs_neg]; exact hv_bd ⟨0, by rw [hd_eq]; omega⟩ j
  · refine ⟨v ⟨0, by rw [hd_eq]; omega⟩, c, hc_pos, fun j => ?_, hv_bd ⟨0, by rw [hd_eq]; omega⟩⟩
    have hj := congrFun hc j
    simpa only [Pi.smul_apply, smul_eq_mul] using hj

private def polyOfIntVec {n : ℕ} (v : Fin n → ℤ) : ℤ[X] :=
  ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.val

private def polyOfRatVec {n : ℕ} (v : Fin n → ℚ) : ℚ[X] :=
  ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.val

private theorem polyOfIntVec_map_rat {n : ℕ} (v : Fin n → ℤ) :
    (polyOfIntVec v).map (algebraMap ℤ ℚ) = polyOfRatVec (fun j => (v j : ℚ)) := by
  simp [polyOfIntVec, polyOfRatVec, Polynomial.map_sum]

private theorem polyOfIntVec_coeff {n : ℕ} (v : Fin n → ℤ) (k : ℕ) :
    (polyOfIntVec v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  rw [polyOfIntVec, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h.symm))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem polyOfRatVec_coeff {n : ℕ} (v : Fin n → ℚ) (k : ℕ) :
    (polyOfRatVec v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  rw [polyOfRatVec, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h.symm))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem polyOfIntVec_natDegree_le {n : ℕ} (v : Fin n → ℤ) :
    (polyOfIntVec v).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [polyOfIntVec_coeff, dif_neg (by omega)]

private theorem polyOfRatVec_eq_self {p : ℚ[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    polyOfRatVec (fun j : Fin (d + 1) => p.coeff j.val) = p := by
  ext k
  rw [polyOfRatVec_coeff]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by omega))).symm

private theorem mul_polyOfRatVec_coeff {n : ℕ} (a : ℚ[X]) (v : Fin n → ℚ) (k : ℕ) :
    (a * polyOfRatVec v).coeff k =
      ∑ j : Fin n, (if j.val ≤ k then a.coeff (k - j.val) else 0) * v j := by
  rw [polyOfRatVec, Finset.mul_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm a (Polynomial.C (v j)), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow']
  split_ifs with h
  · rw [mul_comm]
  · simp

private theorem sum_fin_add3 {α : Type*} [AddCommMonoid α] (a b c : ℕ) (f : Fin (a + b + c) → α) :
    (∑ col : Fin (a + b + c), f col) =
      (∑ j : Fin a, f ⟨j.val, by omega⟩) +
      (∑ j : Fin b, f ⟨a + j.val, by omega⟩) +
      (∑ j : Fin c, f ⟨a + b + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

private noncomputable def buildEuc (a b ua va ub vb : ℚ[X]) (_hb : b ≠ 0) :
    List (ℚ[X] × ℚ[X] × ℚ[X]) :=
  if hrem : a % b = 0 then []
  else
    let q := a / b
    let r := -(a % b)
    let ur := q * ub - ua
    let vr := q * vb - va
    have hr_ne : r ≠ 0 := neg_ne_zero.mpr hrem
    (r, ur, vr) :: buildEuc b r ub vb ur vr hr_ne
termination_by b.natDegree
decreasing_by
  rw [Polynomial.natDegree_neg]
  exact Polynomial.natDegree_lt_natDegree hrem (Polynomial.degree_mod_lt a _hb)

private theorem buildEuc_length_le (a b ua va ub vb : ℚ[X]) (hb : b ≠ 0) :
    (buildEuc a b ua va ub vb hb).length ≤ b.natDegree := by
  induction hn : b.natDegree using Nat.strong_induction_on generalizing a b ua va ub vb with
  | ind d ih =>
    rw [buildEuc]
    split_ifs with hrem
    · simp
    · rw [List.length_cons]
      have hr_ne : -(a % b) ≠ 0 := neg_ne_zero.mpr hrem
      have hr_lt : (-(a % b)).natDegree < b.natDegree := by
        rw [Polynomial.natDegree_neg]
        exact Polynomial.natDegree_lt_natDegree hrem (Polynomial.degree_mod_lt a hb)
      have hrec := ih (-(a % b)).natDegree (hn ▸ hr_lt) b (-(a % b)) ub vb
        ((a / b) * ub - ua) ((a / b) * vb - va) hr_ne rfl
      omega

private noncomputable def eucList (a b ua va ub vb : ℚ[X]) (hb : b ≠ 0) :
    List (ℚ[X] × ℚ[X] × ℚ[X]) :=
  (a, ua, va) :: (b, ub, vb) :: buildEuc a b ua va ub vb hb

private def EucOk (R0 R1 : ℚ[X]) (L : List (ℚ[X] × ℚ[X] × ℚ[X])) : Prop :=
  (∀ x ∈ L, x.1 ≠ 0) ∧
  (∀ x ∈ L, x.2.1 * R0 + x.2.2 * R1 = x.1) ∧
  (∀ i (hi : i + 1 < L.length),
    L[i + 1].1.natDegree < L[i].1.natDegree ∧
    (L[i].2.1 * L[i + 1].2.2 - L[i + 1].2.1 * L[i].2.2 = 1 ∨
     L[i].2.1 * L[i + 1].2.2 - L[i + 1].2.1 * L[i].2.2 = -1)) ∧
  (∀ i (hi : i + 2 < L.length),
    L[i + 2].2.1.natDegree ≤ R1.natDegree - L[i + 1].1.natDegree ∧
    L[i + 2].2.2.natDegree ≤ R0.natDegree - L[i + 1].1.natDegree ∧
    ∃ q : ℚ[X], q.natDegree = L[i].1.natDegree - L[i + 1].1.natDegree ∧
      L[i].1 = q * L[i + 1].1 - L[i + 2].1) ∧
  (∀ i (hi : i < L.length), L[L.length - 1].1 ∣ L[i].1)

private theorem buildEuc_specs (R0 R1 : ℚ[X]) (a b ua va ub vb : ℚ[X]) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b.natDegree < a.natDegree)
    (ha_R0 : a.natDegree ≤ R0.natDegree) (hb_R1 : b.natDegree ≤ R1.natDegree)
    (ha_bez : ua * R0 + va * R1 = a) (hb_bez : ub * R0 + vb * R1 = b)
    (hdet : ua * vb - ub * va = 1 ∨ ua * vb - ub * va = -1)
    (hua_deg : ua.natDegree ≤ R1.natDegree - b.natDegree)
    (hva_deg : va.natDegree ≤ R0.natDegree - b.natDegree)
    (hub_deg : (ub = 0 ∧ b = R1 ∧ va = 0 ∧ ua.natDegree = 0) ∨
      (a.natDegree ≤ R1.natDegree ∧ ub.natDegree ≤ R1.natDegree - a.natDegree))
    (hvb_deg : vb.natDegree ≤ R0.natDegree - a.natDegree) :
    EucOk R0 R1 (eucList a b ua va ub vb hb) := by
  induction hn : b.natDegree using Nat.strong_induction_on generalizing a b ua va ub vb with
  | ind d ih =>
    by_cases hrem : a % b = 0
    · have hL : eucList a b ua va ub vb hb = [(a, ua, va), (b, ub, vb)] := by
        dsimp only [eucList]; rw [buildEuc, dif_pos hrem]
      rw [hL, EucOk]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact absurd hx (List.not_mem_nil)
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ha_bez
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hb_bez
          · exact absurd hx (List.not_mem_nil)
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨hba, hdet⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        omega
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi ⊢
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact ⟨a / b, by have := EuclideanDomain.div_add_mod a b; rw [hrem, add_zero] at this; exact this.symm⟩
        · exact dvd_refl _
    · let q := a / b
      let r := -(a % b)
      let ur := q * ub - ua
      let vr := q * vb - va
      have hr_ne : r ≠ 0 := neg_ne_zero.mpr hrem
      have hL : eucList a b ua va ub vb hb = (a, ua, va) :: eucList b r ub vb ur vr hr_ne := by
        dsimp only [eucList]; rw [buildEuc, dif_neg hrem]
      rw [hL, EucOk]
      have hr_lt : r.natDegree < b.natDegree := by
        dsimp only [r]; rw [Polynomial.natDegree_neg]
        exact Polynomial.natDegree_lt_natDegree hrem (Polynomial.degree_mod_lt a hb)
      have hdiv_eq : a = q * b - r := by
        dsimp only [q, r]
        have := EuclideanDomain.div_add_mod a b
        linear_combination this.symm
      have hr_bez : ur * R0 + vr * R1 = r := by
        dsimp only [ur, vr]
        calc
          (q * ub - ua) * R0 + (q * vb - va) * R1
            = q * (ub * R0 + vb * R1) - (ua * R0 + va * R1) := by ring
          _ = q * b - a := by rw [hb_bez, ha_bez]
          _ = r := by linear_combination -hdiv_eq
      have hdet' : ub * vr - ur * vb = 1 ∨ ub * vr - ur * vb = -1 := by
        dsimp only [ur, vr]
        have heq : ub * (q * vb - va) - (q * ub - ua) * vb = ua * vb - ub * va := by ring
        rw [heq]
        exact hdet
      have hq_ne : q ≠ 0 := by
        intro hq0
        have har : a = -r := by rw [hdiv_eq, hq0, zero_mul, zero_sub]
        have had : a.natDegree = r.natDegree := by rw [har, Polynomial.natDegree_neg]
        omega
      have hq_deg : q.natDegree = a.natDegree - b.natDegree := by
        have hmul_deg : (q * b).natDegree = q.natDegree + b.natDegree := Polynomial.natDegree_mul hq_ne hb
        have hr_qb : r.natDegree < (q * b).natDegree := by omega
        have ha_qb : a.natDegree = (q * b).natDegree := by
          rw [hdiv_eq]
          exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hr_qb
        omega
      have hur_deg : ur.natDegree ≤ R1.natDegree - b.natDegree := by
        dsimp only [ur]
        rcases hub_deg with ⟨rfl, _, _, hua0⟩ | ⟨ha_R1, hub⟩
        · simp [hua0]
        · have hqub : (q * ub).natDegree ≤ q.natDegree + ub.natDegree := Polynomial.natDegree_mul_le
          have h1 : (q * ub).natDegree ≤ R1.natDegree - b.natDegree := by omega
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 hua_deg)
      have hvr_deg : vr.natDegree ≤ R0.natDegree - b.natDegree := by
        dsimp only [vr]
        have hqvb : (q * vb).natDegree ≤ q.natDegree + vb.natDegree := Polynomial.natDegree_mul_le
        have h1 : (q * vb).natDegree ≤ R0.natDegree - b.natDegree := by omega
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 hva_deg)
      have hub_r : ub.natDegree ≤ R1.natDegree - r.natDegree := by
        rcases hub_deg with ⟨rfl, _, _, _⟩ | ⟨_, hub⟩
        · simp
        · omega
      have hvb_r : vb.natDegree ≤ R0.natDegree - r.natDegree := by omega
      have hih := ih r.natDegree (hn ▸ hr_lt) b r ub vb ur vr hb hr_ne hr_lt
        (hba.le.trans ha_R0) (hr_lt.le.trans hb_R1) hb_bez hr_bez hdet' hub_r hvb_r
        (Or.inr ⟨hb_R1, hur_deg⟩) hvr_deg rfl
      rw [EucOk] at hih
      rcases hih with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact h1 x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha_bez
        · exact h2 x hx
      · intro i hi
        cases i with
        | zero => exact ⟨hba, hdet⟩
        | succ i' => exact h3 i' (by simpa [List.length_cons] using hi)
      · intro i hi
        cases i with
        | zero => exact ⟨hur_deg, hvr_deg, q, hq_deg, hdiv_eq⟩
        | succ i' => exact h4 i' (by simp only [List.length_cons] at hi; omega)
      · intro i hi
        let L_tail := eucList b r ub vb ur vr hr_ne
        have hlen_tail : 2 ≤ L_tail.length := by simp [L_tail, eucList]
        have hidx : L_tail.length - 1 < L_tail.length := by omega
        have hlast_eq : ((a, ua, va) :: L_tail)[((a, ua, va) :: L_tail).length - 1] =
            L_tail[L_tail.length - 1] := by
          simp only [List.length_cons]
          have hsub : L_tail.length + 1 - 1 = (L_tail.length - 1) + 1 := by omega
          simp_rw [hsub]
          exact List.getElem_cons_succ (a, ua, va) L_tail (L_tail.length - 1)
            (by simp only [List.length_cons]; omega)
        change ((a, ua, va) :: L_tail)[((a, ua, va) :: L_tail).length - 1].1 ∣
          ((a, ua, va) :: L_tail)[i].1
        rw [hlast_eq]
        cases i with
        | zero =>
          have hd0 : (L_tail[L_tail.length - 1]'hidx).1 ∣ b := h5 0 (by change 0 < L_tail.length; omega)
          have hd1 : (L_tail[L_tail.length - 1]'hidx).1 ∣ r := h5 1 (by change 1 < L_tail.length; omega)
          change (L_tail[L_tail.length - 1]'hidx).1 ∣ a
          exact (dvd_sub (dvd_mul_of_dvd_right hd0 q) hd1).trans (dvd_of_eq hdiv_eq.symm)
        | succ i' =>
          exact h5 i' (by simp only [List.length_cons] at hi; omega)

/-- Polynomial bit-width bound for `SturmChain` witnesses of `P : ℤ[X]` with `deg ≤ D`, `|coeff| ≤ 2^B`. -/
def sturmWidthPoly : Polynomial ℕ :=
  let w1 := kerBasisWidthPoly.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 2) + Polynomial.X
  kerBasisWidthPoly.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 5 + w1) + w1

theorem kerBasisWidthPoly_mono {a b : ℕ} (hab : a ≤ b) :
    kerBasisWidthPoly.eval a ≤ kerBasisWidthPoly.eval b := by
  simp only [kerBasisWidthPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

def SturmChain.Bounded {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) (w : ℕ) : Prop :=
  (∀ i : Fin (m + 2), (W.S i).natDegree ≤ P.natDegree + 1 ∧ ∀ j, |(W.S i).coeff j| ≤ (2 : ℤ) ^ w) ∧
  (∀ k : Fin m, (W.Q k).natDegree ≤ P.natDegree + 1 ∧ (∀ j, |(W.Q k).coeff j| ≤ (2 : ℤ) ^ w) ∧
    0 < W.α k ∧ W.α k ≤ 2 ^ w ∧ 0 < W.β k ∧ W.β k ≤ 2 ^ w) ∧
  W.U.natDegree ≤ P.natDegree + 1 ∧ (∀ j, |W.U.coeff j| ≤ (2 : ℤ) ^ w) ∧
  W.V.natDegree ≤ P.natDegree + 1 ∧ (∀ j, |W.V.coeff j| ≤ (2 : ℤ) ^ w) ∧
  0 < W.c ∧ W.c ≤ 2 ^ w ∧
  W.P_cof0.natDegree ≤ P.natDegree + 1 ∧ (∀ j, |W.P_cof0.coeff j| ≤ (2 : ℤ) ^ w) ∧
  W.P_cof1.natDegree ≤ P.natDegree + 1 ∧ (∀ j, |W.P_cof1.coeff j| ≤ (2 : ℤ) ^ w) ∧
  0 < W.c_div ∧ W.c_div ≤ 2 ^ w

private theorem natAbs_le_of_abs_le {z : ℤ} {n : ℕ} (h : |z| ≤ (n : ℤ)) : z.natAbs ≤ n :=
  Int.ofNat_le.mp ((Int.natCast_natAbs z).symm ▸ h)

private theorem sturm_call1_step (P : ℤ[X]) {D B w1 : ℕ}
    (hD : P.natDegree = D) (hD_pos : 0 < D)
    (hP_bd : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ (D + B))
    (hPd_bd : ∀ j, |P.derivative.coeff j| ≤ (2 : ℤ) ^ (D + B))
    (hw1_ge : kerBasisWidthPoly.eval (6 * (D + B) + 2) + (D + B) ≤ w1)
    (R_i u_i v_i R_prev u_prev v_prev : ℚ[X])
    (hR_i_ne : R_i ≠ 0)
    (hR_deg_lt : R_i.natDegree < R_prev.natDegree)
    (hR_prev_le : R_prev.natDegree ≤ D)
    (hRi_bez : u_i * P.map (algebraMap ℤ ℚ) + v_i * (P.map (algebraMap ℤ ℚ)).derivative = R_i)
    (hdet : u_prev * v_i - u_i * v_prev = 1 ∨ u_prev * v_i - u_i * v_prev = -1)
    (hu_deg : u_i.natDegree ≤ (D - 1) - R_prev.natDegree)
    (hv_deg : v_i.natDegree ≤ D - R_prev.natDegree) :
    ∃ (S_i U_i V_i : ℤ[X]) (lam_i : ℚ), 0 < lam_i ∧
      S_i.map (algebraMap ℤ ℚ) = Polynomial.C lam_i * R_i ∧
      U_i.map (algebraMap ℤ ℚ) = Polynomial.C lam_i * u_i ∧
      V_i.map (algebraMap ℤ ℚ) = Polynomial.C lam_i * v_i ∧
      S_i.natDegree ≤ D + 1 ∧ (∀ j, |S_i.coeff j| ≤ (2 : ℤ) ^ w1) ∧
      U_i.natDegree ≤ D + 1 ∧ (∀ j, |U_i.coeff j| ≤ (2 : ℤ) ^ w1) ∧
      V_i.natDegree ≤ D + 1 ∧ (∀ j, |V_i.coeff j| ≤ (2 : ℤ) ^ w1) := by
  let PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hD ▸ hD_pos)
  have hinjZQ : Function.Injective (algebraMap ℤ ℚ) := fun a b h => Int.cast_injective h
  have hPQ_ne : PQ ≠ 0 := fun h0 => hP_ne (Polynomial.map_injective _ hinjZQ (by simpa [PQ] using h0))
  have hPQ_deg : PQ.natDegree = D := (Polynomial.natDegree_map_eq_of_injective hinjZQ P).trans hD
  have hPQ'_deg : PQ.derivative.natDegree = D - 1 := by
    have hPd_ne : P.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : ℤ[X] => p.coeff (D - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
      have hsub : D - 1 + 1 = D := Nat.sub_add_cancel hD_pos
      have hc' : P.coeff D * (D : ℤ) = 0 := by
        simpa [hsub, Int.natCast_sub hD_pos, hD] using hc
      have hD0 : (D : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hD_pos.ne'
      have hlead0 : P.coeff P.natDegree = 0 := hD.symm ▸ (mul_eq_zero.mp hc').resolve_right hD0
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hlead0
    have h1 := Polynomial.natDegree_map_eq_of_injective hinjZQ P.derivative
    have hPd_deg : P.derivative.natDegree = D - 1 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hD]; omega), zero_mul]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hD_pos, ← hD]
        have hnz : ((P.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0 := by positivity
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) hnz
    simpa [PQ, Polynomial.derivative_map, hPd_deg] using h1
  let du := (D - 1) - R_prev.natDegree
  let dv := D - R_prev.natDegree
  let ds := R_i.natDegree
  let nu := du + 1
  let nv := dv + 1
  let ns := ds + 1
  let n1 := nu + nv + ns
  let k1 := 2 * D + 1
  have hdu_le : du ≤ D := Nat.sub_le_of_le_add (by omega)
  have hdv_le : dv ≤ D := Nat.sub_le _ _
  have hds_le : ds ≤ D := hR_deg_lt.le.trans hR_prev_le
  have hn1_le : n1 ≤ 3 * D + 1 := by
    change ((D - 1 - R_prev.natDegree + 1) + (D - R_prev.natDegree + 1) + (R_i.natDegree + 1)) ≤ 3 * D + 1
    omega
  let splitU (w : Fin n1 → ℚ) : Fin nu → ℚ := fun j => w ⟨j.val, by omega⟩
  let splitV (w : Fin n1 → ℚ) : Fin nv → ℚ := fun j => w ⟨nu + j.val, by omega⟩
  let splitS (w : Fin n1 → ℚ) : Fin ns → ℚ := fun j => w ⟨nu + nv + j.val, by omega⟩
  let splitU_Z (z : Fin n1 → ℤ) : Fin nu → ℤ := fun j => z ⟨j.val, by omega⟩
  let splitV_Z (z : Fin n1 → ℤ) : Fin nv → ℤ := fun j => z ⟨nu + j.val, by omega⟩
  let splitS_Z (z : Fin n1 → ℤ) : Fin ns → ℤ := fun j => z ⟨nu + nv + j.val, by omega⟩
  let M1 : Matrix (Fin k1) (Fin n1) ℤ := fun row col =>
    if _ : col.val < nu then
      if col.val ≤ row.val then P.coeff (row.val - col.val) else 0
    else if _ : col.val < nu + nv then
      if col.val - nu ≤ row.val then P.derivative.coeff (row.val - (col.val - nu)) else 0
    else
      if col.val - (nu + nv) = row.val then -1 else 0
  have hM1_bd : ∀ row col, (M1 row col).natAbs ≤ 2 ^ (D + B) := by
    intro row col
    dsimp only [M1]
    split_ifs
    · exact natAbs_le_of_abs_le (hP_bd _)
    · simp
    · exact natAbs_le_of_abs_le (hPd_bd _)
    · simp
    · exact Nat.one_le_two_pow
    · simp
  have hM1_mul : ∀ (w : Fin n1 → ℚ) (row : Fin k1),
      (M1.map (Int.castRingHom ℚ) *ᵥ w) row =
        (polyOfRatVec (splitU w) * PQ + polyOfRatVec (splitV w) * PQ.derivative -
          polyOfRatVec (splitS w)).coeff row.val := by
    intro w row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
    have hpart : ∀ (f : Fin n1 → ℚ),
        (∑ col : Fin n1, f col) =
          (∑ j : Fin nu, f ⟨j.val, by omega⟩) +
          (∑ j : Fin nv, f ⟨nu + j.val, by omega⟩) +
          (∑ j : Fin ns, f ⟨nu + nv + j.val, by omega⟩) := fun f => by
      change (∑ col : Fin (nu + nv + ns), f col) = _
      exact sum_fin_add3 nu nv ns f
    rw [hpart]
    have hs1 : (∑ j : Fin nu, ((M1 row ⟨j.val, by omega⟩ : ℤ) : ℚ) * w ⟨j.val, by omega⟩) =
        (PQ * polyOfRatVec (splitU w)).coeff row.val := by
      rw [mul_polyOfRatVec_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt1 : (⟨j.val, by omega⟩ : Fin n1).val < nu := j.isLt
      dsimp only [M1, splitU]
      rw [dif_pos hlt1]
      split_ifs with hle <;> simp [PQ, Polynomial.coeff_map]
    have hs2 : (∑ j : Fin nv, ((M1 row ⟨nu + j.val, by omega⟩ : ℤ) : ℚ) * w ⟨nu + j.val, by omega⟩) =
        (PQ.derivative * polyOfRatVec (splitV w)).coeff row.val := by
      rw [mul_polyOfRatVec_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn1 : ¬ (⟨nu + j.val, by omega⟩ : Fin n1).val < nu := by dsimp; omega
      have hlt2 : (⟨nu + j.val, by omega⟩ : Fin n1).val < nu + nv := by dsimp; omega
      dsimp only [M1, splitV]
      rw [dif_neg hn1, dif_pos hlt2]
      simp only [Nat.add_sub_cancel_left]
      split_ifs with hle <;> simp [PQ, Polynomial.derivative_map, Polynomial.coeff_map]
    have hs3 : (∑ j : Fin ns, ((M1 row ⟨nu + nv + j.val, by omega⟩ : ℤ) : ℚ) * w ⟨nu + nv + j.val, by omega⟩) =
        -(polyOfRatVec (splitS w)).coeff row.val := by
      rw [polyOfRatVec_coeff]
      by_cases hr : row.val < ns
      · rw [dif_pos hr, Finset.sum_eq_single ⟨row.val, hr⟩]
        · have hn1 : ¬ (⟨nu + nv + row.val, by omega⟩ : Fin n1).val < nu := by dsimp; omega
          have hn2 : ¬ (⟨nu + nv + row.val, by omega⟩ : Fin n1).val < nu + nv := by dsimp; omega
          dsimp only [M1, splitS]
          rw [dif_neg hn1, dif_neg hn2, if_pos (by show nu + nv + row.val - (nu + nv) = row.val; omega)]
          simp
        · intro j _ hj
          have hn1 : ¬ (⟨nu + nv + j.val, by omega⟩ : Fin n1).val < nu := by dsimp; omega
          have hn2 : ¬ (⟨nu + nv + j.val, by omega⟩ : Fin n1).val < nu + nv := by dsimp; omega
          have hne : (⟨nu + nv + j.val, by omega⟩ : Fin n1).val - (nu + nv) ≠ row.val := by
            intro h; apply hj; exact Fin.ext (by simp at h; exact h)
          dsimp only [M1]
          rw [dif_neg hn1, dif_neg hn2, if_neg hne]
          simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dif_neg hr, neg_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hn1 : ¬ (⟨nu + nv + j.val, by omega⟩ : Fin n1).val < nu := by dsimp; omega
        have hn2 : ¬ (⟨nu + nv + j.val, by omega⟩ : Fin n1).val < nu + nv := by dsimp; omega
        have hne : (⟨nu + nv + j.val, by omega⟩ : Fin n1).val - (nu + nv) ≠ row.val := by
          dsimp; omega
        dsimp only [M1]
        rw [dif_neg hn1, dif_neg hn2, if_neg hne]
        simp
    rw [hs1, hs2, hs3, Polynomial.coeff_sub, Polynomial.coeff_add, mul_comm PQ, mul_comm PQ.derivative]
    ring
  have hM1_iff : ∀ w : Fin n1 → ℚ, M1.map (Int.castRingHom ℚ) *ᵥ w = 0 ↔
      polyOfRatVec (splitU w) * PQ + polyOfRatVec (splitV w) * PQ.derivative = polyOfRatVec (splitS w) := by
    intro w
    constructor
    · intro hw
      rw [← sub_eq_zero]
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < k1
      · exact (hM1_mul w ⟨k, hk⟩).symm.trans (congrFun hw ⟨k, hk⟩)
      · have hdU0 : (polyOfRatVec (splitU w) * PQ).natDegree ≤ 2 * D := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          have hle : (polyOfRatVec (splitU w)).natDegree ≤ du :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
              rw [polyOfRatVec_coeff, dif_neg (by dsimp [nu]; omega)]
          rw [hPQ_deg]; exact (Nat.add_le_add hle le_rfl).trans (by dsimp [du]; omega)
        have hdV0 : (polyOfRatVec (splitV w) * PQ.derivative).natDegree ≤ 2 * D := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          have hle : (polyOfRatVec (splitV w)).natDegree ≤ dv :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
              rw [polyOfRatVec_coeff, dif_neg (by dsimp [nv]; omega)]
          rw [hPQ'_deg]; exact (Nat.add_le_add hle le_rfl).trans (by dsimp [dv]; omega)
        have hdS0 : (polyOfRatVec (splitS w)).natDegree ≤ 2 * D := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => ?_
          rw [polyOfRatVec_coeff, dif_neg (by dsimp [ns]; omega)]
        have hk_gt : 2 * D < k := by dsimp [k1] at hk; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
          ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
            (max_le hdU0 hdV0)) hdS0)) hk_gt)
    · intro heq
      ext row
      rw [Pi.zero_apply, hM1_mul, heq, sub_self, Polynomial.coeff_zero]
  let w0 : Fin n1 → ℚ := fun col =>
    if _ : col.val < nu then u_i.coeff col.val
    else if _ : col.val < nu + nv then v_i.coeff (col.val - nu)
    else R_i.coeff (col.val - (nu + nv))
  have hw0_U : polyOfRatVec (splitU w0) = u_i := by
    have : splitU w0 = fun j : Fin nu => u_i.coeff j.val := by
      ext j; simp [splitU, w0, j.isLt]
    rw [this]; exact polyOfRatVec_eq_self hu_deg
  have hw0_V : polyOfRatVec (splitV w0) = v_i := by
    have : splitV w0 = fun j : Fin nv => v_i.coeff j.val := by
      ext j
      have h1 : ¬ (nu + j.val) < nu := by omega
      have h2 : nu + j.val < nu + nv := by omega
      simp [splitV, w0, h1, h2]
    rw [this]; exact polyOfRatVec_eq_self hv_deg
  have hw0_S : polyOfRatVec (splitS w0) = R_i := by
    have : splitS w0 = fun j : Fin ns => R_i.coeff j.val := by
      ext j
      have h1 : ¬ (nu + nv + j.val) < nu := by omega
      have h2 : ¬ (nu + nv + j.val) < nu + nv := by omega
      simp [splitS, w0, h1, h2]
    rw [this]; exact polyOfRatVec_eq_self le_rfl
  have hw0_ker : M1.map (Int.castRingHom ℚ) *ᵥ w0 = 0 := by
    rw [hM1_iff, hw0_U, hw0_V, hw0_S]
    exact hRi_bez
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have hS0 : polyOfRatVec (splitS w0) = 0 := by simp [splitS, polyOfRatVec, h0]
    rw [hw0_S] at hS0
    exact hR_i_ne hS0
  have hM1_uniq : ∀ w : Fin n1 → ℚ, M1.map (Int.castRingHom ℚ) *ᵥ w = 0 → ∃ c : ℚ, w = c • w0 := by
    intro w hw
    rw [hM1_iff] at hw
    let u' := polyOfRatVec (splitU w)
    let v' := polyOfRatVec (splitV w)
    let s' := polyOfRatVec (splitS w)
    have huv : (v_i * u' - u_i * v') * PQ = v_i * s' - v' * R_i := by
      linear_combination v_i * hw - v' * hRi_bez
    have hv'_deg : v'.natDegree ≤ dv := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
      rw [polyOfRatVec_coeff, dif_neg (by dsimp [nv]; omega)]
    have hs'_deg : s'.natDegree ≤ ds := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
      rw [polyOfRatVec_coeff, dif_neg (by dsimp [ns]; omega)]
    have hrhs_deg : (v_i * s' - v' * R_i).natDegree < PQ.natDegree := by
      have h1 : (v_i * s').natDegree < PQ.natDegree := by
        by_cases hvs : v_i * s' = 0
        · rw [hvs, Polynomial.natDegree_zero, hPQ_deg]; exact hD_pos
        · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          rw [hPQ_deg]
          have : dv + ds < D := by dsimp [dv, ds]; omega
          exact lt_of_le_of_lt (Nat.add_le_add hv_deg hs'_deg) this
      have h2 : (v' * R_i).natDegree < PQ.natDegree := by
        by_cases hvr : v' * R_i = 0
        · rw [hvr, Polynomial.natDegree_zero, hPQ_deg]; exact hD_pos
        · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          rw [hPQ_deg]
          have : dv + R_i.natDegree < D := by dsimp [dv]; omega
          exact lt_of_le_of_lt (Nat.add_le_add hv'_deg le_rfl) this
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
    have hA0 : v_i * u' - u_i * v' = 0 := by
      by_contra hne
      have hd_ge : PQ.natDegree ≤ ((v_i * u' - u_i * v') * PQ).natDegree := by
        rw [Polynomial.natDegree_mul hne hPQ_ne]; exact Nat.le_add_left _ _
      rw [huv] at hd_ge
      omega
    have hvu : v_i * u' = u_i * v' := sub_eq_zero.mp hA0
    let ε : ℚ := if u_prev * v_i - u_i * v_prev = 1 then 1 else -1
    have hε_eq : u_prev * v_i - u_i * v_prev = Polynomial.C ε := by
      dsimp only [ε]; (rcases hdet with h1 | h1 <;> simp [h1]); norm_num
    have hε2 : ε * ε = 1 := by dsimp only [ε]; split_ifs <;> ring
    let lam_poly : ℚ[X] := Polynomial.C ε * (u_prev * v' - v_prev * u')
    have hu'_eq : u' = lam_poly * u_i := by
      have h1 : (u_prev * v_i - u_i * v_prev) * u' = u_i * (u_prev * v' - v_prev * u') := by
        linear_combination u_prev * hvu
      dsimp only [lam_poly]
      calc
        u' = Polynomial.C (ε * ε) * u' := by rw [hε2, Polynomial.C_1, one_mul]
        _ = Polynomial.C ε * (Polynomial.C ε * u') := by rw [Polynomial.C_mul, mul_assoc]
        _ = Polynomial.C ε * ((u_prev * v_i - u_i * v_prev) * u') := by rw [hε_eq]
        _ = _ := by rw [h1]; ring
    have hv'_eq : v' = lam_poly * v_i := by
      have h1 : (u_prev * v_i - u_i * v_prev) * v' = v_i * (u_prev * v' - v_prev * u') := by
        linear_combination v_prev * hvu
      dsimp only [lam_poly]
      calc
        v' = Polynomial.C (ε * ε) * v' := by rw [hε2, Polynomial.C_1, one_mul]
        _ = Polynomial.C ε * (Polynomial.C ε * v') := by rw [Polynomial.C_mul, mul_assoc]
        _ = Polynomial.C ε * ((u_prev * v_i - u_i * v_prev) * v') := by rw [hε_eq]
        _ = _ := by rw [h1]; ring
    have hs'_eq : s' = lam_poly * R_i := by
      dsimp only [s', u', v'] at *
      rw [← hw, hu'_eq, hv'_eq, ← hRi_bez]; ring
    have hlam_deg0 : lam_poly.natDegree = 0 := by
      by_contra hnz
      have hlam_ne : lam_poly ≠ 0 := fun h0 => hnz (by rw [h0, Polynomial.natDegree_zero])
      have hd_eq : s'.natDegree = lam_poly.natDegree + R_i.natDegree := by
        rw [hs'_eq]; exact Polynomial.natDegree_mul hlam_ne hR_i_ne
      dsimp [ds] at hs'_deg
      omega
    let c := lam_poly.coeff 0
    have hlam_C : lam_poly = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hlam_deg0
    refine ⟨c, funext fun col => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h1 : col.val < nu
    · have hc1 := congrArg (fun p : ℚ[X] => p.coeff col.val) hu'_eq
      rw [hlam_C, Polynomial.coeff_C_mul] at hc1
      simpa [u', polyOfRatVec_coeff, splitU, w0, h1] using hc1
    · by_cases h2 : col.val < nu + nv
      · have hc2 := congrArg (fun p : ℚ[X] => p.coeff (col.val - nu)) hv'_eq
        rw [hlam_C, Polynomial.coeff_C_mul] at hc2
        simp only [v', polyOfRatVec_coeff, splitV, show col.val - nu < nv by omega, ↓reduceDIte] at hc2
        rw [show (⟨nu + (col.val - nu), by omega⟩ : Fin n1) = col from Fin.ext (by dsimp; omega)] at hc2
        simpa [w0, h1, h2] using hc2
      · have hc3 := congrArg (fun p : ℚ[X] => p.coeff (col.val - (nu + nv))) hs'_eq
        rw [hlam_C, Polynomial.coeff_C_mul] at hc3
        simp only [s', polyOfRatVec_coeff, splitS, show col.val - (nu + nv) < ns by omega, ↓reduceDIte] at hc3
        rw [show (⟨nu + nv + (col.val - (nu + nv)), by omega⟩ : Fin n1) = col from Fin.ext (by dsimp; omega)] at hc3
        simpa [w0, h1, h2] using hc3
  obtain ⟨z, c, hc_pos, hz_eq, hz_bd⟩ := int_ker_one_dim_multiple M1 hM1_bd w0 hw0_ne hw0_ker hM1_uniq
  have hw1_le : kerBasisWidthPoly.eval (k1 + n1 + (D + B)) ≤ w1 := by
    have hle : k1 + n1 + (D + B) ≤ 6 * (D + B) + 2 := by dsimp [k1]; omega
    exact (kerBasisWidthPoly_mono hle).trans (Nat.le_trans (Nat.le_add_right _ _) hw1_ge)
  have hz_bd_w1 : ∀ j, |z j| ≤ (2 : ℤ) ^ w1 := fun j =>
    (show |z j| ≤ ((2 ^ kerBasisWidthPoly.eval (k1 + n1 + (D + B)) : ℕ) : ℤ) from by
      rw [← Int.natCast_natAbs (z j)]; exact_mod_cast hz_bd j).trans
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_le)
  refine ⟨polyOfIntVec (splitS_Z z), polyOfIntVec (splitU_Z z), polyOfIntVec (splitV_Z z), c, hc_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [polyOfIntVec_map_rat, ← hw0_S]
    ext k; simp only [polyOfRatVec_coeff, Polynomial.coeff_C_mul, splitS_Z, splitS]
    split_ifs with hk
    · exact hz_eq _
    · simp
  · rw [polyOfIntVec_map_rat, ← hw0_U]
    ext k; simp only [polyOfRatVec_coeff, Polynomial.coeff_C_mul, splitU_Z, splitU]
    split_ifs with hk
    · exact hz_eq _
    · simp
  · rw [polyOfIntVec_map_rat, ← hw0_V]
    ext k; simp only [polyOfRatVec_coeff, Polynomial.coeff_C_mul, splitV_Z, splitV]
    split_ifs with hk
    · exact hz_eq _
    · simp
  · exact (polyOfIntVec_natDegree_le _).trans (by dsimp [ns]; omega)
  · intro j; rw [polyOfIntVec_coeff]; split_ifs; exact hz_bd_w1 _; positivity
  · exact (polyOfIntVec_natDegree_le _).trans (by dsimp [nu]; omega)
  · intro j; rw [polyOfIntVec_coeff]; split_ifs; exact hz_bd_w1 _; positivity
  · exact (polyOfIntVec_natDegree_le _).trans (by dsimp [nv]; omega)
  · intro j; rw [polyOfIntVec_coeff]; split_ifs; exact hz_bd_w1 _; positivity

private theorem sturm_call2_step {D w1 w2 : ℕ}
    (hw2_ge : kerBasisWidthPoly.eval (3 * D + 4 + w1) + w1 ≤ w2)
    (S0 S1 S2 : ℤ[X]) (R0k R1k R2k q_k : ℚ[X]) (l0 l1 l2 : ℚ)
    (hl0 : 0 < l0) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hS0Q : S0.map (algebraMap ℤ ℚ) = Polynomial.C l0 * R0k)
    (hS1Q : S1.map (algebraMap ℤ ℚ) = Polynomial.C l1 * R1k)
    (hS2Q : S2.map (algebraMap ℤ ℚ) = Polynomial.C l2 * R2k)
    (hS0_deg : S0.natDegree ≤ D + 1) (hS2_deg : S2.natDegree ≤ D + 1)
    (hS0_bd : ∀ j, |S0.coeff j| ≤ (2 : ℤ) ^ w1)
    (hS1_bd : ∀ j, |S1.coeff j| ≤ (2 : ℤ) ^ w1)
    (hS2_bd : ∀ j, |S2.coeff j| ≤ (2 : ℤ) ^ w1)
    (hR1k_ne : R1k ≠ 0) (hR2k_ne : R2k ≠ 0)
    (hR0_deg : R0k.natDegree ≤ D) (hR1_deg : R1k.natDegree ≤ D)
    (hlt_deg : R2k.natDegree < R1k.natDegree)
    (hqk_deg : q_k.natDegree = R0k.natDegree - R1k.natDegree)
    (hqk_eq : R0k = q_k * R1k - R2k) :
    ∃ (Q_k : ℤ[X]) (α_k β_k : ℕ), 0 < α_k ∧ 0 < β_k ∧
      Polynomial.C (α_k : ℤ) * S0 = Q_k * S1 - Polynomial.C (β_k : ℤ) * S2 ∧
      Q_k.natDegree ≤ D + 1 ∧ (∀ j, |Q_k.coeff j| ≤ (2 : ℤ) ^ w2) ∧
      α_k ≤ 2 ^ w2 ∧ β_k ≤ 2 ^ w2 := by
  let dq := R0k.natDegree - R1k.natDegree
  let nq := dq + 1
  let n2 := 1 + nq + 1
  let k2 := 2 * D + 1
  have hdq_le : dq ≤ D := Nat.sub_le_of_le_add (hR0_deg.trans (Nat.le_add_right _ _))
  have hn2_le : n2 ≤ D + 3 := by dsimp [n2, nq]; omega
  let splitQ (w : Fin n2 → ℚ) : Fin nq → ℚ := fun j => w ⟨1 + j.val, by omega⟩
  let splitQ_Z (z : Fin n2 → ℤ) : Fin nq → ℤ := fun j => z ⟨1 + j.val, by omega⟩
  let M2 : Matrix (Fin k2) (Fin n2) ℤ := fun row col =>
    if col.val = 0 then S0.coeff row.val
    else if _ : col.val < 1 + nq then
      if col.val - 1 ≤ row.val then -S1.coeff (row.val - (col.val - 1)) else 0
    else S2.coeff row.val
  have hM2_bd : ∀ row col, (M2 row col).natAbs ≤ 2 ^ w1 := by
    intro row col
    dsimp only [M2]
    split_ifs
    · exact natAbs_le_of_abs_le (hS0_bd row.val)
    · rw [Int.natAbs_neg]; exact natAbs_le_of_abs_le (hS1_bd _)
    · simp
    · exact natAbs_le_of_abs_le (hS2_bd row.val)
  have hM2_mul : ∀ (w : Fin n2 → ℚ) (row : Fin k2),
      (M2.map (Int.castRingHom ℚ) *ᵥ w) row =
        (Polynomial.C (w 0) * S0.map (algebraMap ℤ ℚ) -
          polyOfRatVec (splitQ w) * S1.map (algebraMap ℤ ℚ) +
          Polynomial.C (w ⟨1 + nq, by omega⟩) * S2.map (algebraMap ℤ ℚ)).coeff row.val := by
    intro w row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
    have hpart' : ∀ (f : Fin n2 → ℚ),
        (∑ col : Fin n2, f col) =
          f 0 + (∑ j : Fin nq, f ⟨1 + j.val, by omega⟩) + f ⟨1 + nq, by omega⟩ := fun f => by
      change (∑ col : Fin (1 + nq + 1), f col) = _
      rw [sum_fin_add3 1 nq 1 f, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [Fin.ext_iff]
    rw [hpart']
    have h0 : ((M2 row 0 : ℤ) : ℚ) * w 0 = (Polynomial.C (w 0) * S0.map (algebraMap ℤ ℚ)).coeff row.val := by
      dsimp only [M2]
      rw [if_pos (Fin.val_zero _), Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm]
    have hmid : (∑ j : Fin nq, ((M2 row ⟨1 + j.val, by omega⟩ : ℤ) : ℚ) * w ⟨1 + j.val, by omega⟩) =
        -(polyOfRatVec (splitQ w) * S1.map (algebraMap ℤ ℚ)).coeff row.val := by
      rw [mul_comm (polyOfRatVec (splitQ w)), mul_polyOfRatVec_coeff, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne0 : (⟨1 + j.val, by omega⟩ : Fin n2).val ≠ 0 := by dsimp; omega
      have hlt1 : (⟨1 + j.val, by omega⟩ : Fin n2).val < 1 + nq := by dsimp; omega
      dsimp only [M2, splitQ]
      rw [if_neg hne0, dif_pos hlt1, show (⟨1 + j.val, by omega⟩ : Fin n2).val - 1 = j.val by dsimp; omega]
      split_ifs with hle
      · simp [Polynomial.coeff_map]
      · simp
    have hlast : ((M2 row ⟨1 + nq, by omega⟩ : ℤ) : ℚ) * w ⟨1 + nq, by omega⟩ =
        (Polynomial.C (w ⟨1 + nq, by omega⟩) * S2.map (algebraMap ℤ ℚ)).coeff row.val := by
      have hne0 : (⟨1 + nq, by omega⟩ : Fin n2).val ≠ 0 := by dsimp; omega
      have hn1 : ¬ (⟨1 + nq, by omega⟩ : Fin n2).val < 1 + nq := by dsimp; omega
      dsimp only [M2]
      rw [if_neg hne0, dif_neg hn1, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm]
    rw [h0, hmid, hlast, Polynomial.coeff_add, Polynomial.coeff_sub]
    ring
  have hM2_iff : ∀ w : Fin n2 → ℚ, M2.map (Int.castRingHom ℚ) *ᵥ w = 0 ↔
      Polynomial.C (w 0) * S0.map (algebraMap ℤ ℚ) -
        polyOfRatVec (splitQ w) * S1.map (algebraMap ℤ ℚ) +
        Polynomial.C (w ⟨1 + nq, by omega⟩) * S2.map (algebraMap ℤ ℚ) = 0 := by
    intro w
    constructor
    · intro hw
      ext r
      rw [Polynomial.coeff_zero]
      by_cases hr : r < k2
      · exact (hM2_mul w ⟨r, hr⟩).symm.trans (congrFun hw ⟨r, hr⟩)
      · have hd0 : (Polynomial.C (w 0) * S0.map (algebraMap ℤ ℚ)).natDegree ≤ D + 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_map_le).trans hS0_deg)
        have hd1 : (polyOfRatVec (splitQ w) * S1.map (algebraMap ℤ ℚ)).natDegree ≤ 2 * D := by
          refine Polynomial.natDegree_mul_le.trans ?_
          have hq_le : (polyOfRatVec (splitQ w)).natDegree ≤ dq :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
              rw [polyOfRatVec_coeff, dif_neg (by dsimp [nq]; omega)]
          have hR1_le : (S1.map (algebraMap ℤ ℚ)).natDegree ≤ D := by
            rw [hS1Q, Polynomial.natDegree_C_mul hl1.ne']; exact hR1_deg
          exact (Nat.add_le_add hq_le hR1_le).trans (by dsimp [dq]; omega)
        have hd2 : (Polynomial.C (w ⟨1 + nq, by omega⟩) * S2.map (algebraMap ℤ ℚ)).natDegree ≤ D + 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_map_le).trans hS2_deg)
        have hr_gt : 2 * D < r := by dsimp [k2] at hr; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
          ((Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (hd0.trans (by omega)) hd1)) (hd2.trans (by omega))))
          (by omega))
    · intro heq
      ext row
      rw [Pi.zero_apply, hM2_mul, heq, Polynomial.coeff_zero]
  let w0 : Fin n2 → ℚ := fun col =>
    if col.val = 0 then l1 * l2
    else if _ : col.val < 1 + nq then (l0 * l2) * q_k.coeff (col.val - 1)
    else l0 * l1
  have hw0_Q : polyOfRatVec (splitQ w0) = Polynomial.C (l0 * l2) * q_k := by
    have : splitQ w0 = fun j : Fin nq => (Polynomial.C (l0 * l2) * q_k).coeff j.val := by
      ext j
      have hne0 : (⟨1 + j.val, by omega⟩ : Fin n2).val ≠ 0 := by dsimp; omega
      have hlt1 : (⟨1 + j.val, by omega⟩ : Fin n2).val < 1 + nq := by dsimp; omega
      simp [splitQ, w0, hne0, hlt1, Polynomial.coeff_C_mul, mul_assoc]
    rw [this]
    exact polyOfRatVec_eq_self ((Polynomial.natDegree_C_mul_le _ _).trans hqk_deg.le)
  have hw0_ker : M2.map (Int.castRingHom ℚ) *ᵥ w0 = 0 := by
    rw [hM2_iff, hw0_Q]
    have h0 : w0 0 = l1 * l2 := rfl
    have hlast : w0 ⟨1 + nq, by omega⟩ = l0 * l1 := by
      have hne0 : (⟨1 + nq, by omega⟩ : Fin n2).val ≠ 0 := by dsimp; omega
      have hn1 : ¬ (⟨1 + nq, by omega⟩ : Fin n2).val < 1 + nq := by dsimp; omega
      simp [w0, hne0, hn1]
    rw [h0, hlast, hS0Q, hS1Q, hS2Q, hqk_eq]
    simp only [Polynomial.C_mul]
    ring
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp only [w0, Pi.zero_apply, Fin.val_zero, ↓reduceIte] at this
    exact (mul_pos hl1 hl2).ne' this
  have hM2_uniq : ∀ w : Fin n2 → ℚ, M2.map (Int.castRingHom ℚ) *ᵥ w = 0 → ∃ c : ℚ, w = c • w0 := by
    intro w hw
    rw [hM2_iff] at hw
    let α' := w 0
    let Q' := polyOfRatVec (splitQ w)
    let β' := w ⟨1 + nq, by omega⟩
    have heq' : (Polynomial.C (α' * l0) * q_k - Polynomial.C l1 * Q') * R1k =
        Polynomial.C (α' * l0 - β' * l2) * R2k := by
      have hw' := hw
      rw [hS0Q, hS1Q, hS2Q] at hw'
      change Polynomial.C α' * (Polynomial.C l0 * R0k) - Q' * (Polynomial.C l1 * R1k) +
          Polynomial.C β' * (Polynomial.C l2 * R2k) = 0 at hw'
      rw [hqk_eq] at hw'
      simp only [Polynomial.C_mul, Polynomial.C_sub]
      linear_combination hw'
    have hαβ : α' * l0 - β' * l2 = 0 := by
      by_contra hne
      have hrhs_ne : Polynomial.C (α' * l0 - β' * l2) * R2k ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hne) hR2k_ne
      have hlhs_ne : Polynomial.C (α' * l0) * q_k - Polynomial.C l1 * Q' ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at heq'
        exact hrhs_ne heq'.symm
      have hd_lhs : R1k.natDegree ≤ ((Polynomial.C (α' * l0) * q_k - Polynomial.C l1 * Q') * R1k).natDegree := by
        rw [Polynomial.natDegree_mul hlhs_ne hR1k_ne]; exact Nat.le_add_left _ _
      have hd_rhs : (Polynomial.C (α' * l0 - β' * l2) * R2k).natDegree = R2k.natDegree :=
        Polynomial.natDegree_C_mul hne
      rw [heq', hd_rhs] at hd_lhs
      omega
    have hQ'_eq : Q' = Polynomial.C (α' * l0 / l1) * q_k := by
      rw [hαβ, Polynomial.C_0, zero_mul] at heq'
      have h0 := (mul_eq_zero.mp heq').resolve_right hR1k_ne
      have h1 : Polynomial.C l1 * Q' = Polynomial.C (α' * l0) * q_k := (sub_eq_zero.mp h0).symm
      have hC : Polynomial.C l1⁻¹ * (Polynomial.C l1 * Q') =
          Polynomial.C l1⁻¹ * (Polynomial.C (α' * l0) * q_k) := congrArg _ h1
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hl1.ne', Polynomial.C_1, one_mul,
        ← mul_assoc, ← Polynomial.C_mul] at hC
      simpa [div_eq_mul_inv, mul_comm l1⁻¹] using hC
    refine ⟨α' / (l1 * l2), funext fun col => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h0c : col.val = 0
    · have hcol : col = 0 := Fin.ext h0c
      rw [hcol]
      change α' = α' / (l1 * l2) * (l1 * l2)
      field_simp [hl1.ne', hl2.ne']
    · by_cases h1c : col.val < 1 + nq
      · have hc := congrArg (fun p : ℚ[X] => p.coeff (col.val - 1)) hQ'_eq
        rw [Polynomial.coeff_C_mul] at hc
        simp only [Q', polyOfRatVec_coeff, splitQ, show col.val - 1 < nq by omega, ↓reduceDIte] at hc
        rw [show (⟨1 + (col.val - 1), by omega⟩ : Fin n2) = col from Fin.ext (by dsimp; omega)] at hc
        rw [hc]
        dsimp only [w0]; rw [if_neg h0c, dif_pos h1c]
        field_simp [hl1.ne', hl2.ne']
      · have hcol_lt := col.isLt
        have hcol_val : col.val = 1 + nq := by dsimp [n2] at hcol_lt; omega
        have hcol : col = ⟨1 + nq, by dsimp [n2]; omega⟩ := Fin.ext hcol_val
        rw [hcol]
        dsimp only [w0]; rw [if_neg (by omega), dif_neg (by omega)]
        change β' = α' / (l1 * l2) * (l0 * l1)
        have hba : β' * l2 = α' * l0 := (sub_eq_zero.mp hαβ).symm
        field_simp [hl1.ne', hl2.ne']
        linarith
  obtain ⟨z, c, hc_pos, hz_eq, hz_bd⟩ := int_ker_one_dim_multiple M2 hM2_bd w0 hw0_ne hw0_ker hM2_uniq
  have hw2_le : kerBasisWidthPoly.eval (k2 + n2 + w1) ≤ w2 := by
    have hle : k2 + n2 + w1 ≤ 3 * D + 4 + w1 := by dsimp [k2]; omega
    exact (kerBasisWidthPoly_mono hle).trans (Nat.le_trans (Nat.le_add_right _ _) hw2_ge)
  have hz_bd_w2 : ∀ j, |z j| ≤ (2 : ℤ) ^ w2 := fun j =>
    (show |z j| ≤ ((2 ^ kerBasisWidthPoly.eval (k2 + n2 + w1) : ℕ) : ℤ) from by
      rw [← Int.natCast_natAbs (z j)]; exact_mod_cast hz_bd j).trans
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw2_le)
  have hα_pos_Z : 0 < z 0 := by
    have : (z 0 : ℚ) = c * (l1 * l2) := by simpa [w0] using hz_eq 0
    exact_mod_cast (by rw [this]; exact mul_pos hc_pos (mul_pos hl1 hl2) : (0 : ℚ) < z 0)
  have hβ_pos_Z : 0 < z ⟨1 + nq, by omega⟩ := by
    have hne0 : (⟨1 + nq, by omega⟩ : Fin n2).val ≠ 0 := by dsimp; omega
    have hn1 : ¬ (⟨1 + nq, by omega⟩ : Fin n2).val < 1 + nq := by dsimp; omega
    have : (z ⟨1 + nq, by omega⟩ : ℚ) = c * (l0 * l1) := by
      rw [hz_eq ⟨1 + nq, by omega⟩]; dsimp only [w0]; rw [if_neg hne0, dif_neg hn1]
    exact_mod_cast (by rw [this]; exact mul_pos hc_pos (mul_pos hl0 hl1) :
      (0 : ℚ) < z ⟨1 + nq, by omega⟩)
  refine ⟨polyOfIntVec (splitQ_Z z), (z 0).toNat, (z ⟨1 + nq, by omega⟩).toNat,
    by omega, by omega, ?_, (polyOfIntVec_natDegree_le _).trans (by dsimp [nq]; omega),
    fun j => by rw [polyOfIntVec_coeff]; split_ifs; exact hz_bd_w2 _; positivity,
    by have h1 : z 0 ≤ ((2 ^ w2 : ℕ) : ℤ) := by
         exact_mod_cast (le_abs_self (z 0)).trans (hz_bd_w2 0)
       omega,
    by have h1 : z ⟨1 + nq, by omega⟩ ≤ ((2 ^ w2 : ℕ) : ℤ) := by
         exact_mod_cast (le_abs_self (z ⟨1 + nq, by omega⟩)).trans (hz_bd_w2 ⟨1 + nq, by omega⟩)
       omega⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  have hza : ((z 0).toNat : ℚ) = (z 0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hα_pos_Z.le
  have hzb : ((z ⟨1 + nq, by omega⟩).toNat : ℚ) = (z ⟨1 + nq, by omega⟩ : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hβ_pos_Z.le
  have hC0 : (Polynomial.C ((z 0).toNat : ℤ)).map (algebraMap ℤ ℚ) = Polynomial.C (z 0 : ℚ) := by
    rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, hza]
  have hC1 : (Polynomial.C ((z ⟨1 + nq, by omega⟩).toNat : ℤ)).map (algebraMap ℤ ℚ) =
      Polynomial.C (z ⟨1 + nq, by omega⟩ : ℚ) := by
    rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, hzb]
  have hQ_map : (polyOfIntVec (splitQ_Z z)).map (algebraMap ℤ ℚ) =
      polyOfRatVec (splitQ (fun j => (z j : ℚ))) := by
    rw [polyOfIntVec_map_rat]
  have hker_rat := (hM2_iff (fun j => (z j : ℚ))).mp (by
    ext row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply]
    have h0 : ∑ col, ((M2 row col : ℤ) : ℚ) * (z col : ℚ) =
        c * ∑ col, ((M2 row col : ℤ) : ℚ) * w0 col := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hz_eq col]; ring
    rw [h0, show (∑ col, ((M2 row col : ℤ) : ℚ) * w0 col) = (M2.map (Int.castRingHom ℚ) *ᵥ w0) row from rfl,
      hw0_ker, Pi.zero_apply, mul_zero])
  have hker' : Polynomial.C (z 0 : ℚ) * S0.map (algebraMap ℤ ℚ) -
      polyOfRatVec (splitQ fun j => (z j : ℚ)) * S1.map (algebraMap ℤ ℚ) +
      Polynomial.C (z ⟨1 + nq, by omega⟩ : ℚ) * S2.map (algebraMap ℤ ℚ) = 0 := hker_rat
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    hC0, hC1, hQ_map]
  exact eq_sub_of_add_eq (sub_eq_zero.mp (by rw [← hker']; ring))

private theorem sturm_call3_step (P Slast : ℤ[X]) {D B w1 w2 : ℕ}
    (hD : P.natDegree = D)
    (hP_bd : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ (D + B))
    (hPd_bd : ∀ j, |P.derivative.coeff j| ≤ (2 : ℤ) ^ (D + B))
    (hw1_ge_DB : D + B ≤ w1)
    (hw2_ge : kerBasisWidthPoly.eval (6 * (D + B) + 5 + w1) + w1 ≤ w2)
    (hSlast_bd : ∀ j, |Slast.coeff j| ≤ (2 : ℤ) ^ w1)
    (Rlast g0 g1 : ℚ[X]) (llast : ℚ) (hllast : 0 < llast)
    (hSlastQ : Slast.map (algebraMap ℤ ℚ) = Polynomial.C llast * Rlast)
    (hRlast_ne : Rlast ≠ 0) (hRlast_deg : Rlast.natDegree ≤ D)
    (hg0 : P.map (algebraMap ℤ ℚ) = Rlast * g0)
    (hg1 : (P.map (algebraMap ℤ ℚ)).derivative = Rlast * g1)
    (hg0_deg : g0.natDegree ≤ D - Rlast.natDegree)
    (hg1_deg : g1.natDegree ≤ (D - 1) - Rlast.natDegree) :
    ∃ (c_div : ℕ) (P0 P1 : ℤ[X]), 0 < c_div ∧ c_div ≤ 2 ^ w2 ∧
      Polynomial.C (c_div : ℤ) * P = Slast * P0 ∧
      Polynomial.C (c_div : ℤ) * P.derivative = Slast * P1 ∧
      P0.natDegree ≤ D + 1 ∧ (∀ j, |P0.coeff j| ≤ (2 : ℤ) ^ w2) ∧
      P1.natDegree ≤ D + 1 ∧ (∀ j, |P1.coeff j| ≤ (2 : ℤ) ^ w2) := by
  let PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hPQ_deg : PQ.natDegree = D := (Polynomial.natDegree_map_eq_of_injective Int.cast_injective P).trans hD
  have hPQ'_deg : PQ.derivative.natDegree ≤ D - 1 := by
    dsimp only [PQ]
    rw [Polynomial.derivative_map]
    refine (Polynomial.natDegree_map_le).trans ?_
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hD]; omega), zero_mul]
  let dc0 := D - Rlast.natDegree
  let dc1 := (D - 1) - Rlast.natDegree
  let nc0 := dc0 + 1
  let nc1 := dc1 + 1
  let n3 := 1 + nc0 + nc1
  let k3 := (2 * D + 1) + (2 * D + 1)
  have hn3_le : n3 ≤ 2 * D + 3 := by dsimp [n3, nc0, nc1, dc0, dc1]; omega
  let splitP0 (w : Fin n3 → ℚ) : Fin nc0 → ℚ := fun j => w ⟨1 + j.val, by omega⟩
  let splitP1 (w : Fin n3 → ℚ) : Fin nc1 → ℚ := fun j => w ⟨1 + nc0 + j.val, by omega⟩
  let splitP0_Z (z : Fin n3 → ℤ) : Fin nc0 → ℤ := fun j => z ⟨1 + j.val, by omega⟩
  let splitP1_Z (z : Fin n3 → ℤ) : Fin nc1 → ℤ := fun j => z ⟨1 + nc0 + j.val, by omega⟩
  let M3 : Matrix (Fin k3) (Fin n3) ℤ := fun row col =>
    if row.val < 2 * D + 1 then
      if col.val = 0 then P.coeff row.val
      else if _ : col.val < 1 + nc0 then
        if col.val - 1 ≤ row.val then -Slast.coeff (row.val - (col.val - 1)) else 0
      else 0
    else
      let r' := row.val - (2 * D + 1)
      if col.val = 0 then P.derivative.coeff r'
      else if _ : col.val < 1 + nc0 then 0
      else
        if col.val - (1 + nc0) ≤ r' then -Slast.coeff (r' - (col.val - (1 + nc0))) else 0
  have hM3_bd : ∀ row col, (M3 row col).natAbs ≤ 2 ^ w1 := by
    intro row col
    dsimp only [M3]
    split_ifs
    · exact natAbs_le_of_abs_le ((hP_bd _).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_ge_DB))
    · rw [Int.natAbs_neg]; exact natAbs_le_of_abs_le (hSlast_bd _)
    · simp
    · simp
    · exact natAbs_le_of_abs_le ((hPd_bd _).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_ge_DB))
    · simp
    · rw [Int.natAbs_neg]; exact natAbs_le_of_abs_le (hSlast_bd _)
    · simp
  have hM3_mul : ∀ (w : Fin n3 → ℚ) (row : Fin k3),
      (M3.map (Int.castRingHom ℚ) *ᵥ w) row =
        if row.val < 2 * D + 1 then
          (Polynomial.C (w 0) * PQ - Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP0 w)).coeff row.val
        else
          (Polynomial.C (w 0) * PQ.derivative - Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP1 w)).coeff
            (row.val - (2 * D + 1)) := by
    intro w row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
    have hpart3 : ∀ (f : Fin n3 → ℚ),
        (∑ col : Fin n3, f col) =
          f 0 + (∑ j : Fin nc0, f ⟨1 + j.val, by omega⟩) +
            (∑ j : Fin nc1, f ⟨1 + nc0 + j.val, by omega⟩) := fun f => by
      change (∑ col : Fin (1 + nc0 + nc1), f col) = _
      rw [sum_fin_add3 1 nc0 nc1 f, Fin.sum_univ_one]
      simp [Fin.ext_iff]
    rw [hpart3]
    split_ifs with hrow
    · have h0 : ((M3 row 0 : ℤ) : ℚ) * w 0 = (Polynomial.C (w 0) * PQ).coeff row.val := by
        dsimp only [M3]; rw [if_pos hrow, if_pos (Fin.val_zero _), Polynomial.coeff_C_mul, mul_comm]
        simp [PQ, Polynomial.coeff_map]
      have h1 : (∑ j : Fin nc0, ((M3 row ⟨1 + j.val, by omega⟩ : ℤ) : ℚ) * w ⟨1 + j.val, by omega⟩) =
          -(Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP0 w)).coeff row.val := by
        rw [mul_polyOfRatVec_coeff, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [M3, splitP0]
        rw [if_pos hrow, if_neg (by omega), dif_pos (by omega),
          show (⟨1 + j.val, by omega⟩ : Fin n3).val - 1 = j.val from Nat.add_sub_cancel_left 1 j.val]
        split_ifs with hle <;> simp [Polynomial.coeff_map]
      have h2 : (∑ j : Fin nc1, ((M3 row ⟨1 + nc0 + j.val, by omega⟩ : ℤ) : ℚ) *
          w ⟨1 + nc0 + j.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          dsimp only [M3]
          rw [if_pos hrow, if_neg (by omega), dif_neg (by omega), Int.cast_zero, zero_mul]
      rw [h0, h1, h2, add_zero, Polynomial.coeff_sub]; ring
    · have h0 : ((M3 row 0 : ℤ) : ℚ) * w 0 =
          (Polynomial.C (w 0) * PQ.derivative).coeff (row.val - (2 * D + 1)) := by
        dsimp only [M3]; rw [if_neg hrow, if_pos (Fin.val_zero _), Polynomial.coeff_C_mul, mul_comm]
        simp [PQ, Polynomial.derivative_map, Polynomial.coeff_map]
      have h1 : (∑ j : Fin nc0, ((M3 row ⟨1 + j.val, by omega⟩ : ℤ) : ℚ) * w ⟨1 + j.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          dsimp only [M3]
          rw [if_neg hrow, if_neg (by omega), dif_pos (by omega), Int.cast_zero, zero_mul]
      have h2 : (∑ j : Fin nc1, ((M3 row ⟨1 + nc0 + j.val, by omega⟩ : ℤ) : ℚ) *
          w ⟨1 + nc0 + j.val, by omega⟩) =
          -(Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP1 w)).coeff (row.val - (2 * D + 1)) := by
        rw [mul_polyOfRatVec_coeff, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [M3, splitP1]
        rw [if_neg hrow, if_neg (by omega), dif_neg (by omega),
          show (⟨1 + nc0 + j.val, by omega⟩ : Fin n3).val - (1 + nc0) = j.val from
            Nat.add_sub_cancel_left (1 + nc0) j.val]
        split_ifs with hle <;> simp [Polynomial.coeff_map]
      rw [h0, h1, h2, add_zero, Polynomial.coeff_sub]; ring
  have hM3_iff : ∀ w : Fin n3 → ℚ, M3.map (Int.castRingHom ℚ) *ᵥ w = 0 ↔
      Polynomial.C (w 0) * PQ = Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP0 w) ∧
      Polynomial.C (w 0) * PQ.derivative = Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP1 w) := by
    intro w
    have hSlast_deg : (Slast.map (algebraMap ℤ ℚ)).natDegree ≤ D := by
      rw [hSlastQ, Polynomial.natDegree_C_mul hllast.ne']; exact hRlast_deg
    constructor
    · intro hw
      constructor <;> rw [← sub_eq_zero] <;> ext r <;> rw [Polynomial.coeff_zero]
      · by_cases hr : r < 2 * D + 1
        · have hmv := congrFun hw ⟨r, by dsimp [k3]; omega⟩
          rw [Pi.zero_apply, hM3_mul, if_pos hr] at hmv
          exact hmv
        · have hd0 : (Polynomial.C (w 0) * PQ).natDegree ≤ 2 * D :=
            (Polynomial.natDegree_C_mul_le _ _).trans (hPQ_deg.le.trans (by omega))
          have hd1 : (Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP0 w)).natDegree ≤ 2 * D := by
            refine Polynomial.natDegree_mul_le.trans ?_
            have hp0 : (polyOfRatVec (splitP0 w)).natDegree ≤ dc0 :=
              Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
                rw [polyOfRatVec_coeff, dif_neg (by dsimp [nc0]; omega)]
            exact (Nat.add_le_add hSlast_deg hp0).trans (by dsimp [dc0]; omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hd0 hd1)) (by omega))
      · by_cases hr : r < 2 * D + 1
        · have hmv := congrFun hw ⟨2 * D + 1 + r, by dsimp [k3]; omega⟩
          rw [Pi.zero_apply, hM3_mul, if_neg (by dsimp; omega)] at hmv
          simpa using hmv
        · have hd0 : (Polynomial.C (w 0) * PQ.derivative).natDegree ≤ 2 * D :=
            (Polynomial.natDegree_C_mul_le _ _).trans (hPQ'_deg.trans (by omega))
          have hd1 : (Slast.map (algebraMap ℤ ℚ) * polyOfRatVec (splitP1 w)).natDegree ≤ 2 * D := by
            refine Polynomial.natDegree_mul_le.trans ?_
            have hp1 : (polyOfRatVec (splitP1 w)).natDegree ≤ dc1 :=
              Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => by
                rw [polyOfRatVec_coeff, dif_neg (by dsimp [nc1]; omega)]
            exact (Nat.add_le_add hSlast_deg hp1).trans (by dsimp [dc1]; omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hd0 hd1)) (by omega))
    · rintro ⟨heq0, heq1⟩
      ext row
      rw [Pi.zero_apply, hM3_mul]
      split_ifs
      · rw [heq0, sub_self, Polynomial.coeff_zero]
      · rw [heq1, sub_self, Polynomial.coeff_zero]
  let w0 : Fin n3 → ℚ := fun col =>
    if col.val = 0 then llast
    else if _ : col.val < 1 + nc0 then g0.coeff (col.val - 1)
    else g1.coeff (col.val - (1 + nc0))
  have hw0_P0 : polyOfRatVec (splitP0 w0) = g0 := by
    have : splitP0 w0 = fun j : Fin nc0 => g0.coeff j.val := by
      ext j
      simp [splitP0, w0, show (1 + j.val) ≠ 0 by omega, show 1 + j.val < 1 + nc0 by omega]
    rw [this]; exact polyOfRatVec_eq_self hg0_deg
  have hw0_P1 : polyOfRatVec (splitP1 w0) = g1 := by
    have : splitP1 w0 = fun j : Fin nc1 => g1.coeff j.val := by
      ext j
      simp [splitP1, w0, show (1 + nc0 + j.val) ≠ 0 by omega,
        show ¬ 1 + nc0 + j.val < 1 + nc0 by omega]
    rw [this]; exact polyOfRatVec_eq_self hg1_deg
  have hw0_ker : M3.map (Int.castRingHom ℚ) *ᵥ w0 = 0 := by
    rw [hM3_iff, hw0_P0, hw0_P1, hSlastQ]
    have h0 : w0 0 = llast := rfl
    rw [h0]
    constructor
    · dsimp only [PQ]; rw [hg0]; ring
    · dsimp only [PQ]; rw [hg1]; ring
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp only [w0, Pi.zero_apply, Fin.val_zero, ↓reduceIte] at this
    exact hllast.ne' this
  have hM3_uniq : ∀ w : Fin n3 → ℚ, M3.map (Int.castRingHom ℚ) *ᵥ w = 0 → ∃ c : ℚ, w = c • w0 := by
    intro w hw
    rw [hM3_iff] at hw
    rcases hw with ⟨heq0, heq1⟩
    let c' := w 0
    have hP0_eq : polyOfRatVec (splitP0 w) = Polynomial.C (c' / llast) * g0 := by
      have heq0' := heq0
      dsimp only [PQ] at heq0'
      rw [hg0, hSlastQ] at heq0'
      have h1 : Rlast * (Polynomial.C c' * g0) = Rlast * (Polynomial.C llast * polyOfRatVec (splitP0 w)) := by
        change Polynomial.C c' * (Rlast * g0) = (Polynomial.C llast * Rlast) * polyOfRatVec (splitP0 w) at heq0'
        linear_combination heq0'
      have h2 := mul_left_cancel₀ hRlast_ne h1
      calc
        polyOfRatVec (splitP0 w)
          = Polynomial.C (llast⁻¹ * llast) * polyOfRatVec (splitP0 w) := by
              rw [inv_mul_cancel₀ hllast.ne', Polynomial.C_1, one_mul]
        _ = Polynomial.C llast⁻¹ * (Polynomial.C llast * polyOfRatVec (splitP0 w)) := by
              rw [Polynomial.C_mul, mul_assoc]
        _ = Polynomial.C llast⁻¹ * (Polynomial.C c' * g0) := by rw [← h2]
        _ = Polynomial.C (c' / llast) * g0 := by
              rw [← mul_assoc, ← Polynomial.C_mul, div_eq_mul_inv, mul_comm c']
    have hP1_eq : polyOfRatVec (splitP1 w) = Polynomial.C (c' / llast) * g1 := by
      have heq1' := heq1
      dsimp only [PQ] at heq1'
      rw [hg1, hSlastQ] at heq1'
      have h1 : Rlast * (Polynomial.C c' * g1) = Rlast * (Polynomial.C llast * polyOfRatVec (splitP1 w)) := by
        change Polynomial.C c' * (Rlast * g1) = (Polynomial.C llast * Rlast) * polyOfRatVec (splitP1 w) at heq1'
        linear_combination heq1'
      have h2 := mul_left_cancel₀ hRlast_ne h1
      calc
        polyOfRatVec (splitP1 w)
          = Polynomial.C (llast⁻¹ * llast) * polyOfRatVec (splitP1 w) := by
              rw [inv_mul_cancel₀ hllast.ne', Polynomial.C_1, one_mul]
        _ = Polynomial.C llast⁻¹ * (Polynomial.C llast * polyOfRatVec (splitP1 w)) := by
              rw [Polynomial.C_mul, mul_assoc]
        _ = Polynomial.C llast⁻¹ * (Polynomial.C c' * g1) := by rw [← h2]
        _ = Polynomial.C (c' / llast) * g1 := by
              rw [← mul_assoc, ← Polynomial.C_mul, div_eq_mul_inv, mul_comm c']
    refine ⟨c' / llast, funext fun col => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h0c : col.val = 0
    · have hcol : col = 0 := Fin.ext h0c
      rw [hcol]
      change c' = c' / llast * llast
      field_simp [hllast.ne']
    · by_cases h1c : col.val < 1 + nc0
      · have hc := congrArg (fun p : ℚ[X] => p.coeff (col.val - 1)) hP0_eq
        rw [Polynomial.coeff_C_mul] at hc
        simp only [polyOfRatVec_coeff, splitP0, show col.val - 1 < nc0 by omega, ↓reduceDIte] at hc
        rw [show (⟨1 + (col.val - 1), by omega⟩ : Fin n3) = col from Fin.ext (by dsimp; omega)] at hc
        rw [hc]
        dsimp only [w0]; rw [if_neg h0c, dif_pos h1c]
      · have hc := congrArg (fun p : ℚ[X] => p.coeff (col.val - (1 + nc0))) hP1_eq
        rw [Polynomial.coeff_C_mul] at hc
        simp only [polyOfRatVec_coeff, splitP1, show col.val - (1 + nc0) < nc1 by omega, ↓reduceDIte] at hc
        rw [show (⟨1 + nc0 + (col.val - (1 + nc0)), by omega⟩ : Fin n3) = col from Fin.ext (by dsimp; omega)] at hc
        rw [hc]
        dsimp only [w0]; rw [if_neg h0c, dif_neg h1c]
  obtain ⟨z, c, hc_pos, hz_eq, hz_bd⟩ := int_ker_one_dim_multiple M3 hM3_bd w0 hw0_ne hw0_ker hM3_uniq
  have hw2_le : kerBasisWidthPoly.eval (k3 + n3 + w1) ≤ w2 := by
    have hle : k3 + n3 + w1 ≤ 6 * (D + B) + 5 + w1 := by dsimp [k3]; omega
    exact (kerBasisWidthPoly_mono hle).trans (Nat.le_trans (Nat.le_add_right _ _) hw2_ge)
  have hz_bd_w2 : ∀ j, |z j| ≤ (2 : ℤ) ^ w2 := fun j =>
    (show |z j| ≤ ((2 ^ kerBasisWidthPoly.eval (k3 + n3 + w1) : ℕ) : ℤ) from by
      rw [← Int.natCast_natAbs (z j)]; exact_mod_cast hz_bd j).trans
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw2_le)
  have hcd_pos_Z : 0 < z 0 := by
    have : (z 0 : ℚ) = c * llast := by simpa [w0] using hz_eq 0
    exact_mod_cast (by rw [this]; exact mul_pos hc_pos hllast : (0 : ℚ) < z 0)
  have hker_rat := (hM3_iff (fun j => (z j : ℚ))).mp (by
    ext row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply]
    have h0 : ∑ col, ((M3 row col : ℤ) : ℚ) * (z col : ℚ) =
        c * ∑ col, ((M3 row col : ℤ) : ℚ) * w0 col := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hz_eq col]; ring
    rw [h0, show (∑ col, ((M3 row col : ℤ) : ℚ) * w0 col) = (M3.map (Int.castRingHom ℚ) *ᵥ w0) row from rfl,
      hw0_ker, Pi.zero_apply, mul_zero])
  refine ⟨(z 0).toNat, polyOfIntVec (splitP0_Z z), polyOfIntVec (splitP1_Z z),
    by omega,
    by have h1 : z 0 ≤ ((2 ^ w2 : ℕ) : ℤ) := by exact_mod_cast (le_abs_self (z 0)).trans (hz_bd_w2 0)
       omega,
    ?_, ?_,
    (polyOfIntVec_natDegree_le _).trans (by dsimp [nc0, dc0]; omega),
    fun j => by rw [polyOfIntVec_coeff]; split_ifs; exact hz_bd_w2 _; positivity,
    (polyOfIntVec_natDegree_le _).trans (by dsimp [nc1, dc1]; omega),
    fun j => by rw [polyOfIntVec_coeff]; split_ifs; exact hz_bd_w2 _; positivity⟩
  · apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    have hzc : ((z 0).toNat : ℚ) = (z 0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hcd_pos_Z.le
    have hC0 : (Polynomial.C ((z 0).toNat : ℤ)).map (algebraMap ℤ ℚ) = Polynomial.C (z 0 : ℚ) := by
      rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, hzc]
    have hP0_map : (polyOfIntVec (splitP0_Z z)).map (algebraMap ℤ ℚ) =
        polyOfRatVec (splitP0 fun j => (z j : ℚ)) := by
      rw [polyOfIntVec_map_rat]
    rw [Polynomial.map_mul, Polynomial.map_mul, hC0, hP0_map]
    exact hker_rat.1
  · apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    have hzc : ((z 0).toNat : ℚ) = (z 0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hcd_pos_Z.le
    have hC0 : (Polynomial.C ((z 0).toNat : ℤ)).map (algebraMap ℤ ℚ) = Polynomial.C (z 0 : ℚ) := by
      rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, hzc]
    have hP1_map : (polyOfIntVec (splitP1_Z z)).map (algebraMap ℤ ℚ) =
        polyOfRatVec (splitP1 fun j => (z j : ℚ)) := by
      rw [polyOfIntVec_map_rat]
    rw [Polynomial.map_mul, Polynomial.map_mul, hC0, hP1_map]
    simpa [PQ, Polynomial.derivative_map] using hker_rat.2

private structure SturmCall1Out (D w1 : ℕ) (R u v : ℚ[X]) where
  S : ℤ[X]
  U : ℤ[X]
  V : ℤ[X]
  lam : ℚ
  lam_pos : 0 < lam
  hS : S.map (algebraMap ℤ ℚ) = Polynomial.C lam * R
  hU : U.map (algebraMap ℤ ℚ) = Polynomial.C lam * u
  hV : V.map (algebraMap ℤ ℚ) = Polynomial.C lam * v
  Sdeg : S.natDegree ≤ D + 1
  Sbd : ∀ j, |S.coeff j| ≤ (2 : ℤ) ^ w1
  Udeg : U.natDegree ≤ D + 1
  Ubd : ∀ j, |U.coeff j| ≤ (2 : ℤ) ^ w1
  Vdeg : V.natDegree ≤ D + 1
  Vbd : ∀ j, |V.coeff j| ≤ (2 : ℤ) ^ w1

theorem sturmChain_exists_bound (P : ℤ[X]) (hP_deg : 0 < P.natDegree)
    (B : ℕ) (hP_bd : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ B) :
    ∃ m : ℕ, m ≤ P.natDegree ∧
      ∃ W : SturmChain P m, W.Valid ∧
        SturmChain.Bounded W (sturmWidthPoly.eval (P.natDegree + B)) := by
  classical
  let D := P.natDegree
  have hD_pos : 0 < D := hP_deg
  let PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP_deg
  have hPQ_ne : PQ ≠ 0 := fun h0 => hP_ne
    (Polynomial.map_injective _ (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ)) (by simpa [PQ] using h0))
  have hPQ_deg : PQ.natDegree = D :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hPd_coeff : ∀ j, P.derivative.coeff j = ((j + 1 : ℕ) : ℤ) * P.coeff (j + 1) := fun j => by
    rw [Polynomial.coeff_derivative]; simp [nsmul_eq_mul, mul_comm]
  have hPd_ne : P.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℤ[X] => p.coeff (D - 1)) h0
    rw [Polynomial.coeff_zero, hPd_coeff, Nat.sub_add_cancel hD_pos] at hc
    have hD0 : ((D : ℤ)) ≠ 0 := Int.ofNat_ne_zero.mpr hD_pos.ne'
    have hlead0 : P.coeff D = 0 := (mul_eq_zero.mp hc).resolve_left hD0
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hlead0
  have hPQ'_ne : PQ.derivative ≠ 0 := by
    intro h0
    apply hPd_ne
    apply Polynomial.map_injective (algebraMap ℤ ℚ)
      (fun a b (h : (algebraMap ℤ ℚ) a = (algebraMap ℤ ℚ) b) => Int.cast_injective h)
    simpa [PQ, Polynomial.derivative_map] using h0
  have hPd_deg : P.derivative.natDegree = D - 1 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [hPd_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by change D < j + 1; omega), mul_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hPd_coeff, Nat.sub_add_cancel hD_pos]
      exact mul_ne_zero (Int.ofNat_ne_zero.mpr hD_pos.ne') (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  have hPQ'_deg : PQ.derivative.natDegree = D - 1 := by
    have := Polynomial.natDegree_map_eq_of_injective
      (by intro a b (h : (algebraMap ℤ ℚ) a = (algebraMap ℤ ℚ) b); exact Int.cast_injective h :
        Function.Injective (algebraMap ℤ ℚ))
      P.derivative
    simpa [PQ, Polynomial.derivative_map, hPd_deg] using this
  have hPd_bd : ∀ j, |P.derivative.coeff j| ≤ (2 : ℤ) ^ (D + B) := by
    intro j
    rw [hPd_coeff]
    by_cases hj : j < D
    · have hj_le : ((j + 1 : ℕ) : ℤ) ≤ 2 ^ D := by
        have h1 : j + 1 ≤ D := hj
        have h2 : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
        exact_mod_cast h1.trans h2
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
      exact mul_le_mul hj_le (hP_bd (j + 1)) (abs_nonneg _) (by positivity)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by change D < j + 1; omega), mul_zero, abs_zero]
      positivity
  have hP_bd_DB : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ (D + B) := fun j =>
    (hP_bd j).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : B ≤ D + B))
  let L_euc := eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne
  have hL_len_ge : 2 ≤ L_euc.length := by simp [L_euc, eucList]
  let m := L_euc.length - 2
  have hm_eq : L_euc.length = m + 2 := by omega
  have hm_le : m ≤ D := by
    have := buildEuc_length_le PQ PQ.derivative 1 0 0 1 hPQ'_ne
    simp only [L_euc, eucList, List.length_cons, m] at this ⊢
    omega
  have hspecs := buildEuc_specs PQ PQ.derivative PQ PQ.derivative 1 0 0 1 hPQ_ne hPQ'_ne
    (by omega) le_rfl le_rfl (by ring) (by ring) (by left; ring)
    (by simp [hPQ'_deg]) (by simp) (Or.inl ⟨rfl, rfl, rfl, by simp⟩) (by simp)
  rw [EucOk] at hspecs
  rcases hspecs with ⟨hR_ne, hR_bez, hR_step, hR_quot, hR_dvd⟩
  let R : Fin (m + 2) → ℚ[X] := fun i => (L_euc[i.val]'(by omega)).1
  let u_euc : Fin (m + 2) → ℚ[X] := fun i => (L_euc[i.val]'(by omega)).2.1
  let v_euc : Fin (m + 2) → ℚ[X] := fun i => (L_euc[i.val]'(by omega)).2.2
  have hm_eq' : (eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne).length = m + 2 := hm_eq
  have hR_deg_le_nat : ∀ k : ℕ, (hk : k < m + 2) → (R ⟨k, hk⟩).natDegree ≤ D := by
    intro k
    induction k with
    | zero => intro hk; simpa [R, L_euc, eucList] using hPQ_deg.le
    | succ k' ih =>
      intro hk
      have hst := (hR_step k' (by rw [hm_eq']; omega)).1
      have ih' := ih (by omega)
      change (R ⟨k' + 1, hk⟩).natDegree < (R ⟨k', by omega⟩).natDegree at hst
      omega
  have hR_deg_le : ∀ i : Fin (m + 2), (R i).natDegree ≤ D := fun i => hR_deg_le_nat i.val i.isLt
  let w1 := kerBasisWidthPoly.eval (6 * (D + B) + 2) + (D + B)
  let w2 := sturmWidthPoly.eval (D + B)
  have hw2_eq : w2 = kerBasisWidthPoly.eval (6 * (D + B) + 5 + w1) + w1 := by
    dsimp only [w2, sturmWidthPoly, w1]
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  have hw1_ge_DB : D + B ≤ w1 := Nat.le_add_left _ _
  have hw1_le_w2 : w1 ≤ w2 := by rw [hw2_eq]; exact Nat.le_add_left _ _
  have h_call1 : ∀ i : Fin (m + 2), Nonempty (SturmCall1Out D w1 (R i) (u_euc i) (v_euc i)) := by
    rintro ⟨iv, hiv⟩
    rcases Nat.lt_trichotomy iv 1 with hi0 | hi1 | hi2
    · have hiv0 : iv = 0 := by omega
      subst hiv0
      refine ⟨⟨P, 1, 0, 1, one_pos, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [R, L_euc, eucList, PQ]
      · simp [u_euc, L_euc, eucList]
      · simp [v_euc, L_euc, eucList]
      · intro j; exact (hP_bd_DB j).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_ge_DB)
      · simp
      · intro j; rw [Polynomial.coeff_one]; split_ifs <;> simp; exact_mod_cast Nat.one_le_two_pow
      · simp
      · intro j; simp
    · subst hi1
      refine ⟨⟨P.derivative, 0, 1, 1, one_pos, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [R, L_euc, eucList, PQ, Polynomial.derivative_map]
      · simp [u_euc, L_euc, eucList]
      · simp [v_euc, L_euc, eucList]
      · intro j; exact (hPd_bd j).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_ge_DB)
      · simp
      · intro j; simp
      · simp
      · intro j; rw [Polynomial.coeff_one]; split_ifs <;> simp; exact_mod_cast Nat.one_le_two_pow
    · have hi_ge2 : 2 ≤ iv := hi2
      let im2 := iv - 2
      have him2 : im2 + 2 < (eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne).length := by rw [hm_eq']; omega
      have hq_i := hR_quot im2 him2
      have hu_deg_le : (u_euc ⟨iv, hiv⟩).natDegree ≤ (D - 1) - (R ⟨iv - 1, by omega⟩).natDegree := by
        have := hq_i.1
        simpa [u_euc, R, L_euc, im2, hPQ'_deg, show im2 + 2 = iv by omega,
          show im2 + 1 = iv - 1 by omega] using this
      have hv_deg_le : (v_euc ⟨iv, hiv⟩).natDegree ≤ D - (R ⟨iv - 1, by omega⟩).natDegree := by
        have := hq_i.2.1
        simpa [v_euc, R, L_euc, im2, hPQ_deg, show im2 + 2 = iv by omega,
          show im2 + 1 = iv - 1 by omega] using this
      obtain ⟨S_i, U_i, V_i, lam_i, hlam_pos, hS, hU, hV, hSdeg, hSbd, hUdeg, hUbd, hVdeg, hVbd⟩ :=
        sturm_call1_step P rfl hD_pos hP_bd_DB hPd_bd le_rfl
          (R ⟨iv, hiv⟩) (u_euc ⟨iv, hiv⟩) (v_euc ⟨iv, hiv⟩)
          (R ⟨iv - 1, by omega⟩) (u_euc ⟨iv - 1, by omega⟩) (v_euc ⟨iv - 1, by omega⟩)
          (by change ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[iv]'(by rw [hm_eq']; omega)).1 ≠ 0
              exact hR_ne _ (List.getElem_mem _))
          (by simpa [R, L_euc, show iv - 1 + 1 = iv by omega] using
              (hR_step (iv - 1) (by rw [hm_eq']; omega)).1)
          (hR_deg_le ⟨iv - 1, by omega⟩)
          (by change ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[iv]'(by rw [hm_eq']; omega)).2.1 * PQ +
                ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[iv]'(by rw [hm_eq']; omega)).2.2 * PQ.derivative =
                ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[iv]'(by rw [hm_eq']; omega)).1
              exact hR_bez _ (List.getElem_mem _))
          (by simpa [u_euc, v_euc, L_euc, show iv - 1 + 1 = iv by omega] using
              (hR_step (iv - 1) (by rw [hm_eq']; omega)).2)
          hu_deg_le hv_deg_le
      exact ⟨⟨S_i, U_i, V_i, lam_i, hlam_pos, hS, hU, hV, hSdeg, hSbd, hUdeg, hUbd, hVdeg, hVbd⟩⟩
  let out1 : ∀ i : Fin (m + 2), SturmCall1Out D w1 (R i) (u_euc i) (v_euc i) := fun i =>
    if h0 : i.val = 0 then
      { S := P, U := 1, V := 0, lam := 1, lam_pos := one_pos
        hS := by
          have : R i = PQ := by
            have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
            rw [hi0]; simp [R, L_euc, eucList]
          rw [this, Polynomial.C_1, one_mul]
        hU := by
          have : u_euc i = 1 := by
            have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
            rw [hi0]; simp [u_euc, L_euc, eucList]
          rw [this, Polynomial.C_1, one_mul, Polynomial.map_one]
        hV := by
          have : v_euc i = 0 := by
            have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
            rw [hi0]; simp [v_euc, L_euc, eucList]
          rw [this, mul_zero, Polynomial.map_zero]
        Sdeg := by omega
        Sbd := fun j => (hP_bd_DB j).trans
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_ge_DB)
        Udeg := by simp
        Ubd := fun j => by
          rw [Polynomial.coeff_one]; split_ifs <;> simp
          exact_mod_cast Nat.one_le_two_pow
        Vdeg := by simp
        Vbd := fun j => by simp }
    else if h1 : i.val = 1 then
      { S := P.derivative, U := 0, V := 1, lam := 1, lam_pos := one_pos
        hS := by
          have : R i = PQ.derivative := by
            have hi1 : i = ⟨1, by have := i.isLt; omega⟩ := Fin.ext h1
            rw [hi1]; simp [R, L_euc, eucList]
          rw [this, Polynomial.C_1, one_mul, Polynomial.derivative_map]
        hU := by
          have : u_euc i = 0 := by
            have hi1 : i = ⟨1, by have := i.isLt; omega⟩ := Fin.ext h1
            rw [hi1]; simp [u_euc, L_euc, eucList]
          rw [this, mul_zero, Polynomial.map_zero]
        hV := by
          have : v_euc i = 1 := by
            have hi1 : i = ⟨1, by have := i.isLt; omega⟩ := Fin.ext h1
            rw [hi1]; simp [v_euc, L_euc, eucList]
          rw [this, Polynomial.C_1, one_mul, Polynomial.map_one]
        Sdeg := by omega
        Sbd := fun j => (hPd_bd j).trans
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_ge_DB)
        Udeg := by simp
        Ubd := fun j => by simp
        Vdeg := by simp
        Vbd := fun j => by
          rw [Polynomial.coeff_one]; split_ifs <;> simp
          exact_mod_cast Nat.one_le_two_pow }
    else Classical.choice (h_call1 i)
  let S_fn : Fin (m + 2) → ℤ[X] := fun i => (out1 i).S
  have hS0_eq : S_fn 0 = P := by simp [S_fn, out1]
  have hS1_eq : S_fn ⟨1, by omega⟩ = P.derivative := by simp [S_fn, out1]
  have hS_ne_Q : ∀ i : Fin (m + 2), (S_fn i).map (algebraMap ℤ ℚ) ≠ 0 := by
    intro i h0
    have hs := (out1 i).hS
    change (S_fn i).map (algebraMap ℤ ℚ) = Polynomial.C (out1 i).lam * R i at hs
    rw [h0] at hs
    have hc0 : Polynomial.C (out1 i).lam ≠ 0 := Polynomial.C_ne_zero.mpr (out1 i).lam_pos.ne'
    exact hR_ne (L_euc[i.val]'(by omega)) (List.getElem_mem _) ((mul_eq_zero.mp hs.symm).resolve_left hc0)
  have hS_ne : ∀ i : Fin (m + 2), S_fn i ≠ 0 := fun i h0 =>
    hS_ne_Q i (by rw [h0, Polynomial.map_zero])
  have h_call2 : ∀ k : Fin m,
      ∃ (Q_k : ℤ[X]) (α_k β_k : ℕ), 0 < α_k ∧ 0 < β_k ∧
        Polynomial.C (α_k : ℤ) * S_fn ⟨k.val, by omega⟩ =
          Q_k * S_fn ⟨k.val + 1, by omega⟩ - Polynomial.C (β_k : ℤ) * S_fn ⟨k.val + 2, by omega⟩ ∧
        Q_k.natDegree ≤ D + 1 ∧ (∀ j, |Q_k.coeff j| ≤ (2 : ℤ) ^ w2) ∧
        α_k ≤ 2 ^ w2 ∧ β_k ≤ 2 ^ w2 := by
    intro k
    obtain ⟨q_k, hqk_deg, hqk_eq⟩ := (hR_quot k.val (by rw [hm_eq']; omega)).2.2
    exact sturm_call2_step (by rw [hw2_eq]; exact Nat.add_le_add_right (kerBasisWidthPoly_mono (by omega)) w1)
      (S_fn ⟨k.val, by omega⟩) (S_fn ⟨k.val + 1, by omega⟩) (S_fn ⟨k.val + 2, by omega⟩)
      (R ⟨k.val, by omega⟩) (R ⟨k.val + 1, by omega⟩) (R ⟨k.val + 2, by omega⟩) q_k
      (out1 ⟨k.val, by omega⟩).lam (out1 ⟨k.val + 1, by omega⟩).lam (out1 ⟨k.val + 2, by omega⟩).lam
      (out1 ⟨k.val, by omega⟩).lam_pos (out1 ⟨k.val + 1, by omega⟩).lam_pos (out1 ⟨k.val + 2, by omega⟩).lam_pos
      (out1 ⟨k.val, by omega⟩).hS (out1 ⟨k.val + 1, by omega⟩).hS (out1 ⟨k.val + 2, by omega⟩).hS
      (out1 ⟨k.val, by omega⟩).Sdeg (out1 ⟨k.val + 2, by omega⟩).Sdeg
      (out1 ⟨k.val, by omega⟩).Sbd (out1 ⟨k.val + 1, by omega⟩).Sbd (out1 ⟨k.val + 2, by omega⟩).Sbd
      (by change ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[k.val + 1]'(by rw [hm_eq']; omega)).1 ≠ 0
          exact hR_ne _ (List.getElem_mem _))
      (by change ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[k.val + 2]'(by rw [hm_eq']; omega)).1 ≠ 0
          exact hR_ne _ (List.getElem_mem _))
      (hR_deg_le ⟨k.val, by omega⟩) (hR_deg_le ⟨k.val + 1, by omega⟩)
      (by simpa [R, L_euc] using (hR_step (k.val + 1) (by rw [hm_eq']; omega)).1)
      (by simpa [R, L_euc] using hqk_deg)
      (by simpa [R, L_euc] using hqk_eq)
  choose Q_fn α_fn β_fn hcall2_spec using h_call2
  let lastIdx : Fin (m + 2) := Fin.last (m + 1)
  let Slast := S_fn lastIdx
  let Rlast := R lastIdx
  let llast := (out1 lastIdx).lam
  have hllast : 0 < llast := (out1 lastIdx).lam_pos
  have hSlastQ : Slast.map (algebraMap ℤ ℚ) = Polynomial.C llast * Rlast := (out1 lastIdx).hS
  have hRlast_ne : Rlast ≠ 0 := by
    change ((eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[m + 1]'(by rw [hm_eq']; omega)).1 ≠ 0
    exact hR_ne _ (List.getElem_mem _)
  have hdvd0 : Rlast ∣ PQ := by
    have h0 := hR_dvd 0 (by rw [hm_eq']; omega)
    have hlast_eq : (eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[(eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne).length - 1].1 = Rlast := by
      simp [Rlast, R, L_euc, lastIdx, hm_eq']
    have hfirst_eq : (eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[0].1 = PQ := by
      simp [eucList]
    rwa [hlast_eq, hfirst_eq] at h0
  have hdvd1 : Rlast ∣ PQ.derivative := by
    have h0 := hR_dvd 1 (by rw [hm_eq']; omega)
    have hlast_eq : (eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[(eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne).length - 1].1 = Rlast := by
      simp [Rlast, R, L_euc, lastIdx, hm_eq']
    have hsecond_eq : (eucList PQ PQ.derivative 1 0 0 1 hPQ'_ne)[1].1 = PQ.derivative := by
      simp [eucList]
    rwa [hlast_eq, hsecond_eq] at h0
  rcases hdvd0 with ⟨g0, hg0⟩
  rcases hdvd1 with ⟨g1, hg1⟩
  have hg0_deg : g0.natDegree ≤ D - Rlast.natDegree := by
    by_cases h0 : g0 = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have : PQ.natDegree = Rlast.natDegree + g0.natDegree := by
        rw [hg0]; exact Polynomial.natDegree_mul hRlast_ne h0
      omega
  have hg1_deg : g1.natDegree ≤ (D - 1) - Rlast.natDegree := by
    by_cases h0 : g1 = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have : PQ.derivative.natDegree = Rlast.natDegree + g1.natDegree := by
        rw [hg1]; exact Polynomial.natDegree_mul hRlast_ne h0
      omega
  have h_call3 :=
    sturm_call3_step P Slast rfl hP_bd_DB hPd_bd hw1_ge_DB hw2_eq.ge
      (out1 lastIdx).Sbd Rlast g0 g1 llast hllast hSlastQ
      hRlast_ne (hR_deg_le lastIdx) hg0 hg1 hg0_deg hg1_deg
  obtain ⟨c_div, P_cof0, P_cof1, hcd_pos, hcd_le, hdiv0, hdiv1, hP0_deg, hP0_bd, hP1_deg, hP1_bd⟩ := h_call3
  let W : SturmChain P m :=
    { S := S_fn
      Q := Q_fn
      α := α_fn
      β := β_fn
      U := (out1 lastIdx).U
      V := (out1 lastIdx).V
      c := 1
      P_cof0 := P_cof0
      P_cof1 := P_cof1
      c_div := c_div }
  refine ⟨m, hm_le, W, ?_, ?_⟩
  · refine ⟨hS0_eq, hS1_eq, Nat.one_pos, hcd_pos, hS_ne, hdiv0, hdiv1, ?_, ?_⟩
    · apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
      simp only [W, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      have hU_eq : ((out1 lastIdx).U).map (algebraMap ℤ ℚ) = Polynomial.C llast * u_euc lastIdx := (out1 lastIdx).hU
      have hV_eq : ((out1 lastIdx).V).map (algebraMap ℤ ℚ) = Polynomial.C llast * v_euc lastIdx := (out1 lastIdx).hV
      have hbez_euc := hR_bez (L_euc[m + 1]'(by omega)) (List.getElem_mem _)
      change u_euc lastIdx * PQ + v_euc lastIdx * PQ.derivative = R lastIdx at hbez_euc
      have hP1 : (P.derivative).map (algebraMap ℤ ℚ) = PQ.derivative := by
        simp [PQ, Polynomial.derivative_map]
      have hP0 : P.map (algebraMap ℤ ℚ) = PQ := rfl
      have h1_fin : (1 : Fin (m + 2)) = ⟨1, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
      rw [hS0_eq, h1_fin, hS1_eq, hU_eq, hV_eq, hP0, hP1]
      calc
        Polynomial.C llast * u_euc lastIdx * PQ +
            Polynomial.C llast * v_euc lastIdx * PQ.derivative
          = Polynomial.C llast * (u_euc lastIdx * PQ + v_euc lastIdx * PQ.derivative) := by ring
        _ = Polynomial.C llast * Rlast := by rw [hbez_euc]
        _ = Slast.map (algebraMap ℤ ℚ) := hSlastQ.symm
        _ = Polynomial.C (1 : ℚ) * (S_fn (Fin.last (m + 1))).map (algebraMap ℤ ℚ) := by
          simp only [Polynomial.C_1, one_mul]; rfl
    · intro k
      obtain ⟨hα, hβ, heq, _⟩ := hcall2_spec k
      exact ⟨hα, hβ, heq⟩
  · have h_w1_w2 : (2 : ℤ) ^ w1 ≤ (2 : ℤ) ^ w2 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1_le_w2
    refine ⟨fun i => ⟨(out1 i).Sdeg, fun j => ((out1 i).Sbd j).trans h_w1_w2⟩,
      fun k => ?_,
      (out1 lastIdx).Udeg, fun j => ((out1 lastIdx).Ubd j).trans h_w1_w2,
      (out1 lastIdx).Vdeg, fun j => ((out1 lastIdx).Vbd j).trans h_w1_w2,
      Nat.one_pos, Nat.one_le_two_pow, hP0_deg, hP0_bd, hP1_deg, hP1_bd, hcd_pos, hcd_le⟩
    obtain ⟨hα, hβ, _, hQd, hQb, hαb, hβb⟩ := hcall2_spec k
    exact ⟨hQd, hQb, hα, hαb, hβ, hβb⟩

end SturmWitness

/-! ### Part 5: `Prop68Cert` Structure, Polynomial Bounds, Soundness & Completeness -/

section Prop68Certificate

/-- Concrete list-backed Sturm chain witness for polynomial-bit certification. -/
structure SturmData where
  m : ℕ
  S : List ℤ[X]
  Q : List ℤ[X]
  α : List ℕ
  β : List ℕ
  U : ℤ[X]
  V : ℤ[X]
  c : ℕ
  P_cof0 : ℤ[X]
  P_cof1 : ℤ[X]
  c_div : ℕ

def SturmData.S_fn (d : SturmData) (i : Fin (d.m + 2)) : ℤ[X] := d.S.getD i.val 0

def SturmData.toChain (P : ℤ[X]) (d : SturmData) : SturmChain P d.m where
  S := d.S_fn
  Q := fun k => d.Q.getD k.val 0
  α := fun k => d.α.getD k.val 0
  β := fun k => d.β.getD k.val 0
  U := d.U
  V := d.V
  c := d.c
  P_cof0 := d.P_cof0
  P_cof1 := d.P_cof1
  c_div := d.c_div

def SturmData.ValidFor (P : ℤ[X]) (d : SturmData) : Prop :=
  d.S.length = d.m + 2 ∧
  d.Q.length = d.m ∧
  d.α.length = d.m ∧
  d.β.length = d.m ∧
  (d.toChain P).Valid

def SturmData.BoundedBy (D_max w : ℕ) (d : SturmData) : Prop :=
  d.m ≤ D_max ∧
  d.S.length = d.m + 2 ∧ d.Q.length = d.m ∧ d.α.length = d.m ∧ d.β.length = d.m ∧
  (∀ i : Fin (d.m + 2), (d.S.getD i.val 0).natDegree ≤ D_max + 1 ∧
    ∀ j, ((d.S.getD i.val 0).coeff j).natAbs ≤ 2 ^ w) ∧
  (∀ k : Fin d.m, (d.Q.getD k.val 0).natDegree ≤ D_max + 1 ∧
    (∀ j, ((d.Q.getD k.val 0).coeff j).natAbs ≤ 2 ^ w) ∧
    0 < d.α.getD k.val 0 ∧ d.α.getD k.val 0 ≤ 2 ^ w ∧
    0 < d.β.getD k.val 0 ∧ d.β.getD k.val 0 ≤ 2 ^ w) ∧
  d.U.natDegree ≤ D_max + 1 ∧ (∀ j, (d.U.coeff j).natAbs ≤ 2 ^ w) ∧
  d.V.natDegree ≤ D_max + 1 ∧ (∀ j, (d.V.coeff j).natAbs ≤ 2 ^ w) ∧
  0 < d.c ∧ d.c ≤ 2 ^ w ∧
  d.P_cof0.natDegree ≤ D_max + 1 ∧ (∀ j, (d.P_cof0.coeff j).natAbs ≤ 2 ^ w) ∧
  d.P_cof1.natDegree ≤ D_max + 1 ∧ (∀ j, (d.P_cof1.coeff j).natAbs ≤ 2 ^ w) ∧
  0 < d.c_div ∧ d.c_div ≤ 2 ^ w

private theorem getD_ofFn_zero {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) (i : Fin m) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

def SturmData.ofChain {P : ℤ[X]} {m : ℕ} (W : SturmChain P m) : SturmData where
  m := m
  S := List.ofFn W.S
  Q := List.ofFn W.Q
  α := List.ofFn W.α
  β := List.ofFn W.β
  U := W.U
  V := W.V
  c := W.c
  P_cof0 := W.P_cof0
  P_cof1 := W.P_cof1
  c_div := W.c_div

theorem SturmData.ofChain_spec {P : ℤ[X]} {m : ℕ} (W : SturmChain P m)
    (hV : W.Valid) {D_max w : ℕ} (hD : P.natDegree ≤ D_max) (hB : SturmChain.Bounded W w)
    (hm : m ≤ D_max) :
    (SturmData.ofChain W).ValidFor P ∧ (SturmData.ofChain W).BoundedBy D_max w := by
  have hS_fn : (SturmData.ofChain W).S_fn = W.S := by
    funext i; exact getD_ofFn_zero W.S i
  have hto : (SturmData.ofChain W).toChain P = W := by
    cases W
    simp only [SturmData.toChain, SturmData.ofChain]
    congr 1 <;> funext i <;> exact getD_ofFn_zero _ i
  have hV' : (SturmData.ofChain W).ValidFor P := by
    refine ⟨by simp [SturmData.ofChain], by simp [SturmData.ofChain],
      by simp [SturmData.ofChain], by simp [SturmData.ofChain], ?_⟩
    rwa [hto]
  refine ⟨hV', hm, by simp [SturmData.ofChain], by simp [SturmData.ofChain],
    by simp [SturmData.ofChain], by simp [SturmData.ofChain], fun i => ?_, fun k => ?_,
    hB.2.2.1.trans (by omega), fun j => natAbs_le_of_abs_le (hB.2.2.2.1 j),
    hB.2.2.2.2.1.trans (by omega), fun j => natAbs_le_of_abs_le (hB.2.2.2.2.2.1 j),
    hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.1.trans (by omega), fun j => natAbs_le_of_abs_le (hB.2.2.2.2.2.2.2.2.2.1 j),
    hB.2.2.2.2.2.2.2.2.2.2.1.trans (by omega),
    fun j => natAbs_le_of_abs_le (hB.2.2.2.2.2.2.2.2.2.2.2.1 j),
    hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hi := hB.1 i
    rw [show (SturmData.ofChain W).S.getD i.val 0 = W.S i from getD_ofFn_zero W.S i]
    exact ⟨hi.1.trans (by omega), fun j => natAbs_le_of_abs_le (hi.2 j)⟩
  · have hk := hB.2.1 k
    rw [show (SturmData.ofChain W).Q.getD k.val 0 = W.Q k from getD_ofFn_zero W.Q k,
      show (SturmData.ofChain W).α.getD k.val 0 = W.α k from getD_ofFn_zero W.α k,
      show (SturmData.ofChain W).β.getD k.val 0 = W.β k from getD_ofFn_zero W.β k]
    exact ⟨hk.1.trans (by omega), fun j => natAbs_le_of_abs_le (hk.2.1 j), hk.2.2⟩

/-- Empty/dummy `SturmData` used when `P.natDegree = 0`. -/
def SturmData.dummy : SturmData where
  m := 0
  S := [1, 1]
  Q := []
  α := []
  β := []
  U := 0
  V := 0
  c := 1
  P_cof0 := 0
  P_cof1 := 0
  c_div := 1

theorem SturmData.dummy_bounded (D_max w : ℕ) : SturmData.dummy.BoundedBy D_max w := by
  refine ⟨Nat.zero_le _, by simp [dummy], by simp [dummy], by simp [dummy], by simp [dummy],
    fun i => ?_, fun k => Fin.elim0 k, by simp [dummy], fun j => by simp [dummy],
    by simp [dummy], fun j => by simp [dummy], one_pos, Nat.one_le_two_pow,
    by simp [dummy], fun j => by simp [dummy], by simp [dummy], fun j => by simp [dummy],
    one_pos, Nat.one_le_two_pow⟩
  fin_cases i
  · refine ⟨by simp [dummy], fun j => ?_⟩
    change ((1 : ℤ[X]).coeff j).natAbs ≤ 2 ^ w
    rw [Polynomial.coeff_one]; split_ifs <;> [exact Nat.one_le_two_pow; exact Nat.zero_le _]
  · refine ⟨by simp [dummy], fun j => ?_⟩
    change ((1 : ℤ[X]).coeff j).natAbs ≤ 2 ^ w
    rw [Polynomial.coeff_one]; split_ifs <;> [exact Nat.one_le_two_pow; exact Nat.zero_le _]

def IntervalNoRoots (P : ℤ[X]) (a b : ℚ) (st : SturmData) : Prop :=
  a < b ∧ Polynomial.aeval (a : ℝ) P ≠ 0 ∧ Polynomial.aeval (b : ℝ) P ≠ 0 ∧
  (P.natDegree = 0 ∨
    (0 < P.natDegree ∧ st.ValidFor P ∧ sturmVarQ st.S_fn a = sturmVarQ st.S_fn b))

def IntervalPosOn (P : ℤ[X]) (a b : ℚ) (st : SturmData) : Prop :=
  a < b ∧ 0 < Polynomial.aeval (a : ℝ) P ∧ Polynomial.aeval (b : ℝ) P ≠ 0 ∧
  (P.natDegree = 0 ∨
    (0 < P.natDegree ∧ st.ValidFor P ∧ sturmVarQ st.S_fn a = sturmVarQ st.S_fn b))

def IntervalUniqueRoot (P : ℤ[X]) (a b : ℚ) (st : SturmData) : Prop :=
  a < b ∧ 0 < P.natDegree ∧
  Polynomial.aeval (a : ℝ) P * Polynomial.aeval (b : ℝ) P < 0 ∧
  st.ValidFor P ∧ sturmVarQ st.S_fn a = sturmVarQ st.S_fn b + 1

def IntervalAtMostOneRoot (P : ℤ[X]) (a b : ℚ) (st : SturmData) : Prop :=
  a < b ∧ Polynomial.aeval (a : ℝ) P ≠ 0 ∧ Polynomial.aeval (b : ℝ) P ≠ 0 ∧
  (P.natDegree = 0 ∨
    (0 < P.natDegree ∧ st.ValidFor P ∧ sturmVarQ st.S_fn a ≤ sturmVarQ st.S_fn b + 1))

def RayNoRootsGe (P : ℤ[X]) (r : ℚ) (st : SturmData) : Prop :=
  0 < r ∧ Polynomial.aeval (r : ℝ) P ≠ 0 ∧ P.leadingCoeff ≠ 0 ∧
  let Q := invRayPoly P.natDegree P r
  (Q.natDegree = 0 ∨
    (0 < Q.natDegree ∧ st.ValidFor Q ∧
      Polynomial.aeval (0 : ℝ) Q ≠ 0 ∧ Polynomial.aeval (1 : ℝ) Q ≠ 0 ∧
      sturmVarQ st.S_fn 0 = sturmVarQ st.S_fn 1))

theorem intervalNoRoots_sound {P : ℤ[X]} {a b : ℚ} {st : SturmData}
    (h : IntervalNoRoots P a b st) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → Polynomial.aeval x P ≠ 0 := by
  rcases h with ⟨hab, ha, hb, hdeg0 | ⟨_, hval, heq⟩⟩
  · intro x _ _ hx0
    let c0 := P.coeff 0
    have hc : P = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hc, Polynomial.aeval_C, eq_intCast] at ha hx0
    exact ha hx0
  · exact sturm_no_roots_of_eq (st.toChain P) hval.2.2.2.2 hab ha hb heq

theorem intervalPosOn_sound {P : ℤ[X]} {a b : ℚ} {st : SturmData}
    (h : IntervalPosOn P a b st) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → 0 < Polynomial.aeval x P := by
  rcases h with ⟨hab, ha, hb, hdeg0 | ⟨_, hval, heq⟩⟩
  · intro x _ _
    let c0 := P.coeff 0
    have hc : P = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hc, Polynomial.aeval_C, eq_intCast] at ha ⊢
    exact ha
  · exact sturm_pos_on_of_no_roots (st.toChain P) hval.2.2.2.2 hab ha hb heq

theorem intervalUniqueRoot_sound {P : ℤ[X]} {a b : ℚ} {st : SturmData}
    (h : IntervalUniqueRoot P a b st) :
    ∃! x : ℝ, (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) ∧ Polynomial.aeval x P = 0 := by
  rcases h with ⟨hab, _, hopp, hval, heq⟩
  exact sturm_unique_root_of_opp (st.toChain P) hval.2.2.2.2 hab hopp heq

theorem intervalAtMostOneRoot_sound {P : ℤ[X]} {a b : ℚ} {st : SturmData}
    (h : IntervalAtMostOneRoot P a b st) :
    ∀ x₁ x₂ : ℝ, (a : ℝ) ≤ x₁ → x₁ ≤ (b : ℝ) → (a : ℝ) ≤ x₂ → x₂ ≤ (b : ℝ) →
      Polynomial.aeval x₁ P = 0 → Polynomial.aeval x₂ P = 0 → x₁ = x₂ := by
  rcases h with ⟨hab, ha, hb, hdeg0 | ⟨_, hval, hle⟩⟩
  · intro x₁ _ _ _ _ _ hx1 _
    let c0 := P.coeff 0
    have hc : P = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hc, Polynomial.aeval_C, eq_intCast] at ha hx1
    exact (ha hx1).elim
  · exact sturm_at_most_one_root (st.toChain P) hval.2.2.2.2 hab ha hb hle

theorem rayNoRootsGe_sound {P : ℤ[X]} {r : ℚ} {st : SturmData}
    (h : RayNoRootsGe P r st) :
    ∀ x : ℝ, (r : ℝ) ≤ x → Polynomial.aeval x P ≠ 0 := by
  rcases h with ⟨hr_pos, hr_ne, hlead, hQ⟩
  intro x hrx hx0
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hr_pos) hrx
  by_cases hP0 : P.natDegree = 0
  · let c0 := P.coeff 0
    have hc : P = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hP0
    rw [hc, Polynomial.leadingCoeff_C] at hlead
    rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx0
    exact hlead hx0
  · let t : ℝ := (r : ℝ) / x
    have ht_pos : 0 < t := div_pos (by exact_mod_cast hr_pos) hx_pos
    have ht_le1 : t ≤ 1 := (div_le_one hx_pos).mpr hrx
    have hQ0 : Polynomial.aeval t (invRayPoly P.natDegree P r) = 0 := by
      rw [invRayPoly_eval (f := P) le_rfl r ht_pos.ne']
      have hrx_eq : (r : ℝ) / t = x := by
        dsimp only [t]
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by exact_mod_cast hr_pos.ne')]
      rw [hrx_eq, hx0, mul_zero]
    rcases hQ with hdeg0 | ⟨_, hval, h0, h1, heq⟩
    · have h0_eq : Polynomial.aeval (0 : ℝ) (invRayPoly P.natDegree P r) =
          ((P.leadingCoeff : ℝ) * (r.num : ℝ) ^ P.natDegree) := by
        have hc0 : (invRayPoly P.natDegree P r).coeff 0 = P.coeff P.natDegree * r.num ^ P.natDegree := by
          dsimp only [invRayPoly]
          rw [coeff_finset_sum]
          rw [Finset.sum_eq_single P.natDegree]
          · rw [Polynomial.coeff_C_mul_X_pow, Nat.sub_self, if_pos rfl, pow_zero, mul_one]
          · intro k hk hne
            have hlt := Finset.mem_range.mp hk
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · simp
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hc0, Polynomial.leadingCoeff]
        simp [eq_intCast]
      have hlead_nz : Polynomial.aeval (0 : ℝ) (invRayPoly P.natDegree P r) ≠ 0 := by
        rw [h0_eq]
        have hrn : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_pos.ne'
        exact mul_ne_zero (Int.cast_ne_zero.mpr hlead) (pow_ne_zero _ (Int.cast_ne_zero.mpr hrn))
      let c0 := (invRayPoly P.natDegree P r).coeff 0
      have hc : invRayPoly P.natDegree P r = Polynomial.C c0 :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hc, Polynomial.aeval_C, eq_intCast] at hQ0 hlead_nz
      exact hlead_nz hQ0
    · exact sturm_no_roots_of_eq (st.toChain (invRayPoly P.natDegree P r))
        hval.2.2.2.2 (zero_lt_one : (0 : ℚ) < 1) h0 h1 heq t ht_pos.le ht_le1 hQ0

theorem intervalNoRoots_complete {P : ℤ[X]} {D B : ℕ} (hP_ne : P ≠ 0)
    (hdeg : P.natDegree ≤ D) (hbd : ∀ j, (P.coeff j).natAbs ≤ 2 ^ B)
    {a b : ℚ} (hab : a < b) (hno : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → Polynomial.aeval x P ≠ 0) :
    ∃ st : SturmData, IntervalNoRoots P a b st ∧ st.BoundedBy D (sturmWidthPoly.eval (D + B)) := by
  by_cases h0 : P.natDegree = 0
  · refine ⟨SturmData.dummy, ⟨hab, hno _ le_rfl (by exact_mod_cast hab.le),
      hno _ (by exact_mod_cast hab.le) le_rfl, Or.inl h0⟩, SturmData.dummy_bounded D _⟩
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero h0
    have hbd' : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ B := fun j => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hbd j
    obtain ⟨m, hm, W, hWV, hWB⟩ := sturmChain_exists_bound P hpos B hbd'
    have hw_mono : sturmWidthPoly.eval (P.natDegree + B) ≤ sturmWidthPoly.eval (D + B) := by
      simp only [sturmWidthPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have hk1 : kerBasisWidthPoly.eval (6 * P.natDegree + 6 * B + 2) ≤
          kerBasisWidthPoly.eval (6 * D + 6 * B + 2) := kerBasisWidthPoly_mono (by omega)
      have hk2 : kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 5 +
          (kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 2) + (P.natDegree + B))) ≤
          kerBasisWidthPoly.eval (6 * (D + B) + 5 +
          (kerBasisWidthPoly.eval (6 * (D + B) + 2) + (D + B))) :=
        kerBasisWidthPoly_mono (by
          have h1 : kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 2) ≤
              kerBasisWidthPoly.eval (6 * (D + B) + 2) := kerBasisWidthPoly_mono (by omega)
          omega)
      have h1 : kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 2) ≤
          kerBasisWidthPoly.eval (6 * (D + B) + 2) := kerBasisWidthPoly_mono (by omega)
      omega
    have hWB' : SturmChain.Bounded W (sturmWidthPoly.eval (D + B)) := by
      have hp : (2 : ℤ) ^ sturmWidthPoly.eval (P.natDegree + B) ≤ (2 : ℤ) ^ sturmWidthPoly.eval (D + B) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw_mono
      have hpN : 2 ^ sturmWidthPoly.eval (P.natDegree + B) ≤ 2 ^ sturmWidthPoly.eval (D + B) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw_mono
      exact ⟨fun i => ⟨(hWB.1 i).1, fun j => (hWB.1 i).2 j |>.trans hp⟩,
        fun k => ⟨(hWB.2.1 k).1, fun j => (hWB.2.1 k).2.1 j |>.trans hp,
          (hWB.2.1 k).2.2.1, (hWB.2.1 k).2.2.2.1.trans hpN,
          (hWB.2.1 k).2.2.2.2.1, (hWB.2.1 k).2.2.2.2.2.trans hpN⟩,
        hWB.2.2.1, fun j => (hWB.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.1, fun j => (hWB.2.2.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.2.2.1, hWB.2.2.2.2.2.2.2.1.trans hpN,
        hWB.2.2.2.2.2.2.2.2.1, fun j => (hWB.2.2.2.2.2.2.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.2.2.2.2.2.2.1, fun j => (hWB.2.2.2.2.2.2.2.2.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.2.2.2.2.2.2.2.2.1, hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hpN⟩
    obtain ⟨hV, hB⟩ := SturmData.ofChain_spec W hWV hdeg hWB' (hm.trans hdeg)
    have ha := hno _ le_rfl (by exact_mod_cast hab.le)
    have hb := hno _ (by exact_mod_cast hab.le) le_rfl
    have hcard := sturm_roots_card_eq W hWV hab ha hb
    have hzero : ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card = 0 := by
      have hPR_ne : P.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
        hP_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx ⟨h1, h2⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne,
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hx
      exact hno x h1.le h2.le hx
    rw [hzero, add_zero] at hcard
    have hS_fn : (SturmData.ofChain W).S_fn = W.S := by
      funext i; exact getD_ofFn_zero W.S i
    exact ⟨SturmData.ofChain W, ⟨hab, ha, hb, Or.inr ⟨hpos, hV, by rwa [hS_fn]⟩⟩, hB⟩

theorem intervalPosOn_complete {P : ℤ[X]} {D B : ℕ} (hP_ne : P ≠ 0)
    (hdeg : P.natDegree ≤ D) (hbd : ∀ j, (P.coeff j).natAbs ≤ 2 ^ B)
    {a b : ℚ} (hab : a < b) (hpos : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → 0 < Polynomial.aeval x P) :
    ∃ st : SturmData, IntervalPosOn P a b st ∧ st.BoundedBy D (sturmWidthPoly.eval (D + B)) := by
  obtain ⟨st, hno, hbd'⟩ := intervalNoRoots_complete hP_ne hdeg hbd hab
    (fun x hx1 hx2 => (hpos x hx1 hx2).ne')
  exact ⟨st, ⟨hab, hpos _ le_rfl (by exact_mod_cast hab.le), hno.2.2.1, hno.2.2.2⟩, hbd'⟩

theorem intervalAtMostOneRoot_complete {P : ℤ[X]} {D B : ℕ} (hP_ne : P ≠ 0)
    (hdeg : P.natDegree ≤ D) (hbd : ∀ j, (P.coeff j).natAbs ≤ 2 ^ B)
    {a b : ℚ} (hab : a < b) (ha : Polynomial.aeval (a : ℝ) P ≠ 0) (hb : Polynomial.aeval (b : ℝ) P ≠ 0)
    (hle1 : ∀ x₁ x₂ : ℝ, (a : ℝ) ≤ x₁ → x₁ ≤ (b : ℝ) → (a : ℝ) ≤ x₂ → x₂ ≤ (b : ℝ) →
      Polynomial.aeval x₁ P = 0 → Polynomial.aeval x₂ P = 0 → x₁ = x₂) :
    ∃ st : SturmData, IntervalAtMostOneRoot P a b st ∧ st.BoundedBy D (sturmWidthPoly.eval (D + B)) := by
  by_cases h0 : P.natDegree = 0
  · exact ⟨SturmData.dummy, ⟨hab, ha, hb, Or.inl h0⟩, SturmData.dummy_bounded D _⟩
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero h0
    have hbd' : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ B := fun j => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hbd j
    obtain ⟨m, hm, W, hWV, hWB⟩ := sturmChain_exists_bound P hpos B hbd'
    have hw_mono : sturmWidthPoly.eval (P.natDegree + B) ≤ sturmWidthPoly.eval (D + B) := by
      simp only [sturmWidthPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have h1 : kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 2) ≤
          kerBasisWidthPoly.eval (6 * (D + B) + 2) := kerBasisWidthPoly_mono (by omega)
      have h2 : kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 5 +
          (kerBasisWidthPoly.eval (6 * (P.natDegree + B) + 2) + (P.natDegree + B))) ≤
          kerBasisWidthPoly.eval (6 * (D + B) + 5 +
          (kerBasisWidthPoly.eval (6 * (D + B) + 2) + (D + B))) := kerBasisWidthPoly_mono (by omega)
      omega
    have hWB' : SturmChain.Bounded W (sturmWidthPoly.eval (D + B)) := by
      have hp : (2 : ℤ) ^ sturmWidthPoly.eval (P.natDegree + B) ≤ (2 : ℤ) ^ sturmWidthPoly.eval (D + B) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw_mono
      have hpN : 2 ^ sturmWidthPoly.eval (P.natDegree + B) ≤ 2 ^ sturmWidthPoly.eval (D + B) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw_mono
      exact ⟨fun i => ⟨(hWB.1 i).1, fun j => (hWB.1 i).2 j |>.trans hp⟩,
        fun k => ⟨(hWB.2.1 k).1, fun j => (hWB.2.1 k).2.1 j |>.trans hp,
          (hWB.2.1 k).2.2.1, (hWB.2.1 k).2.2.2.1.trans hpN,
          (hWB.2.1 k).2.2.2.2.1, (hWB.2.1 k).2.2.2.2.2.trans hpN⟩,
        hWB.2.2.1, fun j => (hWB.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.1, fun j => (hWB.2.2.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.2.2.1, hWB.2.2.2.2.2.2.2.1.trans hpN,
        hWB.2.2.2.2.2.2.2.2.1, fun j => (hWB.2.2.2.2.2.2.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.2.2.2.2.2.2.1, fun j => (hWB.2.2.2.2.2.2.2.2.2.2.2.1 j).trans hp,
        hWB.2.2.2.2.2.2.2.2.2.2.2.2.1, hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hpN⟩
    obtain ⟨hV, hB⟩ := SturmData.ofChain_spec W hWV hdeg hWB' (hm.trans hdeg)
    have hcard := sturm_roots_card_eq W hWV hab ha hb
    have hle_card : ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card ≤ 1 := by
      have hPR_ne : P.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
        hP_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne,
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hx₁ hx₂
      exact hle1 x₁ x₂ hx₁.2.1.le hx₁.2.2.le hx₂.2.1.le hx₂.2.2.le hx₁.1 hx₂.1
    have hS_fn : (SturmData.ofChain W).S_fn = W.S := by
      funext i; exact getD_ofFn_zero W.S i
    exact ⟨SturmData.ofChain W, ⟨hab, ha, hb, Or.inr ⟨hpos, hV, by rw [hS_fn]; omega⟩⟩, hB⟩

theorem intervalUniqueRoot_complete {P : ℤ[X]} {D B : ℕ} (hP_pos : 0 < P.natDegree)
    (hdeg : P.natDegree ≤ D) (hbd : ∀ j, (P.coeff j).natAbs ≤ 2 ^ B)
    {a b : ℚ} (hab : a < b) (hopp : Polynomial.aeval (a : ℝ) P * Polynomial.aeval (b : ℝ) P < 0)
    (hle1 : ∀ x₁ x₂ : ℝ, (a : ℝ) ≤ x₁ → x₁ ≤ (b : ℝ) → (a : ℝ) ≤ x₂ → x₂ ≤ (b : ℝ) →
      Polynomial.aeval x₁ P = 0 → Polynomial.aeval x₂ P = 0 → x₁ = x₂) :
    ∃ st : SturmData, IntervalUniqueRoot P a b st ∧ st.BoundedBy D (sturmWidthPoly.eval (D + B)) := by
  have hP_ne := Polynomial.ne_zero_of_natDegree_gt hP_pos
  have ha : Polynomial.aeval (a : ℝ) P ≠ 0 := left_ne_zero_of_mul hopp.ne
  have hb : Polynomial.aeval (b : ℝ) P ≠ 0 := right_ne_zero_of_mul hopp.ne
  obtain ⟨st, h_atmost, hB⟩ := intervalAtMostOneRoot_complete hP_ne hdeg hbd hab ha hb hle1
  rcases h_atmost.2.2.2 with h0 | ⟨_, hV, hle⟩
  · exact absurd h0 hP_pos.ne'
  · have h_ex : ∃ x : ℝ, (a : ℝ) < x ∧ x < (b : ℝ) ∧ Polynomial.aeval x P = 0 := by
      have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · have hb_pos : 0 < (P.map (algebraMap ℤ ℝ)).eval (b : ℝ) := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using pos_of_mul_neg_right hopp ha_neg.le
        have ha_le : (P.map (algebraMap ℤ ℝ)).eval (a : ℝ) ≤ 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using ha_neg.le
        obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc habR (P.map (algebraMap ℤ ℝ)).continuous.continuousOn ⟨ha_le, hb_pos.le⟩
        have hx0' : Polynomial.aeval x P = 0 := by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0
        exact ⟨x, lt_of_le_of_ne hx.1 (fun h => ha (h ▸ hx0')), lt_of_le_of_ne hx.2 (fun h => hb (h.symm ▸ hx0')), hx0'⟩
      · have hb_neg : (P.map (algebraMap ℤ ℝ)).eval (b : ℝ) < 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using neg_of_mul_neg_right hopp ha_pos.le
        have ha_ge : 0 ≤ (P.map (algebraMap ℤ ℝ)).eval (a : ℝ) := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using ha_pos.le
        obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' habR (P.map (algebraMap ℤ ℝ)).continuous.continuousOn ⟨hb_neg.le, ha_ge⟩
        have hx0' : Polynomial.aeval x P = 0 := by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx0
        exact ⟨x, lt_of_le_of_ne hx.1 (fun h => ha (h ▸ hx0')), lt_of_le_of_ne hx.2 (fun h => hb (h.symm ▸ hx0')), hx0'⟩
    obtain ⟨x₀, hx0a, hx0b, hx0_eq⟩ := h_ex
    have hcard := sturm_roots_card_eq (st.toChain P) hV.2.2.2.2 hab ha hb
    have hx_mem : x₀ ∈ (P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ) := by
      have hPR_ne : P.map (algebraMap ℤ ℝ) ≠ 0 := fun h0 =>
        hP_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne,
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact ⟨hx0_eq, hx0a, hx0b⟩
    have hpos_card : 1 ≤ ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card :=
      Finset.card_pos.mpr ⟨x₀, hx_mem⟩
    have heq_fin : sturmVarQ st.S_fn a = sturmVarQ st.S_fn b + 1 := by
      have hcard' : sturmVarQ st.S_fn a = sturmVarQ st.S_fn b +
          ((P.map (algebraMap ℤ ℝ)).roots.toFinset.filter fun x => (a : ℝ) < x ∧ x < (b : ℝ)).card :=
        hcard
      omega
    exact ⟨st, ⟨hab, hP_pos, hopp, hV, heq_fin⟩, hB⟩

theorem rayNoRootsGe_complete {P : ℤ[X]} {D B B_r : ℕ} (hP_ne : P ≠ 0)
    (hdeg : P.natDegree ≤ D) (hbd : ∀ j, (P.coeff j).natAbs ≤ 2 ^ B)
    {r : ℚ} (hr_pos : 0 < r) (hr_num : r.num.natAbs ≤ 2 ^ B_r) (hr_den : r.den ≤ 2 ^ B_r)
    (hno : ∀ x : ℝ, (r : ℝ) ≤ x → Polynomial.aeval x P ≠ 0) :
    ∃ st : SturmData, RayNoRootsGe P r st ∧
      st.BoundedBy D (sturmWidthPoly.eval (D + (D + 1 + B + D * B_r))) := by
  let Q := invRayPoly P.natDegree P r
  have hQ_deg : Q.natDegree ≤ P.natDegree := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hQ_bd : ∀ j, (Q.coeff j).natAbs ≤ 2 ^ (D + 1 + B + D * B_r) := by
    intro j
    dsimp only [Q, invRayPoly]
    rw [coeff_finset_sum]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (P.natDegree + 1),
          ((Polynomial.C (P.coeff k * r.num ^ k * (r.den : ℤ) ^ (P.natDegree - k)) *
            Polynomial.X ^ (P.natDegree - k)).coeff j).natAbs
        ≤ ∑ k ∈ Finset.range (P.natDegree + 1), 2 ^ (B + D * B_r) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs
          · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
            calc (P.coeff k).natAbs * r.num.natAbs ^ k * r.den ^ (P.natDegree - k)
                ≤ 2 ^ B * (2 ^ B_r) ^ k * (2 ^ B_r) ^ (P.natDegree - k) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (hbd k) (Nat.pow_le_pow_left hr_num k))
                    (Nat.pow_le_pow_left hr_den _)
              _ = 2 ^ B * ((2 ^ B_r) ^ k * (2 ^ B_r) ^ (P.natDegree - k)) := mul_assoc _ _ _
              _ = 2 ^ B * (2 ^ B_r) ^ (k + (P.natDegree - k)) := by rw [← pow_add]
              _ = 2 ^ B * (2 ^ B_r) ^ P.natDegree := by rw [Nat.add_sub_cancel' hk_le]
              _ ≤ 2 ^ B * (2 ^ B_r) ^ D := Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_right (Nat.one_le_two_pow) hdeg)
              _ = 2 ^ (B + D * B_r) := by rw [← pow_mul, mul_comm B_r D, ← pow_add]
          · simp
      _ = (P.natDegree + 1) * 2 ^ (B + D * B_r) := by simp
      _ ≤ 2 ^ (D + 1) * 2 ^ (B + D * B_r) :=
          Nat.mul_le_mul_right _ ((Nat.le_trans (Nat.add_le_add_right hdeg 1) Nat.lt_two_pow_self.le))
      _ = 2 ^ (D + 1 + B + D * B_r) := by rw [← pow_add]; ring_nf
  have hr_ne := hno (r : ℝ) le_rfl
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hQ_0 : Polynomial.aeval (0 : ℝ) Q ≠ 0 := by
    have hc0 : Q.coeff 0 = P.coeff P.natDegree * r.num ^ P.natDegree := by
      dsimp only [Q, invRayPoly]
      rw [coeff_finset_sum, Finset.sum_eq_single P.natDegree]
      · rw [Polynomial.coeff_C_mul_X_pow, Nat.sub_self, if_pos rfl, pow_zero, mul_one]
      · intro k hk hne
        have hlt := Finset.mem_range.mp hk
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hc0]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hlead)
      (pow_ne_zero _ (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hr_pos.ne')))
  have hQ_ne : Q ≠ 0 := fun h => hQ_0 (by simp [h])
  have hQ_no : ∀ t : ℝ, (0 : ℚ) ≤ t → t ≤ (1 : ℚ) → Polynomial.aeval t Q ≠ 0 := by
    intro t ht0 ht1 ht_root
    have ht0' : 0 ≤ t := by simpa using ht0
    have ht1' : t ≤ 1 := by simpa using ht1
    rcases eq_or_lt_of_le ht0' with rfl | ht_pos
    · exact hQ_0 ht_root
    · have hge : (r : ℝ) ≤ (r : ℝ) / t :=
        (le_div_iff₀ ht_pos).mpr (mul_le_of_le_one_right (by exact_mod_cast hr_pos.le) ht1')
      rw [invRayPoly_eval (f := P) le_rfl r ht_pos.ne'] at ht_root
      have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)
      have hcoef_ne : (r.den : ℝ) ^ P.natDegree * t ^ P.natDegree ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hden_pos.ne') (pow_ne_zero _ ht_pos.ne')
      exact hno _ hge ((mul_eq_zero.mp ht_root).resolve_left hcoef_ne)
  obtain ⟨st, hno_st, hB_st⟩ := intervalNoRoots_complete hQ_ne (hQ_deg.trans hdeg) hQ_bd
    (zero_lt_one : (0 : ℚ) < 1) hQ_no
  rcases hno_st.2.2.2 with h0 | ⟨hpos, hV, heq⟩
  · exact ⟨st, ⟨hr_pos, hr_ne, hlead, Or.inl h0⟩, hB_st⟩
  · exact ⟨st, ⟨hr_pos, hr_ne, hlead, Or.inr ⟨hpos, hV, hno_st.2.1, hno_st.2.2.1, heq⟩⟩, hB_st⟩

/-! #### Polynomial Bit-Width Bounds for `Prop68Cert` -/

def tightWidthPoly : Polynomial ℕ :=
  edgeBitsPoly Polynomial.X
    (Polynomial.C 2 * Polynomial.X + inputBitsPoly + matrixWidthPoly + Polynomial.C 2)
    ((Polynomial.C 2 * Polynomial.X + inputBitsPoly + matrixWidthPoly + Polynomial.C 2 + Polynomial.C 2) *
      (Polynomial.X + Polynomial.C 1) + Polynomial.C 1)

def guardMatWidthPoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.X * (Polynomial.X + matrixWidthPoly) + Polynomial.C 2

def cycFactorWidthPoly : Polynomial ℕ :=
  Polynomial.X * (charpolyWidthPoly.comp (Polynomial.X + matrixWidthPoly) + Polynomial.C 2) + Polynomial.X

def cycQuotWidthPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) * Polynomial.C 4

def bezoutAFWidthPoly : Polynomial ℕ :=
  sylvesterPoly.comp (Polynomial.X + cycFactorWidthPoly)

def bezoutCycWidthPoly : Polynomial ℕ :=
  sylvesterPoly.comp (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1 + cycFactorWidthPoly)

def kerSubspaceWidthPoly : Polynomial ℕ :=
  kerBasisWidthPoly.comp
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) + Polynomial.X +
      (Polynomial.X + Polynomial.C 1) * (cycFactorWidthPoly + Polynomial.X * (Polynomial.X + matrixWidthPoly) + Polynomial.X + Polynomial.C 2))

def basisInvWidthPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X + kerSubspaceWidthPoly) + Polynomial.C 1

def quotMatWidthPoly : Polynomial ℕ :=
  Polynomial.C 2 * basisInvWidthPoly + matrixWidthPoly + kerSubspaceWidthPoly + Polynomial.C 2 * Polynomial.X + Polynomial.C 2

def matveevQuotWidthPoly (pM : Polynomial ℕ) : Polynomial ℕ :=
  pM.comp (Polynomial.C 2 * Polynomial.X + quotMatWidthPoly + periodBitsPoly +
    (offsetWidthPoly + basisInvWidthPoly + Polynomial.X + Polynomial.C 2))

def rootSepMaxDegPoly : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X * Polynomial.X + Polynomial.X)

def rootSepMaxCoeffPoly : Polynomial ℕ :=
  kronCharpolyWidthPoly.comp (Polynomial.X + cycFactorWidthPoly) +
  Polynomial.C 2 * cycFactorWidthPoly + Polynomial.C 2 * Polynomial.X + Polynomial.C 4

def rootSepExpCertPoly : Polynomial ℕ :=
  SLC.Routes.ShortA5Bounds.rootSepExpPoly.comp (rootSepMaxDegPoly + rootSepMaxCoeffPoly)

def rootIntervalWidthPoly : Polynomial ℕ :=
  SLC.Routes.ShortA5Bounds.dyadicWitnessPoly.comp (cycFactorWidthPoly + Polynomial.C 1 + rootSepExpCertPoly + Polynomial.X)

def psiWidthPoly : Polynomial ℕ :=
  Polynomial.X * (cycFactorWidthPoly + Polynomial.C 2) + Polynomial.X

def kronPsiWidthPoly : Polynomial ℕ :=
  kronCharpolyWidthPoly.comp (Polynomial.X + psiWidthPoly)

def chainCoeffWidthPoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.X * (Polynomial.X + matrixWidthPoly) + kerSubspaceWidthPoly + guardMatWidthPoly + Polynomial.C 2

def sysSolDegPoly : Polynomial ℕ :=
  sysDegPoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.X + Polynomial.X + chainCoeffWidthPoly)

def sysSolBitsPoly : Polynomial ℕ :=
  sysBitsPoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.X + Polynomial.X + chainCoeffWidthPoly) + Polynomial.C 1

def certDegMaxPoly : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X * Polynomial.X + Polynomial.X + Polynomial.C 1) +
  (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) + sysSolDegPoly

def certSturmCoeffPoly : Polynomial ℕ :=
  let b_base := cycFactorWidthPoly + bezoutAFWidthPoly + bezoutCycWidthPoly + cycQuotWidthPoly +
    psiWidthPoly + kronPsiWidthPoly + sysSolBitsPoly + rootIntervalWidthPoly + Polynomial.C 4
  certDegMaxPoly * (Polynomial.C 4 * rootIntervalWidthPoly + Polynomial.C 4) +
    Polynomial.C 4 * b_base + Polynomial.C 4

def certSturmWidthPoly : Polynomial ℕ :=
  sturmWidthPoly.comp (certDegMaxPoly + certSturmCoeffPoly)

def xInitWidthPoly : Polynomial ℕ :=
  let b_x := Polynomial.C 4 * Polynomial.X * (Polynomial.X + matrixWidthPoly + basisInvWidthPoly +
    kerSubspaceWidthPoly + guardMatWidthPoly + charpolyWidthPoly.comp (Polynomial.X + matrixWidthPoly) +
    (periodBitsPoly + (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) ^ 2 + Polynomial.C 4) *
      (Polynomial.X + matrixWidthPoly + Polynomial.C 2) +
    powOnAPoly.comp (Polynomial.X + matrixWidthPoly + cycFactorWidthPoly +
      (periodBitsPoly + (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) ^ 2 + Polynomial.C 4) +
      basisInvWidthPoly) +
    matveevQuotWidthPoly (Classical.choose MatveevBounds.matveevWidth_polyBounded) + offsetWidthPoly + inputBitsPoly + Polynomial.C 10)
  kerBasisWidthPoly.comp (Polynomial.X + (Polynomial.X + Polynomial.C 1) + b_x) + (Polynomial.X + Polynomial.C 1)

def certMainWidthPoly : Polynomial ℕ :=
  certSturmWidthPoly + xInitWidthPoly + matrixWidthPoly + boxWidthPoly + labelGuessPoly +
  periodBitsPoly + tightWidthPoly + basisInvWidthPoly + kerSubspaceWidthPoly + cycFactorWidthPoly +
  bezoutAFWidthPoly + bezoutCycWidthPoly + cycQuotWidthPoly + psiWidthPoly + kronPsiWidthPoly +
  sysSolBitsPoly + rootIntervalWidthPoly + Polynomial.C 16

/-- Complete Proposition 68 polynomial-space certificate for `P : Rows n r`. -/
structure Prop68Cert (n r : ℕ) where
  M_mat : Matrix (Fin n) (Fin n) ℤ
  tightMask : Fin r → Bool
  v_loose : Fin r → Fin n → ℤ
  a_lbl : Label n r
  s_per : ℕ
  Φ_A : ℤ[X]
  Φ_F : ℤ[X]
  cycDegs : Fin n → ℕ
  cycFacs : Fin n → ℤ[X]
  cycQuots : Fin n → ℤ[X]
  U_AF : ℤ[X]
  V_AF : ℤ[X]
  c_AF : ℕ
  U_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X]
  V_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X]
  c_cyc : Fin (max 1 (2 * n ^ 2)) → ℕ
  d_A : ℕ
  d_V : ℕ
  k_F : ℕ
  C_bas : Matrix (Fin n) (Fin n) ℤ
  C_inv : Matrix (Fin n) (Fin n) ℤ
  c_C : ℕ
  m_roots : ℕ
  roots_p : Fin n → ℤ[X]
  roots_q : Fin n → ℤ[X]
  roots_a : Fin n → ℚ
  roots_b : Fin n → ℚ
  roots_W : Fin n → SturmData
  roots_w_poly : Fin n → Fin n → ℤ[X]
  roots_d_poly : Fin n → ℤ[X]
  roots_d_W : Fin n → SturmData
  roots_eq_quots : Fin n → Fin n → ℤ[X]
  σ_isE : Fin r → Bool
  σ_rootIdx : Fin r → Fin n
  σ_order : Fin r → Fin n
  ψ : Fin r → ℤ[X]
  ψ_rest : Fin r → ℤ[X]
  ψ_eq : Fin r → ℤ[X]
  ψ_div_quot : Fin r → ℤ[X]
  U_sq : Fin r → ℤ[X]
  V_sq : Fin r → ℤ[X]
  c_sq : Fin r → ℕ
  K_rest : Fin r → ℤ[X]
  K_eq : Fin r → ℤ[X]
  W_Krest_int : Fin r → SturmData
  W_Krest_ray : Fin r → SturmData
  W_Keq_int : Fin r → SturmData
  W_Keq_ray : Fin r → SturmData
  W_in_pos : Fin r → SturmData
  x_init : Fin n → ℤ

/-- Integer guard matrix `G_Z j i = P.A j i + ∑ k, P.B j k * M_mat k i`. -/
def certGuardRow {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (j : Fin r) : Fin n → ℤ :=
  fun i => P.A j i + ∑ k : Fin n, P.B j k * M_mat k i

/-- Integer matrix `chain (T) q (v_V l) k` polynomial entries in `X` (`(chainMat M_mat C_bas d_A d_V k) i l`). -/
def certChainMat {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A k : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  fun i l =>
    ∑ s ∈ Finset.range (k + 1),
      let v_s : ℤ := if h : d_A + l.val < n then
        ((M_mat ^ s) *ᵥ (fun r0 => C_bas r0 ⟨d_A + l.val, h⟩)) i else 0
      Polynomial.C ((-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * v_s) * Polynomial.X ^ (k - s)

/-- Helper: `aeval T p *ᵥ v` in `ℤ^n`. -/
def intPolyEvalMatVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (p : ℤ[X]) (v : Fin n → ℤ) : Fin n → ℤ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • ((T ^ k) *ᵥ v)

def certQuotMat {n : ℕ} (M_mat C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (d_A d_V k_F : ℕ) :
    Matrix (Fin k_F) (Fin k_F) ℤ :=
  fun i j =>
    if h1 : d_A + d_V + i.val < n then
      if h2 : d_A + d_V + j.val < n then
        (C_inv * M_mat * C_bas) ⟨d_A + d_V + i.val, h1⟩ ⟨d_A + d_V + j.val, h2⟩
      else 0
    else 0

/-- Polynomial-time / polynomial-bit size bounds on `Prop68Cert`. -/
def Prop68Cert.Bounded {n r : ℕ} (P : Rows n r) (C : Prop68Cert n r) : Prop :=
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let W := certMainWidthPoly.eval L
  let D_max := certDegMaxPoly.eval L
  (∀ i j, (C.M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval L) ∧
  (∀ i j, (C.v_loose i j).natAbs ≤ 2 ^ tightWidthPoly.eval L) ∧
  Labels.Inside (2 ^ boxWidthPoly.eval L) C.a_lbl ∧
  0 < C.s_per ∧ C.s_per ≤ 2 ^ ((boxWidthPoly.eval L + 2) * r * n) ∧
  (Decision.encodeNat C.s_per).length ≤ periodBitsPoly.eval L ∧
  C.Φ_A.natDegree ≤ n ∧ (∀ k, (C.Φ_A.coeff k).natAbs ≤ 2 ^ W) ∧
  C.Φ_F.natDegree ≤ n ∧ (∀ k, (C.Φ_F.coeff k).natAbs ≤ 2 ^ W) ∧
  (∀ i, C.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
    (C.cycFacs i).natDegree ≤ n ∧ (∀ k, ((C.cycFacs i).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.cycQuots i).natDegree ≤ max 1 (2 * n ^ 2) ∧ (∀ k, ((C.cycQuots i).coeff k).natAbs ≤ 2 ^ W)) ∧
  C.U_AF.natDegree ≤ n ∧ (∀ k, (C.U_AF.coeff k).natAbs ≤ 2 ^ W) ∧
  C.V_AF.natDegree ≤ n ∧ (∀ k, (C.V_AF.coeff k).natAbs ≤ 2 ^ W) ∧
  0 < C.c_AF ∧ C.c_AF ≤ 2 ^ W ∧
  (∀ m_i, (C.U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2) ∧ (∀ k, ((C.U_cyc m_i).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2) ∧ (∀ k, ((C.V_cyc m_i).coeff k).natAbs ≤ 2 ^ W) ∧
    0 < C.c_cyc m_i ∧ C.c_cyc m_i ≤ 2 ^ W) ∧
  C.d_A + C.d_V + C.k_F = n ∧
  (∀ i j, (C.C_bas i j).natAbs ≤ 2 ^ W) ∧
  (∀ i j, (C.C_inv i j).natAbs ≤ 2 ^ W) ∧
  0 < C.c_C ∧ C.c_C ≤ 2 ^ W ∧
  C.m_roots ≤ n ∧
  (∀ idx : Fin n, idx.val < C.m_roots →
    (∀ hnxt : idx.val + 1 < n, idx.val + 1 < C.m_roots → C.roots_b idx < C.roots_a ⟨idx.val + 1, hnxt⟩) ∧
    (C.roots_p idx).natDegree ≤ n ∧ (∀ k, ((C.roots_p idx).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.roots_q idx).natDegree ≤ n ∧ (∀ k, ((C.roots_q idx).coeff k).natAbs ≤ 2 ^ W) ∧
    1 ≤ C.roots_a idx ∧ C.roots_a idx < C.roots_b idx ∧
    (Decision.encodeRat (C.roots_a idx)).length ≤ rootIntervalWidthPoly.eval L ∧
    (Decision.encodeRat (C.roots_b idx)).length ≤ rootIntervalWidthPoly.eval L ∧
    (C.roots_W idx).BoundedBy D_max W ∧
    (∀ l, (C.roots_w_poly idx l).natDegree ≤ D_max ∧ (∀ k, ((C.roots_w_poly idx l).coeff k).natAbs ≤ 2 ^ W)) ∧
    (C.roots_d_poly idx).natDegree ≤ D_max ∧
    (∀ k, ((C.roots_d_poly idx).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.roots_d_W idx).BoundedBy D_max W ∧
    (∀ i, (C.roots_eq_quots idx i).natDegree ≤ D_max ∧ (∀ k, ((C.roots_eq_quots idx i).coeff k).natAbs ≤ 2 ^ W))) ∧
  (∀ j, (C.ψ j).natDegree ≤ n ∧ (∀ k, ((C.ψ j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.ψ_rest j).natDegree ≤ n ∧ (∀ k, ((C.ψ_rest j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.ψ_eq j).natDegree ≤ n ∧ (∀ k, ((C.ψ_eq j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.ψ_div_quot j).natDegree ≤ D_max ∧ (∀ k, ((C.ψ_div_quot j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.U_sq j).natDegree ≤ n ∧ (∀ k, ((C.U_sq j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.V_sq j).natDegree ≤ n ∧ (∀ k, ((C.V_sq j).coeff k).natAbs ≤ 2 ^ W) ∧
    0 < C.c_sq j ∧ C.c_sq j ≤ 2 ^ W ∧
    (C.K_rest j).natDegree ≤ n * n ∧ (∀ k, ((C.K_rest j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.K_eq j).natDegree ≤ n * n ∧ (∀ k, ((C.K_eq j).coeff k).natAbs ≤ 2 ^ W) ∧
    (C.W_Krest_int j).BoundedBy D_max W ∧
    (C.W_Krest_ray j).BoundedBy D_max W ∧
    (C.W_Keq_int j).BoundedBy D_max W ∧
    (C.W_Keq_ray j).BoundedBy D_max W ∧
    (C.W_in_pos j).BoundedBy D_max W) ∧
  (∀ i, (C.x_init i).natAbs ≤ 2 ^ W)

/-- Algebraic, spectral, and Sturm validity of `Prop68Cert` (purely `TMPolyTime`-verifiable). -/
def Prop68Cert.AlgValid {n r : ℕ} (P : Rows n r) (C : Prop68Cert n r) : Prop :=
  let M_hom := matHom C.M_mat
  let G := certGuardRow P C.M_mat
  -- (1) Loose row witnesses
  (∀ j : Fin r, C.tightMask j = false →
    Labels.FitsVec (tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) (C.v_loose j) ∧
    Labels.Cone P M_hom (C.v_loose j) ∧
    Labels.J P M_hom j (C.v_loose j) ≠ 0) ∧
  -- (2) Cyclotomic/non-cyclotomic factorization of `charpoly C.M_mat`
  C.Φ_A.Monic ∧ C.Φ_F.Monic ∧
  C.Φ_A.natDegree + C.Φ_F.natDegree = n ∧
  C.Φ_A * C.Φ_F = C.M_mat.charpoly ∧
  C.Φ_F.coeff 0 ≠ 0 ∧
  ∏ i : Fin n, C.cycFacs i = C.Φ_A ∧
  (∀ i : Fin n, (C.cycFacs i).Monic ∧
    (if C.cycDegs i = 0 then C.cycFacs i * C.cycQuots i = Polynomial.X
     else 1 ≤ C.cycDegs i ∧ C.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
       C.cycFacs i * C.cycQuots i = Polynomial.X ^ (C.cycDegs i) - 1)) ∧
  0 < C.c_AF ∧ C.Φ_A * C.U_AF + C.Φ_F * C.V_AF = Polynomial.C (C.c_AF : ℤ) ∧
  (∀ m_i : Fin (max 1 (2 * n ^ 2)), 0 < C.c_cyc m_i ∧
    C.U_cyc m_i * C.Φ_F + C.V_cyc m_i * (Polynomial.X ^ (m_i.val + 1) - 1) =
      Polynomial.C (C.c_cyc m_i : ℤ)) ∧
  -- (3) Adapted basis `C_bas * C_inv = c_C • 1` for `subspaceA ⊕ V ⊕ Q_mod`
  C.d_A + C.d_V + C.k_F = n ∧
  0 < C.c_C ∧
  C.C_bas * C.C_inv = (C.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
  (∀ k : Fin n, k.val < C.d_A →
    intPolyEvalMatVec C.M_mat C.Φ_A (fun i => C.C_bas i k) = 0) ∧
  (∀ k : Fin n, C.d_A ≤ k.val →
    intPolyEvalMatVec C.M_mat C.Φ_F (fun i => C.C_bas i k) = 0) ∧
  (∀ i j : Fin n, C.d_A ≤ j.val → j.val < C.d_A + C.d_V →
    (i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val) →
    (C.C_inv * C.M_mat * C.C_bas) i j = 0) ∧
  -- (4) Root isolation and `System` witnesses on `roots_p idx` (`idx < m_roots`)
  C.m_roots ≤ n ∧
  (∀ idx : Fin n, idx.val < C.m_roots →
    (∀ hnxt : idx.val + 1 < n, idx.val + 1 < C.m_roots → C.roots_b idx < C.roots_a ⟨idx.val + 1, hnxt⟩) ∧
    1 ≤ C.roots_a idx ∧ C.roots_a idx < C.roots_b idx ∧
    (C.roots_p idx).Monic ∧
    0 < (C.roots_p idx).natDegree ∧
    C.roots_p idx * C.roots_q idx = C.Φ_F ∧
    IntervalUniqueRoot (C.roots_p idx) (C.roots_a idx) (C.roots_b idx) (C.roots_W idx) ∧
    IntervalPosOn (C.roots_d_poly idx) (C.roots_a idx) (C.roots_b idx) (C.roots_d_W idx) ∧
    (∀ i : Fin n,
      (C.roots_p idx) * (C.roots_eq_quots idx i) =
        ∑ l : Fin n, if l.val < C.d_V then
          certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly idx l
        else 0)) ∧
  -- (5) Z-row `V`-annihilation & E-row spectral / `System` witnesses
  (∀ j : Fin r,
    if C.σ_isE j = false then
      (∀ k : Fin n, C.d_A ≤ k.val → k.val < C.d_A + C.d_V →
        (∑ i : Fin n, G j i * C.C_bas i k) = 0)
    else
      0 < n ∧
      (C.σ_rootIdx j).val < C.m_roots ∧
      let idx := C.σ_rootIdx j
      let k_ord := C.σ_order j
      let p_r := C.roots_p idx
      let a_r := C.roots_a idx
      let b_r := C.roots_b idx
      (C.ψ j).Monic ∧ (C.ψ_rest j).Monic ∧ (C.ψ_eq j).Monic ∧
      (∀ k : Fin n, C.d_A ≤ k.val → k.val < C.d_A + C.d_V →
        ∀ t : Fin n,
          (∑ i : Fin n, G j i * ((C.M_mat ^ t.val) *ᵥ
            intPolyEvalMatVec C.M_mat (C.ψ j) (fun i0 => C.C_bas i0 k)) i) = 0) ∧
      C.ψ j * C.ψ_div_quot j = C.ψ_rest j * (C.ψ_eq j) ^ (k_ord.val + 1) ∧
      0 < C.c_sq j ∧
      C.U_sq j * C.ψ_eq j + C.V_sq j * (C.ψ_eq j).derivative = Polynomial.C (C.c_sq j : ℤ) ∧
      ((C.ψ_rest j).natDegree = 0 ∨
        (0 < (C.ψ_rest j).natDegree ∧ C.K_rest j = (monicKronMat (C.ψ_rest j)).charpoly ∧
         IntervalNoRoots (C.K_rest j) (a_r ^ 2) (b_r ^ 2) (C.W_Krest_int j) ∧
         RayNoRootsGe (C.K_rest j) (b_r ^ 2) (C.W_Krest_ray j))) ∧
      ((C.ψ_eq j).natDegree = 0 ∨
        (0 < (C.ψ_eq j).natDegree ∧ C.K_eq j = (monicKronMat (C.ψ_eq j)).charpoly ∧
         IntervalAtMostOneRoot (evenSquarePoly p_r * C.K_eq j) (a_r ^ 2) (b_r ^ 2) (C.W_Keq_int j) ∧
         RayNoRootsGe (C.K_eq j) (b_r ^ 2) (C.W_Keq_ray j))) ∧
      let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < C.d_V then
        (∑ i : Fin n, Polynomial.C (G j i) * certChainMat C.M_mat C.C_bas C.d_A k_ord.val i l) *
          C.roots_w_poly idx l
        else 0
      IntervalPosOn (inPoly - C.roots_d_poly idx) a_r b_r (C.W_in_pos j))

/-- Tightness check (co-PSPACE): every `tightMask j = true` row is truly tight for `M_hom`. -/
def Prop68Cert.TightValid {n r : ℕ} (P : Rows n r) (C : Prop68Cert n r) : Prop :=
  ∀ j : Fin r, C.tightMask j = true → Labels.Tight P (matHom C.M_mat) j

/-- Executable masked label matching `Labels.label P M` when `TightValid` and `AlgValid` hold. -/
def labelWithMask {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (x : Vec n) : Label n r :=
  let M_hom := matHom M_mat
  fun j i => if tightMask i then Labels.J P M_hom i (Labels.power M_hom j.val x) else 0

/-- Deterministic single-step transition of the label table `T_tbl`, checked in PSPACE via Savitch. -/
def Prop68Cert.OrbitValid {n r : ℕ} (P : Rows n r) (C : Prop68Cert n r) : Prop :=
  let M_hom := matHom C.M_mat
  let T_tbl := Labels.lookup P M_hom
  let d_per := modForcing (Labels.offset T_tbl C.a_lbl) C.s_per
  Labels.Inside (2 ^ Labels.boxWidth P) C.a_lbl ∧
  0 < C.s_per ∧
  C.s_per ≤ Labels.volume n r (2 ^ Labels.boxWidth P) ∧
  (∀ j < C.s_per, Labels.Inside (2 ^ Labels.boxWidth P) (Labels.replay T_tbl C.a_lbl j)) ∧
  Labels.Cycle T_tbl C.a_lbl C.s_per ∧
  -- Quotient periodicity & Z-row phases in the `C_bas` quotient basis `V_sub`
  (let V_sub : Submodule ℚ (QVec n) :=
    Submodule.span ℚ (Set.range fun k : Fin C.d_V => fun i =>
      (if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0))
   R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init C.s_per) =
     R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init 0) ∧
   ∀ j : Fin r, C.σ_isE j = false →
     ∀ b_phase : Fin (C.s_per * universalPeriod n),
       0 ≤ last n (phase n b_phase
         (SLC.Concise.Differences.residual (castOrbit C.M_mat d_per C.x_init)
           (dotLin (guardRows P M_hom j)) (guardThresholds P d_per j))))

lemma mat_matHom_eq {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) :
    SLC.Concise.GuardOrbit.mat (matHom M_mat) = M_mat := by
  ext i j
  simp [SLC.Concise.GuardOrbit.mat, matHom, Rows.unitVec, mul_ite]

lemma guardRows_matHom_eq {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin r) (i : Fin n) :
    guardRows P (matHom M_mat) j i = (certGuardRow P M_mat j i : ℚ) := by
  simp [guardRows, certGuardRow, mat_matHom_eq]

lemma intPolyEvalMatVec_eq {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (p : ℤ[X]) (v : Fin n → ℤ) :
    (fun i => (intPolyEvalMatVec T p v i : ℚ)) =
      Polynomial.aeval (T_Q T) (p.map (algebraMap ℤ ℚ)) (fun i => (v i : ℚ)) := by
  have hpow : ∀ k (i : Fin n), (((T ^ k) *ᵥ v) i : ℚ) = (T_Q T ^ k) (fun a => (v a : ℚ)) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', pow_succ', Module.End.mul_apply, ← Matrix.mulVec_mulVec]
      change ((∑ j, T i j * ((T ^ k) *ᵥ v) j : ℤ) : ℚ) =
        ∑ j, (T i j : ℚ) * ((T_Q T ^ k) (fun a => (v a : ℚ)) j)
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul, ih j]
  ext i
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_map_le : (p.map (algebraMap ℤ ℚ)).natDegree ≤ p.natDegree))]
  simp only [intPolyEvalMatVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_map, eq_intCast, hpow k i]

lemma cayley_hamilton_ann_all {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (g_row v₀ : QVec n)
    (hinit : ∀ t : Fin n, g_row ⬝ᵥ (T_Q T ^ t.val) v₀ = 0) :
    ∀ t : ℕ, g_row ⬝ᵥ (T_Q T ^ t) v₀ = 0 := by
  let χ := (T.map (Int.castRingHom ℚ)).charpoly
  have hch := Matrix.aeval_self_charpoly (T.map (Int.castRingHom ℚ))
  have hpow_lin : ∀ k : ℕ, T_Q T ^ k = Matrix.toLin' (T.map (Int.castRingHom ℚ) ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ihk =>
      rw [pow_succ', pow_succ', Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ihk]
      rfl
  have hT_lin : Polynomial.aeval (T_Q T) χ = 0 := by
    have hlin : Polynomial.aeval (T_Q T) χ =
        Matrix.toLin' (Polynomial.aeval (T.map (Int.castRingHom ℚ)) χ) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul, hpow_lin k]
    rw [hlin, hch, map_zero]
  have hdeg : χ.natDegree = n := by simp [χ, Matrix.charpoly_natDegree_eq_dim]
  have hmon : χ.Monic := Matrix.charpoly_monic _
  have hpow_n : (T_Q T) ^ n = - ∑ k ∈ Finset.range n, (χ.coeff k) • (T_Q T ^ k) := by
    have h0 := hT_lin
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg.le),
      Finset.sum_range_succ] at h0
    have hcn : χ.coeff n = 1 := hdeg ▸ hmon.coeff_natDegree
    rw [hcn, Algebra.algebraMap_eq_smul_one, one_smul, one_mul] at h0
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h0
    exact eq_neg_of_add_eq_zero_right h0
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < n
    · exact hinit ⟨t, ht⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
      rw [add_comm, pow_add, hpow_n]
      simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        map_neg, map_sum, map_smul, dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [← Module.End.mul_apply, ← pow_add, ih (m + k) (by omega), mul_zero]

lemma certChainMat_eval_eq {n : ℕ} (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A d_V k : ℕ) (hd : d_A + d_V ≤ n) (q : ℝ) (c : Fin d_V → ℝ) :
    let V_gens : Fin d_V → QVec n := fun l i => (C_bas i ⟨d_A + l.val, by omega⟩ : ℚ)
    let w : Fin n → ℝ := ∑ l : Fin d_V, c l • SLC.Transfer.up (V_gens l)
    ∀ i : Fin n,
      chain (realUpdate (fun r => M_mat r)) q w k i =
        ∑ l : Fin d_V, Polynomial.aeval q (certChainMat M_mat C_bas d_A k i ⟨l.val, by omega⟩) * c l := by
  intro V_gens w i
  let A : Module.End ℝ (Fin n → ℝ) := realUpdate (fun r => M_mat r)
  have hchain_pow : ∀ (m : ℕ) (x : Fin n → ℝ),
      chain A q x m = ((A - q • (1 : Module.End ℝ (Fin n → ℝ))) ^ m) x := by
    intro m
    induction m with
    | zero => intro x; simp [chain]
    | succ m ihm =>
      intro x
      rw [chain, ihm x, pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply]
  have hcomm : Commute A ((-q) • (1 : Module.End ℝ (Fin n → ℝ))) := by
    rw [Commute, SemiconjBy, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  have hbin : (A - q • (1 : Module.End ℝ (Fin n → ℝ))) ^ k =
      ∑ s ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - s) * (k.choose s : ℝ) * q ^ (k - s)) • (A ^ s) := by
    have hsubA : A - q • (1 : Module.End ℝ (Fin n → ℝ)) = A + (-q) • (1 : Module.End ℝ (Fin n → ℝ)) := by
      rw [sub_eq_add_neg]
      exact congrArg (A + ·) (neg_smul q (1 : Module.End ℝ (Fin n → ℝ))).symm
    rw [hsubA, hcomm.add_pow k]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [_root_.smul_pow, one_pow, Algebra.mul_smul_comm, mul_one, ← Nat.smul_one_eq_cast,
      Algebra.mul_smul_comm, mul_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hA_pow : ∀ (s : ℕ) (l : Fin d_V) (i0 : Fin n),
      (A ^ s) (SLC.Transfer.up (V_gens l)) i0 =
        (((M_mat ^ s) *ᵥ (fun r0 => C_bas r0 ⟨d_A + l.val, by omega⟩)) i0 : ℝ) := by
    intro s l
    induction s with
    | zero => intro i0; simp [V_gens, SLC.Transfer.up]
    | succ s ih =>
      intro i0
      rw [pow_succ', Module.End.mul_apply, pow_succ', ← Matrix.mulVec_mulVec]
      change (∑ j : Fin n, (M_mat i0 j : ℝ) * (A ^ s) (SLC.Transfer.up (V_gens l)) j) = _
      simp_rw [ih]
      change (∑ j : Fin n, (M_mat i0 j : ℝ) * (((M_mat ^ s) *ᵥ _) j : ℝ)) =
        ((∑ j : Fin n, M_mat i0 j * ((M_mat ^ s) *ᵥ _) j : ℤ) : ℝ)
      simp
  rw [hchain_pow, hbin, LinearMap.sum_apply, Finset.sum_apply]
  dsimp only [w]
  simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum, mul_comm (c l)]
  congr 1
  simp only [certChainMat, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, dif_pos (by omega : d_A + l.val < n)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hA_pow s l i,
    map_neg, map_one, map_intCast, map_natCast, eq_intCast,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  push_cast
  ring

lemma real_norm_pow_A_poly_bound {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {a₀ : QVec n} (ha₀ : a₀ ∈ subspaceA T) :
    ∃ C : ℝ, ∀ t : ℕ, ‖((T_C T ^ t) (fun i => (a₀ i : ℂ)))‖ ≤ C * ((t : ℝ) + 1) ^ n := by
  let f : Module.End ℂ (Fin n → ℂ) := T_C T
  let aℂ : Fin n → ℂ := fun i => (a₀ i : ℂ)
  let s := SLC.Spectral.primarySupport f aℂ
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  have ha0C : (((f ^ universalPeriod n - (1 : Module.End ℂ (Fin n → ℂ))) ^ n * f ^ n) aℂ) = 0 := by
    have hpow_C : ∀ k (x : QVec n) (i : Fin n),
        ((f ^ k) (fun j => (x j : ℂ))) i = (((T_Q T ^ k) x i : ℚ) : ℂ) := by
      intro k x
      induction k with
      | zero => intro i; simp
      | succ k ihk =>
        intro i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change (∑ j, (T i j : ℂ) * ((f ^ k) (fun b => (x b : ℂ)) j)) = _
        simp_rw [ihk]
        change (∑ j, (T i j : ℂ) * (((T_Q T ^ k) x j : ℚ) : ℂ)) =
          (((∑ j, (T i j : ℚ) * (T_Q T ^ k) x j : ℚ) : ℝ) : ℂ)
        simp [T_Q]
    have hsub : ∀ p k (w : QVec n) (i : Fin n),
        (((f ^ p - (1 : Module.End ℂ (Fin n → ℂ))) ^ k) (fun j => (w j : ℂ))) i =
        ((((T_Q T ^ p - (1 : Module.End ℚ (QVec n))) ^ k) w i : ℚ) : ℂ) := by
      intro p k
      induction k with
      | zero => intro w i; simp
      | succ k ihk =>
        intro w i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
          LinearMap.sub_apply, Module.End.one_apply, LinearMap.sub_apply, Module.End.one_apply,
          Pi.sub_apply, Pi.sub_apply, ihk w i, Rat.cast_sub]
        congr 1
        have heq_w : (fun j => (((((T_Q T ^ p - (1 : Module.End ℚ (QVec n))) ^ k) w j : ℚ) : ℂ))) =
            ((f ^ p - (1 : Module.End ℂ (Fin n → ℂ))) ^ k) (fun j => (w j : ℂ)) := by
          ext j; exact (ihk w j).symm
        rw [← heq_w, hpow_C p _ i]
    ext i
    rw [Module.End.mul_apply]
    have hfn : (fun j => (((T_Q T ^ n) a₀ j : ℚ) : ℂ)) = (f ^ n) aℂ :=
      funext fun j => (hpow_C n a₀ j).symm
    rw [← hfn, hsub]
    have hma : M_A T a₀ = 0 := ha₀
    change ((((M_A T a₀) i : ℚ) : ℂ)) = 0
    rw [hma]; simp
  let P_poly : ℂ[X] := (Polynomial.X ^ universalPeriod n - 1) ^ n * Polynomial.X ^ n
  have hP_aeval : Polynomial.aeval f P_poly = (f ^ universalPeriod n - 1) ^ n * f ^ n := by
    simp [P_poly, Algebra.algebraMap_eq_smul_one]
  have hunit : ∀ μ ∈ s, ‖μ‖ ≤ 1 := by
    intro μ hμ
    let u := SLC.Spectral.primaryPart f μ aℂ
    have hu_ne : u ≠ 0 := (SLC.Spectral.mem_primarySupport_iff f).mp hμ
    have hnil : (SLC.Spectral.shift f μ ^ n) u = 0 := by
      have h := SLC.Spectral.primaryPart_shift_pow f μ aℂ
      rwa [hfin] at h
    have hmem : ∀ ν ∈ s, Polynomial.aeval f P_poly (SLC.Spectral.primaryPart f ν aℂ) ∈ f.maxGenEigenspace ν := by
      intro ν _
      rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
      have hcomm : Commute (SLC.Spectral.shift f ν ^ Module.finrank ℂ (Fin n → ℂ)) (Polynomial.aeval f P_poly) := by
        rw [show SLC.Spectral.shift f ν = Polynomial.aeval f (Polynomial.X - Polynomial.C ν) by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], ← map_pow, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
      rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, SLC.Spectral.primaryPart_shift_pow, map_zero]
    have hsum_zero : ∑ ν ∈ s, Polynomial.aeval f P_poly (SLC.Spectral.primaryPart f ν aℂ) = 0 := by
      rw [← map_sum, SLC.Spectral.sum_primaryPart f aℂ, hP_aeval, ha0C]
    have hind := (iSupIndep_iff_finsetSum_eq_imp_eq f.maxGenEigenspace).mp
      f.independent_maxGenEigenspace s
      (fun ν => Polynomial.aeval f P_poly (SLC.Spectral.primaryPart f ν aℂ))
      (fun _ => 0)
      (fun ν hν => ⟨hmem ν hν, Submodule.zero_mem _⟩)
      (by simpa using hsum_zero)
    have hMu0 : Polynomial.aeval f P_poly u = 0 := hind μ hμ
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · by_cases hμp : μ ^ universalPeriod n = 1
      · have hnp : ‖μ‖ ^ universalPeriod n = 1 := by rw [← norm_pow, hμp, norm_one]
        by_contra hlt
        push Not at hlt
        have hgt := pow_lt_pow_left₀ hlt zero_le_one (universalPeriod_pos n).ne'
        rw [one_pow, hnp] at hgt
        exact lt_irrefl 1 hgt
      · exfalso
        have hPeval : P_poly.eval μ ≠ 0 := by
          simp [P_poly, hμp, hμ0, sub_ne_zero]
        have hndvd : ¬ (Polynomial.X - Polynomial.C μ ∣ P_poly) := fun hdvd =>
          hPeval (Polynomial.dvd_iff_isRoot.mp hdvd)
        obtain ⟨A_p, B_p, hAB⟩ := ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hndvd).pow_left (m := n)
        have h1 := congrArg (fun g : Module.End ℂ _ => g u) (congrArg (Polynomial.aeval f) hAB)
        rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
          Module.End.mul_apply, Module.End.one_apply, map_pow,
          show Polynomial.aeval f (Polynomial.X - Polynomial.C μ) = SLC.Spectral.shift f μ by
            simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], hnil, map_zero, zero_add,
          hMu0, map_zero] at h1
        exact hu_ne h1.symm
  let B : ℝ := ∑ μ ∈ s, ∑ d ∈ Finset.range n,
    ∑ i : Fin n, ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) i‖
  refine ⟨max B 0, fun t => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right B 0) (pow_nonneg (by positivity) n))]
  intro i
  let ei : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  have hexp := SLC.Spectral.row_expansion_finite f ei aℂ t
  rw [hfin] at hexp
  have hi_eq : ((f ^ t) aℂ) i =
      ∑ μ ∈ s, ∑ d ∈ Finset.range n,
        SLC.Spectral.jordanTerm μ d (SLC.Spectral.rowCoeff f ei
          (fun ν => SLC.Spectral.primaryPart f ν aℂ) μ d) t := hexp
  rw [hi_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ ∈ s, ‖∑ d ∈ Finset.range n, SLC.Spectral.jordanTerm μ d _ t‖
      ≤ ∑ μ ∈ s, ∑ d ∈ Finset.range n, ‖SLC.Spectral.jordanTerm μ d _ t‖ :=
        Finset.sum_le_sum fun μ _ => norm_sum_le _ _
    _ ≤ ∑ μ ∈ s, ∑ d ∈ Finset.range n,
          ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) i‖ * ((t : ℝ) + 1) ^ n := by
        refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun d hd => ?_
        rw [SLC.Spectral.jordanTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hch : (t.choose d : ℝ) ≤ ((t : ℝ) + 1) ^ n := by
          have h1 : t.choose d ≤ t ^ d := by
            calc t.choose d ≤ d.factorial * t.choose d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
              _ = t.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose t d).symm
              _ ≤ t ^ d := Nat.descFactorial_le_pow _ _
          have h2 : (t : ℝ) ^ d ≤ ((t : ℝ) + 1) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg t) (by linarith) d
          have h3 : ((t : ℝ) + 1) ^ d ≤ ((t : ℝ) + 1) ^ n := pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hd).le
          exact ((by exact_mod_cast h1 : (t.choose d : ℝ) ≤ (t : ℝ) ^ d).trans h2).trans h3
        have hup : ‖μ‖ ^ (t - d) ≤ 1 := pow_le_one₀ (norm_nonneg μ) (hunit μ hμ)
        have hrc : ‖SLC.Spectral.rowCoeff f ei (fun ν => SLC.Spectral.primaryPart f ν aℂ) μ d‖ =
            ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) i‖ := rfl
        rw [hrc]
        calc (t.choose d : ℝ) * ‖μ‖ ^ (t - d) * ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) i‖
            ≤ ((t : ℝ) + 1) ^ n * 1 * ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) i‖ := by gcongr
          _ = ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) i‖ * ((t : ℝ) + 1) ^ n := by ring
    _ ≤ ∑ μ ∈ s, ∑ d ∈ Finset.range n,
          (∑ k : Fin n, ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) k‖) * ((t : ℝ) + 1) ^ n := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun d _ => ?_
        gcongr
        exact Finset.single_le_sum (f := fun k : Fin n =>
          ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ aℂ)) k‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ = B * ((t : ℝ) + 1) ^ n := by simp only [← Finset.sum_mul, B]
    _ ≤ max B 0 * ((t : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg (by positivity) n)

lemma slack_eq_e_plus_rowExpansion {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Vec n)
    (x_init : Vec n) {u : ℕ → QVec n}
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (modForcing d s t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t)
    (j : Fin r) :
    let T := M_mat
    let M_hom := matHom M_mat
    let d_per := modForcing d s
    let G := guardRows P M_hom
    let g := guardThresholds P d_per
    let v'_0 : QVec n := projF T (castOrbit T d_per x_init 0) - u 0
    let fℂ := SLC.Spectral.realMatEnd (T.map Int.cast)
    let gℂ := SLC.Spectral.realRowLinear (fun i => (G j i : ℝ))
    let pℂ := fun z => SLC.Spectral.primaryPart fℂ z (SLC.Spectral.realVec (fun i => (v'_0 i : ℝ)))
    ∃ (e : ℕ → ℝ) (C : ℝ) (m N₀ : ℕ),
      (∀ t ≥ N₀, SLC.PeriodShift.slack (SLC.PeriodShift.Matrices.update (fun i => T i)) d_per
        (SLC.PeriodShift.Matrices.guard G j) (fun t => (g j t : ℝ)) x_init t =
        e t + (∑ z ∈ SLC.Spectral.primarySupport fℂ (SLC.Spectral.realVec (fun i => (v'_0 i : ℝ))),
          ∑ l ∈ Finset.range n,
          SLC.Spectral.jordanTerm z l (SLC.Spectral.rowCoeff fℂ gℂ pℂ z l) t).re) ∧
      (∀ t ≥ N₀, |e t| ≤ C * (t : ℝ) ^ m) := by
  intro T M_hom d_per G g v'_0 fℂ gℂ pℂ
  let d_Q : ℕ → QVec n := fun t i => (d_per t i : ℚ)
  have hd_per : ∀ t, d_per (t + s) = d_per t := modForcing_periodic d s
  have hd_Q : ∀ t, d_Q (t + s) = d_Q t := fun t => by ext i; simp [d_Q, hd_per t]
  have hg_per : ∀ t, g j (t + s) = g j t := guardThresholds_periodic P d s j
  let z' := castOrbit T d_per x_init
  have hz'_orb : Orbit (T_Q T) d_Q z' := castOrbit_is_orbit T d_per x_init
  have hdecomp : ∀ t, z' t = projA T (z' t) + u t + (T_Q T ^ t) v'_0 := by
    intro t
    induction t with
    | zero =>
      have h0 : z' 0 = projA T (z' 0) + projF T (z' 0) := by
        rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
      rw [pow_zero, Module.End.one_apply]
      conv_lhs => rw [h0]
      dsimp only [v'_0]; abel
    | succ t ih =>
      have hpa : projA T (z' (t + 1)) = T_Q T (projA T (z' t)) + projA T (d_Q t) := by
        rw [hz'_orb t, map_add, ← Module.End.mul_apply, projA_comm T, Module.End.mul_apply]
      have hsum_d : projA T (d_Q t) + projF T (d_Q t) = d_Q t := by
        rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
      conv_lhs => rw [hz'_orb t, ih]
      conv_rhs => rw [hpa, hu_orb t]
      have hT_add : ∀ x y : QVec n, T_Q T (x + y) = T_Q T x + T_Q T y := map_add (T_Q T)
      calc T_Q T (projA T (z' t) + u t + (T_Q T ^ t) v'_0) + d_Q t
          = T_Q T (projA T (z' t)) + T_Q T (u t) + T_Q T ((T_Q T ^ t) v'_0) + (projA T (d_Q t) + projF T (d_Q t)) := by
            rw [map_add, map_add, hsum_d]
        _ = (T_Q T (projA T (z' t)) + projA T (d_Q t)) + (T_Q T (u t) + projF T (d_Q t)) + (T_Q T ^ (t + 1)) v'_0 := by
            rw [pow_succ', Module.End.mul_apply]; abel
  have horbit_A : ∀ t, projA T (z' t) =
      (T_Q T ^ t) (projA T (z' 0)) + ∑ k ∈ Finset.range t, (T_Q T ^ (t - 1 - k)) (projA T (d_Q k)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpa : projA T (z' (t + 1)) = T_Q T (projA T (z' t)) + projA T (d_Q t) := by
        rw [hz'_orb t, map_add, ← Module.End.mul_apply, projA_comm T, Module.End.mul_apply]
      rw [hpa, ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, Module.End.one_apply, ← add_assoc]
      congr 1; congr 1
      · rw [pow_succ', Module.End.mul_apply]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [← Module.End.mul_apply, ← pow_succ', show t - 1 - k + 1 = t - k by omega]
  obtain ⟨C₀, hC₀⟩ := real_norm_pow_A_poly_bound T (projA_mem T (z' 0))
  have hC_d : ∀ r0 : Fin s, ∃ C : ℝ, ∀ k : ℕ,
      ‖(T_C T ^ k) (fun i => (projA T (d_Q r0.val) i : ℂ))‖ ≤ C * ((k : ℝ) + 1) ^ n :=
    fun r0 => real_norm_pow_A_poly_bound T (projA_mem T (d_Q r0.val))
  choose C_d hC_d using hC_d
  let C_sum : ℝ := ∑ r0 : Fin s, max (C_d r0) 0
  have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpow_C : ∀ k (x : QVec n),
      (T_C T ^ k) (fun i => (x i : ℂ)) = fun i => (((T_Q T ^ k) x i : ℚ) : ℂ) := by
    intro k x
    induction k with
    | zero => ext i; simp
    | succ k ihk =>
      ext i
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ihk]
      simp [T_C, T_Q, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have hA_bound : ∀ t : ℕ, ‖(fun i => (projA T (z' t) i : ℂ))‖ ≤
      (max C₀ 0 + C_sum) * ((t : ℝ) + 1) ^ (n + 1) := by
    intro t
    have hcast : (fun i => (projA T (z' t) i : ℂ)) =
        (T_C T ^ t) (fun i => (projA T (z' 0) i : ℂ)) +
          ∑ k ∈ Finset.range t, (T_C T ^ (t - 1 - k)) (fun i => (projA T (d_Q k) i : ℂ)) := by
      ext i
      have h1 := congrFun (horbit_A t) i
      simp only [Pi.add_apply, Finset.sum_apply, hpow_C] at h1 ⊢
      simpa using congrArg (Rat.cast : ℚ → ℂ) h1
    rw [hcast]
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖(T_C T ^ t) (fun i => (projA T (z' 0) i : ℂ))‖ ≤ max C₀ 0 * ((t : ℝ) + 1) ^ (n + 1) := by
      refine (hC₀ t).trans ?_
      have ht1 : ((t : ℝ) + 1) ^ n ≤ ((t : ℝ) + 1) ^ (n + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) n) (by linarith)
      calc C₀ * ((t : ℝ) + 1) ^ n ≤ max C₀ 0 * ((t : ℝ) + 1) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg (by linarith) n)
        _ ≤ max C₀ 0 * ((t : ℝ) + 1) ^ (n + 1) := mul_le_mul_of_nonneg_left ht1 (le_max_right C₀ 0)
    have hterm2 : ‖∑ k ∈ Finset.range t, (T_C T ^ (t - 1 - k)) (fun i => (projA T (d_Q k) i : ℂ))‖ ≤
        C_sum * ((t : ℝ) + 1) ^ (n + 1) := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ k ∈ Finset.range t,
          ‖(T_C T ^ (t - 1 - k)) (fun i => (projA T (d_Q k) i : ℂ))‖ ≤ C_sum * ((t : ℝ) + 1) ^ n := by
        intro k _
        let r0 : Fin s := ⟨k % s, Nat.mod_lt k hs⟩
        have hdk : d_Q k = d_Q r0.val := by
          have hdiv := Nat.div_add_mod k s
          have hper' : d_Q (s * (k / s) + k % s) = d_Q (k % s) := by
            induction k / s with
            | zero => simp
            | succ m ih =>
              rw [Nat.mul_succ, add_assoc, add_comm s (k % s), ← add_assoc, hd_Q, ih]
          rw [hdiv] at hper'; exact hper'
        rw [hdk]
        have hk : (((t - 1 - k : ℕ) : ℝ) + 1) ^ n ≤ ((t : ℝ) + 1) ^ n :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : t - 1 - k + 1 ≤ t + 1)) n
        have hcr : max (C_d r0) 0 ≤ C_sum :=
          Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ r0)
        calc ‖(T_C T ^ (t - 1 - k)) (fun i => (projA T (d_Q r0.val) i : ℂ))‖
            ≤ C_d r0 * (((t - 1 - k : ℕ) : ℝ) + 1) ^ n := hC_d r0 (t - 1 - k)
          _ ≤ max (C_d r0) 0 * ((t : ℝ) + 1) ^ n :=
              mul_le_mul (le_max_left _ _) hk (pow_nonneg (by positivity) n) (le_max_right _ _)
          _ ≤ C_sum * ((t : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_right hcr (pow_nonneg (by positivity) n)
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (t : ℝ) * (C_sum * ((t : ℝ) + 1) ^ n)
          ≤ ((t : ℝ) + 1) * (C_sum * ((t : ℝ) + 1) ^ n) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC_sum_nn (pow_nonneg (by positivity) n))
        _ = C_sum * ((t : ℝ) + 1) ^ (n + 1) := by rw [pow_succ]; ring
    linarith [hterm1, hterm2]
  let u_max : ℝ := ∑ r0 : Fin s, ∑ i : Fin n, |(u r0.val i : ℝ)|
  have hu_bound : ∀ t : ℕ, ‖(fun i => (u t i : ℂ))‖ ≤ u_max := by
    intro t
    let r0 : Fin s := ⟨t % s, Nat.mod_lt t hs⟩
    have hut : u t = u r0.val := by
      have hdiv := Nat.div_add_mod t s
      have hper' : u (s * (t / s) + t % s) = u (t % s) := by
        induction t / s with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, add_assoc, add_comm s (t % s), ← add_assoc, hu_per, ih]
      rw [hdiv] at hper'; exact hper'
    rw [hut, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    intro i
    change ‖(u r0.val i : ℂ)‖ ≤ u_max
    rw [Complex.norm_ratCast]
    exact (Finset.single_le_sum (f := fun i0 : Fin n => |(u r0.val i0 : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun r1 : Fin s => ∑ i0 : Fin n, |(u r1.val i0 : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r0))
  let g_max : ℝ := ∑ r0 : Fin s, |(g j r0.val : ℝ)|
  have hg_bound : ∀ t : ℕ, |(g j t : ℝ)| ≤ g_max := by
    intro t
    let r0 : Fin s := ⟨t % s, Nat.mod_lt t hs⟩
    have hgt : g j t = g j r0.val := by
      have hdiv := Nat.div_add_mod t s
      have hper' : g j (s * (t / s) + t % s) = g j (t % s) := by
        induction t / s with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, add_assoc, add_comm s (t % s), ← add_assoc, hg_per, ih]
      rw [hdiv] at hper'; exact hper'
    rw [hgt]
    exact Finset.single_le_sum (f := fun r1 : Fin s => |(g j r1.val : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ r0)
  let e : ℕ → ℝ := fun t => ((G j ⬝ᵥ projA T (z' t) + G j ⬝ᵥ u t - g j t : ℚ) : ℝ)
  let vℂ : Fin n → ℂ := SLC.Spectral.realVec (fun i => (v'_0 i : ℝ))
  refine ⟨e,
    (∑ i : Fin n, |(G j i : ℝ)|) * (max C₀ 0 + C_sum) * (2 : ℝ) ^ (n + 1) +
      (∑ i : Fin n, |(G j i : ℝ)|) * u_max + g_max, n + 1, 1, fun t ht => ?_, fun t ht => ?_⟩
  · have hpow_fℂ : ∀ t0 : ℕ, (fℂ ^ t0) vℂ = fun i => (((T_Q T ^ t0) v'_0 i : ℚ) : ℂ) := by
      intro t0
      induction t0 with
      | zero => ext i; simp [vℂ, SLC.Spectral.realVec]
      | succ t0 ih =>
        ext i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
        change (∑ a, (T i a : ℂ) * (((T_Q T ^ t0) v'_0 a : ℚ) : ℂ)) = _
        simp [fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, T_Q]
    have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
    have hexp := SLC.Spectral.row_expansion_finite fℂ gℂ vℂ t
    rw [hfin] at hexp
    have hgℂ_val : gℂ ((fℂ ^ t) vℂ) = (((G j ⬝ᵥ (T_Q T ^ t) v'_0 : ℚ) : ℝ) : ℂ) := by
      rw [hpow_fℂ t]
      simp [gℂ, SLC.Spectral.realRowLinear, dotProduct]
    have hre_val : (∑ z ∈ SLC.Spectral.primarySupport fℂ vℂ, ∑ l ∈ Finset.range n,
        SLC.Spectral.jordanTerm z l (SLC.Spectral.rowCoeff fℂ gℂ pℂ z l) t).re =
        ((G j ⬝ᵥ (T_Q T ^ t) v'_0 : ℚ) : ℝ) := by
      have h1 := congrArg Complex.re hexp
      rw [hgℂ_val, Complex.ofReal_re] at h1
      exact h1.symm
    rw [hre_val]
    have hsl : SLC.PeriodShift.slack (SLC.PeriodShift.Matrices.update (fun i => T i)) d_per
        (SLC.PeriodShift.Matrices.guard G j) (fun t => (g j t : ℝ)) x_init t =
        ((G j ⬝ᵥ z' t : ℚ) : ℝ) - (g j t : ℝ) := by
      simp [SLC.PeriodShift.slack, SLC.PeriodShift.Matrices.guard_eq, z', castOrbit, dotProduct]
    rw [hsl, hdecomp t, dotProduct_add, dotProduct_add]
    dsimp only [e]
    push_cast; ring
  · let g_L1 : ℝ := ∑ i : Fin n, |(G j i : ℝ)|
    have hgnn : 0 ≤ g_L1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdot_le : ∀ w : QVec n, |((G j ⬝ᵥ w : ℚ) : ℝ)| ≤ g_L1 * ‖(fun i => (w i : ℂ))‖ := by
      intro w
      rw [dotProduct, Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin n, |((G j i * w i : ℚ) : ℝ)|
          = ∑ i : Fin n, |(G j i : ℝ)| * ‖(w i : ℂ)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Rat.cast_mul, abs_mul]; congr 1; simp [Complex.norm_ratCast]
        _ ≤ ∑ i : Fin n, |(G j i : ℝ)| * ‖(fun k => (w k : ℂ))‖ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (abs_nonneg _)
        _ = g_L1 * ‖(fun i => (w i : ℂ))‖ := (Finset.sum_mul _ _ _).symm
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h1 : |((G j ⬝ᵥ projA T (z' t) : ℚ) : ℝ)| ≤
        g_L1 * (max C₀ 0 + C_sum) * (2 : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1) := by
      have ht_le : ((t : ℝ) + 1) ^ (n + 1) ≤ (2 * (t : ℝ)) ^ (n + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
      rw [mul_pow] at ht_le
      calc |((G j ⬝ᵥ projA T (z' t) : ℚ) : ℝ)|
          ≤ g_L1 * ‖(fun i => (projA T (z' t) i : ℂ))‖ := hdot_le _
        _ ≤ g_L1 * ((max C₀ 0 + C_sum) * ((t : ℝ) + 1) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (hA_bound t) hgnn
        _ ≤ g_L1 * ((max C₀ 0 + C_sum) * ((2 : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_le (add_nonneg (le_max_right _ _) hC_sum_nn)) hgnn
        _ = g_L1 * (max C₀ 0 + C_sum) * (2 : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1) := by ring
    have h2 : |((G j ⬝ᵥ u t : ℚ) : ℝ)| ≤ g_L1 * u_max * (t : ℝ) ^ (n + 1) := by
      have ht_pow : (1 : ℝ) ≤ (t : ℝ) ^ (n + 1) := one_le_pow₀ ht1
      have hu_nn : 0 ≤ u_max := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc |((G j ⬝ᵥ u t : ℚ) : ℝ)| ≤ g_L1 * ‖(fun i => (u t i : ℂ))‖ := hdot_le (u t)
        _ ≤ g_L1 * u_max := mul_le_mul_of_nonneg_left (hu_bound t) hgnn
        _ ≤ g_L1 * u_max * (t : ℝ) ^ (n + 1) := le_mul_of_one_le_right (mul_nonneg hgnn hu_nn) ht_pow
    have h3 : |(g j t : ℝ)| ≤ g_max * (t : ℝ) ^ (n + 1) :=
      (hg_bound t).trans (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) (one_le_pow₀ ht1))
    dsimp only [e]
    rw [Rat.cast_sub, Rat.cast_add]
    have htri : |((G j ⬝ᵥ projA T (z' t) : ℚ) : ℝ) + ((G j ⬝ᵥ u t : ℚ) : ℝ) - (g j t : ℝ)| ≤
        |((G j ⬝ᵥ projA T (z' t) : ℚ) : ℝ)| + |((G j ⬝ᵥ u t : ℚ) : ℝ)| + |(g j t : ℝ)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine htri.trans ?_
    linarith

lemma cert_hmax_of_ann {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (g_row : QVec n)
    (ψ ψ_rest ψ_eq ψ_div_quot U_sq V_sq K_rest K_eq p_r : ℤ[X])
    (a_r b_r : ℚ) (W_Krest_int W_Krest_ray W_Keq_int W_Keq_ray : SturmData)
    (r_r : ℝ) (k_ord c_sq D : ℕ)
    (hD1 : D + 1 = n) (hr_gt1 : 1 < r_r) (ha1 : (1 : ℝ) ≤ (a_r : ℝ))
    (har : (a_r : ℝ) ≤ r_r) (hrb : r_r ≤ (b_r : ℝ)) (hp_r : Polynomial.aeval r_r p_r = 0)
    (hψr_m : ψ_rest.Monic) (hψe_m : ψ_eq.Monic)
    (hψ_div : ψ * ψ_div_quot = ψ_rest * ψ_eq ^ (k_ord + 1))
    (hcsq_pos : 0 < c_sq)
    (hsq_bez : U_sq * ψ_eq + V_sq * ψ_eq.derivative = Polynomial.C (c_sq : ℤ))
    (hKrest : ψ_rest.natDegree = 0 ∨
      (0 < ψ_rest.natDegree ∧ K_rest = (monicKronMat ψ_rest).charpoly ∧
        IntervalNoRoots K_rest (a_r ^ 2) (b_r ^ 2) W_Krest_int ∧
        RayNoRootsGe K_rest (b_r ^ 2) W_Krest_ray))
    (hKeq : ψ_eq.natDegree = 0 ∨
      (0 < ψ_eq.natDegree ∧ K_eq = (monicKronMat ψ_eq).charpoly ∧
        IntervalAtMostOneRoot (evenSquarePoly p_r * K_eq) (a_r ^ 2) (b_r ^ 2) W_Keq_int ∧
        RayNoRootsGe K_eq (b_r ^ 2) W_Keq_ray))
    (v₀ : QVec n)
    (hv₀_ann : ∀ t : ℕ, g_row ⬝ᵥ (T_Q T ^ t)
      (Polynomial.aeval (T_Q T) (ψ.map (algebraMap ℤ ℚ)) v₀) = 0) :
    SLC.Spectral.MaxOrder (SLC.Spectral.primarySupport (SLC.Spectral.realMatEnd (T.map Int.cast))
      (SLC.Spectral.realVec fun i => (v₀ i : ℝ))) (D + 1)
      (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
        (SLC.Spectral.realRowLinear fun i => (g_row i : ℝ))
        (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
          (SLC.Spectral.realVec fun i => (v₀ i : ℝ))))
      r_r k_ord := by
  intro μ _ d hd hnz
  have hd_lt : d < n := by omega
  have hdvd_C := rowCoeff_eq_zero_of_ann T g_row v₀ ψ hv₀_ann μ d hd_lt hnz
  have hdiv_C : (Polynomial.X - Polynomial.C μ) ^ (d + 1) ∣
      ψ_rest.map (algebraMap ℤ ℂ) * (ψ_eq.map (algebraMap ℤ ℂ)) ^ (k_ord + 1) := by
    refine hdvd_C.trans ?_
    have h1 := congrArg (Polynomial.map (algebraMap ℤ ℂ)) hψ_div
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow] at h1
    exact ⟨ψ_div_quot.map (algebraMap ℤ ℂ), h1.symm⟩
  have ha_nn : (0 : ℝ) ≤ (a_r : ℝ) := zero_le_one.trans ha1
  have hr_sq_a : (a_r : ℝ) ^ 2 ≤ r_r ^ 2 := pow_le_pow_left₀ ha_nn har 2
  have hr_sq_b : r_r ^ 2 ≤ (b_r : ℝ) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hr_gt1.le) hrb 2
  have hμ_rest : Polynomial.aeval μ ψ_rest = 0 → ‖μ‖ < r_r := by
    intro hμr
    rcases hKrest with h0 | ⟨hpos_r, hKr_eq, hint, hray⟩
    · have h1 : ψ_rest = 1 := Polynomial.eq_one_of_monic_natDegree_zero hψr_m h0
      rw [h1, map_one] at hμr
      exact (one_ne_zero hμr).elim
    · have hno_ge : ∀ y : ℝ, r_r ^ 2 ≤ y → Polynomial.aeval y (monicKronMat ψ_rest).charpoly ≠ 0 := by
        intro y hy
        rw [← hKr_eq]
        by_cases hyb : y ≤ (b_r : ℝ) ^ 2
        · refine intervalNoRoots_sound hint y ?_ ?_
          · exact_mod_cast hr_sq_a.trans hy
          · exact_mod_cast hyb
        · push Not at hyb
          exact rayNoRootsGe_sound hray y (by exact_mod_cast hyb.le)
      exact ((kron_norm_sq_spec hψr_m hpos_r (zero_lt_one.trans hr_gt1)).2.mpr hno_ge) μ hμr
  have hμ_eq : Polynomial.aeval μ ψ_eq = 0 → ‖μ‖ ≤ r_r := by
    intro hμe
    rcases hKeq with h0 | ⟨hpos_e, hKe_eq, hint, hray⟩
    · have h1 : ψ_eq = 1 := Polynomial.eq_one_of_monic_natDegree_zero hψe_m h0
      rw [h1, map_one] at hμe
      exact (one_ne_zero hμe).elim
    · have hno_gt : ∀ y : ℝ, r_r ^ 2 < y → Polynomial.aeval y (monicKronMat ψ_eq).charpoly ≠ 0 := by
        intro y hy hroot
        rw [← hKe_eq] at hroot
        by_cases hyb : y ≤ (b_r : ℝ) ^ 2
        · have h_atmost := intervalAtMostOneRoot_sound hint
          have hy_root : Polynomial.aeval y (evenSquarePoly p_r * K_eq) = 0 := by
            rw [map_mul, hroot, mul_zero]
          have hr_root : Polynomial.aeval (r_r ^ 2) (evenSquarePoly p_r * K_eq) = 0 := by
            rw [map_mul, evenSquarePoly_eval, hp_r, zero_mul, zero_mul]
          have hy_a : (a_r : ℝ) ^ 2 ≤ y := hr_sq_a.trans hy.le
          have heq_y := h_atmost y (r_r ^ 2)
            (by exact_mod_cast hy_a) (by exact_mod_cast hyb)
            (by exact_mod_cast hr_sq_a) (by exact_mod_cast hr_sq_b) hy_root hr_root
          linarith
        · push Not at hyb
          exact rayNoRootsGe_sound hray y (by exact_mod_cast hyb.le) hroot
      exact ((kron_norm_sq_spec hψe_m hpos_e (zero_lt_one.trans hr_gt1)).1.mpr hno_gt) μ hμe
  by_cases h_in_rest : Polynomial.aeval μ ψ_rest = 0
  · exact Or.inl (hμ_rest h_in_rest)
  · have hcop_rest : IsCoprime ((Polynomial.X - Polynomial.C μ) ^ (d + 1)) (ψ_rest.map (algebraMap ℤ ℂ)) := by
      have hndvd : ¬ (Polynomial.X - Polynomial.C μ ∣ ψ_rest.map (algebraMap ℤ ℂ)) := fun hdvd =>
        h_in_rest (by
          have h1 := Polynomial.dvd_iff_isRoot.mp hdvd
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using h1)
      exact ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hndvd).pow_left
    have hdvd_eq_pow : (Polynomial.X - Polynomial.C μ) ^ (d + 1) ∣
        (ψ_eq.map (algebraMap ℤ ℂ)) ^ (k_ord + 1) :=
      hcop_rest.dvd_of_dvd_mul_left hdiv_C
    have hdvd_eq : Polynomial.X - Polynomial.C μ ∣ ψ_eq.map (algebraMap ℤ ℂ) := by
      have h1 : Polynomial.X - Polynomial.C μ ∣ (ψ_eq.map (algebraMap ℤ ℂ)) ^ (k_ord + 1) :=
        (dvd_pow_self _ (Nat.succ_ne_zero d)).trans hdvd_eq_pow
      exact (Polynomial.irreducible_X_sub_C μ).prime.dvd_of_dvd_pow h1
    have hμ_in_eq : Polynomial.aeval μ ψ_eq = 0 := by
      have h1 := Polynomial.dvd_iff_isRoot.mp hdvd_eq
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using h1
    have hnorm_le := hμ_eq hμ_in_eq
    rcases hnorm_le.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_contra hk_gt
      push Not at hk_gt
      let ψℂ := ψ_eq.map (algebraMap ℤ ℂ)
      have hψℂ_ne : ψℂ ≠ 0 := (hψe_m.map (algebraMap ℤ ℂ)).ne_zero
      have hndvd2 : ¬ (Polynomial.X - Polynomial.C μ) ^ 2 ∣ ψℂ := by
        intro ⟨q, hq⟩
        have hderiv : Polynomial.X - Polynomial.C μ ∣ ψℂ.derivative := by
          rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
            show (2 : ℕ) - 1 = 1 by rfl, pow_one]
          have hd1 : Polynomial.X - Polynomial.C μ ∣ ((2 : ℕ) : ℂ[X]) * (Polynomial.X - Polynomial.C μ) * q :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
          have hd2 : Polynomial.X - Polynomial.C μ ∣ (Polynomial.X - Polynomial.C μ) ^ 2 * q.derivative :=
            dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
          exact dvd_add hd1 hd2
        have h1 := congrArg (Polynomial.aeval μ) hsq_bez
        rw [map_add, map_mul, map_mul, Polynomial.aeval_C, eq_intCast] at h1
        have hev1 : Polynomial.aeval μ ψ_eq = 0 := hμ_in_eq
        have hev2 : Polynomial.aeval μ ψ_eq.derivative = 0 := by
          have hrt : (ψ_eq.derivative.map (algebraMap ℤ ℂ)).eval μ = 0 := by
            rw [← Polynomial.derivative_map]
            exact Polynomial.dvd_iff_isRoot.mp hderiv
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hrt
        rw [hev1, hev2, mul_zero, mul_zero, add_zero] at h1
        have hc0 : (c_sq : ℤ) = 0 := Int.cast_injective (α := ℂ) (by simpa using h1.symm)
        omega
      have hno_pow : ∀ m e : ℕ, m < e → ¬ (Polynomial.X - Polynomial.C μ) ^ e ∣ ψℂ ^ m := by
        intro m
        induction m with
        | zero =>
          intro e he ⟨q, hq⟩
          have h1 : Polynomial.X - Polynomial.C μ ∣ (1 : ℂ[X]) := by
            rw [pow_zero] at hq
            exact (dvd_pow_self _ (Nat.ne_of_gt he)).trans ⟨q, hq⟩
          exact (Polynomial.irreducible_X_sub_C μ).not_isUnit (isUnit_of_dvd_one h1)
        | succ m ihm =>
          intro e he hdvd
          have hp_irr := Polynomial.irreducible_X_sub_C μ
          have hp_dvd_mul : Polynomial.X - Polynomial.C μ ∣ ψℂ ^ m * ψℂ := by
            rw [← pow_succ]
            exact (dvd_pow_self (Polynomial.X - Polynomial.C μ) (by omega : e ≠ 0)).trans hdvd
          have hp_dvd_ψ : Polynomial.X - Polynomial.C μ ∣ ψℂ := by
            rcases hp_irr.prime.dvd_or_dvd hp_dvd_mul with h_m | h_ψ
            · exact hp_irr.prime.dvd_of_dvd_pow h_m
            · exact h_ψ
          obtain ⟨q₁, hq₁⟩ := hp_dvd_ψ
          have hq₁_ndvd : ¬ Polynomial.X - Polynomial.C μ ∣ q₁ := by
            intro hq₁d
            apply hndvd2
            rw [hq₁, sq]
            exact mul_dvd_mul_left _ hq₁d
          have hdvd' : (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C μ) ^ (e - 1) ∣
              (Polynomial.X - Polynomial.C μ) * (ψℂ ^ m * q₁) := by
            have he1 : e = 1 + (e - 1) := by omega
            calc (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C μ) ^ (e - 1)
                = (Polynomial.X - Polynomial.C μ) ^ e := by
                  conv_rhs => rw [he1, pow_add, pow_one]
              _ ∣ ψℂ ^ (m + 1) := hdvd
              _ = (Polynomial.X - Polynomial.C μ) * (ψℂ ^ m * q₁) := by rw [pow_succ, hq₁]; ring
          have hdvd'' : (Polynomial.X - Polynomial.C μ) ^ (e - 1) ∣ ψℂ ^ m * q₁ :=
            (mul_dvd_mul_iff_left hp_irr.ne_zero).mp hdvd'
          have hcop : IsCoprime ((Polynomial.X - Polynomial.C μ) ^ (e - 1)) q₁ :=
            (hp_irr.coprime_iff_not_dvd.mpr hq₁_ndvd).pow_left
          exact ihm (e - 1) (by omega) (hcop.dvd_of_dvd_mul_right hdvd'')
      exact absurd hdvd_eq_pow (hno_pow (k_ord + 1) (d + 1) (by omega))

theorem prop68Cert_sound {n r : ℕ} (P : Rows n r) (C : Prop68Cert n r)
    (hAlg : C.AlgValid P) (hOrb : C.OrbitValid P) :
    Nontermination P.Step := by
  classical
  let M_hom := matHom C.M_mat
  let T := SLC.Concise.GuardOrbit.mat M_hom
  have hT_eq : T = C.M_mat := mat_matHom_eq C.M_mat
  let d := Labels.offset (Labels.lookup P M_hom) C.a_lbl
  let s := C.s_per
  have hs : 0 < s := hOrb.2.1
  let d_per := modForcing d s
  let G := guardRows P M_hom
  let g := guardThresholds P d_per
  obtain ⟨hcycFac_prod, hcycFac_dvd, hcAF_pos, hbezAF, hcyc_cop,
    hd_sum, hcC_pos, hC_mul, hbas_A, hbas_F, hV_inv_mat, hm_le, hroots_spec, hrows_spec⟩ :=
    hAlg.2.2.2.2.2.2
  have hΦA_m : C.Φ_A.Monic := hAlg.2.1
  have hΦF_m : C.Φ_F.Monic := hAlg.2.2.1
  have hdeg_sum : C.Φ_A.natDegree + C.Φ_F.natDegree = n := hAlg.2.2.2.1
  have hprod_χ : C.Φ_A * C.Φ_F = C.M_mat.charpoly := hAlg.2.2.2.2.1
  have hΦF_c0 : C.Φ_F.coeff 0 ≠ 0 := hAlg.2.2.2.2.2.1
  have hA_roots : ∀ μ : ℂ, Polynomial.aeval μ C.Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1 := by
    intro μ hμ
    refine roots_of_cycFacs_witness hΦA_m C.cycDegs C.cycFacs ?_ ?_ hμ
    · rw [← Polynomial.map_prod, hcycFac_prod]
    · intro i
      have hi := hcycFac_dvd i
      split_ifs with h0
      · rw [if_pos h0] at hi
        exact ⟨(C.cycQuots i).map (algebraMap ℤ ℚ), by
          rw [← Polynomial.map_mul, hi.2, Polynomial.map_X]⟩
      · rw [if_neg h0] at hi
        refine ⟨hi.2.1, hi.2.2.1, (C.cycQuots i).map (algebraMap ℤ ℚ), ?_⟩
        rw [← Polynomial.map_mul, hi.2.2.2, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
  have hF_roots : ∀ μ : ℂ, Polynomial.aeval μ C.Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1 := by
    intro μ hμ
    refine ⟨fun h0 => hΦF_c0 ?_, fun m hm hμm => ?_⟩
    · subst h0
      have h1 := congrArg Complex.re hμ
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, eq_intCast, Complex.intCast_re] at h1
      exact Int.cast_injective h1
    · have hχ_root : Polynomial.aeval μ (C.M_mat.map (Int.castRingHom ℚ)).charpoly = 0 := by
        have hmap : (C.M_mat.map (Int.castRingHom ℚ)).charpoly = C.M_mat.charpoly.map (algebraMap ℤ ℚ) := by
          rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
            Matrix.charmatrix_map]; rfl
        rw [hmap, Polynomial.aeval_map_algebraMap, ← hprod_χ, map_mul, hμ, mul_zero]
      have hfin : IsOfFinOrder μ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hμm⟩
      let m₀ := orderOf μ
      have hm₀_pos : 0 < m₀ := orderOf_pos_iff.mpr hfin
      have hprim : IsPrimitiveRoot μ m₀ := IsPrimitiveRoot.orderOf μ
      have hmin_dvd : Polynomial.cyclotomic m₀ ℚ ∣ (C.M_mat.map (Int.castRingHom ℚ)).charpoly := by
        rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hm₀_pos]
        exact minpoly.dvd ℚ μ hχ_root
      have hdeg_cyc : Nat.totient m₀ ≤ n := by
        have h1 := Polynomial.natDegree_le_of_dvd hmin_dvd (Matrix.charpoly_monic _).ne_zero
        rwa [Polynomial.natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
      have hm₀_le : m₀ ≤ max 1 (2 * n ^ 2) :=
        ((totient_sq_bound m₀).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg_cyc 2))).trans
          (le_max_right 1 (2 * n ^ 2))
      let m_i : Fin (max 1 (2 * n ^ 2)) := ⟨m₀ - 1, by omega⟩
      obtain ⟨hc_pos, hbez⟩ := hcyc_cop m_i
      have h1 := congrArg (Polynomial.aeval μ) hbez
      rw [map_add, map_mul, map_mul, hμ, mul_zero, zero_add, map_sub, map_pow,
        Polynomial.aeval_X, map_one, show m_i.val + 1 = m₀ by dsimp [m_i]; omega,
        pow_orderOf_eq_one, sub_self, mul_zero, Polynomial.aeval_C, eq_intCast] at h1
      have h2 := Int.cast_injective (α := ℂ) h1.symm
      exact hc_pos.ne' (by exact_mod_cast h2)
  have hker := ker_phi_eq_subspaceA_F C.M_mat hcAF_pos hΦA_m hΦF_m hprod_χ hbezAF hA_roots hF_roots
  let V_gens : Fin C.d_V → QVec n := fun k i =>
    if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0
  let V_sub : Submodule ℚ (QVec n) := Submodule.span ℚ (Set.range V_gens)
  have hVF : V_sub ≤ subspaceF C.M_mat := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [← hker.2]
    change V_gens k ∈ LinearMap.ker _
    rw [LinearMap.mem_ker]
    have hlt : C.d_A + k.val < n := by omega
    have hcol := hbas_F ⟨C.d_A + k.val, hlt⟩ (by simp)
    have hvec : V_gens k = fun i => (C.C_bas i ⟨C.d_A + k.val, hlt⟩ : ℚ) := by
      ext i; simp [V_gens, hlt]
    rw [hvec, ← intPolyEvalMatVec_eq, hcol]
    ext i; simp
  have hVinv : ∀ v ∈ V_sub, T_Q C.M_mat v ∈ V_sub := by
    have hgen_inv : ∀ k : Fin C.d_V, T_Q C.M_mat (V_gens k) ∈ V_sub := by
      intro k
      let j_idx : Fin n := ⟨C.d_A + k.val, by omega⟩
      have hj1 : C.d_A ≤ j_idx.val := by simp [j_idx]
      have hj2 : j_idx.val < C.d_A + C.d_V := by simp [j_idx, k.isLt]
      have hmul_col : (C.c_C : ℤ) • (C.M_mat *ᵥ fun r0 => C.C_bas r0 j_idx) =
          C.C_bas *ᵥ (C.C_inv *ᵥ (C.M_mat *ᵥ fun r0 => C.C_bas r0 j_idx)) := by
        rw [Matrix.mulVec_mulVec, hC_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hcoeff_col : ∀ i : Fin n, (C.C_inv *ᵥ (C.M_mat *ᵥ fun r0 => C.C_bas r0 j_idx)) i =
          (C.C_inv * C.M_mat * C.C_bas) i j_idx := fun i => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have hsum_V : (C.c_C : ℚ) • T_Q C.M_mat (V_gens k) =
          ∑ m : Fin C.d_V, ((C.C_inv * C.M_mat * C.C_bas) ⟨C.d_A + m.val, by omega⟩ j_idx : ℚ) • V_gens m := by
        ext r0
        have hr0 : ((C.c_C : ℤ) * (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx) r0 : ℚ) =
            ∑ i : Fin n, (C.C_bas r0 i : ℚ) * ((C.C_inv *ᵥ (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx)) i : ℚ) := by
          have hc0 := congrArg (Int.cast : ℤ → ℚ) (congrFun hmul_col r0)
          simpa [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using hc0
        have hvec_V : (fun a => (C.C_bas a j_idx : ℚ)) = V_gens k := by
          ext a; simp [V_gens, j_idx, show C.d_A + k.val < n by omega]
        have hlhs : ((C.c_C : ℚ) • T_Q C.M_mat (V_gens k)) r0 =
            ((C.c_C : ℤ) * (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx) r0 : ℚ) := by
          rw [← hvec_V]
          simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        rw [hlhs, hr0]
        have hsplit1 : ∑ i : Fin n, (C.C_bas r0 i : ℚ) * ((C.C_inv *ᵥ (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx)) i : ℚ) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => C.d_A ≤ i.val ∧ i.val < C.d_A + C.d_V),
              (C.C_bas r0 i : ℚ) * ((C.C_inv * C.M_mat * C.C_bas) i j_idx : ℚ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => C.d_A ≤ i.val ∧ i.val < C.d_A + C.d_V)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (C.d_A ≤ i.val ∧ i.val < C.d_A + C.d_V)),
              (C.C_bas r0 i : ℚ) * ((C.C_inv *ᵥ (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx)) i : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' := (Finset.mem_filter.mp hi).2
            have hor : i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val := by omega
            rw [hcoeff_col i, hV_inv_mat i j_idx hj1 hj2 hor, Int.cast_zero, mul_zero]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun i _ => by rw [hcoeff_col i]
        rw [hsplit1, Finset.sum_apply]
        refine Finset.sum_bij (fun i hi => ⟨i.val - C.d_A, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => Fin.ext (by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun m _ => ⟨⟨C.d_A + m.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left m.isLt C.d_A) (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right C.d_A m.val,
              Nat.add_lt_add_left m.isLt C.d_A⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have hi' := (Finset.mem_filter.mp hi).2
            have hidx : C.d_A + (i.val - C.d_A) = i.val := by omega
            have hfin_eq : (⟨C.d_A + (i.val - C.d_A), by omega⟩ : Fin n) = i := Fin.ext hidx
            simp [V_gens, Pi.smul_apply, smul_eq_mul, hidx, hfin_eq, mul_comm])
      have hcC_ne : (C.c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
      rw [show T_Q C.M_mat (V_gens k) = (C.c_C : ℚ)⁻¹ • ((C.c_C : ℚ) • T_Q C.M_mat (V_gens k)) by
        rw [smul_smul, inv_mul_cancel₀ hcC_ne, one_smul], hsum_V]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
    intro v hv
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hgen_inv k)
  have hVspan : ∀ w : QVec n, w ∈ V_sub ↔ RatSpan V_gens w := by
    intro w
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨fun k => c k, by simp [Finsupp.sum_fintype]⟩
    · rintro ⟨c, rfl⟩; exact ⟨Finsupp.equivFunOnFinite.symm c, by simp [Finsupp.sum_fintype]⟩
  have h68 := proposition68_unconditional P M_hom hs d
  obtain ⟨u, ⟨hu_mem, hu_orb, hu_per⟩, _⟩ := h68.2.1
  let r_real : Fin C.m_roots → ℝ := fun idx =>
    Classical.choose (intervalUniqueRoot_sound (hroots_spec ⟨idx.val, by omega⟩ idx.isLt).2.2.2.2.2.2.1)
  have hr_spec : ∀ idx : Fin C.m_roots,
      (C.roots_a ⟨idx.val, by omega⟩ : ℝ) ≤ r_real idx ∧
      r_real idx ≤ (C.roots_b ⟨idx.val, by omega⟩ : ℝ) ∧
      Polynomial.aeval (r_real idx) (C.roots_p ⟨idx.val, by omega⟩) = 0 := fun idx =>
    (Classical.choose_spec (intervalUniqueRoot_sound (hroots_spec ⟨idx.val, by omega⟩ idx.isLt).2.2.2.2.2.2.1)).1
  have hr_gt1 : ∀ idx : Fin C.m_roots, 1 < r_real idx := by
    intro idx
    have hs := hr_spec idx
    have hsp := hroots_spec ⟨idx.val, by omega⟩ idx.isLt
    have ha1 : (1 : ℝ) ≤ (C.roots_a ⟨idx.val, by omega⟩ : ℝ) := by exact_mod_cast hsp.2.1
    have hne : r_real idx ≠ (C.roots_a ⟨idx.val, by omega⟩ : ℝ) := fun heq =>
      hsp.2.2.2.2.2.2.1.2.2.1.ne' (by
        have ha_ne : Polynomial.aeval (C.roots_a ⟨idx.val, by omega⟩ : ℝ) (C.roots_p ⟨idx.val, by omega⟩) ≠ 0 :=
          left_ne_zero_of_mul hsp.2.2.2.2.2.2.1.2.2.1.ne
        exact absurd (heq ▸ hs.2.2) ha_ne)
    exact lt_of_le_of_lt ha1 (lt_of_le_of_ne hs.1 hne.symm)
  have hr_strict : StrictMono r_real := by
    intro i j hij
    have h1 := (hr_spec i).2.1
    have h2 := (hr_spec j).1
    have hchain : ∀ (k : ℕ) (hik : i.val < k) (hkm : k < C.m_roots),
        (C.roots_b ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩ : ℝ) < (C.roots_a ⟨k, lt_of_lt_of_le hkm hm_le⟩ : ℝ) := by
      intro k
      induction k with
      | zero => intro hik; omega
      | succ k ihk =>
        intro hik hkm
        have hk_m : k < C.m_roots := Nat.lt_of_succ_lt hkm
        have hk_n : k < n := lt_of_lt_of_le hk_m hm_le
        have hi_n : i.val < n := lt_of_lt_of_le i.isLt hm_le
        by_cases heq : k = i.val
        · subst heq
          exact_mod_cast (hroots_spec ⟨i.val, hi_n⟩ i.isLt).1 (lt_of_lt_of_le hkm hm_le) hkm
        · have hprev := ihk (by omega) hk_m
          have hstep : (C.roots_a ⟨k, hk_n⟩ : ℝ) < (C.roots_b ⟨k, hk_n⟩ : ℝ) := by
            exact_mod_cast (hroots_spec ⟨k, hk_n⟩ hk_m).2.2.1
          have hnxt : (C.roots_b ⟨k, hk_n⟩ : ℝ) < (C.roots_a ⟨k + 1, lt_of_lt_of_le hkm hm_le⟩ : ℝ) := by
            exact_mod_cast (hroots_spec ⟨k, hk_n⟩ hk_m).1 (lt_of_lt_of_le hkm hm_le) hkm
          linarith
    exact lt_of_le_of_lt h1 ((hchain j.val hij j.isLt).trans_le h2)
  let roots : Finset ℝ := Finset.univ.image r_real
  let D := n - 1
  let σ : Fin r → Option (ℝ × ℕ) := fun j =>
    if h : C.σ_isE j = true then
      some (r_real ⟨(C.σ_rootIdx j).val, (by
        have hj' := hrows_spec j; simp [h] at hj'; exact hj'.2.1)⟩, (C.σ_order j).val)
    else none
  have hpos : ∀ q ∈ roots, 0 < q := by
    rintro q hq
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hq
    exact zero_lt_one.trans (hr_gt1 idx)
  have hZ : ∀ j : Fin r, σ j = none → ∀ v ∈ V_sub, G j ⬝ᵥ v = 0 := by
    intro j hj v hv
    have hj_false : C.σ_isE j = false := by
      by_contra hne
      have ht : C.σ_isE j = true := Bool.eq_true_of_not_eq_false hne
      simp [σ, ht] at hj
    have hrow := hrows_spec j
    rw [if_pos hj_false] at hrow
    obtain ⟨c, rfl⟩ := (hVspan v).mp hv
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hdot0 : G j ⬝ᵥ V_gens k = 0 := by
      have hk_dot := hrow ⟨C.d_A + k.val, by omega⟩ (by simp) (by simp [k.isLt])
      have h0 : ∑ i : Fin n, G j i * V_gens k i =
          ((∑ i : Fin n, certGuardRow P C.M_mat j i * C.C_bas i ⟨C.d_A + k.val, by omega⟩ : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [G]
        rw [guardRows_matHom_eq, Int.cast_mul]
        congr 1
        simp [V_gens, show C.d_A + k.val < n by omega]
      change (∑ i : Fin n, G j i * V_gens k i) = 0
      rw [h0, hk_dot, Int.cast_zero]
    rw [hdot0, mul_zero]
  have hclose : R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init s) =
      R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init 0) :=
    hOrb.2.2.2.2.2.1
  have hu_mem_M : ∀ t, u t ∈ subspaceF C.M_mat := by
    simpa only [M_hom, mat_matHom_eq] using hu_mem
  have hu_orb_M : Orbit (T_Q C.M_mat) (fun t => projF C.M_mat (fun i => (d_per t i : ℚ))) u := by
    simpa only [M_hom, mat_matHom_eq] using hu_orb
  have hv0_mem : projF C.M_mat (castOrbit C.M_mat d_per C.x_init 0) - u 0 ∈ V_sub :=
    (quotient_closes_iff C.M_mat hVF hVinv hs (castOrbit_is_orbit C.M_mat d_per C.x_init)
      hu_mem_M hu_orb_M (by simpa using hu_per 0)).mp hclose
  have hE_spec : ∀ j r₀ k_ord, σ j = some (r₀, k_ord) →
      RowSpectral (fun i => T i) d_per G g C.x_init V_gens roots D σ j := by
    intro j r₀ k_ord hσj
    have hj_true : C.σ_isE j = true := by
      by_contra hne
      have hf : C.σ_isE j = false := Bool.eq_false_of_not_eq_true hne
      simp [σ, hf] at hσj
    simp only [σ, dif_pos hj_true, Option.some.injEq, Prod.mk.injEq] at hσj
    obtain ⟨hr₀_eq, hk_eq⟩ := hσj
    have hj_row := hrows_spec j
    rw [if_neg (by simp [hj_true])] at hj_row
    obtain ⟨hn_pos, hidx_lt, hψ_m, hψr_m, hψe_m, hψ_ann, hψ_div, hcsq_pos, hsq_bez,
      hKrest, hKeq, hWin⟩ := hj_row
    let idx : Fin C.m_roots := ⟨(C.σ_rootIdx j).val, hidx_lt⟩
    subst hr₀_eq hk_eq
    have hr₀_mem : r_real idx ∈ roots := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hr₀_gt1 : 1 < r_real idx := hr_gt1 idx
    have hk_leD : (C.σ_order j).val ≤ D := by
      have := (C.σ_order j).isLt; dsimp [D]; omega
    have hD1_eq : D + 1 = n := by dsimp [D]; omega
    have hV_ann_all : ∀ k : Fin C.d_V, ∀ t : ℕ,
        G j ⬝ᵥ (T_Q C.M_mat ^ t) (Polynomial.aeval (T_Q C.M_mat) ((C.ψ j).map (algebraMap ℤ ℚ)) (V_gens k)) = 0 := by
      intro k
      refine cayley_hamilton_ann_all C.M_mat (G j) _ fun t => ?_
      have ht := hψ_ann ⟨C.d_A + k.val, by omega⟩ (by simp) (by simp [k.isLt]) t
      have hvec : V_gens k = fun i0 => (C.C_bas i0 ⟨C.d_A + k.val, by omega⟩ : ℚ) := by
        ext i0; simp [V_gens, show C.d_A + k.val < n by omega]
      rw [hvec, ← intPolyEvalMatVec_eq]
      have hpow_Q : ∀ (s0 : ℕ) (v : Fin n → ℤ),
          (T_Q C.M_mat ^ s0) (fun i0 => (v i0 : ℚ)) = fun i0 => (((C.M_mat ^ s0) *ᵥ v) i0 : ℚ) := by
        intro s0 v
        induction s0 with
        | zero => ext i0; simp
        | succ s0 ihs =>
          ext i0
          rw [pow_succ', Module.End.mul_apply, ihs, pow_succ', ← Matrix.mulVec_mulVec]
          simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [hpow_Q t.val]
      have hsum_q : G j ⬝ᵥ (fun i0 => (((C.M_mat ^ t.val) *ᵥ
          intPolyEvalMatVec C.M_mat (C.ψ j) (fun i1 => C.C_bas i1 ⟨C.d_A + k.val, by omega⟩)) i0 : ℚ)) =
          ((∑ i : Fin n, certGuardRow P C.M_mat j i * ((C.M_mat ^ t.val) *ᵥ
            intPolyEvalMatVec C.M_mat (C.ψ j) (fun i1 => C.C_bas i1 ⟨C.d_A + k.val, by omega⟩)) i : ℤ) : ℚ) := by
        rw [dotProduct, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [G]
        rw [guardRows_matHom_eq, Int.cast_mul]
      rw [hsum_q, ht, Int.cast_zero]
    have hmax_of_ann : ∀ v₀ : QVec n,
        (∀ t : ℕ, G j ⬝ᵥ (T_Q C.M_mat ^ t)
          (Polynomial.aeval (T_Q C.M_mat) ((C.ψ j).map (algebraMap ℤ ℚ)) v₀) = 0) →
        SLC.Spectral.MaxOrder (SLC.Spectral.primarySupport (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realVec fun i => (v₀ i : ℝ))) (D + 1)
          (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
            (SLC.Spectral.realRowLinear fun i => (G j i : ℝ))
            (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
              (SLC.Spectral.realVec fun i => (v₀ i : ℝ))))
          (r_real idx) (C.σ_order j).val := by
      intro v₀ hv₀_ann
      have hsp_idx := hroots_spec ⟨idx.val, lt_of_lt_of_le idx.isLt hm_le⟩ idx.isLt
      have ha1 : (1 : ℝ) ≤ (C.roots_a (C.σ_rootIdx j) : ℝ) := by
        exact_mod_cast hsp_idx.2.1
      simpa only [hT_eq] using cert_hmax_of_ann C.M_mat (G j)
        (C.ψ j) (C.ψ_rest j) (C.ψ_eq j) (C.ψ_div_quot j) (C.U_sq j) (C.V_sq j)
        (C.K_rest j) (C.K_eq j) (C.roots_p (C.σ_rootIdx j))
        (C.roots_a (C.σ_rootIdx j)) (C.roots_b (C.σ_rootIdx j))
        (C.W_Krest_int j) (C.W_Krest_ray j) (C.W_Keq_int j) (C.W_Keq_ray j)
        (r_real idx) (C.σ_order j).val (C.c_sq j) D hD1_eq hr₀_gt1 ha1
        (hr_spec idx).1 (hr_spec idx).2.1 (hr_spec idx).2.2
        hψr_m hψe_m hψ_div hcsq_pos hsq_bez hKrest hKeq v₀ hv₀_ann
    have hv0_ann : ∀ t : ℕ, G j ⬝ᵥ (T_Q C.M_mat ^ t)
        (Polynomial.aeval (T_Q C.M_mat) ((C.ψ j).map (algebraMap ℤ ℚ))
          (projF C.M_mat (castOrbit C.M_mat d_per C.x_init 0) - u 0)) = 0 := by
      obtain ⟨c, hc⟩ := (hVspan _).mp hv0_mem
      intro t
      rw [hc, map_sum, map_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, map_smul, dotProduct_smul, smul_eq_mul, hV_ann_all k t, mul_zero]
    unfold RowSpectral
    have hσ_val : σ j = some (r_real idx, (C.σ_order j).val) := by
      simp [σ, dif_pos hj_true, idx]
    rw [hσ_val]
    refine ⟨hr₀_mem, hr₀_gt1, hk_leD, ?_, fun k => ?_⟩
    · obtain ⟨e, C_e, m_e, N₀, hexp, he⟩ :=
        slack_eq_e_plus_rowExpansion P C.M_mat hs d C.x_init hu_orb_M hu_per j
      refine ⟨SLC.Spectral.primarySupport (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realVec fun i => ((projF T (castOrbit T d_per C.x_init 0) - u 0) i : ℝ)),
        SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realRowLinear fun i => (G j i : ℝ))
          (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
            (SLC.Spectral.realVec fun i => ((projF T (castOrbit T d_per C.x_init 0) - u 0) i : ℝ))),
        e, C_e, m_e, N₀, ?_, he, ?_⟩
      · intro t ht
        simpa only [hT_eq, hD1_eq] using hexp t ht
      · simpa only [hT_eq, hD1_eq] using hmax_of_ann _ hv0_ann
    · let fℂ := SLC.Spectral.realMatEnd (T.map Int.cast)
      let gℂ := SLC.Spectral.realRowLinear (fun i => (G j i : ℝ))
      let vℂ := SLC.Spectral.realVec (fun i => (V_gens k i : ℝ))
      refine ⟨SLC.Spectral.primarySupport fℂ vℂ,
        SLC.Spectral.rowCoeff fℂ gℂ (fun z => SLC.Spectral.primaryPart fℂ z vℂ),
        fun t => ?_, ?_⟩
      · have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
        have hpow : ∀ t0 : ℕ, (fℂ ^ t0) vℂ =
            fun i => (((realUpdate (fun i => T i))^[t0] (SLC.Transfer.up (V_gens k)) i : ℝ) : ℂ) := by
          intro t0
          induction t0 with
          | zero => ext i; simp [vℂ, SLC.Spectral.realVec, SLC.Transfer.up]
          | succ t0 iht =>
            ext i
            rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', iht]
            change (∑ a, ((T i a : ℝ) : ℂ) * (((realUpdate (fun i => T i))^[t0] (SLC.Transfer.up (V_gens k)) a : ℝ) : ℂ)) =
              (((∑ a, (T i a : ℝ) * (realUpdate (fun i => T i))^[t0] (SLC.Transfer.up (V_gens k)) a : ℝ) : ℂ))
            push_cast; rfl
        have hexp := SLC.Spectral.row_expansion_finite fℂ gℂ vℂ t
        rw [hfin] at hexp
        have hg_re : (gℂ ((fℂ ^ t) vℂ)).re =
            SLC.Transfer.realRows G j ((realUpdate (fun i => T i))^[t] (SLC.Transfer.up (V_gens k))) := by
          rw [hpow t]
          simp [gℂ, SLC.Spectral.realRowLinear, SLC.Transfer.realRows, SLC.Chain.row_apply, SLC.Transfer.up]
        rw [← hg_re, hexp, hD1_eq]
      · simpa only [fℂ, gℂ, vℂ, hT_eq, hD1_eq] using hmax_of_ann (V_gens k) (hV_ann_all k)
  have hE_sys : ∀ r₀ ∈ roots, System (fun i => T i) G V_gens D σ r₀ := by
    intro r₀ hr₀
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hr₀
    have hidx_lt : idx.val < C.m_roots := idx.isLt
    have hsp := hroots_spec ⟨idx.val, by omega⟩ hidx_lt
    have hd_pos : 0 < Polynomial.aeval (r_real idx) (C.roots_d_poly ⟨idx.val, by omega⟩) :=
      intervalPosOn_sound hsp.2.2.2.2.2.2.2.1 (r_real idx) (hr_spec idx).1 (hr_spec idx).2.1
    let c_sol : Fin C.d_V → ℝ := fun l =>
      Polynomial.aeval (r_real idx) (C.roots_w_poly ⟨idx.val, by omega⟩ ⟨l.val, by omega⟩) /
        Polynomial.aeval (r_real idx) (C.roots_d_poly ⟨idx.val, by omega⟩)
    let w : Fin n → ℝ := ∑ l : Fin C.d_V, c_sol l • SLC.Transfer.up (V_gens l)
    have hV_eq_Cbas : ∀ l : Fin C.d_V, V_gens l = fun i => (C.C_bas i ⟨C.d_A + l.val, by omega⟩ : ℚ) := by
      intro l; ext i; simp [V_gens, show C.d_A + l.val < n by omega]
    have hw_eq : w = ∑ l : Fin C.d_V, c_sol l • SLC.Transfer.up (fun i => (C.C_bas i ⟨C.d_A + l.val, by omega⟩ : ℚ)) := by
      dsimp only [w]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hV_eq_Cbas l]
    have hT_up : realUpdate (fun r => T r) = realUpdate (fun r => C.M_mat r) := by
      simp [hT_eq]
    refine ⟨w, ⟨c_sol, rfl⟩, ?_, fun j k_ord hσj => ?_⟩
    · ext i
      have hev := certChainMat_eval_eq C.M_mat C.C_bas C.d_A C.d_V (D + 1) (by omega) (r_real idx) c_sol i
      have hD1 : D + 1 = n := by
        have : 0 < n := lt_of_le_of_lt idx.val.zero_le (lt_of_lt_of_le idx.isLt hm_le)
        dsimp [D]; omega
      rw [hD1] at hev
      rw [hD1, hw_eq, hT_up, hev]
      have hq := hsp.2.2.2.2.2.2.2.2 i
      have hq_ev := congrArg (Polynomial.aeval (r_real idx)) hq
      rw [map_mul, (hr_spec idx).2.2, zero_mul, map_sum] at hq_ev
      have hsum_eq : ∑ l : Fin C.d_V,
          Polynomial.aeval (r_real idx) (certChainMat C.M_mat C.C_bas C.d_A n i ⟨l.val, by omega⟩) * c_sol l =
          (∑ l : Fin n, Polynomial.aeval (r_real idx) (if l.val < C.d_V then
            certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly ⟨idx.val, by omega⟩ l else 0)) /
            Polynomial.aeval (r_real idx) (C.roots_d_poly ⟨idx.val, by omega⟩) := by
        rw [Finset.sum_div]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => l.val < C.d_V)]
        have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ l.val < C.d_V),
            Polynomial.aeval (r_real idx) (if l.val < C.d_V then
              certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly ⟨idx.val, by omega⟩ l else 0) /
              Polynomial.aeval (r_real idx) (C.roots_d_poly ⟨idx.val, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [if_neg (Finset.mem_filter.mp hl).2, map_zero, zero_div]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun l _ => ⟨l.val, by omega⟩)
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun l _ => by
            rw [if_pos l.isLt, map_mul]
            dsimp only [c_sol]
            ring)
      rw [hsum_eq, ← hq_ev, zero_div]
      rfl
    · have hj_true : C.σ_isE j = true := by
        by_contra hne
        have hf : C.σ_isE j = false := Bool.eq_false_of_not_eq_true hne
        simp [σ, hf] at hσj
      simp only [σ, dif_pos hj_true, Option.some.injEq, Prod.mk.injEq] at hσj
      obtain ⟨hr_eq, hk_eq⟩ := hσj
      have hj_row := hrows_spec j
      rw [if_neg (by simp [hj_true])] at hj_row
      have hidx_eq : (⟨(C.σ_rootIdx j).val, hj_row.2.1⟩ : Fin C.m_roots) = idx :=
        hr_strict.injective hr_eq
      have hidx_fin : C.σ_rootIdx j = ⟨idx.val, by omega⟩ := by
        ext; exact_mod_cast congrArg Fin.val hidx_eq
      have hWin := hj_row.2.2.2.2.2.2.2.2.2.2.2
      rw [hidx_fin] at hWin
      have hpos_diff := intervalPosOn_sound hWin (r_real idx) (hr_spec idx).1 (hr_spec idx).2.1
      rw [map_sub, sub_pos] at hpos_diff
      have hdot_eq : SLC.Transfer.realRows G j (chain (realUpdate (fun i => T i)) (r_real idx) w k_ord) =
          (∑ l : Fin C.d_V, Polynomial.aeval (r_real idx)
            ((∑ i : Fin n, Polynomial.C (certGuardRow P C.M_mat j i) *
              certChainMat C.M_mat C.C_bas C.d_A k_ord i ⟨l.val, by omega⟩) *
              C.roots_w_poly ⟨idx.val, by omega⟩ ⟨l.val, by omega⟩)) /
            Polynomial.aeval (r_real idx) (C.roots_d_poly ⟨idx.val, by omega⟩) := by
        change ∑ i : Fin n, (G j i : ℝ) * chain (realUpdate (fun i => T i)) (r_real idx) w k_ord i = _
        have hch := certChainMat_eval_eq C.M_mat C.C_bas C.d_A C.d_V k_ord (by omega) (r_real idx) c_sol
        rw [hw_eq, hT_up]
        simp_rw [hch, Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, map_mul, map_sum]
        dsimp only [c_sol]
        rw [← mul_div_assoc]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [G]
        rw [map_mul, Polynomial.aeval_C, eq_intCast, guardRows_matHom_eq]; rfl
      have hsplit_in : (∑ l : Fin C.d_V, Polynomial.aeval (r_real idx)
            ((∑ i : Fin n, Polynomial.C (certGuardRow P C.M_mat j i) *
              certChainMat C.M_mat C.C_bas C.d_A k_ord i ⟨l.val, by omega⟩) *
              C.roots_w_poly ⟨idx.val, by omega⟩ ⟨l.val, by omega⟩)) =
          Polynomial.aeval (r_real idx) (∑ l : Fin n, if l.val < C.d_V then
            (∑ i : Fin n, Polynomial.C (certGuardRow P C.M_mat j i) *
              certChainMat C.M_mat C.C_bas C.d_A k_ord i l) *
              C.roots_w_poly ⟨idx.val, by omega⟩ l else 0) := by
        rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => l.val < C.d_V)]
        have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ l.val < C.d_V),
            Polynomial.aeval (r_real idx) (if l.val < C.d_V then
              (∑ i : Fin n, Polynomial.C (certGuardRow P C.M_mat j i) *
                certChainMat C.M_mat C.C_bas C.d_A k_ord i l) *
                C.roots_w_poly ⟨idx.val, by omega⟩ l else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [if_neg (Finset.mem_filter.mp hl).2, map_zero]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun l _ => ⟨l.val, by omega⟩)
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun l _ => by simp only [if_pos l.isLt])
      rw [hdot_eq, hsplit_in, ← hk_eq]
      exact (one_le_div hd_pos).mpr hpos_diff.le
  have hres : ∀ j : Fin r, σ j = none →
      ∀ b_phase : Fin (s * universalPeriod n),
        0 ≤ last n (phase n b_phase
          (SLC.Concise.Differences.residual (castOrbit T d_per C.x_init) (dotLin (G j)) (g j))) := by
    intro j hj b_phase
    have hj_false : C.σ_isE j = false := by
      by_contra hne
      have ht : C.σ_isE j = true := Bool.eq_true_of_not_eq_false hne
      simp [σ, ht] at hj
    simpa only [hT_eq] using hOrb.2.2.2.2.2.2 j hj_false b_phase
  have hVF' : V_sub ≤ subspaceF T := by simpa only [hT_eq] using hVF
  have hVinv' : ∀ v ∈ V_sub, T_Q T v ∈ V_sub := by simpa only [hT_eq] using hVinv
  have hclose_T : R_proj T V_sub (castOrbit T d_per C.x_init s) =
      R_proj T V_sub (castOrbit T d_per C.x_init 0) := by
    rw [hT_eq]; exact hclose
  have hpass : Labels.Passes P M_hom s d :=
    (h68.2.2.1 hVF' hVinv' V_gens hVspan C.x_init roots hpos D σ hZ hE_spec hE_sys
      hu_mem hu_orb hu_per).2 ⟨(quotient_closes_iff T hVF' hVinv' hs (castOrbit_is_orbit T d_per C.x_init)
        hu_mem hu_orb (by simpa using hu_per 0)).mp hclose_T, hres⟩
  exact Labels.run_of_eventual P M_hom hpass

/-! ### Part 3b: Completeness (`prop68Cert_complete` and `nontermination_iff_exists_prop68Cert`) -/

lemma tightWidth_le_tightWidthPoly {n r : ℕ} (P : Rows n r) :
    Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P) ≤
      tightWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length := by
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  have hn : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  have hb : Labels.inputBits P ≤ inputBitsPoly.eval L := (labels_guess_polyBounded P).1
  have hm : Labels.matrixWidth P ≤ matrixWidthPoly.eval L := (labels_guess_polyBounded P).2.1
  unfold Labels.tightWidth SLC.Branching.Short.bits SLC.Branching.Short.widths Labels.growth
    IntegerHull.Box.edgeBits IntegerHull.Box.rayExponent tightWidthPoly edgeBitsPoly rayExponentPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  dsimp only [L] at hn hb hm
  have h1 : 2 * n + Labels.inputBits P + Labels.matrixWidth P + 2 ≤
      2 * (Decision.encodePackedRows ⟨n, r, P⟩).length +
        inputBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length +
        matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length + 2 := by omega
  have h2 : (2 * n + Labels.inputBits P + Labels.matrixWidth P + 2 + 2) * (n + 1) + 1 ≤
      (2 * (Decision.encodePackedRows ⟨n, r, P⟩).length +
        inputBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length +
        matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length + 2 + 2) *
        ((Decision.encodePackedRows ⟨n, r, P⟩).length + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
  have h3 : (1 + (4 * n + 1) + (2 * n + Labels.inputBits P + Labels.matrixWidth P + 2)) * (4 * n + 1) ≤
      (1 + (4 * (Decision.encodePackedRows ⟨n, r, P⟩).length + 1) +
        (2 * (Decision.encodePackedRows ⟨n, r, P⟩).length +
          inputBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length +
          matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length + 2)) *
        (4 * (Decision.encodePackedRows ⟨n, r, P⟩).length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

lemma data_eq_lookup_of_some {n r : ℕ} (P : Rows n r) (hfunc : Labels.Functional P)
    (h : Label n r) (p : Vec n × Label n r) (hp : Labels.data P h = some p) :
    Labels.lookup P (Labels.chosen P) h = some p := by
  unfold Labels.data Labels.search at hp
  cases hrep : Labels.representative P (Labels.chosen P) (Labels.inputBits P) (Labels.matrixWidth P) h with
  | none => simp [hrep] at hp
  | some z =>
    have hs := Labels.representative_sound P (Labels.chosen P) (Labels.input_height P)
      (Labels.recover_size P _) hrep
    have hcomp := Labels.compute_eq P (Labels.chosen P) (Labels.input_height P)
      (Labels.recover_size P _) z.2
    have hlkp := Labels.lookup_correct P (Labels.chosen P) hfunc z.1 z.2 hs.1
    rw [hs.2] at hlkp
    change Labels.compute P (Labels.chosen P) (Labels.inputBits P) (Labels.matrixWidth P) z.2 =
      Labels.label P (Labels.chosen P) z.2 at hcomp
    change Option.map (fun z => (z.2 - (Labels.chosen P) z.1,
      Labels.compute P (Labels.chosen P) (Labels.inputBits P) (Labels.matrixWidth P) z.2))
      (Labels.representative P (Labels.chosen P) (Labels.inputBits P) (Labels.matrixWidth P) h) = some p at hp
    rw [hrep, Option.map_some, hcomp] at hp
    rw [← hp, hlkp]

lemma replay_data_eq_lookup {n r : ℕ} (P : Rows n r) (hfunc : Labels.Functional P)
    (a : Label n r) {s : ℕ} (hs : 0 < s) (hcyc : Labels.Cycle (Labels.data P) a s) :
    (∀ t ≤ s, Labels.replay (Labels.lookup P (Labels.chosen P)) a t =
      Labels.replay (Labels.data P) a t) ∧
    Labels.Cycle (Labels.lookup P (Labels.chosen P)) a s ∧
    modForcing (Labels.offset (Labels.lookup P (Labels.chosen P)) a) s =
      modForcing (Labels.offset (Labels.data P) a) s := by
  have hrep : ∀ t ≤ s, Labels.replay (Labels.lookup P (Labels.chosen P)) a t =
      Labels.replay (Labels.data P) a t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht_lt : t < s := by omega
      obtain ⟨p, hp⟩ := hcyc.2 t ht_lt
      have ih' := ih (Nat.le_of_lt ht_lt)
      change ((Labels.lookup P (Labels.chosen P) (Labels.replay (Labels.lookup P (Labels.chosen P)) a t)).getD
        (0, Labels.replay (Labels.lookup P (Labels.chosen P)) a t)).2 =
        ((Labels.data P (Labels.replay (Labels.data P) a t)).getD
          (0, Labels.replay (Labels.data P) a t)).2
      rw [ih', data_eq_lookup_of_some P hfunc _ p hp, hp]
  have hcyc' : Labels.Cycle (Labels.lookup P (Labels.chosen P)) a s := by
    refine ⟨(hrep s le_rfl).trans hcyc.1, fun t ht => ?_⟩
    obtain ⟨p, hp⟩ := hcyc.2 t ht
    rw [hrep t ht.le]
    exact ⟨p, data_eq_lookup_of_some P hfunc _ p hp⟩
  have hmod : modForcing (Labels.offset (Labels.lookup P (Labels.chosen P)) a) s =
      modForcing (Labels.offset (Labels.data P) a) s := by
    funext t
    have ht_lt : t % s < s := Nat.mod_lt t hs
    obtain ⟨p, hp⟩ := hcyc.2 (t % s) ht_lt
    simp only [modForcing, Labels.offset]
    rw [hrep (t % s) ht_lt.le, data_eq_lookup_of_some P hfunc _ p hp, hp]
  exact ⟨hrep, hcyc', hmod⟩

lemma coprime_of_no_common_complex_root {p q : ℤ[X]} (hp : p ≠ 0)
    (hno : ∀ μ : ℂ, Polynomial.aeval μ p = 0 → Polynomial.aeval μ q = 0 → False) :
    IsCoprime (p.map (algebraMap ℤ ℚ)) (q.map (algebraMap ℤ ℚ)) := by
  let pQ := p.map (algebraMap ℤ ℚ)
  let qQ := q.map (algebraMap ℤ ℚ)
  let g := EuclideanDomain.gcd pQ qQ
  have hpQ_ne : pQ ≠ 0 := fun h0 =>
    hp (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa [pQ] using h0))
  have hg_ne : g ≠ 0 := fun hg0 =>
    hpQ_ne ((EuclideanDomain.gcd_eq_zero_iff (a := pQ) (b := qQ)).mp hg0).1
  have hg_deg : g.natDegree = 0 := by
    by_contra hpos
    have hg_pos : 0 < (g.map (algebraMap ℚ ℂ)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℂ)]
      exact Nat.pos_of_ne_zero hpos
    have hg_deg_ne : (g.map (algebraMap ℚ ℂ)).degree ≠ 0 := fun h0 => by
      have h1 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      omega
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℚ ℂ)) hg_deg_ne
    have hμ_g : Polynomial.aeval μ g = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
    have hμ_p : Polynomial.aeval μ p = 0 := by
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left pQ qQ
      have h1 := congrArg (Polynomial.aeval μ) hr
      simp only [map_mul] at h1
      rw [show Polynomial.aeval μ (EuclideanDomain.gcd pQ qQ) = 0 from hμ_g, zero_mul] at h1
      have h1' : p.eval₂ ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) μ = 0 := by
        simpa [pQ, Polynomial.aeval_def, Polynomial.eval₂_map] using h1
      rw [Polynomial.aeval_def, ← hcomp]
      exact h1'
    have hμ_q : Polynomial.aeval μ q = 0 := by
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right pQ qQ
      have h1 := congrArg (Polynomial.aeval μ) hr
      simp only [map_mul] at h1
      rw [show Polynomial.aeval μ (EuclideanDomain.gcd pQ qQ) = 0 from hμ_g, zero_mul] at h1
      have h1' : q.eval₂ ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) μ = 0 := by
        simpa [qQ, Polynomial.aeval_def, Polynomial.eval₂_map] using h1
      rw [Polynomial.aeval_def, ← hcomp]
      exact h1'
    exact hno μ hμ_p hμ_q
  have hg_unit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [Polynomial.degree_eq_natDegree hg_ne, hg_deg]; rfl)
  exact EuclideanDomain.gcd_isUnit_iff.mp hg_unit

lemma int_dvd_of_monic_rat_dvd {f g : ℤ[X]} (hf : f.Monic)
    (hdvd : f.map (algebraMap ℤ ℚ) ∣ g.map (algebraMap ℤ ℚ)) :
    ∃ q : ℤ[X], f * q = g := by
  have hmod_map : (g %ₘ f).map (algebraMap ℤ ℚ) = (g.map (algebraMap ℤ ℚ)) %ₘ (f.map (algebraMap ℤ ℚ)) :=
    Polynomial.map_modByMonic (algebraMap ℤ ℚ) hf
  have hmod_zero : (g.map (algebraMap ℤ ℚ)) %ₘ (f.map (algebraMap ℤ ℚ)) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hf.map (algebraMap ℤ ℚ))).mpr hdvd
  rw [hmod_zero] at hmod_map
  have hmodZ : g %ₘ f = 0 :=
    Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hmod_map)
  have hdiv := Polynomial.modByMonic_add_div g f
  rw [hmodZ, zero_add] at hdiv
  exact ⟨g /ₘ f, hdiv⟩

lemma rowCoeff_eq_zero_invariant_roots {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (g_row v₀ : QVec n) {q : ℚ[X]} (hq : Irreducible q)
    (_hq_dvd : q ∣ (T.map (Int.castRingHom ℚ)).charpoly) (d : ℕ)
    {μ₁ μ₂ : ℂ} (hμ₁ : Polynomial.aeval μ₁ q = 0) (hμ₂ : Polynomial.aeval μ₂ q = 0) :
    SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
      (SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ)))
      (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
        (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) μ₁ d = 0 ↔
    SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
      (SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ)))
      (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
        (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) μ₂ d = 0 := by
  classical
  haveI : Fact (Irreducible q) := ⟨hq⟩
  let K := AdjoinRoot q
  letI : Field K := AdjoinRoot.instField
  let ξ : K := AdjoinRoot.root q
  let TQ : Matrix (Fin n) (Fin n) ℚ := T.map (Int.castRingHom ℚ)
  let χ : K[X] := TQ.charpoly.map (AdjoinRoot.of q)
  have hχ_ne : χ ≠ 0 := (TQ.charpoly_monic.map (AdjoinRoot.of q)).ne_zero
  let m : ℕ := χ.rootMultiplicity ξ
  obtain ⟨qK, hχ_eq, hnotdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ_ne ξ
  have hcopK : IsCoprime ((Polynomial.X - Polynomial.C ξ) ^ m) qK :=
    ((Polynomial.irreducible_X_sub_C ξ).coprime_iff_not_dvd.mpr hnotdvd).pow_left
  obtain ⟨uK, vK, hbezK⟩ := hcopK
  let TK : Module.End K (Fin n → K) := Matrix.toLin' (TQ.map (AdjoinRoot.of q))
  let vK_vec : Fin n → K := fun j => AdjoinRoot.of q (v₀ j)
  let gK_vec : Fin n → K := fun i => AdjoinRoot.of q (g_row i)
  let pK_vec : Fin n → K := Polynomial.aeval TK (vK * qK) vK_vec
  let α : K := ∑ i : Fin n, gK_vec i * (((TK - ξ • (1 : Module.End K (Fin n → K))) ^ d) pK_vec i)
  have h_eval : ∀ (μ : ℂ) (hμ : Polynomial.aeval μ q = 0),
      let φ : K →ₐ[ℚ] ℂ := AdjoinRoot.liftAlgHom q (Algebra.ofId ℚ ℂ) μ
        (by simpa [Polynomial.aeval_def] using hμ)
      φ α =
        SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (T.map Int.cast))
          (SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ)))
          (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (T.map Int.cast)) z
            (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) μ d := by
    intro μ hμ φ
    have hφ_of : ∀ r : ℚ, φ (AdjoinRoot.of q r) = algebraMap ℚ ℂ r :=
      fun r => AdjoinRoot.liftAlgHom_of q (Algebra.ofId ℚ ℂ) μ _ r
    have hφ_root : φ ξ = μ := AdjoinRoot.liftAlgHom_root q (Algebra.ofId ℚ ℂ) μ _
    let fℂ := SLC.Spectral.realMatEnd (T.map Int.cast)
    let gℂ := SLC.Spectral.realRowLinear (fun i => (g_row i : ℝ))
    let vℂ := SLC.Spectral.realVec (fun i => (v₀ i : ℝ))
    have hfℂ_eq : fℂ = Matrix.toLin' (TQ.map (algebraMap ℚ ℂ)) := by
      ext w i
      simp [fℂ, SLC.Spectral.realMatEnd, TQ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hφ_T : (TQ.map (AdjoinRoot.of q)).map φ.toRingHom = TQ.map (algebraMap ℚ ℂ) := by
      ext i j; simp [Matrix.map_apply, hφ_of]
    have hpow_φ : ∀ k (w : Fin n → K) (i : Fin n),
        φ ((TK ^ k) w i) = ((fℂ ^ k) (fun j => φ (w j))) i := by
      intro k w
      induction k with
      | zero => intro i; simp
      | succ k ihk =>
        intro i
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, hfℂ_eq]
        change φ (∑ j, AdjoinRoot.of q (TQ i j) * (TK ^ k) w j) =
          ∑ j, algebraMap ℚ ℂ (TQ i j) * ((fℂ ^ k) (fun b => φ (w b))) j
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hφ_of, ihk j]
    have haeval_φ : ∀ (P : K[X]) (w : Fin n → K) (i : Fin n),
        φ (Polynomial.aeval TK P w i) =
          Polynomial.aeval fℂ (P.map φ.toRingHom) (fun j => φ (w j)) i := by
      intro P w i
      have hdeg : (P.map φ.toRingHom).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self P.natDegree),
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg)]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
        Module.End.mul_apply, Module.End.one_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
        map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Polynomial.coeff_map, hpow_φ k w i]; rfl
    have hshift_φ : ∀ k (w : Fin n → K) (i : Fin n),
        φ (((TK - ξ • (1 : Module.End K (Fin n → K))) ^ k) w i) =
          ((SLC.Spectral.shift fℂ μ ^ k) (fun j => φ (w j))) i := by
      intro k w
      induction k with
      | zero => intro i; simp
      | succ k ihk =>
        intro i
        conv_lhs =>
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
        have hrhs : ((SLC.Spectral.shift fℂ μ ^ (k + 1)) (fun j => φ (w j))) i =
            (fℂ ((SLC.Spectral.shift fℂ μ ^ k) (fun j => φ (w j))) i) -
              μ * ((SLC.Spectral.shift fℂ μ ^ k) (fun j => φ (w j))) i := by
          rw [pow_succ', Module.End.mul_apply]
          rfl
        rw [hrhs]
        congr 1
        · have heq : (fun j => φ (((TK - ξ • (1 : Module.End K (Fin n → K))) ^ k) w j)) =
              (SLC.Spectral.shift fℂ μ ^ k) (fun j => φ (w j)) := funext fun j => ihk j
          have h1 := hpow_φ 1 (((TK - ξ • (1 : Module.End K (Fin n → K))) ^ k) w) i
          simpa only [pow_one, heq] using h1
        · rw [map_mul, hφ_root, ihk i]
    let pℂ_vec : Fin n → ℂ := fun j => φ (pK_vec j)
    have hpℂ_eq : pℂ_vec = Polynomial.aeval fℂ ((vK * qK).map φ.toRingHom) vℂ := by
      have hv_eq : (fun j => φ (vK_vec j)) = vℂ := by
        ext a; simp [vK_vec, vℂ, SLC.Spectral.realVec, hφ_of]
      ext j
      dsimp only [pℂ_vec, pK_vec]
      rw [haeval_φ, hv_eq]
    have hχ_C : χ.map φ.toRingHom = (TQ.map (algebraMap ℚ ℂ)).charpoly := by
      change (TQ.charpoly.map (AdjoinRoot.of q)).map φ.toRingHom = _
      rw [Polynomial.map_map]
      have hcomp : φ.toRingHom.comp (AdjoinRoot.of q) = algebraMap ℚ ℂ := by
        ext r; exact hφ_of r
      rw [hcomp, ← Matrix.charpoly_map]
    have hcharC_aeval : Polynomial.aeval fℂ (TQ.map (algebraMap ℚ ℂ)).charpoly = 0 := by
      have hch0 := Matrix.aeval_self_charpoly (TQ.map (algebraMap ℚ ℂ))
      rw [hfℂ_eq]
      have h_lin : Polynomial.aeval (Matrix.toLin' (TQ.map (algebraMap ℚ ℂ)))
          ((TQ.map (algebraMap ℚ ℂ)).charpoly) =
          Matrix.toLin' (Polynomial.aeval (TQ.map (algebraMap ℚ ℂ))
            ((TQ.map (algebraMap ℚ ℂ)).charpoly)) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul]
        congr 1
        clear hχ_eq hbezK
        induction k with
        | zero => simp only [pow_zero, Matrix.toLin'_one]; rfl
        | succ k ihk =>
          have hk' : k ∈ Finset.range ((TQ.map (algebraMap ℚ ℂ)).charpoly.natDegree + 1) :=
            Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp ‹_›))
          rw [pow_succ', pow_succ', Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ihk hk']
      rw [h_lin, hch0, map_zero]
    have hcharC_eq : (TQ.map (algebraMap ℚ ℂ)).charpoly =
        (Polynomial.X - Polynomial.C μ) ^ m * (qK.map φ.toRingHom) := by
      rw [← hχ_C, hχ_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
      change (Polynomial.X - Polynomial.C (φ ξ)) ^ m * (qK.map φ.toRingHom) = _
      rw [hφ_root]
    have hbezC : (uK.map φ.toRingHom) * (Polynomial.X - Polynomial.C μ) ^ m +
        (vK.map φ.toRingHom) * (qK.map φ.toRingHom) = 1 := by
      have h1 := congrArg (Polynomial.map φ.toRingHom) hbezK
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one] at h1
      change (uK.map φ.toRingHom) * (Polynomial.X - Polynomial.C (φ ξ)) ^ m +
        (vK.map φ.toRingHom) * (qK.map φ.toRingHom) = 1 at h1
      rwa [hφ_root] at h1
    have hpℂ_mem : pℂ_vec ∈ fℂ.maxGenEigenspace μ := by
      rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
      have hnil_m : (SLC.Spectral.shift fℂ μ ^ m) pℂ_vec = 0 := by
        rw [hpℂ_eq, show SLC.Spectral.shift fℂ μ = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], ← map_pow,
          ← Module.End.mul_apply, ← map_mul, Polynomial.map_mul,
          show (Polynomial.X - Polynomial.C μ) ^ m * ((vK.map φ.toRingHom) * (qK.map φ.toRingHom)) =
            (vK.map φ.toRingHom) * ((Polynomial.X - Polynomial.C μ) ^ m * (qK.map φ.toRingHom)) by ring,
          ← hcharC_eq, map_mul, hcharC_aeval, mul_zero, LinearMap.zero_apply]
      have hm_le_n : m ≤ Module.finrank ℂ (Fin n → ℂ) := by
        have h1 : (Polynomial.X - Polynomial.C ξ) ^ m ∣ χ := ⟨qK, hχ_eq⟩
        have h2 := Polynomial.natDegree_le_of_dvd h1 hχ_ne
        rw [(Polynomial.monic_X_sub_C ξ).natDegree_pow m, Polynomial.natDegree_X_sub_C, mul_one] at h2
        have h3 : χ.natDegree = n := by
          rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (AdjoinRoot.of q)),
            Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        rw [Module.finrank_fin_fun ℂ]; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_le_n
      rw [hk, add_comm, pow_add, Module.End.mul_apply, hnil_m, map_zero]
    let w_rest : Fin n → ℂ := Polynomial.aeval fℂ ((uK.map φ.toRingHom) * (Polynomial.X - Polynomial.C μ) ^ m) vℂ
    have hsplit : pℂ_vec + w_rest = vℂ := by
      rw [hpℂ_eq]
      dsimp only [w_rest]
      rw [add_comm, ← LinearMap.add_apply, ← map_add, Polynomial.map_mul, hbezC, map_one,
        Module.End.one_apply]
    have hqK_w : Polynomial.aeval fℂ (qK.map φ.toRingHom) w_rest = 0 := by
      dsimp only [w_rest]
      rw [← Module.End.mul_apply, ← map_mul,
        show (qK.map φ.toRingHom) * ((uK.map φ.toRingHom) * (Polynomial.X - Polynomial.C μ) ^ m) =
          (uK.map φ.toRingHom) * ((Polynomial.X - Polynomial.C μ) ^ m * (qK.map φ.toRingHom)) by ring,
        ← hcharC_eq, map_mul, hcharC_aeval, mul_zero, LinearMap.zero_apply]
    have hqK_eval : (qK.map φ.toRingHom).eval μ ≠ 0 := by
      have hev : (qK.map φ.toRingHom).eval μ = φ (qK.eval ξ) := by
        rw [← hφ_root, Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ qK (RingHom.id K) φ.toRingHom ξ).symm
      rw [hev]
      exact (map_ne_zero φ).mpr fun h0 => hnotdvd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hw_prim : SLC.Spectral.primaryPart fℂ μ w_rest = 0 := by
      have hcopC : IsCoprime ((Polynomial.X - Polynomial.C μ) ^ Module.finrank ℂ (Fin n → ℂ)) (qK.map φ.toRingHom) :=
        ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr
          (fun hdvd => hqK_eval (Polynomial.dvd_iff_isRoot.mp hdvd))).pow_left
      obtain ⟨A_p, B_p, hAB⟩ := hcopC
      have h1 := congrArg (fun g : Module.End ℂ _ => g (SLC.Spectral.primaryPart fℂ μ w_rest))
        (congrArg (Polynomial.aeval fℂ) hAB)
      rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.mul_apply, Module.End.one_apply] at h1
      have hshift_prim : Polynomial.aeval fℂ ((Polynomial.X - Polynomial.C μ) ^ Module.finrank ℂ (Fin n → ℂ))
          (SLC.Spectral.primaryPart fℂ μ w_rest) = 0 := by
        rw [map_pow, show Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) = SLC.Spectral.shift fℂ μ by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one]]
        exact SLC.Spectral.primaryPart_shift_pow fℂ μ w_rest
      have hqK_prim : Polynomial.aeval fℂ (qK.map φ.toRingHom) (SLC.Spectral.primaryPart fℂ μ w_rest) = 0 := by
        have hmem_sp : ∀ ν ∈ SLC.Spectral.primarySupport fℂ w_rest,
            Polynomial.aeval fℂ (qK.map φ.toRingHom) (SLC.Spectral.primaryPart fℂ ν w_rest) ∈
              fℂ.maxGenEigenspace ν := by
          intro ν _
          rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
          have hcomm : Commute (SLC.Spectral.shift fℂ ν ^ Module.finrank ℂ (Fin n → ℂ))
              (Polynomial.aeval fℂ (qK.map φ.toRingHom)) := by
            rw [show SLC.Spectral.shift fℂ ν = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C ν) by
              simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], ← map_pow,
              Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
          rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply,
            SLC.Spectral.primaryPart_shift_pow, map_zero]
        have hsum_q : ∑ ν ∈ SLC.Spectral.primarySupport fℂ w_rest,
            Polynomial.aeval fℂ (qK.map φ.toRingHom) (SLC.Spectral.primaryPart fℂ ν w_rest) = 0 := by
          rw [← map_sum, SLC.Spectral.sum_primaryPart fℂ w_rest, hqK_w]
        have hind := (iSupIndep_iff_finsetSum_eq_imp_eq fℂ.maxGenEigenspace).mp
          fℂ.independent_maxGenEigenspace (SLC.Spectral.primarySupport fℂ w_rest)
          (fun ν => Polynomial.aeval fℂ (qK.map φ.toRingHom) (SLC.Spectral.primaryPart fℂ ν w_rest))
          (fun _ => 0) (fun ν hν => ⟨hmem_sp ν hν, Submodule.zero_mem _⟩) (by simpa using hsum_q)
        by_cases hμs : μ ∈ SLC.Spectral.primarySupport fℂ w_rest
        · exact hind μ hμs
        · rw [SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hμs, map_zero]
      rw [hshift_prim, map_zero, zero_add, hqK_prim, map_zero] at h1
      exact h1.symm
    have hpℂ_prim : SLC.Spectral.primaryPart fℂ μ vℂ = pℂ_vec := by
      rw [← hsplit, map_add, hw_prim, add_zero]
      have hsum_p : pℂ_vec = ∑ ν ∈ ({μ} : Finset ℂ), if ν = μ then pℂ_vec else 0 := by simp
      have huniq := (SLC.Spectral.primaryPart_unique fℂ (s := {μ}) (q := fun ν => if ν = μ then pℂ_vec else 0)
        hsum_p (fun ν hν => by simp only [Finset.mem_singleton.mp hν, ↓reduceIte]; exact hpℂ_mem)).1
      simpa using (huniq μ (Finset.mem_singleton_self μ)).symm
    rw [SLC.Spectral.rowCoeff, hpℂ_prim]
    dsimp only [α]
    rw [map_sum]
    change ∑ i : Fin n, φ (gK_vec i * _) = gℂ ((SLC.Spectral.shift fℂ μ ^ d) pℂ_vec)
    simp only [gℂ, SLC.Spectral.realRowLinear, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hshift_φ d pK_vec i]
    congr 1
    dsimp only [gK_vec]
    rw [hφ_of]; simp
  let φ₁ := AdjoinRoot.liftAlgHom q (Algebra.ofId ℚ ℂ) μ₁ (by simpa [Polynomial.aeval_def] using hμ₁)
  let φ₂ := AdjoinRoot.liftAlgHom q (Algebra.ofId ℚ ℂ) μ₂ (by simpa [Polynomial.aeval_def] using hμ₂)
  rw [← h_eval μ₁ hμ₁, ← h_eval μ₂ hμ₂]
  constructor
  · intro h1
    have hα : α = 0 := (map_eq_zero_iff φ₁ φ₁.toRingHom.injective).mp h1
    rw [hα, map_zero]
  · intro h2
    have hα : α = 0 := (map_eq_zero_iff φ₂ φ₂.toRingHom.injective).mp h2
    rw [hα, map_zero]

lemma pow_monic_coeff_bound {D B : ℕ} {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree ≤ D)
    (hbd : ∀ i, (f.coeff i).natAbs ≤ 2 ^ B) (k : ℕ) :
    (f ^ k).Monic ∧ (f ^ k).natDegree ≤ k * D ∧
      ∀ i, ((f ^ k).coeff i).natAbs ≤ 2 ^ (k * (D + 1 + B)) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.monic_one, by simp, fun i => ?_⟩
    rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
  | succ k ih =>
    obtain ⟨ih_m, ih_d, ih_b⟩ := ih
    refine ⟨ih_m.mul hf, ?_, fun i => ?_⟩
    · rw [pow_succ, Polynomial.natDegree_mul ih_m.ne_zero hf.ne_zero]
      have : k * D + D = (k + 1) * D := by ring
      omega
    · rw [pow_succ, Polynomial.coeff_mul]
      refine (Int.natAbs_sum_le _ _).trans ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((f ^ k).coeff a * f.coeff b).natAbs)]
      have hsub : (Finset.range (i + 1)).filter (fun a => i - a ≤ D) ⊆
          (Finset.range (i + 1)).filter (fun a => i - a ≤ D) := Subset.rfl
      calc ∑ a ∈ Finset.range (i + 1), ((f ^ k).coeff a * f.coeff (i - a)).natAbs
          = ∑ a ∈ Finset.range (i + 1), ((f ^ k).coeff a).natAbs * (f.coeff (i - a)).natAbs := by
              refine Finset.sum_congr rfl fun a _ => Int.natAbs_mul _ _
        _ = ∑ a ∈ (Finset.range (i + 1)).filter (fun a => i - a ≤ D),
              ((f ^ k).coeff a).natAbs * (f.coeff (i - a)).natAbs := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (i + 1)) (fun a => i - a ≤ D)]
              have h0 : ∑ a ∈ (Finset.range (i + 1)).filter (fun a => ¬ (i - a ≤ D)),
                  ((f ^ k).coeff a).natAbs * (f.coeff (i - a)).natAbs = 0 := by
                refine Finset.sum_eq_zero fun a ha => ?_
                have ha' := (Finset.mem_filter.mp ha).2
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)),
                  Int.natAbs_zero, mul_zero]
              rw [h0, add_zero]
        _ ≤ ∑ _a ∈ (Finset.range (i + 1)).filter (fun a => i - a ≤ D),
              2 ^ (k * (D + 1 + B)) * 2 ^ B :=
              Finset.sum_le_sum fun a _ => Nat.mul_le_mul (ih_b a) (hbd _)
        _ ≤ (D + 1) * (2 ^ (k * (D + 1 + B)) * 2 ^ B) := by
              rw [Finset.sum_const, smul_eq_mul]
              refine Nat.mul_le_mul_right _ ?_
              have hmap : ((Finset.range (i + 1)).filter (fun a => i - a ≤ D)).image (fun a => i - a) ⊆
                  Finset.range (D + 1) := by
                intro b hb
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
                have ha' := (Finset.mem_filter.mp ha).2
                exact Finset.mem_range.mpr (by omega)
              have hinj : Set.InjOn (fun a => i - a) ((Finset.range (i + 1)).filter (fun a => i - a ≤ D)) := by
                intro a₁ ha₁ a₂ ha₂ heq
                dsimp only at heq
                have h1 := (Finset.mem_filter.mp ha₁).1
                have h2 := (Finset.mem_filter.mp ha₂).1
                rw [Finset.mem_range] at h1 h2
                omega
              rw [← Finset.card_image_of_injOn hinj]
              exact (Finset.card_le_card hmap).trans (by simp)
        _ ≤ 2 ^ (D + 1) * (2 ^ (k * (D + 1 + B)) * 2 ^ B) :=
              Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := D + 1)).le
        _ = 2 ^ ((k + 1) * (D + 1 + B)) := by
              rw [← pow_add, ← pow_add]
              congr 1; ring

lemma shift_aeval_zero_of_rowCoeff_zero {n : ℕ} (fℂ : Module.End ℂ (Fin n → ℂ))
    (gℂ : (Fin n → ℂ) →ₗ[ℂ] ℂ) {μ : ℂ} (u : Fin n → ℂ)
    (hu_nil : (SLC.Spectral.shift fℂ μ ^ n) u = 0)
    (m : ℕ) (hcoeff : ∀ d, m ≤ d → d < n → gℂ ((SLC.Spectral.shift fℂ μ ^ d) u) = 0)
    (P : ℂ[X]) (hm : (Polynomial.X - Polynomial.C μ) ^ m ∣ P) :
    gℂ (Polynomial.aeval fℂ P u) = 0 := by
  obtain ⟨Q, rfl⟩ := hm
  let R : ℂ[X] := Q.comp (Polynomial.X + Polynomial.C μ)
  have hQ_eq : Q = R.comp (Polynomial.X - Polynomial.C μ) := by
    dsimp only [R]; rw [Polynomial.comp_assoc]; simp
  have hR_sum : R = ∑ d ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff d) * Polynomial.X ^ d := by
    conv_lhs => rw [Polynomial.as_sum_range' R (R.natDegree + 1) (Nat.lt_succ_self _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hP_sum : (Polynomial.X - Polynomial.C μ) ^ m * Q =
      ∑ d ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff d) * (Polynomial.X - Polynomial.C μ) ^ (m + d) := by
    conv_lhs => rw [hQ_eq, hR_sum, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [pow_add]; ring
  rw [hP_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul, map_pow,
    show Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) = SLC.Spectral.shift fℂ μ by
      simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one]]
  by_cases hlt : m + d < n
  · rw [hcoeff (m + d) (by omega) hlt, mul_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [hk, add_comm, pow_add, Module.End.mul_apply, hu_nil, map_zero, map_zero, mul_zero]

lemma cert_aeval_vec {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (P_p : ℤ[X]) (w : QVec n) (i0 : Fin n) :
    Polynomial.aeval (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) (P_p.map (algebraMap ℤ ℂ))
        (SLC.Spectral.realVec fun a => (w a : ℝ)) i0 =
      ((Polynomial.aeval (T_Q M_mat) (P_p.map (algebraMap ℤ ℚ)) w i0 : ℚ) : ℂ) := by
  let fℂ := SLC.Spectral.realMatEnd (M_mat.map Int.cast)
  have hdeg_eq : (P_p.map (algebraMap ℤ ℂ)).natDegree = (P_p.map (algebraMap ℤ ℚ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg_eq.symm.le)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Module.End.one_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    Rat.cast_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpw : ∀ (k0 : ℕ) (j0 : Fin n),
      (fℂ ^ k0) (SLC.Spectral.realVec fun a => (w a : ℝ)) j0 =
        (((T_Q M_mat ^ k0) w j0 : ℚ) : ℂ) := by
    intro k0
    induction k0 with
    | zero => intro j0; simp [SLC.Spectral.realVec]
    | succ k0 ihk =>
      intro j0
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      have hfℂ_app : ∀ (u0 : Fin n → ℂ), fℂ u0 j0 = ∑ a, (M_mat j0 a : ℂ) * u0 a := by
        intro u0; simp [fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      have hTQ_app : ∀ (u0 : QVec n), T_Q M_mat u0 j0 = ∑ a, (M_mat j0 a : ℚ) * u0 a := by
        intro u0; simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [hfℂ_app, hTQ_app]
      simp_rw [ihk]
      push_cast; rfl
  rw [hpw k i0, Polynomial.coeff_map, Polynomial.coeff_map, eq_intCast, eq_intCast]
  simp

end Prop68Certificate

end Theorem65PSPACE

end SLC.Unconditional.VerifiersB



