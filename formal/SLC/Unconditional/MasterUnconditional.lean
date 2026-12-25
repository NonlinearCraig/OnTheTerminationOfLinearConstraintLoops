import SLC.Unconditional.PolyTimeKit
import SLC.Unconditional.MatveevUnitData
import SLC.Unconditional.TuringCostModel
import SLC.Unconditional.RegDSL
import SLC.Unconditional.CookLevinSubsetSum
import SLC.Unconditional.ArithAndCodecs
import SLC.Unconditional.UniversalHardness
import SLC.Unconditional.CompilersSubsetAndSeparations
import SLC.Unconditional.CompilersTapeAndOrbits
import SLC.Unconditional.VerifiersNPAndExpFinal4
import SLC.Unconditional.VerifiersPSPACEFinal5d
import SLC.Unconditional.P65Complete

/-!
# Unconditional Complexity and Logarithmic-Period Master Results

Assembles zero-premise theorems on the physical single-tape deterministic Turing-machine
cost model `SLC.Unconditional.Turing.turingCostModel` (and `turingDetSignCostModel` for
Theorem 52) together with Matveev linear-forms-in-logarithms unit-circle separation bounds.
-/

namespace SLC.Unconditional

open Matrix
open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.Separations
open SLC.Complexity.Thresholds
open SLC.Complexity.AffineMarkov
open SLC.Complexity.AlgebraicOrbits

/-- **Theorem 1 (Unconditional)**: complete integer `Σ⁰₂` / `Π⁰₂` classification,
effective-certificate impossibility, and single-tape Turing-machine `NP` / `coNP`
completeness of serialized nontermination and termination over `ℚ` and `ℝ`. -/
theorem theorem1_unconditional :
    (SLC.Family.SigmaComplete SLC.Coding.NT ∧
     SLC.Family.PiComplete (fun z => ¬ SLC.Coding.NT z) ∧
     (¬ SLC.Consequences.Certifiable SLC.Coding.NT) ∧
     (¬ SLC.Consequences.Certifiable fun z => ¬ SLC.Coding.NT z) ∧
     ∃ (n m : ℕ) (A : ℕ → Rows (n + 1) (m + 1)),
       SLC.Family.Specification A ∧
       (¬ SLC.Consequences.Certifiable fun p => Nontermination (A p).Step) ∧
       (¬ SLC.Consequences.Certifiable fun p => ¬ Nontermination (A p).Step)) ∧
    (NPComplete Turing.turingCostModel SLC.Master.ratNontermLang ∧
     NPComplete Turing.turingCostModel SLC.Master.realNontermLang ∧
     CoNPComplete Turing.turingCostModel SLC.Master.ratTermLang ∧
     CoNPComplete Turing.turingCostModel SLC.Master.realTermLang) :=
  CompilersA.theorem1_complete_turing
    Universal.subsetSumLang_npHard_turing
    VerifiersA.ratNontermLang_inNP
    VerifiersA.realNontermLang_inNP

/-- **Theorem 13 (Unconditional)**: `NP`-completeness of serialized nontermination over `ℚ`, `ℝ`,
and common rational grids, together with `coNP`-completeness of termination over `ℚ` and `ℝ`,
on `Turing.turingCostModel`. -/
theorem theorem13_unconditional :
    NPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermRatLang ∧
    NPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermRealLang ∧
    NPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermGridLang ∧
    CoNPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldTermRatLang ∧
    CoNPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldTermRealLang := by
  have hHard := CompilersA.theorem1_13_hard_turing Universal.subsetSumLang_npHard_turing
  have hRat : NPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermRatLang :=
    ⟨VerifiersA.fieldNontermRatLang_inNP, hHard.1⟩
  have hReal : NPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermRealLang :=
    ⟨VerifiersA.fieldNontermRealLang_inNP, hHard.2.1⟩
  have hGrid : NPComplete Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermGridLang :=
    ⟨VerifiersA.fieldNontermGridLang_inNP, hHard.2.2.1⟩
  exact ⟨hRat, hReal, hGrid,
    (coNPComplete_co_iff_npComplete Turing.turingCostModel).mpr hRat,
    (coNPComplete_co_iff_npComplete Turing.turingCostModel).mpr hReal⟩

/-- **Corollary 21, Theorem 27, and Theorem 29 (Unconditional)**:
`coNP`-completeness on `Turing.turingCostModel` of all eight serialized field finite-depth,
one-step cover, affine-DTI, and finite-runtime languages over `ℚ` and `ℝ`. -/
theorem corollary21_theorem27_29_unconditional :
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPComplete Turing.turingCostModel ratCoverLang ∧
    CoNPComplete Turing.turingCostModel realCoverLang ∧
    CoNPComplete Turing.turingCostModel ratDTILang ∧
    CoNPComplete Turing.turingCostModel realDTILang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteTimeRatLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteTimeRealLang := by
  have hD := CompilersA.depth_cover_dti_coNPHard_turing Universal.subsetSumLang_npHard_turing
  have hT := CompilersA.theorem27_time_coNPHard_turing Universal.subsetSumLang_npHard_turing
  exact ⟨⟨VerifiersA.fieldFiniteDepthRatLang_inCoNP, hD.1⟩,
    ⟨VerifiersA.fieldFiniteDepthRealLang_inCoNP, hD.2.1⟩,
    ⟨VerifiersA.ratCoverLang_inCoNP, hD.2.2.1⟩,
    ⟨VerifiersA.realCoverLang_inCoNP, hD.2.2.2.1⟩,
    ⟨VerifiersA.ratDTILang_inCoNP, hD.2.2.2.2.1⟩,
    ⟨VerifiersA.realDTILang_inCoNP, hD.2.2.2.2.2⟩,
    ⟨VerifiersA.fieldFiniteTimeRatLang_inCoNP, hT.1⟩,
    ⟨VerifiersA.fieldFiniteTimeRealLang_inCoNP, hT.2⟩⟩

/-- **Theorem 24 Quantitative Degree Bound (Unconditional)**. -/
theorem theorem24_degree_unconditional {n r : ℕ} (P : Rows n r) :
    SLC.IntegerLift.Degree24 (SLC.IntegerLift.qrows P.A) (SLC.IntegerLift.qrows P.B)
      (SLC.IntegerLift.midpointWidth n
        (max (SLC.IntegerLift.inputWidth P) (encodePackedRows ⟨n, r, P⟩).length) + 1)
      (VerifiersB.degree24_poly.eval (encodePackedRows ⟨n, r, P⟩).length) :=
  VerifiersB.degree24_unconditional P

/-- **Lemma 33 Quantitative Central-Slack and Pólya Cutoff (Unconditional)**. -/
theorem lemma33_cutoff_unconditional {n r : ℕ} (P : Rows n r) :
    let w := encodePackedRows ⟨n, r, P⟩
    let L := max (SLC.IntegerLift.inputWidth P) w.length
    let W := SLC.IntegerLift.scale n L (VerifiersB.degree24_poly.eval w.length)
    let K := 2 * W + L + 2
    (SLC.IntegerLift.scaleCheck P L W = true ↔ SLC.IntegerLift.FiniteRuntime P) ∧
    (SLC.IntegerLift.FiniteRuntime P → ∀ k, SLC.IntegerLift.Length P k →
      k < 2 ^ SLC.IntegerLift.runtimeExponent n L W) ∧
    SLC.IntegerLift.bound n (SLC.IntegerLift.inputWidth P) (2 ^ W)
        (SLC.IntegerLift.slackCap (2 ^ W) (2 ^ W) (2 ^ L)) ≤
      2 ^ (SLC.Quantitative24.theorem32Lemma33Poly VerifiersB.degree24_poly).eval w.length ∧
    SLC.IntegerLift.modulusWidth n (SLC.IntegerLift.inputWidth P) * n + K * r * (n + 1) ≤
      (SLC.Quantitative24.theorem32Lemma33Poly VerifiersB.degree24_poly).eval w.length :=
  VerifiersB.lemma33_cutoff_unconditional P

/-- **Theorem 31 (Unconditional)**: `integerFiniteDepthLang` is `coNP`-complete on
`Turing.turingCostModel`. -/
theorem theorem31_unconditional :
    CoNPComplete Turing.turingCostModel integerFiniteDepthLang :=
  ⟨VerifiersA.integerFiniteDepthLang_inCoNP,
   CompilersA.theorem31_coNPHard_turing Universal.subsetSumLang_npHard_turing⟩

/-- **Theorem 32 (Unconditional)**: `integerFiniteRuntimeLang` is `PSPACE`-complete on
`Turing.turingCostModel`, and `boundedDetFiniteRuntimeLang` is `PSPACE`-hard in fixed dimension. -/
theorem theorem32_unconditional :
    PSPACEComplete Turing.turingCostModel integerFiniteRuntimeLang ∧
    PSPACEHard Turing.turingCostModel
      (boundedDetFiniteRuntimeLang
        (Fintype.card (SLC.BoundedGraph.Tape.Col Universal.Q_U Universal.b_U))
        (Fintype.card (SLC.BoundedGraph.Tape.Row Universal.Q_U Universal.b_U))) := by
  have h32 := CompilersB.theorem32_pspaceHard_unconditional
    Universal.Q_U Universal.b_U Universal.boundedTapeRejectsLang_pspaceHard
  exact ⟨⟨VerifiersB.integerFiniteRuntimeLang_inPSPACE, h32.2⟩, h32.1⟩

/-- **Lemma 34 (Unconditional)**: single-tape Turing-machine polynomial-time pencil row-basis
and modulus factorization (`CompilersA.computes_pencilFactor`). -/
theorem lemma34_unconditional :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p CompilersA.pencilFactorWord t ∧
      (∀ {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℤ),
        ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) (Polynomial ℤ))
          (U : Matrix (Fin r) (Fin s) (Polynomial ℤ))
          (V : Matrix (Fin s) (Fin r) (Polynomial ℚ))
          (I : Fin r → Fin n),
          r ≤ s ∧ r ≤ n ∧
          SLC.PencilBasis.genericRank (SLC.PencilBasis.pencil A B) = r ∧
          E = U * SLC.PencilBasis.pencil A B ∧
          SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) = V * SLC.IntegerLift.rational E ∧
          SLC.IntegerLift.rational U * V = 1 ∧
          LinearIndependent SLC.PencilBasis.Qz (SLC.PencilBasis.generic E).row ∧
          (∀ i j, (E i j).natDegree ≤ 1) ∧
          (∀ i j, (U i j).natDegree ≤ n) ∧
          (∀ i j, (V i j).natDegree ≤ 1) ∧
          (E.submatrix id I).det ≠ 0 ∧
          0 < SLC.IntegerLift.modulus E I ∧
          SLC.IntegerLift.Correct A B (SLC.IntegerLift.P₀ U V) (SLC.IntegerLift.modulus E I)) := by
  obtain ⟨p, t, ht, hc, hval, _⟩ := CompilersA.computes_pencilFactor
  refine ⟨p, t, ht, hc, fun A B => ?_⟩
  obtain ⟨r, E, U, V, I, hrs, hrn, hgr, hE, hP, hUV, hli, hdE, hdU, hdV, hdet, hmod, hcor, _⟩ :=
    hval A B
  exact ⟨r, E, U, V, I, hrs, hrn, hgr, hE, hP, hUV, hli, hdE, hdU, hdV, hdet, hmod, hcor⟩

/-- **Theorem 39 (Unconditional)**: every difference level `diffLang i j` (`0 ≤ i < j ≤ 4`)
is `DP`-complete on `Turing.turingCostModel`. -/
theorem theorem39_unconditional :
    ∀ i j : Fin 5, i < j → DPComplete Turing.turingCostModel (diffLang i j) := by
  have hHard := CompilersA.theorem39_all_pairs_dpHard_turing
    Universal.subsetSumLang_npHard_turing Universal.subsetSumNoLang_coNPHard_turing
  exact fun i j hij => ⟨VerifiersA.diffLang_inDP_all i j, hHard i j hij⟩

/-- **Corollary 41 (Unconditional)**: termination-promise `coNP`-hardness and `coNP`-completeness
across `ℚ`, `ℝ`, and `ℤ` on `Turing.turingCostModel`. -/
theorem corollary41_unconditional :
    (∀ x : Word, CompilersA.compileSSPromiseOutWord x ∈
      promise41Set ∪ {encLoopPacked trivialC1Loop}) ∧
    (∀ I : SLC.SubsetRows.FiniteInstance,
      CompilersA.compileSSPromiseOutWord (SLC.Master.encodeSSInstance I) ∈ promise41Set) ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPHard Turing.turingCostModel integerFiniteDepthLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPComplete Turing.turingCostModel integerFiniteDepthLang :=
  CompilersA.corollary41_coNPHard_and_complete_turing
    Universal.subsetSumLang_npHard_turing
    VerifiersA.fieldFiniteDepthRatLang_inCoNP
    VerifiersA.integerFiniteDepthLang_inCoNP

/-- **Proposition 43 (Unconditional)**: single-tape Turing-machine polynomial-time isolation
transformation (`CompilersA.computes_isolationTransform`). -/
theorem proposition43_unconditional (bounded : Bool) :
    ∃ (g : Word → Word) (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p g t ∧
      (∀ {d r : ℕ} (P : Rows d r),
        g (encodePackedRows ⟨d, r, P⟩) =
          encodePackedRows ⟨d + 4, r + 14, SLC.Isolation.transform P bounded⟩) ∧
      (∀ w : Word, (¬ ∃ (d r : ℕ) (P : Rows d r), w = encodePackedRows ⟨d, r, P⟩) →
        g w = []) ∧
      (∀ {d r : ℕ} (P : Rows d r),
        (g (encodePackedRows ⟨d, r, P⟩)).length ≤
          prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length) := by
  obtain ⟨p, t, ht, hc, hv, hb, hl⟩ := CompilersA.computes_isolationTransform bounded
  exact ⟨_, p, t, ht, hc, hv, hb, hl⟩

/-- **Corollary 44 (Unconditional)**: `PSPACE`-completeness on `Turing.turingCostModel` of
bounded termination without a finite-depth ranking, including in fixed dimension for bounded
deterministic transition polyhedra. -/
theorem corollary44_unconditional :
    PSPACEComplete Turing.turingCostModel boundedTermNoDepthLang ∧
    PSPACEComplete Turing.turingCostModel
      (boundedDetTermNoDepthLang
        (Fintype.card (SLC.BoundedGraph.Tape.Col Universal.Q_U Universal.b_U) + 4)
        (Fintype.card (SLC.BoundedGraph.Tape.Row Universal.Q_U Universal.b_U) + 14)) := by
  have h44 := CompilersB.corollary44_pspaceHard_unconditional
    Universal.Q_U Universal.b_U Universal.boundedTapeRejectsLang_pspaceHard
  exact ⟨⟨VerifiersB.boundedTermNoDepthLang_inPSPACE, h44.2⟩,
    ⟨VerifiersB.boundedDetTermNoDepthLang_inPSPACE _ _, h44.1⟩⟩

/-- **Theorem 45 and Lemma 46 (Unconditional)**: `EXPTIME`-completeness on
`Turing.turingCostModel` of binary runtime and depth thresholds over `ℚ` and `ℝ` and binary
integer depth thresholds (in both `Master` and `Thresholds` encodings), together with
`EXPTIME`-hardness on the 9-variable runtime and 10-variable depth `{k, k + 1}` promise
sublanguages. -/
theorem theorem45_46_unconditional :
    EXPTIMEComplete Turing.turingCostModel SLC.Master.intDepthLeLang ∧
    EXPTIMEComplete Turing.turingCostModel SLC.Master.ratDepthLeLang ∧
    EXPTIMEComplete Turing.turingCostModel SLC.Master.realDepthLeLang ∧
    EXPTIMEComplete Turing.turingCostModel SLC.Master.ratTimeLeLang ∧
    EXPTIMEComplete Turing.turingCostModel SLC.Master.realTimeLeLang ∧
    EXPTIMEComplete Turing.turingCostModel fieldRuntimeThresholdRatLang ∧
    EXPTIMEComplete Turing.turingCostModel fieldRuntimeThresholdRealLang ∧
    EXPTIMEComplete Turing.turingCostModel fieldDepthThresholdRatLang ∧
    EXPTIMEComplete Turing.turingCostModel fieldDepthThresholdRealLang ∧
    EXPTIMEComplete Turing.turingCostModel integerDepthThresholdLang ∧
    EXPTIMEHard Turing.turingCostModel fieldRuntimePromise9RatLang ∧
    EXPTIMEHard Turing.turingCostModel fieldRuntimePromise9RealLang ∧
    EXPTIMEHard Turing.turingCostModel fieldDepthPromise10RatLang ∧
    EXPTIMEHard Turing.turingCostModel fieldDepthPromise10RealLang ∧
    EXPTIMEHard Turing.turingCostModel integerDepthPromise10Lang := by
  obtain ⟨_, _, _, _, _, _, hM⟩ := CompilersB.theorem45_master_exptimeHard_unconditional
    Universal.blank_U Universal.pm_U Universal.out_U Universal.emittedThresholdLang_exptimeHard
  have hT := CompilersB.theorem45_thresholds_exptimeHard_unconditional
    Universal.blank_U Universal.pm_U Universal.out_U Universal.emittedHorizonLang_exptimeHard
  exact ⟨⟨VerifiersA.intDepthLeLang_inEXPTIME, hM.1⟩,
    ⟨VerifiersA.ratDepthLeLang_inEXPTIME, hM.2.1⟩,
    ⟨VerifiersA.realDepthLeLang_inEXPTIME, hM.2.2.1⟩,
    ⟨VerifiersA.ratTimeLeLang_inEXPTIME, hM.2.2.2.1⟩,
    ⟨VerifiersA.realTimeLeLang_inEXPTIME, hM.2.2.2.2⟩,
    ⟨VerifiersA.fieldRuntimeThresholdRatLang_inEXPTIME, hT.2.2.1⟩,
    ⟨VerifiersA.fieldRuntimeThresholdRealLang_inEXPTIME, hT.2.2.2.1⟩,
    ⟨VerifiersA.fieldDepthThresholdRatLang_inEXPTIME, hT.2.2.2.2.2.2.2.1⟩,
    ⟨VerifiersA.fieldDepthThresholdRealLang_inEXPTIME, hT.2.2.2.2.2.2.2.2.1⟩,
    ⟨VerifiersA.integerDepthThresholdLang_inEXPTIME, hT.2.2.2.2.2.2.2.2.2⟩,
    hT.1, hT.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩

/-- **Theorem 48 (Unconditional)**: `coNEXPTIME`-completeness on `Turing.turingCostModel` of
integer binary runtime thresholds (`Master.intTimeLeLang` and `integerRuntimeThresholdLang`),
`coNEXPTIME`-hardness on the 1-component `{k, k + 1}` promise and exact-runtime languages,
and `NEXPTIME ∧ coNEXPTIME` decomposition of `integerExactRuntimeLang`. -/
theorem theorem48_unconditional :
    CoNEXPTIMEComplete Turing.turingCostModel SLC.Master.intTimeLeLang ∧
    CoNEXPTIMEComplete Turing.turingCostModel integerRuntimeThresholdLang ∧
    CoNEXPTIMEHard Turing.turingCostModel integerRuntimePromise1Lang ∧
    CoNEXPTIMEHard Turing.turingCostModel integerExactRuntimeLang ∧
    (∃ L₁ L₂ : Lang,
      InNEXPTIME Turing.turingCostModel L₁ ∧
      InCoNEXPTIME Turing.turingCostModel L₂ ∧
      ∀ w : Word, integerExactRuntimeLang w ↔ L₁ w ∧ L₂ w) := by
  have hM := CompilersB.theorem48_master_coNEXPTIMEHard_unconditional
    Universal.b_tile Universal.tiledLang_nexptimeHard
  have hT := CompilersB.theorem48_thresholds_coNEXPTIMEHard_unconditional
    Universal.squareTilingLang_nexptimeHard
  exact ⟨⟨VerifiersA.intTimeLeLang_inCoNEXPTIME, hM⟩,
    ⟨VerifiersA.integerRuntimeThresholdLang_inCoNEXPTIME, hT.2.1⟩,
    hT.1, hT.2.2,
    VerifiersA.integerExactRuntimeLang_inNEXPTIME_inter_CoNEXPTIME⟩

/-- **Corollary 49 (Unconditional)**: `PSPACE`-completeness on `Turing.turingCostModel` of
bounded-polyhedron integer binary runtime thresholds, including in fixed dimension for bounded
deterministic transition polyhedra. -/
theorem corollary49_unconditional :
    PSPACEComplete Turing.turingCostModel boundedIntegerRuntimeThresholdLang ∧
    PSPACEComplete Turing.turingCostModel
      (boundedDetRuntimeThresholdLang
        (Fintype.card (SLC.BoundedGraph.Tape.Col Universal.Q_U Universal.b_U))
        (Fintype.card (SLC.BoundedGraph.Tape.Row Universal.Q_U Universal.b_U))) := by
  have h49 := CompilersB.corollary49_bounded_pspaceHard_unconditional
    Universal.Q_U Universal.b_U Universal.boundedTapeRejectsLang_pspaceHard
  exact ⟨⟨VerifiersB.boundedIntegerRuntimeThresholdLang_inPSPACE, h49.2.1⟩,
    ⟨VerifiersB.boundedDetRuntimeThresholdLang_inPSPACE _ _, h49.1⟩⟩

/-- **Theorem 17 Complete 12-Cell Classification Table (Unconditional on `Turing.turingCostModel`)**:
all 12 cells (6 decision problems × integers vs. fields `ℚ`/`ℝ`) verified with zero conditional
premises. -/
theorem theorem17_unconditional : SLC.Master.Theorem17Classification Turing.turingCostModel where
  row1_integer := ⟨SLC.theorem1_integer.2, SLC.theorem9⟩
  row1_fields := ⟨theorem1_unconditional.2.2.2.1, theorem1_unconditional.2.2.2.2⟩
  row2_integer := SLC.corollary16
  row2_fields :=
    let hDP := CompilersA.theorem17_row2_fields_dpHard_turing
      Universal.subsetSumLang_npHard_turing Universal.subsetSumNoLang_coNPHard_turing
    ⟨⟨VerifiersA.ratTermInfDepthLang_inDP, hDP.1⟩,
     ⟨VerifiersA.realTermInfDepthLang_inDP, hDP.2⟩⟩
  row3_integer := theorem31_unconditional
  row3_fields :=
    ⟨corollary21_theorem27_29_unconditional.1,
     corollary21_theorem27_29_unconditional.2.1⟩
  row4_integer :=
    ⟨theorem32_unconditional.1, _, _, theorem32_unconditional.2⟩
  row4_fields :=
    ⟨corollary21_theorem27_29_unconditional.2.2.2.2.2.2.1,
     corollary21_theorem27_29_unconditional.2.2.2.2.2.2.2⟩
  row5_integer := theorem45_46_unconditional.1
  row5_fields :=
    ⟨theorem45_46_unconditional.2.1,
     theorem45_46_unconditional.2.2.1⟩
  row6_integer := theorem48_unconditional.1
  row6_fields :=
    ⟨theorem45_46_unconditional.2.2.2.1,
     theorem45_46_unconditional.2.2.2.2.1⟩

/-- **Theorem 50 (Unconditional)**: two-way polynomial reductions on `Turing.turingCostModel`
between deterministic affine runtime thresholds, depth thresholds, and bounded substochastic
loops over `ℚ` and `ℝ`. -/
theorem theorem50_unconditional :
    PolyReducible Turing.turingCostModel affineDepthRatLang affineTimeRatLang ∧
    PolyReducible Turing.turingCostModel affineTimeRatLang affineDepthRatLang ∧
    PolyReducible Turing.turingCostModel affineDepthRealLang affineTimeRealLang ∧
    PolyReducible Turing.turingCostModel affineTimeRealLang affineDepthRealLang ∧
    PolyReducible Turing.turingCostModel affineDepthRatLang affineBoundedSubstochasticLang ∧
    PolyReducible Turing.turingCostModel affineDepthRealLang affineBoundedSubstochasticLang :=
  CompilersB.theorem50_unconditional

/-- **Theorem 51 (Unconditional)**: two-way polynomial reductions on `Turing.turingCostModel`
between deterministic affine thresholds and finite Markov orbit hitting over `ℚ` and `ℝ`. -/
theorem theorem51_unconditional :
    PolyReducible Turing.turingCostModel affineTimeRatLang markovHitRatLang ∧
    PolyReducible Turing.turingCostModel affineDepthRatLang markovHitRatLang ∧
    PolyReducible Turing.turingCostModel affineTimeRealLang markovHitRealLang ∧
    PolyReducible Turing.turingCostModel affineDepthRealLang markovHitRealLang ∧
    PolyReducible Turing.turingCostModel markovHitRatLang affineTimeRatLang ∧
    PolyReducible Turing.turingCostModel markovHitRatLang affineDepthRatLang ∧
    PolyReducible Turing.turingCostModel markovHitRealLang affineTimeRealLang ∧
    PolyReducible Turing.turingCostModel markovHitRealLang affineDepthRealLang :=
  CompilersB.theorem51_unconditional

/-- **Theorem 52 (Unconditional in `NP^{DetSign}` on `turingDetSignCostModel`)**:
deterministic affine runtime and depth thresholds over `ℚ` and `ℝ` belong to `InNP` relative
to the concrete single-tape Turing determinant-sign oracle model `turingDetSignCostModel`. -/
theorem theorem52_unconditional :
    InNP CompilersB.turingDetSignCostModel affineTimeRatLang ∧
    InNP CompilersB.turingDetSignCostModel affineTimeRealLang ∧
    InNP CompilersB.turingDetSignCostModel affineDepthRatLang ∧
    InNP CompilersB.turingDetSignCostModel affineDepthRealLang :=
  CompilersB.theorem52_unconditional

/-- **Lemma 53 (Unconditional)**: polynomial reductions on `Turing.turingCostModel` from
prescribed-time matrix-power equations (`PinTime`) to deterministic affine runtime and depth
thresholds over `ℚ` and `ℝ`. -/
theorem lemma53_unconditional :
    PolyReducible Turing.turingCostModel (co pinTimeFeasibleRatLang) affineTimeRatLang ∧
    PolyReducible Turing.turingCostModel (co pinTimeFeasibleRealLang) affineTimeRealLang ∧
    PolyReducible Turing.turingCostModel (co pinTimeFeasibleRatLang) affineDepthRatLang ∧
    PolyReducible Turing.turingCostModel (co pinTimeFeasibleRealLang) affineDepthRealLang ∧
    PolyReducible Turing.turingCostModel pinTimeFeasibleRatLang (co affineTimeRatLang) ∧
    PolyReducible Turing.turingCostModel pinTimeFeasibleRealLang (co affineTimeRealLang) :=
  CompilersB.lemma53_unconditional

/-- **Theorem 54 (Unconditional)**: polynomial reductions on `Turing.turingCostModel` from
`< 0` and `≤ 0` signed square-root comparisons to deterministic affine runtime and depth
thresholds over `ℚ` and `ℝ`. -/
theorem theorem54_unconditional :
    PolyReducible Turing.turingCostModel sqrtSumNonposLang (affineTimeLang ℚ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNonposLang (affineTimeLang ℝ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNonposLang (affineDepthLang ℚ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNonposLang (affineDepthLang ℝ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNegLang (affineTimeLang ℚ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNegLang (affineTimeLang ℝ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNegLang (affineDepthLang ℚ) ∧
    PolyReducible Turing.turingCostModel sqrtSumNegLang (affineDepthLang ℝ) := by
  have h := CompilersB.theorem54_unconditional
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- **Proposition 55 (Unconditional)**: `NP`-hardness and `coNP`-hardness on
`Turing.turingCostModel` of permutation-matrix and roots-of-unity Jordan-block deterministic
affine runtime and depth thresholds over `ℚ` and `ℝ`. -/
theorem proposition55_unconditional :
    NPHard Turing.turingCostModel (permAffineTimeLang ℚ) ∧
    NPHard Turing.turingCostModel (permAffineTimeLang ℝ) ∧
    NPHard Turing.turingCostModel (jordanAffineDepthLang ℚ) ∧
    NPHard Turing.turingCostModel (jordanAffineDepthLang ℝ) ∧
    NPHard Turing.turingCostModel (affineTimeLang ℚ) ∧
    NPHard Turing.turingCostModel (affineTimeLang ℝ) ∧
    NPHard Turing.turingCostModel (affineDepthLang ℚ) ∧
    NPHard Turing.turingCostModel (affineDepthLang ℝ) ∧
    CoNPHard Turing.turingCostModel (permAffinePathLang ℚ) ∧
    CoNPHard Turing.turingCostModel (permAffinePathLang ℝ) ∧
    CoNPHard Turing.turingCostModel (co (permAffineTimeLang ℚ)) ∧
    CoNPHard Turing.turingCostModel (co (permAffineTimeLang ℝ)) ∧
    CoNPHard Turing.turingCostModel (jordanAffineNotDepthLang ℚ) ∧
    CoNPHard Turing.turingCostModel (jordanAffineNotDepthLang ℝ) ∧
    CoNPHard Turing.turingCostModel (co (jordanAffineDepthLang ℚ)) ∧
    CoNPHard Turing.turingCostModel (co (jordanAffineDepthLang ℝ)) := by
  rcases CompilersB.prop55_unconditional with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- **Corollary 64 (Unconditional)**: reverse polynomial reduction from `co positivityLang`
to single-start ranked termination across `ℤ`, `ℚ`, and `ℝ` on `Turing.turingCostModel`,
paired with the polynomial-time forward Positivity query compiler. -/
theorem corollary64_unconditional :
    (PolyReducible Turing.turingCostModel (co positivityLang) singleOrbitRankedIntLang ∧
     PolyReducible Turing.turingCostModel (co positivityLang) singleOrbitRankedRatLang ∧
     PolyReducible Turing.turingCostModel (co positivityLang) singleOrbitRankedRealLang) ∧
    (∃ (g : Word → Word) (p : Turing.TMProgram) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p g t ∧
      (∀ {n m : ℕ} (P : SLC.SingleOrbit.Integral n m) (x : Vec n),
        g (encodeSingleOrbit ⟨n, m, P, x⟩) =
          encodePositivityQuery ⟨(m + 1) * (n + 1),
            SLC.SingleOrbit.query P.loop (SLC.Reachable.liftZ x)⟩)) := by
  obtain ⟨p, t, ht, hc, hspec⟩ := CompilersB.corollary64_forward_query_unconditional
  exact ⟨CompilersB.corollary64_reverse_unconditional, ⟨_, p, t, ht, hc, hspec⟩⟩

/-- **Proposition 68 & Theorem 65 Polynomial-Bit Sturm/Matveev Certificate Equivalence
(Unconditional)**: under the single-successor functional and bounded-deviation promises,
integer nontermination is equivalent to existence of a polynomially bit-bounded rational
Sturm/Matveev certificate `Prop68Cert n r` (discharging `UnitData` unconditionally). -/
theorem prop68_cert_iff_unconditional {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r)
    (hfunc : SLC.Labels.Functional P) (hdev : ∃ M : Vec n →+ Vec n, SLC.Labels.RealDeviation P M) :
    Nontermination P.Step ↔
      ∃ C : VerifiersB.Prop68Cert n r,
        C.Bounded P ∧ C.AlgValid P ∧ C.TightValid P ∧ C.OrbitValid P :=
  VerifiersB.nontermination_iff_exists_prop68Cert hn_pos P hfunc hdev

/-- **Theorem 65 One-Successor `PSPACE`-Hardness (Unconditional on `Turing.turingCostModel`)**:
both the fixed-dimension, fixed-matrix language `fixedMatrixOneSuccessorTermLang` and the
general serialized language `oneSuccessorTermLang` are `PSPACE`-hard on single-tape Turing
machines. -/
theorem theorem65_one_successor_pspaceHard_unconditional :
    PSPACEHard Turing.turingCostModel
      (SLC.Concise.BranchingComplete.fixedMatrixOneSuccessorTermLang
        (t := SLC.Concise.BranchingComplete.commonT Universal.Q_U Universal.b_U)
        (SLC.Concise.BranchingComplete.commonM Universal.Q_U Universal.b_U)) ∧
    PSPACEHard Turing.turingCostModel SLC.Concise.BranchingComplete.oneSuccessorTermLang := by
  obtain ⟨p_c, t_c, ht_c, hc_c⟩ := CompilersB.computes_compileCommonOne65 Universal.Q_U Universal.b_U
  exact SLC.Concise.BranchingComplete.theorem65_one_successor_pspaceHard
    Turing.turingCostModel Universal.Q_U Universal.b_U
    Universal.boundedTapeRejectsLang_pspaceHard
    (CompilersB.compileCommonOne65 Universal.Q_U Universal.b_U) p_c t_c ht_c hc_c
    (fun s TM init => CompilersB.compileCommonOne65_valid TM init)
    (CompilersB.compileCommonOne65_bad Universal.Q_U Universal.b_U)

/-- **Theorem 65 One-Successor `InPSPACE` (Unconditional on `Turing.turingCostModel`)**. -/
theorem oneSuccessorTermLang_inPSPACE_unconditional :
    InPSPACE Turing.turingCostModel SLC.Concise.BranchingComplete.oneSuccessorTermLang :=
  VerifiersB.oneSuccessorTermLang_inPSPACE

/-- **Theorem 65 One-Successor `PSPACE`-Completeness (Unconditional on `Turing.turingCostModel`)**. -/
theorem oneSuccessorTermLang_pspaceComplete_unconditional :
    PSPACEComplete Turing.turingCostModel SLC.Concise.BranchingComplete.oneSuccessorTermLang :=
  ⟨oneSuccessorTermLang_inPSPACE_unconditional,
   theorem65_one_successor_pspaceHard_unconditional.2⟩

/-- **Theorem 65 Fixed-Matrix One-Successor `PSPACE`-Completeness
(Unconditional on `Turing.turingCostModel`)**. -/
theorem fixedMatrixOneSuccessorTermLang_pspaceComplete_unconditional :
    PSPACEComplete Turing.turingCostModel
      (SLC.Concise.BranchingComplete.fixedMatrixOneSuccessorTermLang
        (t := SLC.Concise.BranchingComplete.commonT Universal.Q_U Universal.b_U)
        (SLC.Concise.BranchingComplete.commonM Universal.Q_U Universal.b_U)) :=
  ⟨VerifiersB.fixedMatrixOneSuccessorTermLang_inPSPACE _,
   theorem65_one_successor_pspaceHard_unconditional.1⟩

/-- **Unified Master Theorem 65 (Unconditional on `Turing.turingCostModel`)**:
zero-premise instantiation of `SLC.Concise.BranchingComplete.theorem65_complete` at
`(Universal.Q_U, Universal.b_U)` on single-tape deterministic Turing machines. -/
theorem theorem65_unconditional :
    let n := SLC.Concise.BranchingComplete.commonN Universal.Q_U Universal.b_U
    let r := SLC.Concise.BranchingComplete.commonR Universal.Q_U Universal.b_U
    let t := SLC.Concise.BranchingComplete.commonT Universal.Q_U Universal.b_U
    let M := SLC.Concise.BranchingComplete.commonM Universal.Q_U Universal.b_U
    let P : ℕ → Rows n r := SLC.Concise.BranchingComplete.commonTwoFamily Universal.Q_U Universal.b_U
    let i := SLC.Concise.BranchingComplete.commonTwoBit Universal.Q_U Universal.b_U
    SLC.Coding.Pi2 (fun z => ¬ SLC.Coding.NT z) ∧
    SLC.Source.Sigma2 SLC.Coding.NT ∧
    SLC.CommonMatrix.Two M P i ∧
    (∀ p, SLC.Branching.Successors.check (P p) 3 = false ∧ SLC.Branching.Endpoints (P p) i) ∧
    (∀ {α : Type} [Primcodable α] {A : α → Prop}, SLC.Coding.Pi2 A →
      ∃ f : α → SLC.Coding.Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, SLC.CommonMatrix.Promised (f x) ∧ (A x ↔ ¬ SLC.Coding.NT (f x))) ∧
    (∀ {α : Type} [Primcodable α] {A : α → Prop}, SLC.Source.Sigma2 A →
      ∃ f : α → SLC.Coding.Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, SLC.CommonMatrix.Promised (f x) ∧ (A x ↔ SLC.Coding.NT (f x))) ∧
    (∀ {s : ℕ} (TM : SLC.BoundedGraph.Tape.Machine Universal.Q_U Universal.b_U)
      (init : SLC.BoundedGraph.Tape.Config Universal.Q_U Universal.b_U s),
      let R := SLC.Concise.BranchingComplete.commonOneCompile TM init
      SLC.CommonMatrix.One M R
        (SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next TM) (SLC.BoundedGraph.Tape.End TM) init) ∧
      SLC.Branching.Successors.check R 2 = false ∧
      (∃ C : ℝ, 0 ≤ C ∧ SLC.Bit.CloseTo M C (SLC.Isolation.FE R)) ∧
      SLC.Isolation.Height R (4 * SLC.BoundedGraph.Tape.relax Universal.Q_U Universal.b_U s) ∧
      4 * SLC.BoundedGraph.Tape.relax Universal.Q_U Universal.b_U s <
        (2 : ℤ) ^ SLC.BoundedGraph.Tape.coeffBits Universal.Q_U Universal.b_U s ∧
      (¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next TM) (SLC.BoundedGraph.Tape.End TM) init ↔
        ¬ Nontermination R.Step) ∧
      (¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next TM) (SLC.BoundedGraph.Tape.End TM) init ↔
        ¬ SLC.Coding.NT R.toInput) ∧
      (encodePackedRows ⟨n, t, R⟩).length ≤
        (t * (12 * n + 4) * (2 * Universal.Q_U + Universal.b_U + 4) * 2 + 4) *
          (encodeTapeInstance ⟨s, TM, init⟩).length +
        packedRowsSizePoly.eval
          (max n t + (8 * (Universal.b_U + 1) ^ 2 + (2 * Universal.Q_U + Universal.b_U + 4) * 4 + 1))) ∧
    PSPACEHard Turing.turingCostModel
      (SLC.Concise.BranchingComplete.fixedMatrixOneSuccessorTermLang (t := t) M) ∧
    PSPACEHard Turing.turingCostModel SLC.Concise.BranchingComplete.oneSuccessorTermLang ∧
    PSPACEComplete Turing.turingCostModel SLC.Concise.BranchingComplete.oneSuccessorTermLang ∧
    (∀ {n' r' : ℕ} (P' : Rows n' r'),
      SLC.Branching.Successors.check P' 2 = false →
      (∃ M', SLC.Labels.RealDeviation P' M') →
      (Nontermination P'.Step ↔ ∃ a s,
        SLC.Labels.check (2 ^ SLC.Labels.boxWidth P') (SLC.Labels.data P') a s = true ∧
        SLC.Labels.Passes P' (SLC.Labels.chosen P') s (SLC.Labels.offset (SLC.Labels.data P') a)) ∧
      (∀ {a s}, SLC.Labels.check (2 ^ SLC.Labels.boxWidth P') (SLC.Labels.data P') a s = true →
        let L := (encodePackedRows ⟨n', r', P'⟩).length
        SLC.Labels.labelBits a ≤ n' * (r' * (SLC.Labels.boxWidth P' + 1)) ∧
        SLC.Labels.labelBits a ≤ SLC.Concise.BranchingComplete.labelGuessPoly.eval L ∧
        0 < s ∧ s ≤ 2 ^ ((SLC.Labels.boxWidth P' + 2) * r' * n') ∧
        (encodeNat s).length ≤ SLC.Concise.BranchingComplete.periodBitsPoly.eval L)) := by
  obtain ⟨p_c, t_c, ht_c, hc_c⟩ := CompilersB.computes_compileCommonOne65 Universal.Q_U Universal.b_U
  obtain ⟨p_s, s_s, hs_s, hdec_s⟩ := VerifiersB.oneSuccessorTermLang_inPSPACE
  exact SLC.Concise.BranchingComplete.theorem65_complete
    Turing.turingCostModel Universal.Q_U Universal.b_U
    Universal.boundedTapeRejectsLang_pspaceHard
    (CompilersB.compileCommonOne65 Universal.Q_U Universal.b_U) p_c t_c ht_c hc_c
    (fun s TM init => CompilersB.compileCommonOne65_valid TM init)
    (CompilersB.compileCommonOne65_bad Universal.Q_U Universal.b_U)
    p_s s_s hs_s hdec_s

/-- **Lemma 70 (Unconditional)**: single-tape Turing-machine polynomial-time recurrence
projection and multiplier construction (`CompilersA.computes_recurrenceProjection`). -/
theorem lemma70_unconditional :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p CompilersA.recurrenceProjectionWord t ∧
      (∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ),
        let P := SLC.PencilBasis.pencil A B
        let r := SLC.RecurrenceProjection.order P
        ∃ (J : Fin r → Fin m) (I : Fin r → Fin n)
          (R : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (k_R : ℤ)
          (N_R : Matrix (Fin n) (Fin n) (Polynomial ℤ))
          (Z : Matrix (Fin n) (Fin m) (Polynomial ℚ)) (k_Z : ℤ)
          (N_Z : Matrix (Fin n) (Fin m) (Polynomial ℤ)),
          r ≤ m ∧ r ≤ n ∧
          SLC.RecurrenceProjection.Projects P R Z (P.submatrix J I).det ∧
          (P.submatrix J I).det ≠ 0 ∧
          0 < k_R ∧
          SLC.IntegerLift.rational N_R = Polynomial.C (k_R : ℚ) • R ∧
          (∀ i j, (R i j).natDegree ≤ m + 1) ∧
          (∀ i j, (N_R i j).natDegree ≤ m + 1) ∧
          0 < k_Z ∧
          SLC.IntegerLift.rational N_Z = Polynomial.C (k_Z : ℚ) • Z ∧
          (∀ i j, (Z i j).natDegree ≤ m + 2 * r) ∧
          (∀ i j, (N_Z i j).natDegree ≤ m + 2 * r)) := by
  obtain ⟨p, t, ht, hc, hval, _⟩ := CompilersA.computes_recurrenceProjection
  refine ⟨p, t, ht, hc, fun A B => ?_⟩
  obtain ⟨J, I, R, k_R, N_R, Z, k_Z, N_Z, hrm, hrn, hproj, hdet, hkR, hNR, hdR, hdNR,
    hkZ, hNZ, hdZ, hdNZ, _⟩ := hval A B
  exact ⟨J, I, R, k_R, N_R, Z, k_Z, N_Z, hrm, hrn, hproj, hdet, hkR, hNR, hdR, hdNR,
    hkZ, hNZ, hdZ, hdNZ⟩

/-- **Lemma 74 Logarithmic-Period Height Bound (Unconditional via Matveev's Theorem)**:
discharges the unit-circle separation premise for every period `s ≤ 2 ^ l`. -/
theorem lemma74_unconditional {n d b q s l u : ℕ}
    (hs : 0 < s) (hl : s ≤ 2 ^ l) (hn : n ≤ 2 ^ d)
    (hq : 0 < q) (hqb : q ≤ 2 ^ b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2 ^ b : ℤ))
    {x e : ℕ → Fin n → ℂ} (he : ∀ t i, ‖e t i‖ ≤ (2 : ℝ) ^ u)
    (no_root : ∀ z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots, z ^ s ≠ 1)
    (per : ∀ t, x (t + s) = x t)
    (rec : ∀ t, x (t + 1) = ((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)) *ᵥ x t + e t)
    (t : ℕ) :
    2 + ‖x t‖ ≤ (2 : ℝ) ^ (MatveevBounds.matveevWidth n d b l u) :=
  MatveevBounds.lemma74_log_unconditional hs hl hn hq hqb M hM he no_root per rec t

end SLC.Unconditional
