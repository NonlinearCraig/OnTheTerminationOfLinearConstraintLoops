import SLC
import Lean.Util.CollectAxioms

/-!
Check every declaration in the imported project modules, including private
helpers. Lean's dependency traversal is shared across the declarations.
A missing import is checked separately against the source tree by verify.py.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SLC).isPrefixOf mod then
      modules := modules + 1
      names := names ++ data.constNames
  if names.isEmpty then throwError "No project declarations found"
  let mut used : Array Name := #[]
  for n in names do
    for ax in (← Lean.collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
      unless used.contains ax do
        used := used.push ax
  IO.println s!"Checked {modules} SLC modules. Axioms used: {used}"

-- Checking the public types keeps the paper-to-Lean references live.
#check SLC.thirds_unbounded
#check SLC.thirds_terminates
#check SLC.Budgets.exact_visits
#check SLC.Clocks.forced_slot
#check SLC.Machine.exact_endpoints
#check SLC.Direct.block_reduction
#check SLC.DirectRows.reduction
#check SLC.DirectRows.two_successors
#check SLC.fixed_start
#check SLC.finiteTest_iff
#check SLC.Coding.test_primitive_recursive
#check SLC.Coding.uniform_upper
#check SLC.Coding.termination_upper
#check SLC.rational_code
#check SLC.Source.complete
#check SLC.Source.neither_re
#check SLC.Grid.System.coefficients
#check SLC.Grid.System.family_upper
#check SLC.Grid.Loops.rows_grid
#check SLC.Pulses.Rounds.all_depths
#check SLC.Reserves.Schedule.Valid.safe
#check SLC.Fields.strict_increase_cone
#check SLC.Fields.strict_increase
#check SLC.Fields.path_gap
#check SLC.Fields.infinite_iff
#check SLC.Fields.common_grid_iff
#check SLC.Covers.terminating_cover
#check SLC.Grid.Isolated.termination_gap
#check SLC.Ranking.covers_paths
#check SLC.DirectRows.halts_iff
#check SLC.Grid.grid_iff
#check SLC.Grid.System.code_pr
#check SLC.Trials.sustain
#check SLC.Trials.round_classification
#check SLC.PointRay.point_ray
#check SLC.PointRay.reject
#check SLC.Conditional.termination_re
#check SLC.Conditional.complete_domain
#check SLC.Conditional.total_complete
#check SLC.Conditional.point_upper
#check SLC.Conditional.ray_upper
#check SLC.Conditional.simulation_iff
#check SLC.Conditional.point_complete
#check SLC.Conditional.ray_complete
#check SLC.Conditional.undecidable
#check SLC.Piecewise.pw_dti
#check SLC.Piecewise.mp_dti
#check SLC.Piecewise.DTI.terminates
#check SLC.Piecewise.shear_separates
#check SLC.Piecewise.flip_separates
#check SLC.Piecewise.strict_union
#check SLC.Piecewise.field_shear_separates
#check SLC.Doubling.terminates
#check SLC.Doubling.integer_terminates
#check SLC.Doubling.integer_no_dti
#check SLC.Doubling.field_no_dti

#check SLC.Example5.example5
#check SLC.Example5.through_claim
#check SLC.Example5.trace_with_reserves
#check SLC.Example5.no_infinite
#check SLC.Universal.realize
#check SLC.Prime.compile
#check SLC.Load.input_pr
#check SLC.Load.reduction
#check SLC.DirectTheorem.realize
#check SLC.DirectTheorem.no_enumerator
#check SLC.theorem6
#check SLC.theorem6_explicit
#check SLC.Universal.exists_pair
#check SLC.Universal.all_iff
#check SLC.TrialClock.warmup_obstruction
#check SLC.TrialClock.warmup_bound
#check SLC.OneTrial.sound
#check SLC.OneTrial.complete
#check SLC.TrialSafety.q_viable
#check SLC.TrialReport.reports
#check SLC.TrialBuild.builds
#check SLC.Repeated.simulation
#check SLC.Repeated.realization
#check SLC.theorem9
#check SLC.theorem9_explicit
#check SLC.theorem1_integer
#check SLC.Consequences.certifiable_iff
#check SLC.Consequences.missed_family_codes
#check SLC.no_certificates
#check SLC.DepthUpper.upper
#check SLC.DepthUpper.hasDepth_re
#check SLC.DepthUpper.no_depth_pi1
#check SLC.corollary16
#check SLC.SubsetRows.reduction
#check SLC.SubsetRows.FiniteInstance.payload_bits
#check SLC.SubsetRows.FiniteInstance.payload_iff
#check SLC.SubsetRows.stabilizes
#check SLC.SubsetRows.terminating_cover
#check SLC.Dual.rank_iff_no_chain
#check SLC.Dual.rank_matrix_iff
#check SLC.Dual.runtime_matrix_iff
#check SLC.Chain.theorem19
#check SLC.Chain.OneStep.rank
#check SLC.Transfer.theorem19_mixed
#check SLC.Transfer.theorem19_real
#check SLC.Paper.Signs.lemma20
#check SLC.Chain.Cone.lemma28
#check SLC.SubsetRows.Depth.theorem29_reduction
#check SLC.Sharp.theorem36
#check SLC.Sharp.theorem36_integer
#check SLC.SpectrumFields.finite_pair
#check SLC.Spectrum.depth
#check SLC.Spectrum.runtime
#check SLC.Spectrum.terminates
#check SLC.Spectrum.entry_bound
#check SLC.theorem37_integer
#check SLC.OneVariable.integer
#check SLC.OneVariable.field
#check SLC.SpectrumEnds.integer_minimum
#check SLC.SpectrumEnds.field_minimum
#check SLC.Separations.strict_inclusions
#check SLC.SubsetRows.FiniteInstance.five
#check SLC.SubsetRows.pairs
#check SLC.SubsetRows.pair_size
#check SLC.SubsetRows.pair_entries
#check SLC.SubsetRows.product_laws
#check SLC.SubsetRows.frozen_laws
#check SLC.Separations.Promise.corollary41
#check SLC.Denominator.exact_grid_runtime
#check SLC.Denominator.exponential_bits
#check SLC.Isolation.nontermination_iff
#check SLC.Isolation.no_depth
#check SLC.Isolation.lengths
#check SLC.Isolation.fixed_grid
#check SLC.Isolation.preserves_bounded
#check SLC.Isolation.preserves_deterministic
#check SLC.Isolation.height

#check SLC.Boundary.runtime_boundary
#check SLC.Boundary.ranking_boundary
#check SLC.SpectrumFields.theorem37
#check SLC.Spectrum.rows_hull
#check SLC.Spectrum.payload_le
#check SLC.theorem37_integer_data
#check SLC.Horizon.example57
#check SLC.Reachable.hull_test
#check SLC.Reachable.integer_test
#check SLC.OrbitClock.corollary64

#check SLC.SpectrumFields.theorem37_fields_data
#check SLC.SpectrumFields.finite_data
#check SLC.Bellman.sandwich_scaled
#check SLC.Bellman.attain_scaled
#check SLC.Projection.finite
#check SLC.Projection.real
#check SLC.FlowRows.project
#check SLC.PrescribedPath.lemma47
#check SLC.PrescribedPath.bounded
#check SLC.PrescribedPath.drop
#check SLC.PrescribedPath.both_fields
#check SLC.ReachableBounds.verification_pi1
#check SLC.ReachableBounds.fixed_upper
#check SLC.ReachableBounds.bounded_upper
#check SLC.ReachableBounds.finite_upper
#check SLC.ReachableBounds.noheight
#check SLC.ReachableBounds.effective
#check SLC.Reachable.proposition63_integer

#check SLC.ReachableBounds.integer_noheight
#check SLC.StackCode.rational_code
#check SLC.StackCode.payload
#check SLC.StackCode.tape_payload
#check SLC.StackCode.padded_prefix
#check SLC.StackCode.threshold
#check SLC.StackCode.pop_code
#check SLC.StackCode.select_code
#check SLC.StackCode.step_code
#check SLC.StackCode.iterate_code
#check SLC.StackCode.Codec.simulation
#check SLC.StackCode.Codec.gap
#check SLC.StackCode.exists_codec
#check SLC.Iteration.compile
#check SLC.Iteration.Compiled.iterate
#check SLC.Iteration.Compiled.signal
#check SLC.Iteration.fixed_signal
#check SLC.Iteration.stack_iteration
#check SLC.Iteration.fixed_machine
#check SLC.PiecewiseMap.compile
#check SLC.PiecewiseMap.lift
#check SLC.PiecewiseMap.step_form
#check SLC.PiecewiseMap.table
#check SLC.StackConsequences.table
#check SLC.StackConsequences.finite_machine
#check SLC.StackConsequences.dichotomy
#check SLC.SingleStart.projected_edges
#check SLC.SingleStart.zero_coefficient
#check SLC.SingleStart.first_iff
#check SLC.SingleStart.fourteen
#check SLC.PinTime.Input.lemma53_explicit
#check SLC.PinTime.Input.guard_count
#check SLC.Transfer.rank_iff
#check SLC.Transfer.rational_witness
#check SLC.Transfer.runtime_iff
#check SLC.Isolation.proposition43
#check SLC.Slacks.central
#check SLC.Slacks.extend_integer
#check SLC.Slacks.window
#check SLC.Rotation.proposition62
#check SLC.Rotation.small_drop
#check SLC.Signal.lemma58
#check SLC.Signal.homogeneous
#check SLC.Signal.trail_bounds
#check SLC.Signal.shared
#check SLC.FirstComponent.lemma59
#check SLC.FirstComponent.prefix_bound
#check SLC.FirstComponent.terminates
#check SLC.SignalBridge.hit
#check SLC.SignalBridge.three_domains
#check SLC.SignalBridge.lemma59
#check SLC.GatedRows.all_eq
#check SLC.ReachableSignal.clock_iff
#check SLC.ReachableSignal.linear_results
#check SLC.OutputStages.output_pr
#check SLC.OutputStages.finite_iff
#check SLC.OutputStages.complete
#check SLC.PinTime.Plan.exact_length
#check SLC.PinTime.Input.lemma53
#check SLC.PinTime.Input.affine_iff

/- Regression tests for the statements, independent of the inferred types printed
above. A name alone could survive a change to a theorem's hypotheses. -/
namespace SLC.StatementTests

example {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ) (z : Vec d) :
    RunFrom (rationalStep A B h) z ↔ ∀ n : ℕ, PathFrom (rationalStep A B h) z n :=
  fixed_start A B h z

example {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ) :
    (Coding.system (clearRows A B h).toInput).Step = rationalStep A B h :=
  rational_code A B h

example : Source.Sigma2 Coding.NT := Coding.uniform_upper
example : Coding.Pi2 (fun p => ¬ Coding.NT p) := Coding.termination_upper

example {n : ℕ} (M : Fin n → Machine.Instr (Fin n)) (pc : Fin n) (a b : ℕ) :
    let p := DirectRows.input (Equiv.refl (Fin n)) M pc a b
    (Machine.Halts M ⟨pc, Machine.Normalize.input a b⟩ ↔ Budgets.Cycle (Coding.system p).Step) ∧
    (Budgets.Cycle (Coding.system p).Step ↔ Coding.NT p) :=
  DirectRows.reduction _ M pc a b

example (I : Fields.Instance) :
    (Fields.Solvable I → ∃ X : ℕ → Fields.State ℤ, ∀ t, Fields.Edge I (X t) (X (t + 1))) ∧
    (¬ Fields.Solvable I → ∃ N : ℕ, ∀ (X : ℕ → Fields.State ℝ) (l : ℕ),
      (∀ t < l, Fields.Edge I (X t) (X (t + 1))) → l ≤ N) :=
  Fields.path_gap I

example {d r : ℕ} (P : Rows d r) (z : Vec d) (i j : Fin d) :
    (∀ u, REPred (Conditional.Point P z i j u)) ∧ Coding.Pi2 (Conditional.Ray P z i j) :=
  ⟨Conditional.point_upper P z i j, Conditional.ray_upper P z i j⟩

example {d : ℕ} (R : Vec d → Vec d → Prop) :
    ((Piecewise.PW R ∨ Ranking.HasDepth R) → Piecewise.DTI R) ∧
    (Piecewise.DTI R → ¬ Nontermination R) :=
  ⟨fun h => h.elim Piecewise.pw_dti Piecewise.mp_dti, Piecewise.DTI.terminates⟩

example :
    ¬ ∃ T : Coding.Input → Prop, ComputablePred T ∧
      ∀ p, DirectTheorem.Binary p → (T p ↔ ¬ Coding.NT p) :=
  theorem6.1

example (D : ℕ → Prop) (hD : REPred D) :
    ∃ f : ℕ → Coding.Input, Primrec f ∧ ∀ n,
      (f n).1 = (f 0).1 ∧ (f n).2.1 = (f 0).2.1 ∧ DirectTheorem.Binary (f n) ∧
      (D n ↔ Budgets.Cycle (Coding.system (f n)).Step) ∧
      (Budgets.Cycle (Coding.system (f n)).Step ↔ Coding.NT (f n)) :=
  theorem6_explicit.2 D hD

example : ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)), Family.Specification A :=
  theorem9

example : ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)),
    (∀ p, (A p).A 0 0 = (p : ℤ)) ∧
    (∀ p, (A p).rhs = (A 0).rhs ∧ (A p).B = (A 0).B ∧
      ∀ i j, ¬(i = 0 ∧ j = 0) → (A p).A i j = (A 0).A i j) ∧
    Primrec (fun p => (A p).toInput) ∧
    Family.SigmaComplete (fun p => Nontermination (A p).Step) ∧
    Family.PiComplete (fun p => ¬Nontermination (A p).Step) ∧
    ∀ p, (Nontermination (A p).Step ↔ Source.SomeDivergence p) ∧
      (∀ x y z w, (A p).Step x y → (A p).Step x z → (A p).Step x w →
        y = z ∨ y = w ∨ z = w) ∧
      (∀ l, ∃ x, PathFrom (A p).Step x l) ∧
      (∃ x y z w, (A p).Step x y ∧ (A p).Step z w ∧ y - x = -(w - z) ∧ y ≠ x) ∧
      ¬Budgets.Cycle (A p).Step ∧ ∀ q : ℕ, 2 ≤ q → ∃ x, Grid.OnGrid (A p) q x x :=
  theorem9_explicit

example : Family.SigmaComplete Coding.NT ∧ Family.PiComplete (fun z => ¬Coding.NT z) :=
  theorem1_integer

example : Family.PiComplete fun z => ¬Coding.NT z ∧ ¬Ranking.HasDepth (Coding.system z).Step :=
  corollary16.1

example : (¬Consequences.Certifiable Coding.NT) ∧
    (¬Consequences.Certifiable fun z => ¬Coding.NT z) :=
  ⟨no_certificates.1,no_certificates.2.1⟩

example (d t : Option ℕ) (hd : Spectrum.Positive d) (ht : Spectrum.Positive t) :
    ∃ n ≤ 4, ∃ r ≤ 14, ∃ P : Rows n r, Spectrum.Joint P d t :=
  theorem37_integer d t hd ht

example (d t : Option ℕ) (hd : Spectrum.Positive d) (ht : Spectrum.Positive t) :
    ∃ n ≤ 4, ∃ r ≤ 14, ∃ P : Rows n r, Spectrum.Realization P d t :=
  theorem37_integer_data d t hd ht

example (d t : Option ℕ) (h : SpectrumFields.possible d t) :
    ∃ n ≤ 3, ∃ r ≤ 10, ∃ P : Rows n r, SpectrumFields.Data P d t :=
  SpectrumFields.theorem37_fields_data d t h

example (d t : Option ℕ) : SpectrumFields.Realized ℝ d t ↔ SpectrumFields.possible d t :=
  SpectrumFields.theorem37 ℝ d t

example (d t : Option ℕ) : SpectrumFields.Realized ℚ d t ↔ SpectrumFields.possible d t :=
  SpectrumFields.theorem37 ℚ d t

example {d r m : ℕ} (P : Rows d r) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Separations.Over ℚ P) F :=
  Routes.RationalComplete.rows_rat_stabilizes P F

example {d r m k : ℕ} (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Separations.Over ℚ P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Separations.Over ℚ P) :=
  Routes.RationalComplete.rows_rat_terminating_cover P F U cover terminates

example {d r m k : ℕ} (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Chain.Edge A B c x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Chain.Edge A B c) :=
  Routes.RationalComplete.rat_terminating_cover A B c F U cover terminates

example {d r : ℕ} (P : Rows d r) :
    Nontermination (Separations.Over ℚ P) ↔ Nonempty (Routes.RationalComplete.RationalA2Cert P) :=
  Routes.RationalComplete.rat_nontermination_iff_a2Cert P

example {d r : ℕ} (P : Rows d r) :
    (∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid P q)) ↔
      Nonempty (Routes.RationalComplete.GridA2Cert P) :=
  Routes.RationalComplete.grid_nontermination_iff_a2Cert P

end SLC.StatementTests

-- Further results from the unified local proof collection.
#check SLC.RegularSigns.series_stable
#check SLC.RegularSigns.terminating_cover
#check SLC.RegularSigns.rational_stabilizes
#check SLC.RegularSigns.rational_terminating_cover
#check SLC.RegularSigns.affine_witness
#check SLC.RegularSigns.affine_terminating_cover
#check SLC.RegularSigns.mixed_witness
#check SLC.RegularSigns.mixed_terminating_cover
#check SLC.Saturated.saturate
#check SLC.Saturated.lemma22
#check SLC.Saturated.lemma22_generic
#check SLC.Saturated.necessary24
#check SLC.Saturated.Necessary.interior
#check SLC.Saturated.Necessary.ranking
#check SLC.Saturated.Necessary.runtime
#check SLC.IntegerHull.rank_iff_hull
#check SLC.IntegerHull.integer_generators
#check SLC.IntegerHull.infinite_certificate
#check SLC.IntegerHull.small_augmentation
#check SLC.IntegerHull.Box.certificate_bits
#check SLC.IntegerHull.theorem31_rows
#check SLC.IntegerHull.theorem31_certificate
#check SLC.IntegerHull.transfer_cutoff
#check SLC.BoundedGraph.Tape.hardness32
#check SLC.BoundedGraph.Tape.reductions
#check SLC.BoundedGraph.Tape.coefficient_bits
#check SLC.BoundedGraph.Tape.radius_bits
#check SLC.PencilBasis.lemma34
#check SLC.PencilBasis.bounded_basis
#check SLC.PencilBasis.bounded_integral_bits
#check SLC.IntegerLift.primitive_block
#check SLC.IntegerLift.finite_integer_lifting
#check SLC.IntegerLift.finite_identity
#check SLC.IntegerLift.finite_reduce
#check SLC.IntegerLift.one_modulus
#check SLC.IntegerLift.bounded_right
#check SLC.IntegerHull.Box.short_denominator
#check SLC.IntegerHull.theorem42_depth
#check SLC.IntegerHull.Runtime.time_scale
#check SLC.IntegerHull.theorem42
#check SLC.IntegerHull.theorem42_exact
#check SLC.BoundedGraph.corollary44
#check SLC.BoundedGraph.corollary44_bits
#check SLC.BoundedGraph.remaining_rank
#check SLC.BoundedGraph.coordinates
#check SLC.BoundedGraph.vertex_bits
#check SLC.Tiling.theorem48
#check SLC.Tiling.binary_threshold
#check SLC.Tiling.code_runtime
#check SLC.Tiling.matrix_bound
#check SLC.Tiling.one_component
#check SLC.BoundedGraph.corollary49
#check SLC.BoundedGraph.bounded_threshold
#check SLC.BoundedGraph.corollary49_bits
#check SLC.AffineThreshold.Loop.theorem50
#check SLC.AffineThreshold.Loop.theorem50_rational
#check SLC.AffineThreshold.Loop.theorem50_field
#check SLC.AffineThreshold.Level.sizeBase_length
#check SLC.Markov.hit_thresholds
#check SLC.Markov.forward_bits
#check SLC.Markov.hit_real_thresholds
#check SLC.MarkovEmbed.theorem51
#check SLC.MarkovEmbed.theorem51_full
#check SLC.MarkovEmbed.compileList_bits
#check SLC.Determinant.theorem52_sign
#check SLC.Determinant.output_bits
#check SLC.Determinant.k_eq
#check SLC.Determinant.dimensions
#check SLC.Determinant.square_iff
#check SLC.Determinant.theorem52_verification
#check SLC.Determinant.theorem52_oracle
#check SLC.Determinant.verification_size
#check SLC.TimedRows.System.lemma53
#check SLC.TimedRows.System.binary_lemma53
#check SLC.RootThreshold.Input.theorem54
#check SLC.RootThreshold.separation
#check SLC.RootThreshold.Input.compare
#check SLC.RootThreshold.Input.diagonalize
#check SLC.RootThreshold.Input.eigen_bounds
#check SLC.RootThreshold.Input.triangular
#check SLC.Periodic.Formula.prop55
#check SLC.Periodic.primeAt_le
#check SLC.Periodic.Formula.polynomial_size
#check SLC.Reachable.System.rank_iff
#check SLC.Reachable.System.time_iff
#check SLC.FieldBounds.prefix_code
#check SLC.FieldBounds.represent
#check SLC.FieldBounds.fields
#check SLC.FieldBounds.verified_iff
#check SLC.FieldBounds.verification_pi1
#check SLC.FieldBounds.real_verification_pi1
#check SLC.FieldBounds.depth_fields
#check SLC.FieldBounds.depth_upper
#check SLC.FieldBounds.bounded_upper
#check SLC.FieldBounds.fixed_upper
#check SLC.FieldBounds.finite_upper
#check SLC.FieldBounds.real_depth_upper
#check SLC.FieldBounds.real_bounded_upper
#check SLC.FieldBounds.real_fixed_upper
#check SLC.FieldBounds.real_finite_upper
#check SLC.FieldBounds.field_noheight
#check SLC.FieldBounds.real_noheight
#check SLC.FieldBounds.incomplete
#check SLC.Faces.finite_tests
#check SLC.Reachable.System.finite_displacements
#check SLC.Reachable.System.geometric
#check SLC.Reachable.System.proposition63_fields
#check SLC.RationalLP.check_iff
#check SLC.RationalLP.misses_iff
#check SLC.Reachable.System.path_iff
#check SLC.Reachable.System.margins_iff
#check SLC.Reachable.System.accepts_iff
#check SLC.Reachable.System.search_iff
#check SLC.Reachable.System.search_real_iff
#check SLC.Reachable.Integral.check_iff
#check SLC.Reachable.Integral.accepts_iff
#check SLC.Reachable.Integral.search_iff
#check SLC.SingleOrbit.positive_iff
#check SLC.SingleOrbit.at_block
#check SLC.SingleOrbit.finite_case
#check SLC.SingleOrbit.forward64
#check SLC.SingleOrbit.forward_real
#check SLC.SingleOrbit.Integral.forward_integer
#check SLC.RegularSigns.Rate.critical_eigen
#check SLC.RegularSigns.Rate.large_eigen
#check SLC.RegularSigns.Rate.small_eigen
#check SLC.RegularSigns.Rate.first_layer
#check SLC.RegularSigns.Windows.first_layer
#check SLC.RegularSigns.Windows.single_column
#check SLC.RegularSigns.Shift.Block.preimage
#check SLC.RegularSigns.Shift.eliminate
#check SLC.RegularSigns.Shift.eliminate_family
#check RC3.GraphCode.theorem67_first
#check RC3.realize_small
#check RC3.undecidable_on_promise
#check RC3.undecidable_termination
#check RC3.undecidable_nontermination
#check RC3.Family.code_pr

-- Further results from the unified local proof collection.
#check SLC.Saturated.rat_poly_support
#check SLC.Saturated.rat_poly
#check SLC.Saturated.polya
#check SLC.Saturated.polya_family
#check SLC.Uniform.reduced_degrees
#check SLC.Saturated.Averaging.estimate
#check SLC.IntegerLift.integer_time
#check SLC.IntegerLift.timeCheck_iff
#check SLC.IntegerLift.runtimeCheck_iff
#check SLC.IntegerLift.bound_bits
#check SLC.IntegerLift.quantitative_time
#check SLC.IntegerLift.runtimeExponent_affine
#check SLC.IntegerLift.basis_and_modulus_bits
#check SLC.IntegerLift.bounded_test
#check SLC.FieldBounds.start_code
#check SLC.FieldBounds.step_code
#check SLC.FieldBounds.edges_code
#check SLC.FieldBounds.verify_input
#check SLC.FieldBounds.synthesis_input
#check SLC.SingleOrbit.Integral.agree
#check SLC.SingleOrbit.Query.edge_eq
#check SLC.SingleOrbit.Query.reverse64
#check SLC.SingleOrbit.fromInteger
#check SLC.SingleOrbit.fromRational
#check SLC.SingleOrbit.fromReal
#check SLC.RecurrenceProjection.lemma66
#check SLC.RecurrenceProjection.for_minor
#check SLC.RecurrenceProjection.lemma66_integer
#check SLC.RecurrenceProjection.Projects.free
#check SLC.RecurrenceProjection.Projects.scale

-- Integer classification in the 61-page edition
#check SLC.Edition61.test_at_start
#check SLC.Edition61.integer_run
#check SLC.Edition61.integer_classification
#check SLC.Edition61.same_family

-- Real stabilization, bounded systems and grid certificates
#check SLC.RegularSigns.Windows.lemma65
#check SLC.RegularSigns.real_mixed_run
#check SLC.RegularSigns.real_mixed_stabilizes
#check SLC.RegularSigns.real_mixed_terminating_cover
#check SLC.RegularSigns.real_stabilizes
#check SLC.RegularSigns.real_terminating_cover
#check SLC.OrbitCover.rational_drift
#check SLC.OrbitCover.fixed_of_returns
#check SLC.OrbitCover.bounded_iff
#check SLC.OrbitCover.decision
#check SLC.OrbitCover.signs
#check SLC.OrbitCover.covered
#check SLC.OrbitCover.terminating_cover
#check SLC.OrbitCover.grid_returns
#check SLC.OrbitCover.mixed_grid_fixed
#check SLC.OrbitCover.mixed_fixed_of_slacks
#check SLC.OrbitCover.rational_mixed_fixed
#check SLC.OrbitCover.strict_fixed_iff
#check SLC.OrbitCover.strict_certificate
#check SLC.FixedCert.certificate
#check SLC.FixedCert.rational_iff
#check SLC.FixedCert.word_count
#check SLC.FixedCert.verifier_bounds
#check SLC.FixedCert.Expr.check_eq
#check SLC.FixedCert.Expr.operations_eq
#check SLC.FixedCert.mixed_grid
#check SLC.FixedCert.bounded_fields
#check SLC.FixedCert.weak_grid
#check SLC.FixedCert.bounded_grid
#check SLC.FixedCert.theorem13_bounded

-- Further ranking, time and fixed machine results
#check SLC.Saturated.Run.complete
#check SLC.Saturated.theorem27_rat
#check SLC.Saturated.theorem27_real
#check SLC.Uniform.normalized_rank
#check SLC.IntegerLift.time_of_degree
#check SLC.IntegerLift.midpoint_from_basis
#check SLC.Sweep.universal_tape
#check SLC.Sweep.fixed_signal
#check SLC.Restarts.late_halt
#check SLC.Restarts.large_signal
#check SLC.SignalHeight.fourteen
#check SLC.StackConsequences.one_ranks
#check SLC.OutputMachine.never
#check SLC.OutputMachine.finite
#check SLC.OutputMachine.payload_pr
#check SLC.OutputMachine.payload_eq
#check SLC.OutputTransfer.eventually
#check SLC.OutputRank.depth_iff
#check SLC.OutputRows.Realizes.terminates
#check SLC.OutputRows.fixed_rows
#check SLC.OutputRows.reductions
#check SLC.OutputRows.theorem56_family

-- Section 14. The common matrix and the two-successor family
#check SLC.Bit.simulation
#check SLC.Bit.segment
#check SLC.Bit.deviation
#check SLC.Bit.matrices
#check SLC.Bit.free
#check SLC.Bit.two_successors
#check SLC.CommonMatrix.runs
#check SLC.CommonMatrix.split_fe
#check SLC.CommonMatrix.bounded
#check SLC.CommonMatrix.segment
#check SLC.CommonMatrix.free_left
#check SLC.CommonMatrix.single_left
#check SLC.CommonMatrix.two_padded
#check SLC.CommonMatrix.same_matrix
#check SLC.CommonMatrix.roundtrip
#check SLC.CommonMatrix.Two.reduce
#check SLC.CommonMatrix.two_complete
#check SLC.CommonMatrix.fixed_dimension
#check SLC.Branching.endpoints
#check SLC.Branching.boundary65
#check SLC.Branching.Successors.compress
#check SLC.Branching.Successors.check_iff
#check SLC.Branching.Successors.functional
#check SLC.Branching.Successors.binary
#check SLC.Branching.Successors.single
#check SLC.Branching.Countdown.cycle_insufficient

-- Section 14. Matrix recovery and periodic labels
#check SLC.Branching.Short.integer
#check SLC.Branching.Short.lemma66
#check SLC.Labels.common_source
#check SLC.Labels.determine
#check SLC.Labels.lemma67
#check SLC.Labels.search_correct
#check SLC.Labels.compute_eq
#check SLC.Labels.short_query
#check SLC.Labels.periodic_search
#check SLC.Labels.recover_correct
#check SLC.Labels.choose_matrix
#check SLC.Labels.guess_small
#check SLC.Labels.data_small
#check SLC.Labels.rhs_small
#check SLC.Labels.periodic_from_input

-- Proposition 68. Finite differences and the polynomial subclass
#check SLC.Concise.Differences.eventual_iff
#check SLC.Concise.Differences.phase_samples
#check SLC.Concise.Differences.all_phases
#check SLC.Concise.Differences.project
#check SLC.Concise.Differences.closes_iff
#check SLC.Concise.Differences.repeats
#check SLC.Concise.Differences.advance
#check SLC.Concise.Differences.formula
#check SLC.Concise.Differences.residual_degree
#check SLC.Concise.Differences.residual_test
#check SLC.Concise.Candidate.sign_box
#check SLC.Concise.Candidate.common_signs
#check SLC.Branching.Phases.shared
#check SLC.Concise.GuardOrbit.multiple
#check SLC.Concise.GuardOrbit.passes
#check SLC.Concise.GuardOrbit.formula
#check SLC.Concise.GuardOrbit.degree
#check SLC.Concise.GuardOrbit.affine
#check SLC.Concise.GuardOrbit.cleared
#check SLC.Concise.GuardOrbit.correct
#check SLC.Concise.GuardOrbit.identity_iff
#check SLC.Concise.GuardOrbit.infinite_iff
#check SLC.Concise.GuardOrbit.correct_answer
#check SLC.Concise.GuardOrbit.deviation_iff
#check SLC.Concise.GuardOrbit.reports
#check SLC.Concise.GuardOrbit.total

-- Appendix C. Spectral, translation and size arguments
#check SLC.Spectral.mean_wave
#check SLC.Spectral.rmean_square
#check SLC.Spectral.leading_positive
#check SLC.Spectral.positive_of_expansion
#check SLC.Spectral.row_expansion
#check SLC.Spectral.lemma72
#check SLC.PeriodShift.jordan
#check SLC.PeriodShift.real_dominance
#check SLC.PeriodShift.common_shift
#check SLC.PeriodShift.lemma73
#check SLC.PeriodShift.Matrices.generators
#check SLC.PeriodShift.Matrices.integer_shift
#check SLC.PeriodHeight.off_circle
#check SLC.PeriodHeight.unit_circle
#check SLC.PeriodHeight.triangular
#check SLC.PeriodHeight.dyadic
#check SLC.PeriodHeight.reciprocal
#check SLC.PeriodHeight.diagonal
#check SLC.PeriodHeight.eigen_bound
#check SLC.PeriodHeight.annihilator
#check SLC.PeriodHeight.matrix_bound
#check SLC.PeriodHeight.matrix_dyadic
#check SLC.PeriodHeight.lemma74_of_data

-- Further results from the unified local proof collection.
#check SLC.RegularSigns.strict_rational_run
#check SLC.RegularSigns.strict_rational_stabilizes
#check SLC.RegularSigns.strict_rational_terminating_cover
#check SLC.Saturated.theorem24_rat
#check SLC.Saturated.theorem24_real
#check SLC.Saturated.criterion_rat
#check SLC.Saturated.criterion_real
#check SLC.Saturated.LocalFamily.glue
#check SLC.Saturated.inverse
#check SLC.Uniform.uniform_pencil
#check SLC.Uniform.lemma25_fixed
#check SLC.Uniform.Program.Estimates.basis
#check SLC.Uniform.Program.Estimates.tests
#check SLC.Uniform.derivative_limit
#check SLC.Uniform.critical_of_local_min
#check SLC.Saturated.Averaging.Grid.average
#check SLC.Saturated.Averaging.explicit_precision
#check SLC.Saturated.Averaging.objective_error
#check SLC.Saturated.theorem27_affine
#check SLC.Saturated.Explicit.theorem27_loop
#check SLC.Saturated.Paired.positiveRoots_iff
#check SLC.IntegerLift.time_of_local
#check SLC.IntegerLift.row_mass
#check SLC.IntegerLift.midpoint_height
#check SLC.IntegerLift.midpointWidth_affine
#check SLC.Restarts.simulate
#check SLC.Restarts.eventually_no_halt
#check SLC.Restarts.never_halt
#check SLC.Restarts.horner_pr
#check SLC.Sweep.Implements.block
#check SLC.Sweep.unary_code
#check SLC.Sweep.compile_tape
#check SLC.Sweep.fixed_family
#check SLC.Sweep.Spec.synthesis_complete
#check SLC.Sweep.Spec.verification_complete
#check SLC.Sweep.theorem56_family
#check SLC.StackConsequences.one_has
#check SLC.StackConsequences.has_first
#check SLC.Source.zero_complete
#check SLC.Sweep.late_signal
#check SLC.SignalHeight.uniform
#check SLC.Sweep.large_coefficients
#check SLC.Sweep.UnboundedHeight.size
#check SLC.Sweep.corollary60
#check SLC.Sweep.Spec.corollary61
#check SLC.Sweep.corollary61
#check SLC.RegularSigns.Shift.ordinary
#check SLC.RegularSigns.Shift.compress
#check SLC.RegularSigns.Polynomial.Degree.real_polynomial
#check SLC.RecurrenceProjection.lemma66_bits
#check SLC.RecurrenceProjection.lemma66_rational_bits

-- Numbering used in the concise appendices.
#check SLC.Edition61.lemma69
#check SLC.Edition61.lemma70_projection
#check SLC.Edition61.lemma70_bits
#check SLC.Edition61.theorem71

-- Corollary 21. Same trace and lower-bound instances for covers and DTI.
#check SLC.CoverDecision.common_trace
#check SLC.CoverDecision.reduction

-- Unconditional finite-dimensional primary decomposition and Lemma 72.
#check SLC.Spectral.exists_primary_decomposition
#check SLC.Spectral.row_expansion_finite
#check SLC.Spectral.lemma72_finite
#check SLC.Spectral.primaryPart_conj
#check SLC.Spectral.rowCoeff_conj
#check SLC.Spectral.lemma72_matrix
#check SLC.Spectral.lemma72_rat_matrix

-- Spectral support bridge and rational invariant subspaces for Lemma 73.
#check SLC.PeriodShift.supported_of_jordanTerm
#check SLC.PeriodShift.supported_of_expansion
#check SLC.PeriodShift.chain_vanish_of_supported
#check SLC.PeriodShift.Matrices.data_of_spectral
#check SLC.PeriodShift.Matrices.integer_shift_of_spectral
#check SLC.PeriodShift.Matrices.rational_kernel_closure
#check SLC.PeriodShift.Matrices.span_chain

-- Unconditional arithmetic bounds and RootData for Lemma 74.
#check SLC.PeriodHeight.rootData_of_int_poly
#check SLC.PeriodHeight.complex_reciprocal
#check SLC.PeriodHeight.rational_off_circle_rootData
#check SLC.PeriodHeight.rational_period_root_lower
#check SLC.PeriodHeight.rational_unit_one_bound
#check SLC.PeriodHeight.rational_gap_unconditional
#check SLC.PeriodHeight.lemma74_unconditional
#check SLC.PeriodHeight.lemma74_of_unitData

-- Cyclotomic order bound and parameter-free orbit checker for Proposition 68.
#check SLC.Concise.GuardOrbit.totient_sq_bound
#check SLC.Concise.GuardOrbit.universalPeriod_pos
#check SLC.Concise.GuardOrbit.dvd_universalPeriod
#check SLC.Concise.GuardOrbit.universalPeriod_le_two_pow
#check SLC.Concise.GuardOrbit.poly_of_cyclotomic_roots
#check SLC.Concise.GuardOrbit.autoChecked
#check SLC.Concise.GuardOrbit.autoChecked_reports
#check SLC.Concise.GuardOrbit.autoChecked_total_of_roots

-- Unified Rows sign stabilization, active-face decomposition and common-grid covers.
#check SLC.RationalStabilization.rows_real_stabilizes
#check SLC.RationalStabilization.rows_real_mixed_stabilizes
#check SLC.RationalStabilization.rows_real_terminating_cover
#check SLC.RationalStabilization.rows_real_mixed_terminating_cover
#check SLC.RationalStabilization.interior_real_to_rational
#check SLC.RationalStabilization.interior_rational_stabilizes
#check SLC.RationalStabilization.interior_rational_terminating_cover
#check SLC.RationalStabilization.active_tail_decomposition
#check SLC.RationalStabilization.real_face_regular_run
#check SLC.RationalStabilization.affine_face_rational_run
#check SLC.RationalStabilization.bounded_common_grid_stabilizes
#check SLC.RationalStabilization.bounded_mixed_stabilizes_all

-- Assembled Lemma 26 and unconditional Theorem 31 multi-way characterization.
#check SLC.Saturated.Averaging.lemma26_assembled
#check SLC.Saturated.Averaging.lemma26_assembled_specialized
#check SLC.Saturated.Averaging.lemma26_positive_objective
#check SLC.Saturated.Averaging.lemma26_positive_objective_specialized
#check SLC.IntegerHull.depth_exists_iff_finiteDepth
#check SLC.IntegerHull.trace_certifies_depth
#check SLC.IntegerHull.theorem31_complete

-- Unified Proposition 63 across all three domains and raw-code Theorem 56 completeness.
#check SLC.Reachable.box_int_finite
#check SLC.Reachable.integer_local_of_real_local
#check SLC.Reachable.proposition63_encoded_fields
#check SLC.Reachable.proposition63_encoded_integer
#check SLC.Reachable.proposition63_all_domains
#check SLC.ReachableComplete.compileTemplate_pr
#check SLC.ReachableComplete.compileTemplate_terminates
#check SLC.ReachableComplete.theorem56_raw_complete

-- Complexity classes (P, NP, coNP, DP, PSPACE, EXPTIME, coNEXPTIME) and SLC bridges.
#check SLC.Complexity.InP_TM2
#check SLC.Complexity.InP_TM2_co
#check SLC.Complexity.inNP_of_reducible
#check SLC.Complexity.inCoNP_of_reducible
#check SLC.Complexity.inDP_of_reducible
#check SLC.Complexity.inPSPACE_of_reducible
#check SLC.Complexity.inEXPTIME_of_reducible
#check SLC.Complexity.inCoNEXPTIME_of_reducible
#check SLC.Complexity.dpHard_of_wedge
#check SLC.Complexity.theorem13_bounded_inNP_and_coNP
#check SLC.Complexity.theorem1_13_loop_npHard
#check SLC.Complexity.theorem21_29_coNPHard
#check SLC.Complexity.corollary41_promise_coNPHard
#check SLC.Complexity.theorem39_dpHard
#check SLC.Complexity.theorem17_row2_dpHard

-- Wave 2: Canonical rational primary splitting, Cesaro positivity and Proposition 68.
#check SLC.Concise.PeriodicComplete.ker_sq_eq_ker
#check SLC.Concise.PeriodicComplete.isCompl_A_F
#check SLC.Concise.PeriodicComplete.annihilates_on_A
#check SLC.Concise.PeriodicComplete.no_fixed_on_F
#check SLC.Concise.PeriodicComplete.exists_unique_periodic_on_F
#check SLC.Concise.PeriodicComplete.cesaro_positive_frequency
#check SLC.Concise.PeriodicComplete.D_quot_no_root_of_unity
#check SLC.Concise.PeriodicComplete.quotient_periodic_height_bound
#check SLC.Concise.PeriodicComplete.z_residual_test_iff
#check SLC.Concise.PeriodicComplete.proposition68_iff
#check SLC.Concise.PeriodicComplete.growing_row_necessity

-- Wave 2: Concrete computational cost model and diagonalization separations.
#check SLC.Complexity.Concrete.wordCostModel
#check SLC.Complexity.Concrete.nonempty_costModel
#check SLC.Complexity.Concrete.inP_computable_decider
#check SLC.Complexity.Concrete.inNP_computable_decider
#check SLC.Complexity.Concrete.inCoNP_computable_decider
#check SLC.Complexity.Concrete.inDP_computable_decider
#check SLC.Complexity.Concrete.inEXPTIME_computable_decider
#check SLC.Complexity.Concrete.inNEXPTIME_computable_decider
#check SLC.Complexity.Concrete.inCoNEXPTIME_computable_decider
#check SLC.Complexity.Concrete.allTrueProg_inP
#check SLC.Complexity.Concrete.diagLang_not_inNEXPTIME
#check SLC.Complexity.Concrete.diagLang_not_inCoNEXPTIME
#check SLC.Complexity.Concrete.diagLang_not_inPSPACE
#check SLC.Complexity.Concrete.diagLang_not_inDP

-- Wave 2: Serialized decision complexity for Prop 21, Thm 27, Thm 31, Thm 32 and Lem 34.
#check SLC.Complexity.Decision.encodePackedRows_injective
#check SLC.Complexity.Decision.length_encodePackedRows_le_poly
#check SLC.Complexity.Decision.encodePackedRows_converse_bounds
#check SLC.Complexity.Decision.prop21_domain_equiv
#check SLC.Complexity.Decision.theorem31_numbered_polyBounded
#check SLC.Complexity.Decision.theorem31_certificate_reduction
#check SLC.Complexity.Decision.theorem31_inCoNP
#check SLC.Complexity.Decision.prop21_theorem27_depth_coNPComplete
#check SLC.Complexity.Decision.theorem27_time_coNPComplete
#check SLC.Complexity.Decision.theorem31_coNPComplete
#check SLC.Complexity.Decision.lemma34_polyBounded_bits
#check SLC.Complexity.Decision.tapeCompiledLoop_spec
#check SLC.Complexity.Decision.theorem32_pspaceHard
#check SLC.Complexity.Decision.theorem32_spaceCutoff_polyBounded
#check SLC.Complexity.Decision.theorem32_pspaceComplete

-- Wave 2: Complete Lemma 30 across all hulls, domains and exact depths.
#check SLC.IntegerHull.edgeBits_affine
#check SLC.IntegerHull.realHull_eq_realGenerated
#check SLC.IntegerHull.lemma30_integer_hull_bits
#check SLC.IntegerHull.lemma30_integer_hull_bits_both
#check SLC.IntegerHull.generated_real_iff_rat
#check SLC.IntegerHull.exactIntegerDepth_eq_exactDepth
#check SLC.IntegerHull.depth_rat_iff_real
#check SLC.IntegerHull.lemma30_integer_small_complete
#check SLC.IntegerHull.lemma30_rational_small_complete
#check SLC.IntegerHull.lemma30_complete

-- Wave 2: Exact paper slack ceiling and polynomial cutoffs for Lemma 33.
#check SLC.Slacks.paper_window_bound
#check SLC.Slacks.paper_slack_ceiling
#check SLC.IntegerLift.paper_central_slacks
#check SLC.IntegerLift.paper_quantitative_trim
#check SLC.IntegerLift.lemma33_complete
#check SLC.IntegerLift.lemma33_time_bound
#check SLC.IntegerLift.paperSlackBits_polyBounded
#check SLC.IntegerLift.runtimeExponent_polyBounded
#check SLC.IntegerLift.paperPolyaCutoff_polyExp_bound

-- Wave 2: Nine-variable runtime and ten-variable depth compilers for Theorem 45.
#check SLC.Theorem45.homogenize_promise
#check SLC.Theorem45.compileConeRows_promise
#check SLC.Theorem45.compileTime_bounded
#check SLC.Theorem45.compileTime_rank1
#check SLC.Theorem45.theorem45_complete

-- Wave 2: Piecewise-rational LP attainment and endpoint sign stability for Lemma 25.
#check SLC.Uniform.exists_optimal_basic_feasible
#check SLC.Uniform.phi_optimal_block
#check SLC.Uniform.eta_optimal_block
#check SLC.Uniform.lemma25_piecewise_rational
#check SLC.Uniform.endpoint_sign_stability_zero
#check SLC.Uniform.endpoint_sign_stability_one
#check SLC.Uniform.phi_testBits_le_fixed
#check SLC.Uniform.eta_testBits_le_fixed
#check SLC.Uniform.lemma25_complete

-- Wave 2: Active-face polynomial shift operators, rational recurrence and trace dominance.
#check SLC.Routes.RationalRecurrence.face_operator_decomposition
#check SLC.Routes.RationalRecurrence.regularize_on_face
#check SLC.Routes.RationalRecurrence.rational_run_of_rational_recurrence_part
#check SLC.Routes.RationalRecurrence.pure_free_face_rational_run
#check SLC.Routes.RationalRecurrence.rational_stabilizes_of_recurrence_realizable
#check SLC.Routes.RationalRecurrence.rational_terminating_cover_of_recurrence_realizable
#check SLC.Routes.RationalRecurrence.trace_dominance
#check SLC.Routes.RationalRecurrence.trace_dominance_rat

-- Wave 3: Branching completeness and periodic guard equivalence (Theorem 65, Proposition 68).
#check SLC.Concise.BranchingComplete.passes_iff_periodic_guard
#check SLC.Concise.BranchingComplete.subspaceF_eq_bot_of_roots
#check SLC.Concise.BranchingComplete.proposition68_complete
#check SLC.Concise.BranchingComplete.labels_guess_polyBounded
#check SLC.Concise.BranchingComplete.proposition68_phases_and_cyclotomic
#check SLC.Concise.BranchingComplete.commonTwoFamily_two
#check SLC.Concise.BranchingComplete.commonOneCompile_spec
#check SLC.Concise.BranchingComplete.theorem65_one_successor_pspaceHard
#check SLC.Concise.BranchingComplete.theorem65_one_successor_pspace
#check SLC.Concise.BranchingComplete.theorem65_structural
#check SLC.Concise.BranchingComplete.theorem65_complete

-- Wave 3: Separation hierarchy, termination promises and isolated bounded graphs (39, 41, 43, 44).
#check SLC.Complexity.Separations.levelLang_zero_eq
#check SLC.Complexity.Separations.levelLang_one_equivs
#check SLC.Complexity.Separations.levelLang_two_eq
#check SLC.Complexity.Separations.levelLang_three_eq
#check SLC.Complexity.Separations.levelLang_four_eq
#check SLC.Complexity.Separations.length_encLoopPacked_pairLoop_le
#check SLC.Complexity.Separations.diffLang_inDP
#check SLC.Complexity.Separations.theorem39_all_pairs_dpHard
#check SLC.Complexity.Separations.theorem39_dpComplete
#check SLC.Complexity.Separations.length_encLoopPacked_promise_out_le
#check SLC.Complexity.Separations.corollary41_coNPHard_and_complete
#check SLC.Complexity.Separations.proposition43_polyBounded
#check SLC.Complexity.Separations.tapeIsolatedLoop_spec
#check SLC.Complexity.Separations.corollary44_pspaceHard
#check SLC.Complexity.Separations.corollary44_pspaceComplete

-- Wave 3: Binary thresholds for runtime and depth (Theorem 45, Lemma 46, Theorem 48, Corollary 49).
#check SLC.Complexity.Thresholds.encodeThresholdInput_injective
#check SLC.Complexity.Thresholds.encodeThresholdInput_converse_bounds
#check SLC.Complexity.Thresholds.fieldRuntimeThresholdRatLang_eq_real
#check SLC.Complexity.Thresholds.fieldDepthThresholdRatLang_eq_real
#check SLC.Complexity.Thresholds.lemma46_tape_payload_bits
#check SLC.Complexity.Thresholds.theorem45_compile_bit_bounds
#check SLC.Complexity.Thresholds.theorem45Compile_spec
#check SLC.Complexity.Thresholds.theorem45_exptimeHard
#check SLC.Complexity.Thresholds.theorem45_exptimeComplete
#check SLC.Complexity.Thresholds.length_encodeThresholdInput_tiling48_le
#check SLC.Complexity.Thresholds.theorem48_coNEXPTIMEHard
#check SLC.Complexity.Thresholds.theorem48_coNEXPTIMEComplete
#check SLC.Complexity.Thresholds.boundedGraph_bits_polyBounded
#check SLC.Complexity.Thresholds.corollary49_pspaceHard
#check SLC.Complexity.Thresholds.corollary49_bounded_pspaceHard
#check SLC.Complexity.Thresholds.corollary49_pspaceComplete

-- Wave 3: Affine thresholds, Markov orbits, determinant oracle and prescribed times (50, 51, 52, 53).
#check SLC.Complexity.AffineMarkov.encodeAffineInput_injective
#check SLC.Complexity.AffineMarkov.encodeAffineInput_converse_bounds
#check SLC.Complexity.AffineMarkov.encodeMarkovInput_injective
#check SLC.Complexity.AffineMarkov.encodeMarkovInput_converse_bounds
#check SLC.Complexity.AffineMarkov.theorem50_polyBounded
#check SLC.Complexity.AffineMarkov.theorem50_polyReducible
#check SLC.Complexity.AffineMarkov.theorem51_polyBounded
#check SLC.Complexity.AffineMarkov.theorem51_polyReducible
#check SLC.Complexity.AffineMarkov.theorem52_polyBounded_oracle
#check SLC.Complexity.AffineMarkov.theorem52_inNP_of_signOracle
#check SLC.Complexity.AffineMarkov.encodePinTimeInput_converse_bounds
#check SLC.Complexity.AffineMarkov.lemma53_polyBounded
#check SLC.Complexity.AffineMarkov.lemma53_polyReducible

-- Wave 3: Signed square-root sums, roots-of-unity schedules and single-start orbits (54, 55, 64).
#check SLC.Complexity.AlgebraicOrbits.encodeRatLoopInstance_injective
#check SLC.Complexity.AlgebraicOrbits.length_encodeRatLoopInstance_le
#check SLC.Complexity.AlgebraicOrbits.ratLoopData_transfer
#check SLC.Complexity.AlgebraicOrbits.encodeRootInput_converse_bounds
#check SLC.Complexity.AlgebraicOrbits.rootThreshold_compiled_polyBounded
#check SLC.Complexity.AlgebraicOrbits.theorem54_polyReducible
#check SLC.Complexity.AlgebraicOrbits.encodeFormula3SAT_converse_bounds
#check SLC.Complexity.AlgebraicOrbits.compilePeriodicPerm_isPerm
#check SLC.Complexity.AlgebraicOrbits.compilePeriodicJordan_isJordan
#check SLC.Complexity.AlgebraicOrbits.periodic_compiled_polyBounded
#check SLC.Complexity.AlgebraicOrbits.prop55_npHard_coNPHard
#check SLC.Complexity.AlgebraicOrbits.corollary64_domain_equiv
#check SLC.Complexity.AlgebraicOrbits.corollary64_reverse_polyBounded
#check SLC.Complexity.AlgebraicOrbits.corollary64_reverse_polyReducible
#check SLC.Complexity.AlgebraicOrbits.corollary64_forward_query_polyBounded

-- Wave 3: Conjugate-dominance certificates, rational covers and Lemma 70 bit bounds (13, 14, 70).
#check SLC.Routes.ConjugateCertificate.lemma70_polyBounded_bits
#check SLC.Routes.ConjugateCertificate.lemma70_nonzero_minor_polyBounded_bits
#check SLC.Routes.ConjugateCertificate.lemma70_face_polyBounded_of_packed
#check SLC.Routes.ConjugateCertificate.trace_mode_eventually_sign
#check SLC.Routes.ConjugateCertificate.controlled_of_modes_and_expPoly
#check SLC.Routes.ConjugateCertificate.rational_run_and_signs_of_a2_cert
#check SLC.Routes.ConjugateCertificate.common_grid_of_a2_cert
#check SLC.Routes.ConjugateCertificate.rational_stabilizes_of_ratCertComplete
#check SLC.Routes.ConjugateCertificate.rational_terminating_cover_of_ratCertComplete
#check SLC.Routes.ConjugateCertificate.interior_a2_cert_of_nt_rat
#check SLC.Routes.ConjugateCertificate.strict_ratCertComplete
#check SLC.Routes.ConjugateCertificate.pure_free_ratCertComplete
#check SLC.Routes.ConjugateCertificate.bounded_ratCertComplete
#check SLC.Routes.ConjugateCertificate.bounded_realCertComplete
#check SLC.Routes.ConjugateCertificate.theorem1_13_npHard_packed
#check SLC.Routes.ConjugateCertificate.theorem1_13_coNPHard_packed
#check SLC.Routes.ConjugateCertificate.theorem1_13_inNP_of_shortCert
#check SLC.Routes.ConjugateCertificate.theorem1_13_npComplete
#check SLC.Routes.ConjugateCertificate.theorem1_13_coNPComplete

-- Wave 3: Quantitative Bernstein-Polya sufficiency and bit cutoffs (24, 27, 31, 32, 33).
#check SLC.Quantitative24.cutoffN_general_add_le_two_pow
#check SLC.Quantitative24.lemma26_quantitative_grid_cutoff
#check SLC.Quantitative24.lemma25_endpoint_radius_le_two_pow
#check SLC.Quantitative24.sample_eval_eq_bernPoly_eval
#check SLC.Quantitative24.vector_bernstein_polyKernel_real
#check SLC.Quantitative24.vector_bernstein_polyKernel_rat
#check SLC.Quantitative24.degree24_of_quantitative_grid
#check SLC.Quantitative24.DeletionTrace.theorem27_deletion_trace_rat
#check SLC.Quantitative24.theorem27_step_lemma25_polyBounded
#check SLC.Quantitative24.fixed_dim_block_count
#check SLC.Quantitative24.fixed_dim_testBits_affine
#check SLC.Quantitative24.theorem31_numbered_lemma25_polyBounded
#check SLC.Quantitative24.theorem31_fixed_dim_testBits_affine
#check SLC.Quantitative24.theorem32_lemma33_polynomial_space_cutoff
#check SLC.Quantitative24.theorem32_lemma33_polya_cutoff
#check SLC.Quantitative24.theorem32_lemma33_fixed_dim_linear_cutoff

-- Wave 3: Master classification table and exponential sharpness bounds (Theorem 1, 17, 29).
#check SLC.Master.encodeSSInstance_converse_bounds
#check SLC.Master.length_encLoopPacked_toLoop_le_poly
#check SLC.Master.length_encLoopPacked_depthLoop_le_poly
#check SLC.Master.theorem29_reduction_polyBounded
#check SLC.Master.theorem29_complete
#check SLC.Master.theorem1_part_i
#check SLC.Master.theorem1_part_ii
#check SLC.Master.theorem1_complete
#check SLC.Master.theorem17_complete
#check SLC.Master.sharpRows_bits_linear
#check SLC.Master.theorem17_exponential_bounds
#check SLC.Master.theorem17_concrete_nondegenerate
#check SLC.Master.theorem17_concrete_classification

-- Wave 4: Appendix A.2-A.5 conjugate elimination, field traces, root separation and unconditional rational covers.
#check SLC.Routes.LiftedPencil.liftedPencil_scale_row
#check SLC.Routes.LiftedPencil.evalPolyMat_liftedPencil_eq_zero_iff
#check SLC.Routes.LiftedPencil.lift_mixed_run
#check SLC.Routes.LiftedPencil.lift_over_run
#check SLC.Routes.LiftedPencil.lift_grid_run
#check SLC.Routes.LiftedPencil.lift_onGrid_run
#check SLC.Routes.LiftedPencil.recover_mixed_run
#check SLC.Routes.LiftedPencil.recover_grid_run
#check SLC.Routes.LiftedPencil.clear_rat_mixed
#check SLC.Routes.LiftedPencil.clear_rat_edge
#check SLC.Routes.CompanionOrbit.pencil_projection_with_scale
#check SLC.Routes.CompanionOrbit.stateStack_step
#check SLC.Routes.CompanionOrbit.stateStack_pow
#check SLC.Routes.CompanionOrbit.stateStack_zero_iff
#check SLC.Routes.CompanionOrbit.stateStack_mode_annihilate
#check SLC.Routes.CompanionOrbit.extract_cyclic_orbit
#check SLC.Routes.SpectralChain.specSet_ne_zero
#check SLC.Routes.SpectralChain.conjugate_mem_specSet
#check SLC.Routes.SpectralChain.projPolyMat_conjugate_eval
#check SLC.Routes.SpectralChain.spectralProj_idempotent
#check SLC.Routes.SpectralChain.spectralProj_on_genEigen
#check SLC.Routes.SpectralChain.sum_spectralProj_eq_one
#check SLC.Routes.SpectralChain.realSpectralProj_on_genEigen
#check SLC.Routes.SpectralChain.markerVec_mulVec
#check SLC.Routes.SpectralChain.markerVec_alpha_pow
#check SLC.Routes.SpectralChain.span_of_markerVec_ne_zero
#check SLC.Routes.PhaseRegularization.expPolySum_leading_pos
#check SLC.Routes.PhaseRegularization.expPolySum_cap_of_abs_le
#check SLC.Routes.PhaseRegularization.e_vec_dot_Pi_eq
#check SLC.Routes.PhaseRegularization.phase_regularize_keepW
#check SLC.Routes.GaloisTransport.exists_sol_subfield_of_ext
#check SLC.Routes.GaloisTransport.transport_mode_lift
#check SLC.Routes.GaloisTransport.remove_slower_conjugates
#check SLC.Routes.FieldTraceRealization.approx_at_id_small_at_conjugates
#check SLC.Routes.FieldTraceRealization.ratTraceEval_cast_complex
#check SLC.Routes.FieldTraceRealization.mem_real_span_of_subfield_ker
#check SLC.Routes.FieldTraceRealization.realize_type_b_mode
#check SLC.Routes.FreeAndTraceRounding.polyRowToWindow
#check SLC.Routes.FreeAndTraceRounding.distinct_rates_zero_iff
#check SLC.Routes.FreeAndTraceRounding.controlled_of_trace_and_free
#check SLC.Routes.FreeAndTraceRounding.combine_trace_and_free_rat
#check SLC.Routes.FreeAndTraceRounding.combine_trace_and_free_grid
#check SLC.Routes.ShortA5Bounds.a2Degree_polyBounded
#check SLC.Routes.ShortA5Bounds.int_poly_complex_root_le
#check SLC.Routes.ShortA5Bounds.int_poly_pos_root_sandwich
#check SLC.Routes.ShortA5Bounds.int_poly_root_separation
#check SLC.Routes.ShortA5Bounds.exists_short_dyadics_in_interval
#check SLC.Routes.ShortA5Bounds.number_field_linear_sol_bits
#check SLC.Routes.RationalComplete.real_mixed_nontermination_iff_a2Cert
#check SLC.Routes.RationalComplete.real_nontermination_iff_a2Cert
#check SLC.Routes.RationalComplete.rat_mixed_nontermination_iff_a2Cert
#check SLC.Routes.RationalComplete.rat_nontermination_iff_a2Cert
#check SLC.Routes.RationalComplete.rat_a2Cert_polyBounded_degree
#check SLC.Routes.RationalComplete.grid_mixed_nontermination_iff_a2Cert
#check SLC.Routes.RationalComplete.grid_nontermination_iff_a2Cert
#check SLC.Routes.RationalComplete.rows_rat_mixed_stabilizes
#check SLC.Routes.RationalComplete.rows_rat_stabilizes
#check SLC.Routes.RationalComplete.fe_rat_stabilizes
#check SLC.Routes.RationalComplete.rat_mixed_stabilizes
#check SLC.Routes.RationalComplete.rat_stabilizes
#check SLC.Routes.RationalComplete.rows_rat_mixed_terminating_cover
#check SLC.Routes.RationalComplete.rows_rat_terminating_cover
#check SLC.Routes.RationalComplete.fe_rat_terminating_cover
#check SLC.Routes.RationalComplete.rat_mixed_terminating_cover
#check SLC.Routes.RationalComplete.rat_terminating_cover

-- Wave 5: Unconditional single-tape Turing-machine complexity and Matveev logarithmic-period bounds.
#check SLC.Unconditional.Turing.turingCostModel
#check SLC.Unconditional.MatveevBounds.matveev_unit_circle_separation
#check SLC.Unconditional.MatveevBounds.lemma74_log_unconditional
#check SLC.Unconditional.MatveevBounds.quotient_periodic_height_log_bound
#check SLC.Unconditional.CookLevin.threeSATLang_npHard
#check SLC.Unconditional.CookLevin.subsetSumLang_npHard
#check SLC.Unconditional.Universal.subsetSumLang_npHard_turing
#check SLC.Unconditional.Universal.subsetSumNoLang_coNPHard_turing
#check SLC.Unconditional.Universal.boundedTapeRejectsLang_pspaceHard
#check SLC.Unconditional.Universal.emittedHorizonLang_exptimeHard
#check SLC.Unconditional.Universal.emittedThresholdLang_exptimeHard
#check SLC.Unconditional.Universal.tiledLang_nexptimeHard
#check SLC.Unconditional.Universal.squareTilingLang_nexptimeHard
#check SLC.Unconditional.theorem1_unconditional
#check SLC.Unconditional.theorem13_unconditional
#check SLC.Unconditional.theorem17_unconditional
#check SLC.Unconditional.corollary21_theorem27_29_unconditional
#check SLC.Unconditional.theorem24_degree_unconditional
#check SLC.Unconditional.theorem31_unconditional
#check SLC.Unconditional.theorem32_unconditional
#check SLC.Unconditional.lemma33_cutoff_unconditional
#check SLC.Unconditional.lemma34_unconditional
#check SLC.Unconditional.theorem39_unconditional
#check SLC.Unconditional.corollary41_unconditional
#check SLC.Unconditional.proposition43_unconditional
#check SLC.Unconditional.corollary44_unconditional
#check SLC.Unconditional.theorem45_46_unconditional
#check SLC.Unconditional.theorem48_unconditional
#check SLC.Unconditional.corollary49_unconditional
#check SLC.Unconditional.theorem50_unconditional
#check SLC.Unconditional.theorem51_unconditional
#check SLC.Unconditional.theorem52_unconditional
#check SLC.Unconditional.lemma53_unconditional
#check SLC.Unconditional.theorem54_unconditional
#check SLC.Unconditional.proposition55_unconditional
#check SLC.Unconditional.corollary64_unconditional
#check SLC.Unconditional.VerifiersB.proposition68_unconditional
#check SLC.Unconditional.prop68_cert_iff_unconditional
#check SLC.Concise.BranchingComplete.theorem65_structural
#check SLC.Unconditional.theorem65_one_successor_pspaceHard_unconditional
#check SLC.Unconditional.VerifiersB.oneSuccessorTermLang_inPSPACE
#check SLC.Unconditional.oneSuccessorTermLang_pspaceComplete_unconditional
#check SLC.Unconditional.fixedMatrixOneSuccessorTermLang_pspaceComplete_unconditional
#check SLC.Unconditional.theorem65_unconditional
#check SLC.Unconditional.lemma70_unconditional
#check SLC.Unconditional.lemma74_unconditional

namespace SLC.UnconditionalStatementTests

open Matrix

example : SLC.Master.Theorem17Classification SLC.Unconditional.Turing.turingCostModel :=
  SLC.Unconditional.theorem17_unconditional

example :
    SLC.Complexity.NPComplete SLC.Unconditional.Turing.turingCostModel SLC.Master.ratNontermLang ∧
    SLC.Complexity.NPComplete SLC.Unconditional.Turing.turingCostModel SLC.Master.realNontermLang ∧
    SLC.Complexity.CoNPComplete SLC.Unconditional.Turing.turingCostModel SLC.Master.ratTermLang ∧
    SLC.Complexity.CoNPComplete SLC.Unconditional.Turing.turingCostModel SLC.Master.realTermLang :=
  SLC.Unconditional.theorem1_unconditional.2

example :
    SLC.Complexity.PSPACEHard SLC.Unconditional.Turing.turingCostModel
      SLC.Concise.BranchingComplete.oneSuccessorTermLang :=
  SLC.Unconditional.theorem65_one_successor_pspaceHard_unconditional.2

example :
    SLC.Complexity.PSPACEComplete SLC.Unconditional.Turing.turingCostModel
      SLC.Concise.BranchingComplete.oneSuccessorTermLang :=
  SLC.Unconditional.oneSuccessorTermLang_pspaceComplete_unconditional

example :
    SLC.Complexity.PSPACEComplete SLC.Unconditional.Turing.turingCostModel
      (SLC.Concise.BranchingComplete.fixedMatrixOneSuccessorTermLang
        (t := SLC.Concise.BranchingComplete.commonT
          SLC.Unconditional.Universal.Q_U SLC.Unconditional.Universal.b_U)
        (SLC.Concise.BranchingComplete.commonM
          SLC.Unconditional.Universal.Q_U SLC.Unconditional.Universal.b_U)) :=
  SLC.Unconditional.fixedMatrixOneSuccessorTermLang_pspaceComplete_unconditional

example {n d b q s l u : ℕ}
    (hs : 0 < s) (hl : s ≤ 2 ^ l) (hn : n ≤ 2 ^ d)
    (hq : 0 < q) (hqb : q ≤ 2 ^ b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2 ^ b : ℤ))
    {x e : ℕ → Fin n → ℂ} (he : ∀ t i, ‖e t i‖ ≤ (2 : ℝ) ^ u)
    (no_root : ∀ z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots, z ^ s ≠ 1)
    (per : ∀ t, x (t + s) = x t)
    (rec : ∀ t, x (t + 1) = ((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)) *ᵥ x t + e t)
    (t : ℕ) :
    2 + ‖x t‖ ≤ (2 : ℝ) ^ (SLC.Unconditional.MatveevBounds.matveevWidth n d b l u) :=
  SLC.Unconditional.lemma74_unconditional hs hl hn hq hqb M hM he no_root per rec t

end SLC.UnconditionalStatementTests
