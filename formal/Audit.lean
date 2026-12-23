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
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Checked {modules} SLC modules. Axioms used: {state.axioms}"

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
