import SLC.RowMatrices
import SLC.PointRay

/-!
# Conditional termination at a point and along a ray

The upper bounds apply to every integer system with fixed rows and
arbitrary integer starting vector. They use the uniform primitive
recursive finite path test, so no branching bound is needed.

For the lower bounds, programs are numbered as in `SLC.Source`.
The hypothesis about simulation is stated separately from the
computability and completeness arguments.
-/

namespace SLC.Conditional

open Nat.Partrec (Code)
open Encodable Denumerable

def REComplete (P : ℕ → Prop) : Prop :=
  REPred P ∧ ∀ {α : Type} [Primcodable α] {Q : α → Prop}, REPred Q → Q ≤₀ P

def Pi2Complete (P : ℕ → Prop) : Prop :=
  Coding.Pi2 P ∧ ∀ {α : Type} [Primcodable α] {Q : α → Prop}, Coding.Pi2 Q → Q ≤₀ P

/-- Natural-number indices are decoded using the same universal
partial recursive evaluator as the source of the repeated trials. -/
def Domain (p e : ℕ) : Prop := ((ofNat Code p).eval e).Dom

def Total (p : ℕ) : Prop := ∀ e, Domain p e

theorem total_iff (p : ℕ) : Total p ↔ ¬ Source.SomeDivergence p := by
  simp only [Total, Domain, Source.SomeDivergence, Source.Diverges, not_exists, not_not]

/-- A single program has a complete halting domain. It unpairs its
input into a program and an argument, then runs that program. -/
theorem complete_domain : ∃ p, REComplete (Domain p) := by
  let universal (n : ℕ) := (ofNat Code n.unpair.1).eval n.unpair.2
  have hu : Partrec universal :=
    Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hu)
  refine ⟨encode c, (Code.eval_part.comp (Computable.const (ofNat Code (encode c)))
    Computable.id).dom_re, ?_⟩
  intro α inst Q hq
  obtain ⟨d, hd⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hq)
  refine ⟨fun x => Nat.pair (encode d) (encode x),
    Primrec₂.natPair.to_comp.comp (Computable.const _) Computable.encode, ?_⟩
  intro x
  unfold Domain
  rw [ofNat_encode, hc]
  simp only [universal, Nat.unpair_pair, ofNat_encode, hd, encodek₂, Part.coe_some, Part.bind_some]
  change Q x ↔ ∃ _ : Q x, True
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.choose⟩

theorem total_complete : Pi2Complete Total := by
  constructor
  · simp only [Coding.Pi2, total_iff, not_not]
    exact Source.membership
  · intro α inst Q hq
    obtain ⟨f, hf, spec⟩ := Source.hardness hq
    refine ⟨f, hf, fun x => ?_⟩
    rw [total_iff, ← spec]
    exact not_not.symm

theorem REComplete.undecidable {P : ℕ → Prop} (complete : REComplete P) :
    ¬ ComputablePred P := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible
      (complete.2 (ComputablePred.halting_problem_re 0)) h)

theorem Pi2Complete.undecidable {P : ℕ → Prop} (complete : Pi2Complete P) :
    ¬ ComputablePred P := by
  intro h
  have dec := ComputablePred.computable_of_manyOneReducible (complete.2 total_complete.1) h
  exact Source.neither_re.2 (dec.of_eq total_iff).to_re

/-! ## The finite witness predicate at a specified start -/

variable {d r : ℕ}

/-- Mathlib's integer encoding interleaves the two signs. -/
private theorem sign_code (z : ℤ) :
    encode z = 2*z.toNat + (2*(-z).toNat - 1) := by
  cases z with
  | ofNat n =>
    change 2*n = 2*(n : ℤ).toNat + (2*(-(n : ℤ)).toNat - 1)
    omega
  | negSucc n =>
    change 2*n+1 = _
    omega

private theorem parts_pr :
    (Primrec fun z : ℤ => z.toNat) ∧ (Primrec fun z : ℤ => (-z).toNat) := by
  have enc : Primrec fun z : ℤ => encode z := Primrec.encode
  have half := Primrec.nat_div.comp enc (Primrec.const 2)
  have even := Primrec.eq.comp (Primrec.nat_mul.comp (Primrec.const 2) half) enc
  constructor
  · apply (Primrec.ite even half (Primrec.const 0)).of_eq
    intro z
    rw [sign_code]
    split <;> omega
  · apply (Primrec.ite even (Primrec.const 0) (Primrec.nat_add.comp half (Primrec.const 1))).of_eq
    intro z
    rw [sign_code]
    split <;> omega

private theorem pack_pr {α : Type} [Primcodable α] (n : ℕ) (f : α → ℕ → ℕ)
    (hf : ∀ i < n, Primrec fun a => f a i) :
    Primrec fun a => Coding.pack n (f a) := by
  induction n generalizing f with
  | zero => exact Primrec.const _
  | succ n ih =>
    exact Primrec₂.natPair.comp (hf 0 (by omega))
      (ih (fun a j => f a (j+1)) fun i hi => hf (i+1) (by omega))

/-- Convert a raw integer vector to the code used by the path checker. -/
theorem vecCode_pr : Primrec fun z : Vec d => Coding.vecCode z := by
  unfold Coding.vecCode
  apply pack_pr
  intro i hi
  simp only [dif_pos hi]
  have at_i : Primrec fun z : Vec d => z ⟨i,hi⟩ :=
    Primrec.fin_app.comp Primrec.id (Primrec.const _)
  exact Primrec₂.natPair.comp (parts_pr.1.comp at_i) (parts_pr.2.comp at_i)

private theorem exists_re {α : Type} [Primcodable α] {R : α × ℕ → Prop}
    (hr : ComputablePred R) : REPred fun a => ∃ n, R (a,n) := by
  obtain ⟨b, hb, rfl⟩ := ComputablePred.computable_iff.mp hr
  have find : Partrec fun a : α => Nat.rfind fun n => Part.some (b (a,n)) :=
    Partrec.rfind hb.to₂.partrec₂
  apply find.dom_re.of_eq
  intro a
  simp only [Nat.rfind_dom, Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  exact exists_congr fun _ => eq_comm

variable (P : Rows d r)

/-- Every execution from this particular integer state terminates. -/
def Terminates (z : Vec d) : Prop := ¬ RunFrom P.Step z

theorem run_iff (z : Vec d) :
    RunFrom P.Step z ↔ ∀ n, Coding.cert P.toInput (Coding.vecCode z) n := by
  rw [P.fixed_start]
  simp only [Deep, Coding.cert_iff, P.decode_step, Coding.vec_code]

private theorem specialize {D : Type} [Primcodable D] (f : D → ℕ) (hf : Primrec f)
    (R : Coding.Input → ℕ → ℕ → Prop)
    (hr : PrimrecPred fun a : (Coding.Input × ℕ) × ℕ => R a.1.1 a.1.2 a.2)
    (q : Coding.Input) : PrimrecPred fun a : D × ℕ => R q (f a.1) a.2 := by
  have pr : Primrec fun a : D × ℕ => ((q, f a.1), a.2) :=
    ((Primrec.const q).pair (hf.comp Primrec.fst)).pair Primrec.snd
  exact hr.comp pr

theorem certificate_pr (q : Coding.Input) (m : ℕ) :
    PrimrecPred fun a : Vec m × ℕ => Coding.cert q (Coding.vecCode a.1) a.2 :=
  specialize _ vecCode_pr Coding.cert Coding.test_primitive_recursive q

/-- The full set of terminating starts of a fixed loop is recursively enumerable. -/
theorem termination_re : REPred (Terminates P) := by
  apply (exists_re (certificate_pr P.toInput d).not.computablePred).of_eq
  intro z
  simp only [Terminates, run_iff, not_forall]

/-! ## Two variable coordinates of the initial state -/

/-- The two indices are coordinates of the same starting vector.
The upper bounds also hold if they coincide. -/
def start (z : Vec d) (i j : Fin d) (u v : ℕ) : Vec d :=
  z + (u : ℤ) • Rows.unitVec i + (v : ℤ) • Rows.unitVec j

private theorem shift_pr (c : ℤ) : Primrec fun n : ℕ => c + (n : ℤ) := by
  have pos := Primrec.nat_add.comp (Primrec.const c.toNat) Primrec.id
  have neg : Primrec fun _ : ℕ => (-c).toNat := Primrec.const _
  have twicePos := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp pos neg)
  have twiceNeg := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp neg pos)
  apply Primrec.encode_iff.mp
  apply (Primrec.nat_add.comp twicePos (Primrec.nat_sub.comp twiceNeg (Primrec.const 1))).of_eq
  intro n
  rw [sign_code]
  simp only [id]
  omega

variable (z : Vec d) (i j : Fin d)

theorem start_pr : Primrec fun a : ℕ × ℕ => start z i j a.1 a.2 := by
  have coord (t : Fin d) : Primrec fun a : ℕ × ℕ => start z i j a.1 a.2 t := by
    let h := shift_pr (z t)
    by_cases hi : i = t <;> by_cases hj : j = t
    · apply (h.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)).of_eq
      intro a
      simp [start, Rows.unitVec, hi, hj, add_assoc]
    · apply (h.comp Primrec.fst).of_eq
      intro a
      simp [start, Rows.unitVec, hi, hj]
    · apply (h.comp Primrec.snd).of_eq
      intro a
      simp [start, Rows.unitVec, hi, hj]
    · apply (Primrec.const (z t)).of_eq
      intro a
      simp [start, Rows.unitVec, hi, hj]
  have hc := (Primrec.fin_curry₁ (f := fun t (a : ℕ × ℕ) => start z i j a.1 a.2 t)).mpr coord
  exact Primrec.fin_curry.mpr (Primrec₂.mk (hc.comp Primrec.snd Primrec.fst))

def Point (u v : ℕ) := Terminates P (start z i j u v)

def Ray (u : ℕ) := ∀ v, Point P z i j u v

theorem point_upper (u : ℕ) : REPred (Point P z i j u) := by
  have pr : Primrec fun v => start z i j u v :=
    (start_pr z i j).comp ((Primrec.const u).pair Primrec.id)
  exact Partrec.comp (termination_re P) pr.to_comp

private theorem extend {α : Type} [Primcodable α] (T : α → ℕ → Prop)
    (ht : PrimrecPred fun a : α × ℕ => T a.1 a.2)
    (g : ℕ × ℕ → α) (hg : Primrec g) :
    PrimrecPred fun a : (ℕ × ℕ) × ℕ => T (g a.1) a.2 :=
  ht.comp ((hg.comp Primrec.fst).pair Primrec.snd)

theorem ray_upper : Coding.Pi2 (Ray P z i j) := by
  have pr := extend (fun (x : Vec d) n => Coding.cert P.toInput (Coding.vecCode x) n)
    (certificate_pr P.toInput d) _ (start_pr z i j)
  refine ⟨_, pr.computablePred, fun u => ?_⟩
  simp only [Ray, Point, Terminates, not_forall, not_not]
  simp only [run_iff]

/-! ## The two many-one reductions -/

open SLC.PointRay (A B tau)

private theorem power_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem A_pr : Primrec A := by
  have quadratic := Primrec.nat_mul.comp (Primrec.const 2)
    (power_pr.comp Primrec.id (Primrec.const 2))
  have linear := Primrec.nat_mul.comp (Primrec.const 7) Primrec.id
  have time : Primrec tau :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 8) quadratic) linear
  exact power_pr.comp (Primrec.const 2) time

theorem B_pr (p : ℕ) : Primrec (B p) :=
  A_pr.comp (Primrec.nat_add.comp (Primrec.const (p+1)) Primrec.id)

/-- The outstanding simulation interface. The reader predicate includes
the guard on the source of the marked edge and both loading stages. -/
def Simulates : Prop :=
  ∀ u v, RunFrom P.Step (start z i j u v) ↔ PointRay.Runs Source.Diverges u v

/-- The interface is equivalent to the displayed equation in the paper. -/
theorem simulation_iff :
    Simulates P z i j ↔
      ∀ u v, RunFrom P.Step (start z i j u v) ↔
        ∃ p e, u = A p ∧ v = B p e ∧ Source.Diverges p e := by
  simp only [Simulates, PointRay.point_ray]

variable {P z i j}

/-- At a fixed program number the second marker codes the input. -/
theorem point_reduction (sim : Simulates P z i j) (p : ℕ) :
    Domain p ≤₀ Point P z i j (A p) := by
  refine ⟨B p, (B_pr p).to_comp, fun e => ?_⟩
  unfold Point Terminates
  rw [sim, PointRay.point]
  exact not_not.symm

theorem ray_reduction (sim : Simulates P z i j) : Total ≤₀ Ray P z i j := by
  refine ⟨A, A_pr.to_comp, fun p => ?_⟩
  unfold Simulates at sim
  simp only [Ray, Point, Terminates, sim, PointRay.ray, Total, Domain, Source.Diverges, not_not]

theorem point_complete (sim : Simulates P z i j) :
    ∃ u, REComplete (Point P z i j u) := by
  obtain ⟨p, hp⟩ := complete_domain
  refine ⟨A p, point_upper P z i j _, ?_⟩
  intro α inst Q hq
  exact (hp.2 hq).trans (point_reduction sim p)

theorem ray_complete (sim : Simulates P z i j) : Pi2Complete (Ray P z i j) := by
  refine ⟨ray_upper P z i j, ?_⟩
  intro α inst Q hq
  exact (total_complete.2 hq).trans (ray_reduction sim)

theorem undecidable (sim : Simulates P z i j) : ¬ ComputablePred (Terminates P) := by
  obtain ⟨u, hu⟩ := point_complete sim
  have red : Point P z i j u ≤₀ Terminates P :=
    ⟨start z i j u, ((start_pr z i j).comp ((Primrec.const u).pair Primrec.id)).to_comp,
      fun _ => Iff.rfl⟩
  exact fun h => hu.undecidable (ComputablePred.computable_of_manyOneReducible red h)

end SLC.Conditional
