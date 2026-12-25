import SLC.Paper.IntegerHullComplete
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Complete Lemma 30 across all hulls and all depths

Assembles the full quantitative and structural content of Lemma 30:
1. Explicit affine scaling `(4n+1)b + ρ + c_n` of the integer bit-length bound
   (linear in `b + ρ` for fixed `n`), and `rayExponent n b + 1` bit bounds on
   normalized rational point generators.
2. Exact finite generation `P_I = conv V + rec P` with bounded integer edges
   over both `ℚ` and `ℝ`, including empty relations.
3. Carathéodory compression to at most `2n+1` point generators for both `P_I`
   and `P`, preserving depth at every `d : ℕ` (including `d = 0`), infinite
   depth, and the exact `WithTop ℕ` least depth over `ℤ`, `ℚ`, and `ℝ`.
-/

namespace SLC.IntegerHull

open Finset Separations

variable {n r b ρ : ℕ}

section BitBounds

theorem rayExponent_affine (n b : ℕ) :
    Box.rayExponent n b = (4 * n + 1) * b + Box.rayExponent n 0 := by
  unfold Box.rayExponent
  ring

theorem edgeBits_affine (n b ρ : ℕ) :
    Box.edgeBits n b ρ = (4 * n + 1) * b + ρ + Box.edgeBits n 0 0 := by
  unfold Box.edgeBits
  rw [rayExponent_affine]
  ring

/-- A rational edge fits in `width` magnitude bits if it admits a common
positive denominator `< 2 ^ width` and integer numerators with `natAbs < 2 ^ width`. -/
def RatPointFits (width : ℕ) (z : QEdge n) : Prop :=
  ∃ (num : ZEdge n) (den : ℕ), 0 < den ∧ den < 2 ^ width ∧
    Box.Fits width num ∧ z = (den : ℚ)⁻¹ • liftPair num

theorem point_ratPointFits {P : Rows n r} (p : Box.Point P (Box.bound n (2 ^ b))) :
    RatPointFits (Box.rayExponent n b + 1) p.normalized := by
  have pow_lt : 2 ^ Box.rayExponent n b < 2 ^ (Box.rayExponent n b + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have bpow := Box.bound_pow n b
  refine ⟨p.num, p.den, p.pos, p.property.2.2.1.trans_lt (bpow.trans_lt pow_lt),
    ⟨fun j => (p.property.1.1 j).trans_lt (bpow.trans_lt pow_lt),
      fun j => (p.property.1.2 j).trans_lt (bpow.trans_lt pow_lt)⟩, rfl⟩

end BitBounds

section RealHull

abbrev RVec (n : ℕ) := Fin n → ℝ
abbrev REdge (n : ℕ) := RVec n × RVec n

noncomputable def realCastVec (x : Vec n) : RVec n := fun j => x j

noncomputable def realLiftPair : ZEdge n →+ REdge n where
  toFun z := (realCastVec z.1, realCastVec z.2)
  map_zero' := by ext <;> simp [realCastVec]
  map_add' a b := by ext <;> simp [realCastVec]

theorem realLiftPair_apply (x y : Vec n) :
    realLiftPair (x, y) = (realCastVec x, realCastVec y) := rfl

noncomputable def realOfQEdge (z : QEdge n) : REdge n :=
  (Transfer.up z.1, Transfer.up z.2)

theorem realOfQEdge_add (x y : QEdge n) :
    realOfQEdge (x + y) = realOfQEdge x + realOfQEdge y := by
  ext <;> simp [realOfQEdge, Transfer.up]

theorem realOfQEdge_sub (x y : QEdge n) :
    realOfQEdge (x - y) = realOfQEdge x - realOfQEdge y := by
  ext <;> simp [realOfQEdge, Transfer.up]

theorem realOfQEdge_smul (t : ℚ) (x : QEdge n) :
    realOfQEdge (t • x) = (t : ℝ) • realOfQEdge x := by
  ext <;> simp [realOfQEdge, Transfer.up]

theorem realOfQEdge_liftPair (z : ZEdge n) :
    realOfQEdge (liftPair z) = realLiftPair z := by
  ext <;> simp [realOfQEdge, realLiftPair, liftPair, Transfer.up, castVec, realCastVec]

/-- The real convex hull of the images of admissible points. -/
def RealConv {α X : Type} [AddCommGroup X] [Module ℝ X]
    (s : α → Prop) (f : α → X) (x : X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → α) (w : I → ℝ),
    (∀ i, s (z i)) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f (z i) = x

theorem RealConv.single {α X : Type} [AddCommGroup X] [Module ℝ X]
    {s : α → Prop} {f : α → X} {z : α} (hz : s z) : RealConv s f (f z) :=
  ⟨Unit, inferInstance, fun _ => z, fun _ => 1, fun _ => hz, fun _ => zero_le_one,
    by simp, by simp⟩

theorem RealConv.combine {α X : Type} [AddCommGroup X] [Module ℝ X]
    {s : α → Prop} {f : α → X} {I : Type} [Fintype I] (v : I → X) (w : I → ℝ)
    (hv : ∀ i, RealConv s f (v i)) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) :
    RealConv s f (∑ i, w i • v i) := by
  unfold RealConv at hv
  choose J inst u a hu ha m e using hv
  letI : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i, inferInstance, fun p => u p.1 p.2, fun p => w p.1 * a p.1 p.2,
    fun p => hu p.1 p.2, fun p => mul_nonneg (hw _) (ha _ _), ?_, ?_⟩
  · simp only [Fintype.sum_sigma, ← mul_sum, m, mul_one, mass]
  · simp only [Fintype.sum_sigma, mul_smul, ← Finset.smul_sum, e]

theorem RealConv.mix {α X : Type} [AddCommGroup X] [Module ℝ X]
    {s : α → Prop} {f : α → X} {x y : X} (hx : RealConv s f x) (hy : RealConv s f y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a + b = 1) :
    RealConv s f (a • x + b • y) := by
  let z (i : Bool) := if i then x else y
  let w (i : Bool) := if i then a else b
  have h := RealConv.combine (s := s) (f := f) z w (by intro i; cases i <;> assumption)
    (by intro i; cases i <;> assumption) (by simpa [w] using ab)
  simpa [w, z] using h

theorem real_fixed_weights {I X : Type} [Fintype I] [AddCommGroup X] [Module ℝ X]
    (v : I → X) (x : X) :
    RealConv (fun _ => True) v x ↔
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · rintro ⟨J, inst, u, a, _, ha, mass, rfl⟩
    let w (i : I) := ∑ j, if u j = i then a j else 0
    refine ⟨w, fun i => sum_nonneg fun j _ => ?_, ?_, ?_⟩
    · split
      · exact ha _
      · exact le_rfl
    · unfold w
      rw [sum_comm]
      simp [mass]
    · simp only [w, sum_smul, ite_smul, zero_smul]
      rw [sum_comm]
      simp
  · rintro ⟨w, hw, mass, e⟩
    exact ⟨I, inferInstance, id, w, fun _ => trivial, hw, mass, e⟩

/-- Integer edge hull, interpreted over `ℝ`. -/
noncomputable def realHull (P : Rows n r) (x y : RVec n) : Prop :=
  RealConv (valid P) realLiftPair (x, y)

noncomputable def realForm (P : Rows n r) (i : Fin r) : REdge n →ₗ[ℝ] ℝ where
  toFun z := Chain.row (fun j => (P.A i j : ℝ)) z.1 +
    Chain.row (fun j => (P.B i j : ℝ)) z.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' t x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]

theorem realForm_realLiftPair (P : Rows n r) (i : Fin r) (z : ZEdge n) :
    realForm P i (realLiftPair z) = (P.lhs i z : ℝ) := by
  rcases z with ⟨x, y⟩
  rw [Rows.lhs_eq]
  push_cast
  rfl

theorem realForm_realOfQEdge (P : Rows n r) (i : Fin r) (z : QEdge n) :
    realForm P i (realOfQEdge z) = (form P i z : ℝ) := by
  simp [realForm, form, realOfQEdge, Transfer.up, Chain.row_apply]

def RealRay (P : Rows n r) (z : REdge n) : Prop :=
  ∀ i, 0 ≤ realForm P i z

/-- Real convex combination of point generators plus a real recession direction. -/
def RealGenerated (P : Rows n r) {I : Type} (v : I → REdge n) (z : REdge n) : Prop :=
  ∃ y, RealConv (fun _ => True) v y ∧ RealRay P (z - y)

theorem RealGenerated.feasible {I : Type} {P : Rows n r} {v : I → REdge n}
    (ok : ∀ i, Over ℝ P (v i).1 (v i).2) {z : REdge n} (h : RealGenerated P v z) :
    Over ℝ P z.1 z.2 := by
  obtain ⟨y, ⟨J, inst, u, w, _, hw, mass, rfl⟩, ray⟩ := h
  intro i
  change (P.rhs i : ℝ) ≤ realForm P i z
  have hr := ray i
  rw [map_sub] at hr
  apply le_trans _ (sub_nonneg.mp hr)
  rw [map_sum]
  calc
    (P.rhs i : ℝ) = ∑ j, w j * (P.rhs i : ℝ) := by rw [← sum_mul, mass, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => by
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (ok (u j) i) (hw j)

private theorem exists_height (P : Rows n r) : ∃ H : ℕ, 1 ≤ H ∧ Box.Height P H := by
  let f : Fin r → ℕ := fun i =>
    (P.rhs i).natAbs + ∑ j : Fin n, ((P.A i j).natAbs + (P.B i j).natAbs)
  refine ⟨1 + ∑ i, f i, Nat.le_add_right _ _, fun i => ⟨?_, fun j => ?_, fun j => ?_⟩⟩
  · have hi : f i ≤ ∑ i, f i := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.le_add_right _ _).trans (hi.trans (Nat.le_add_left _ _))
  · have hj : (P.A i j).natAbs + (P.B i j).natAbs ≤
        ∑ j : Fin n, ((P.A i j).natAbs + (P.B i j).natAbs) :=
      single_le_sum (f := fun j => (P.A i j).natAbs + (P.B i j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hi : f i ≤ ∑ i, f i := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.le_add_right _ _).trans (hj.trans ((Nat.le_add_left _ _).trans
      (hi.trans (Nat.le_add_left _ _))))
  · have hj : (P.A i j).natAbs + (P.B i j).natAbs ≤
        ∑ j : Fin n, ((P.A i j).natAbs + (P.B i j).natAbs) :=
      single_le_sum (f := fun j => (P.A i j).natAbs + (P.B i j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hi : f i ≤ ∑ i, f i := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.le_add_left _ _).trans (hj.trans ((Nat.le_add_left _ _).trans
      (hi.trans (Nat.le_add_left _ _))))

section RealCone

private noncomputable def valueR {C : Type} [Fintype C] (a : C → ℤ) : (C → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (a j : ℝ) * x j
  map_add' x y := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem valueR_eq {C : Type} [Fintype C] (a : C → ℤ) (x : C → ℝ) :
    valueR a x = ∑ j, (a j : ℝ) * x j := rfl

private noncomputable def upR {C : Type} (u : C → ℤ) : C → ℝ := fun j => u j

private theorem valueR_upR {C : Type} [Fintype C] (a u : C → ℤ) :
    valueR a (upR u) = (Box.value a (Box.up u) : ℝ) := by
  simp [valueR_eq, upR, Box.value_eq, Box.up]

private def FeasibleR {C I : Type} [Fintype C] (M : I → C → ℤ) (x : C → ℝ) : Prop :=
  ∀ i, 0 ≤ valueR (M i) x

private noncomputable def activeR {C I : Type} [Fintype C] [Fintype I]
    (M : I → C → ℤ) (x : C → ℝ) : Finset I :=
  letI := Classical.propDecidable
  univ.filter fun i => valueR (M i) x ≠ 0

private theorem mem_activeR {C I : Type} [Fintype C] [Fintype I]
    {M : I → C → ℤ} {x : C → ℝ} {i : I} :
    i ∈ activeR M x ↔ valueR (M i) x ≠ 0 := by
  classical
  simp [activeR]

private theorem small_kernelR {C I : Type} [Fintype C] [Fintype I]
    (M : I → C → ℤ) {H : ℕ} (height : ∀ i j, (M i j).natAbs ≤ H)
    (S : Finset I) (x : C → ℝ) (ne : x ≠ 0) (hx : ∀ i ∈ S, valueR (M i) x = 0) :
    ∃ u : C → ℤ, upR u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ Box.radius (Fintype.card C) H) ∧
      ∀ i ∈ S, valueR (M i) (upR u) = 0 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
  let x' : C → ℝ := (x k)⁻¹ • x
  have hxk : x' k = 1 := by simp [x', inv_mul_cancel₀ hk]
  have hx' : ∀ i ∈ S, valueR (M i) x' = 0 := fun i hi => by
    simp [x', map_smul, hx i hi]
  let proj : (C → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y => y k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : Unit ⊕ S ⊕ S → (C → ℚ) →ₗ[ℚ] ℚ :=
    Sum.elim (fun _ => proj) (Sum.elim (fun i => Box.value (M i.val))
      (fun i => -Box.value (M i.val)))
  let rhs : Unit ⊕ S ⊕ S → ℚ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) (fun _ => 0))
  have rat_sol : ∃ y : C → ℚ, ∀ a, rhs a ≤ L a y := by
    by_contra no
    obtain ⟨w, hnn, hzero, hpos⟩ := (SLC.Paper.farkas L rhs).mp no
    have pos0 : (0 : ℚ) < w (.inl ()) := by
      simpa [rhs, Fintype.sum_sum_type] using hpos
    have col_zero (j : C) : (if j = k then w (.inl ()) else 0) +
        ∑ i : S, (w (.inr (.inl i)) - w (.inr (.inr i))) * (M i.val j : ℚ) = 0 := by
      let ej : C → ℚ := fun t => if t = j then 1 else 0
      have hz := hzero ej
      dsimp only [L] at hz
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at hz
      simp only [Sum.elim_inl, Sum.elim_inr, proj, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.neg_apply, ej, Box.value_eq, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, ↓reduceIte] at hz
      have eqj : ∑ i : S, w (.inr (.inl i)) * (M i.val j : ℚ) +
          ∑ i : S, w (.inr (.inr i)) * -(M i.val j : ℚ) =
          ∑ i : S, (w (.inr (.inl i)) - w (.inr (.inr i))) * (M i.val j : ℚ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        ring
      rw [eqj] at hz
      have hif : (if j = k then w (.inl ()) else 0) =
          (if k = j then w (.inl default) else 0) := by
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, ne_comm.mp hjk]
      rw [hif]
      exact hz
    have real_eq : (w (.inl ()) : ℝ) * x' k +
        ∑ i : S, ((w (.inr (.inl i)) : ℝ) - w (.inr (.inr i))) * valueR (M i.val) x' = 0 := by
      have step1 : (∑ j : C, ((if j = k then (w (.inl ()) : ℝ) else 0) +
          ∑ i : S, ((w (.inr (.inl i)) : ℝ) - w (.inr (.inr i))) * (M i.val j : ℝ)) * x' j) = 0 := by
        apply sum_eq_zero
        intro j _
        have cj : ((if j = k then (w (.inl ()) : ℝ) else 0) +
            ∑ i : S, ((w (.inr (.inl i)) : ℝ) - w (.inr (.inr i))) * (M i.val j : ℝ)) = 0 := by
          have := congrArg (Rat.cast (K := ℝ)) (col_zero j)
          simpa [apply_ite (Rat.cast (K := ℝ))] using this
        rw [cj, zero_mul]
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte] at step1
      rw [← step1]
      congr 1
      simp only [valueR_eq, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    have s_zero : ∑ i : S, ((w (.inr (.inl i)) : ℝ) - w (.inr (.inr i))) * valueR (M i.val) x' = 0 :=
      sum_eq_zero fun i _ => by rw [hx' i.val i.property, mul_zero]
    rw [hxk, mul_one, s_zero, add_zero] at real_eq
    exact (Rat.cast_pos.mpr pos0).ne' real_eq
  obtain ⟨y, hy⟩ := rat_sol
  have hyk : (1 : ℚ) ≤ y k := hy (.inl ())
  have yne : y ≠ 0 := fun h0 => by rw [h0] at hyk; norm_num at hyk
  have hyS : ∀ i ∈ S, Box.value (M i) y = 0 := fun i hi => by
    have h1 : 0 ≤ Box.value (M i) y := hy (.inr (.inl ⟨i, hi⟩))
    have h2 : 0 ≤ -Box.value (M i) y := hy (.inr (.inr ⟨i, hi⟩))
    linarith
  obtain ⟨u, nu, small, ker⟩ := Box.small_kernel M height S y yne hyS
  refine ⟨u, ?_, small, fun i hi => ?_⟩
  · intro hu
    apply nu
    funext j
    have hj : (u j : ℝ) = 0 := congrFun hu j
    have hzj : u j = 0 := Int.cast_eq_zero.mp hj
    simp [Box.up, hzj]
  · rw [valueR_upR, ker i hi, Rat.cast_zero]

private theorem cutR {C I : Type} [Fintype C] [Fintype I]
    {M : I → C → ℤ} {x y : C → ℝ} (ok : FeasibleR M x) (flat : activeR M y ⊆ activeR M x)
    (pos : ∃ i, 0 < valueR (M i) y) :
    ∃ t : ℝ, 0 < t ∧ FeasibleR M (x - t • y) ∧ activeR M (x - t • y) ⊂ activeR M x := by
  classical
  let S := univ.filter fun i => 0 < valueR (M i) y
  obtain ⟨j, hj⟩ := pos
  let f (i : I) := valueR (M i) x / valueR (M i) y
  obtain ⟨k, hk, least⟩ := exists_min_image S f ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have p := (mem_filter.mp hk).2
  have mem : k ∈ activeR M x := flat (mem_activeR.mpr p.ne')
  have hp : 0 < f k := div_pos (lt_of_le_of_ne' (ok k) (mem_activeR.mp mem)) p
  refine ⟨f k, hp, fun i => ?_, ?_, ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
    rcases lt_or_ge 0 (valueR (M i) y) with hi | hi
    · exact (le_div_iff₀ hi).mp (least i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le hi).trans (ok i)
  · intro i hi
    by_contra no
    have eq : valueR (M i) x = 0 := by_contra fun bad => no (mem_activeR.mpr bad)
    have ey : valueR (M i) y = 0 := by_contra fun bad => no (flat (mem_activeR.mpr bad))
    exact (mem_activeR.mp hi) (by rw [map_sub, map_smul, ey, eq, smul_zero, sub_zero])
  · intro sub
    apply mem_activeR.mp (sub mem)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    exact (div_mul_cancel₀ _ p.ne').symm

private theorem small_rayR {C I : Type} [Fintype C] [Fintype I]
    {M : I → C → ℤ} {H : ℕ} (height : ∀ i j, (M i j).natAbs ≤ H)
    {x : C → ℝ} (ok : FeasibleR M x) (ne : x ≠ 0) :
    ∃ u : C → ℤ, upR u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ Box.radius (Fintype.card C) H) ∧
      FeasibleR M (upR u) ∧ activeR M (upR u) ⊆ activeR M x := by
  classical
  let S : Set (C → ℝ) := {y | FeasibleR M y ∧ y ≠ 0 ∧ activeR M y ⊆ activeR M x}
  obtain ⟨z, hz, least⟩ := Set.IsPWO.exists_minimalFor (fun y => (activeR M y).card) S
    (Set.isPWO_of_wellQuasiOrderedLE _) ⟨x, ok, ne, Subset.rfl⟩
  let T := univ.filter fun i => valueR (M i) z = 0
  obtain ⟨u, nu, small, kernel⟩ := small_kernelR M height T z hz.2.1
    (fun _ hi => (mem_filter.mp hi).2)
  have sub : activeR M (upR u) ⊆ activeR M z := by
    intro i hi
    exact mem_activeR.mpr fun e => (mem_activeR.mp hi) (kernel i (mem_filter.mpr ⟨mem_univ _, e⟩))
  by_cases good : FeasibleR M (upR u)
  · exact ⟨u, nu, small, good, sub.trans hz.2.2⟩
  have neg : ∀ i, valueR (M i) (upR u) ≤ 0 := by
    intro i
    by_contra! pos
    obtain ⟨t, ht, p, ss⟩ := cutR hz.1 sub ⟨i, pos⟩
    have nz : z - t • upR u ≠ 0 := by
      intro eq
      apply good
      intro j
      have l := hz.1 j
      rw [sub_eq_zero.mp eq, map_smul, smul_eq_mul] at l
      exact nonneg_of_mul_nonneg_right l ht
    have strict := card_lt_card ss
    exact strict.not_ge (least ⟨p, nz, ss.1.trans hz.2.2⟩ strict.le)
  have cast : upR (-u) = -upR u := by ext; simp [upR]
  refine ⟨-u, by rw [cast]; exact neg_ne_zero.mpr nu,
    fun j => by simpa using small j, ?_, ?_⟩
  · intro i
    rw [cast, map_neg]
    exact neg_nonneg.mpr (neg i)
  · rw [cast]
    intro i hi
    exact hz.2.2 (sub (by simpa [mem_activeR] using hi))

private theorem expansionR {C I : Type} [Fintype C] [Fintype I]
    {M : I → C → ℤ} {H : ℕ} (height : ∀ i j, (M i j).natAbs ≤ H)
    (det : ∀ x : C → ℝ, (∀ i, valueR (M i) x = 0) → x = 0)
    {x : C → ℝ} (ok : FeasibleR M x) :
    ∃ (J : Type) (_ : Fintype J) (u : J → C → ℤ) (w : J → ℝ),
      (∀ j, FeasibleR M (upR (u j))) ∧
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j • upR (u j) = x := by
  classical
  suffices aux : ∀ m : ℕ, ∀ z, FeasibleR M z → (activeR M z).card ≤ m →
      ∃ (J : Type) (_ : Fintype J) (u : J → C → ℤ) (w : J → ℝ),
        (∀ j, FeasibleR M (upR (u j))) ∧
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j • upR (u j) = z from
    aux _ x ok (card_le_univ _)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z hz bound
    by_cases zero : z = 0
    · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun j => Empty.elim j,
        fun j => Empty.elim j, by simp [zero]⟩
    obtain ⟨a, ne, _, good, sub⟩ := small_rayR height hz zero
    have pos : ∃ i, 0 < valueR (M i) (upR a) := by
      by_contra! neg
      exact ne (det _ fun i => le_antisymm (neg i) (good i))
    obtain ⟨t, ht, p, ss⟩ := cutR hz sub pos
    obtain ⟨J, inst, u, w, feas, hw, eq⟩ := ih _ ((card_lt_card ss).trans_le bound) _ p le_rfl
    let v : Option J → C → ℤ := fun i => Option.elim i a u
    let b : Option J → ℝ := fun i => Option.elim i t w
    refine ⟨Option J, inferInstance, v, b, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact good
      · exact feas i
    · rintro (_ | i)
      · exact ht.le
      · exact hw i
    · rw [Fintype.sum_option]
      change t • upR a + (∑ i, w i • upR (u i)) = z
      rw [eq, add_sub_cancel]

private noncomputable def projR {n : ℕ} : (Box.Col n → ℝ) →ₗ[ℝ] REdge n where
  toFun x := (fun j => x (Box.src j) - x (Box.negSrc j),
    fun j => x (Box.tgt j) - x (Box.negTgt j))
  map_add' x y := by ext <;> simp <;> ring
  map_smul' t x := by ext <;> simp [mul_sub]

private theorem lift_projR (x : Box.Col n → ℤ) :
    realLiftPair (Box.projZ x) = projR (upR x) := by
  rw [show Box.projZ x = ((Box.projZ x).1, (Box.projZ x).2) from rfl, realLiftPair_apply]
  ext <;> simp [realCastVec, Box.projZ, projR, upR]

private theorem unit_valueR (P : Rows n r) (i : Box.Col n) (x : Box.Col n → ℝ) :
    valueR (Box.matrix P (.inl i)) x = x i := by
  simp [Box.matrix, valueR_eq, ite_mul, apply_ite (fun q : ℤ => (q : ℝ))]

private theorem feasible_iffR (P : Rows n r) (x : Box.Col n → ℝ) :
    FeasibleR (Box.matrix P) x ↔ (∀ j, 0 ≤ x j) ∧
      ∀ i, x Box.head * P.rhs i ≤ realForm P i (projR x) := by
  have eq (i : Fin r) :
      valueR (Box.matrix P (.inr i)) x =
        realForm P i (projR x) - x Box.head * P.rhs i := by
    simp only [valueR_eq, Box.matrix, Box.entries, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_unique, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib,
      realForm, projR, Chain.row_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Box.src, Box.negSrc, Box.tgt, Box.negTgt, Box.head, mul_sub, sum_sub_distrib]
    ring
  simp only [FeasibleR, Sum.forall, unit_valueR, eq, sub_nonneg]

private noncomputable def encode0R (z : REdge n) : Box.Col n → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun j => max (z.1 j) 0)
    (Sum.elim (fun j => max (-z.1 j) 0) (Sum.elim (fun j => max (z.2 j) 0)
      (fun j => max (-z.2 j) 0))))

private theorem proj_encode0R (z : REdge n) : projR (encode0R z) = z := by
  have aux (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with le | le
    · rw [max_eq_right le, max_eq_left (neg_nonneg.mpr le), zero_sub, neg_neg]
    rw [max_eq_left le, max_eq_right (neg_nonpos.mpr le), sub_zero]
  ext <;> simp [projR, encode0R, Box.src, Box.negSrc, Box.tgt, Box.negTgt, aux]

private theorem real_ray_decompose (P : Rows n r) {d : REdge n} (hd : RealRay P d) :
    ∃ (J : Type) (_ : Fintype J) (u : J → ZEdge n) (w : J → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j i, 0 ≤ P.lhs i (u j)) ∧ ∑ j, w j • realLiftPair (u j) = d := by
  classical
  obtain ⟨H, pos, hH⟩ := exists_height P
  have feas : FeasibleR (Box.matrix P) (encode0R d) := by
    rw [feasible_iffR, proj_encode0R]
    constructor
    · rintro (_ | _ | _ | _ | _)
      · exact le_rfl
      all_goals exact le_max_right _ _
    · intro i
      rw [show encode0R d Box.head = 0 from rfl, zero_mul]
      exact hd i
  have det : ∀ x : Box.Col n → ℝ, (∀ i, valueR (Box.matrix P i) x = 0) → x = 0 := by
    intro x h
    funext j
    exact (unit_valueR P j x).symm.trans (h (.inl j))
  obtain ⟨J, inst, u, w, ok, nn, eq⟩ :=
    expansionR (Box.matrix_height P pos hH) det feas
  have head_zero : ∀ j, w j ≠ 0 → u j Box.head = 0 := by
    intro j hj
    have h0 : encode0R d Box.head = 0 := rfl
    rw [← eq, Finset.sum_apply] at h0
    have term_nn : ∀ l ∈ univ, 0 ≤ (w l • upR (u l)) Box.head := fun l _ => by
      have nn_l := ((feasible_iffR P _).mp (ok l)).1 Box.head
      exact mul_nonneg (nn l) nn_l
    have term_zero := (sum_eq_zero_iff_of_nonneg term_nn).mp h0 j (mem_univ j)
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at term_zero
    have up_zero := term_zero.resolve_left hj
    exact_mod_cast (show (u j Box.head : ℝ) = 0 from up_zero)
  let K := {j : J // 0 < w j}
  refine ⟨K, inferInstance, fun j => Box.projZ (u j.val), fun j => w j.val,
    fun j => j.property.le, ?_, ?_⟩
  · intro j i
    have hz := ((feasible_iffR P _).mp (ok j.val)).2 i
    rw [upR, head_zero j.val j.property.ne', Int.cast_zero, zero_mul, ← lift_projR,
      realForm_realLiftPair] at hz
    exact_mod_cast hz
  · have proj_eq : ∑ j : K, w j.val • realLiftPair (Box.projZ (u j.val)) =
        ∑ j : J, w j • projR (upR (u j)) := by
      simp_rw [lift_projR]
      have hsub : (∑ j : K, w j.val • projR (upR (u j.val))) =
          ∑ j ∈ univ.filter (fun j => 0 < w j), w j • projR (upR (u j)) := by
        rw [← Finset.sum_coe_sort (univ.filter fun j => 0 < w j)]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => by simp)) _ _ fun _ => rfl
      rw [hsub, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hp
      · rfl
      · have w0 : w j = 0 := le_antisymm (le_of_not_gt hp) (nn j)
        simp [w0]
    rw [proj_eq]
    simp_rw [← map_smul, ← map_sum, eq, proj_encode0R]

end RealCone

private theorem realHull_add_ray_single {P : Rows n r} {v₀ r₀ : ZEdge n}
    (hv : valid P v₀) (hr : ∀ i, 0 ≤ P.lhs i r₀) {c : ℝ} (hc : 0 ≤ c) :
    realHull P (realLiftPair v₀ + c • realLiftPair r₀).1
      (realLiftPair v₀ + c • realLiftPair r₀).2 := by
  obtain ⟨M, hM⟩ := exists_nat_ge c
  let M' := M + 1
  have hM'pos : (0 : ℝ) < M' := by positivity
  have hM'le : c ≤ M' := hM.trans (by exact_mod_cast Nat.le_succ M)
  let t : ℝ := c / M'
  have ht0 : 0 ≤ t := div_nonneg hc hM'pos.le
  have ht1 : t ≤ 1 := (div_le_one hM'pos).mpr hM'le
  have hv1 : valid P (v₀ + M' • r₀) := by
    intro i
    change P.rhs i ≤ P.lhs i (v₀ + M' • r₀)
    rw [map_add, map_nsmul, nsmul_eq_mul]
    exact (hv i).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hr i)))
  have mix := RealConv.mix (RealConv.single (f := realLiftPair) hv)
    (RealConv.single (f := realLiftPair) hv1) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have eq : (1 - t) • realLiftPair v₀ + t • realLiftPair (v₀ + M' • r₀) =
      realLiftPair v₀ + c • realLiftPair r₀ := by
    rw [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    congr 1
    rw [show t * (M' : ℝ) = c from div_mul_cancel₀ c hM'pos.ne']
  rw [eq] at mix
  exact mix

theorem realHull_add_ray {P : Rows n r} {y d : REdge n}
    (hy : realHull P y.1 y.2) (hd : RealRay P d) :
    realHull P (y + d).1 (y + d).2 := by
  obtain ⟨J, instJ, u, w, hw, hu, h_d⟩ := real_ray_decompose P hd
  rw [← h_d]
  by_cases hJ : IsEmpty J
  · have sum0 : ∑ j : J, w j • realLiftPair (u j) = 0 := sum_eq_zero fun j _ => (hJ.false j).elim
    simpa [sum0] using hy
  rw [not_isEmpty_iff] at hJ
  let m : ℝ := Fintype.card J
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨I, instI, v, a, hv, ha, mass_a, h_y⟩ := hy
  let S := I × J
  let pts : S → REdge n := fun p => realLiftPair (v p.1) + (m * w p.2) • realLiftPair (u p.2)
  let wt : S → ℝ := fun p => a p.1 * m⁻¹
  have hpts : ∀ p : S, realHull P (pts p).1 (pts p).2 := fun p =>
    realHull_add_ray_single (hv p.1) (hu p.2) (mul_nonneg hm.le (hw p.2))
  have hwt : ∀ p : S, 0 ≤ wt p := fun p => mul_nonneg (ha p.1) (inv_nonneg.mpr hm.le)
  have hmass : ∑ p : S, wt p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [wt, sum_const, card_univ, nsmul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← sum_mul, ← mul_sum, mass_a, mul_one]
    exact mul_inv_cancel₀ hm.ne'
  have hsum : ∑ p : S, wt p • pts p =
      (∑ i : I, a i • realLiftPair (v i)) + ∑ j : J, w j • realLiftPair (u j) := by
    rw [Fintype.sum_prod_type]
    simp only [wt, pts, smul_add, sum_add_distrib]
    congr 1
    · simp_rw [mul_smul, ← Finset.smul_sum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      change m⁻¹ • m • realLiftPair (v i) = realLiftPair (v i)
      rw [← mul_smul, inv_mul_cancel₀ hm.ne', one_smul]
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [smul_smul, ← sum_smul]
      have hcoef : ∑ i : I, a i * m⁻¹ * (m * w j) = w j := by
        have factor : ∀ i : I, a i * m⁻¹ * (m * w j) = a i * (m⁻¹ * m * w j) := fun i => by ring
        simp_rw [factor, ← sum_mul, mass_a, one_mul, inv_mul_cancel₀ hm.ne', one_mul]
      rw [hcoef]
  have h_y' : (∑ i : I, a i • realLiftPair (v i)) = y := h_y
  rw [← h_y', ← hsum]
  exact RealConv.combine pts wt hpts hwt hmass

/-- Exact equality `P_I = conv_ℝ V + rec_ℝ P` for any finite integer generator set `v`
that already generates `hull P` over `ℚ`. -/
theorem realHull_eq_realGenerated {P : Rows n r} {I : Type} [Fintype I] (v : I → ZEdge n)
    (ok : ∀ i, valid P (v i))
    (hQ : ∀ z : QEdge n, hull P z.1 z.2 → Generated P (fun i => liftPair (v i)) z) :
    ∀ z : REdge n, realHull P z.1 z.2 ↔ RealGenerated P (fun i => realLiftPair (v i)) z := by
  intro z
  constructor
  · rintro ⟨J, instJ, u, w, hu, hw, mass, h_z⟩
    have step : ∀ j : J, ∃ a : I → ℚ,
        (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
        Ray P (liftPair (u j) - ∑ i, a i • liftPair (v i)) := by
      intro j
      obtain ⟨y, hy, ray⟩ := hQ (liftPair (u j)) (hull_single (hu j))
      obtain ⟨a, ha, massa, eqy⟩ := (fixed_weights (fun i => liftPair (v i)) y).mp hy
      exact ⟨a, ha, massa, eqy ▸ ray⟩
    choose a ha massa hray using step
    let β (i : I) : ℝ := ∑ j : J, w j * (a j i : ℝ)
    have hβ : ∀ i, 0 ≤ β i := fun i =>
      sum_nonneg fun j _ => mul_nonneg (hw j) (Rat.cast_nonneg.mpr (ha j i))
    have massβ : ∑ i : I, β i = 1 := by
      unfold β
      rw [sum_comm]
      simp_rw [← mul_sum, ← Rat.cast_sum, massa, Rat.cast_one, mul_one, mass]
    refine ⟨∑ i : I, β i • realLiftPair (v i),
      (real_fixed_weights (fun i => realLiftPair (v i)) _).mpr ⟨β, hβ, massβ, rfl⟩,
      fun k => ?_⟩
    have sum_eq : z - ∑ i : I, β i • realLiftPair (v i) =
        ∑ j : J, w j • (realLiftPair (u j) - ∑ i : I, (a j i : ℝ) • realLiftPair (v i)) := by
      rw [← show (∑ j : J, w j • realLiftPair (u j)) = z from h_z]
      simp only [smul_sub, sum_sub_distrib]
      congr 1
      simp only [β, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [mul_smul, Finset.smul_sum]
    rw [sum_eq, map_sum]
    apply sum_nonneg
    intro j _
    rw [map_smul, smul_eq_mul]
    apply mul_nonneg (hw j)
    have rq : (0 : ℝ) ≤ (form P k (liftPair (u j) - ∑ i, a j i • liftPair (v i)) : ℝ) :=
      Rat.cast_nonneg.mpr (hray j k)
    rw [← realForm_realOfQEdge, realOfQEdge_sub, map_sub, realOfQEdge_liftPair] at rq
    have sum_cast : realOfQEdge (∑ i : I, a j i • liftPair (v i)) =
        ∑ i : I, (a j i : ℝ) • realLiftPair (v i) := by
      ext m <;> simp [realOfQEdge, Transfer.up, realLiftPair, liftPair,
        Prod.fst_sum, Prod.snd_sum, sum_apply, castVec, realCastVec]
    rw [sum_cast] at rq
    rw [map_sub]
    exact rq
  · rintro ⟨y, ⟨J, instJ, u, w, _, hw, mass, rfl⟩, ray⟩
    have hy : realHull P (∑ j, w j • realLiftPair (v (u j))).1
        (∑ j, w j • realLiftPair (v (u j))).2 :=
      RealConv.combine (fun j => realLiftPair (v (u j))) w
        (fun j => RealConv.single (ok (u j))) hw mass
    simpa only [add_sub_cancel] using realHull_add_ray hy ray

end RealHull

section FullIntegerHull

/-- Full bounded-bit finite generation of `P_I = conv V + rec P` over `ℚ`,
including empty relations. -/
theorem lemma30_integer_hull_bits (P : Rows n r) (h : Box.Height P (2 ^ b)) (hr : r < 2 ^ ρ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      (∀ i, valid P (v i) ∧ Box.Fits (Box.edgeBits n b ρ) (v i)) ∧
      ((∃ x y, P.Step x y) ↔ Nonempty I) ∧
      ∀ z : QEdge n, hull P z.1 z.2 ↔ Generated P (fun i => liftPair (v i)) z := by
  obtain ⟨I, inst, v, ok, gen⟩ := Box.integer_bounded_generators P (Nat.pow_pos (by decide)) h
  refine ⟨I, inst, v, fun i => ⟨(ok i).1, (ok i).2.fits hr⟩, ⟨?_, ?_⟩, gen⟩
  · rintro ⟨x, y, e⟩
    obtain ⟨_, hz, _⟩ := (gen (liftPair (x, y))).mp (hull_single e)
    by_contra none
    letI : IsEmpty I := not_nonempty_iff.mp none
    obtain ⟨w, _, mass, _⟩ := (fixed_weights _ _).mp hz
    simp at mass
  · rintro ⟨i⟩
    exact ⟨(v i).1, (v i).2, (ok i).1⟩

/-- Full bounded-bit finite generation of `P_I = conv V + rec P` simultaneously
over both `ℚ` and `ℝ`. -/
theorem lemma30_integer_hull_bits_both (P : Rows n r)
    (h : Box.Height P (2 ^ b)) (hr : r < 2 ^ ρ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      (∀ i, valid P (v i) ∧ Box.Fits (Box.edgeBits n b ρ) (v i)) ∧
      ((∃ x y, P.Step x y) ↔ Nonempty I) ∧
      (∀ z : QEdge n, hull P z.1 z.2 ↔ Generated P (fun i => liftPair (v i)) z) ∧
      (∀ z : REdge n, realHull P z.1 z.2 ↔ RealGenerated P (fun i => realLiftPair (v i)) z) := by
  obtain ⟨I, inst, v, ok, ne, gen⟩ := lemma30_integer_hull_bits P h hr
  exact ⟨I, inst, v, ok, ne, gen,
    realHull_eq_realGenerated v (fun i => (ok i).1) (fun z hz => (gen z).mp hz)⟩

end FullIntegerHull

section RealAuxEquiv

namespace RealAux

private noncomputable def base {I : Type} (x : RVec n) : RVec n × (I → ℝ) := (x, 0)

private noncomputable def proj {I : Type} (a : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ) : RVec n →ₗ[ℝ] ℝ where
  toFun x := a (base x)
  map_add' x y := by rw [← map_add]; simp [base]
  map_smul' t x := by rw [RingHom.id_apply, ← map_smul]; simp [base]

private noncomputable def unit {I : Type} [DecidableEq I] (j : I) : RVec n × (I → ℝ) :=
  (0, fun i => if j = i then 1 else 0)

private noncomputable def ceiling {I : Type} [Fintype I] [DecidableEq I]
    (a : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ) : ℝ := ∑ j, |a (unit j)|

private theorem upper {I : Type} [Fintype I] [DecidableEq I]
    (a : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) :
    a (0, w) ≤ ceiling a := by
  have eq : ∑ i, w i • (unit i : RVec n × (I → ℝ)) = (0, w) := by
    ext j
    · simp [Prod.fst_sum, unit]
    · simp [Prod.snd_sum, unit, Finset.sum_apply, mul_ite]
  rw [← eq, map_sum]
  calc
    _ ≤ ∑ i, w i * ceiling a := by
      apply sum_le_sum
      intro i _
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (single_le_sum (f := fun j => |a (unit j)|) (fun _ _ => abs_nonneg _) (mem_univ i)))
        (hw i)
    _ = _ := by rw [← sum_mul, mass, one_mul]

private theorem split {I : Type} (a : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ) (x : RVec n) (w : I → ℝ) :
    a (x, w) = proj a x + a (0, w) := by
  change _ = a (x, 0) + _
  rw [← map_add]
  simp

private noncomputable def coord {I : Type} (i : I) : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := x.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def mass {I : Type} [Fintype I] : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x.2 i
  map_add' x y := by simp only [Prod.snd_add, Pi.add_apply, sum_add_distrib]
  map_smul' t x := by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

private noncomputable def offset {I : Type} [Fintype I] (v : I → REdge n) :
    (RVec n × (I → ℝ)) →ₗ[ℝ] REdge n where
  toFun x := ∑ i, x.2 i • v i
  map_add' x y := by simp only [Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' t x := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private noncomputable def left {I : Type} [Fintype I] (v : I → REdge n) :
    (RVec n × (I → ℝ)) →ₗ[ℝ] REdge n where
  toFun x := (x.1, 0) - offset v x
  map_add' x y := by
    rw [map_add, Prod.fst_add, show (x.1 + y.1, (0 : RVec n)) = (x.1, 0) + (y.1, 0) by simp]
    exact add_sub_add_comm _ _ _ _
  map_smul' t x := by
    simp only [Prod.smul_fst, map_smul, RingHom.id_apply, smul_sub, Prod.smul_mk, smul_zero]

private noncomputable def right {I : Type} : (RVec n × (I → ℝ)) →ₗ[ℝ] REdge n where
  toFun y := (0, y.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private noncomputable def A {I : Type} [Fintype I] (P : Rows n r) (v : I → REdge n) :
    Aux.Index r I → (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ :=
  Sum.elim coord (Sum.elim (fun _ => mass) (Sum.elim (fun _ => -mass)
    (Sum.elim coord (Sum.elim (fun i => -coord i) (fun i => (realForm P i).comp (left v))))))

private noncomputable def B {I : Type} [Fintype I] (P : Rows n r) :
    Aux.Index r I → (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (fun i => -coord i) (Sum.elim coord (fun i => (realForm P i).comp right)))))

private noncomputable def rhs {I : Type} (s : ℝ) : Aux.Index r I → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => s) (Sum.elim (fun _ => -s)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 0)))))

private def edge {I : Type} [Fintype I] (P : Rows n r) (v : I → REdge n) (s : ℝ) :=
  Chain.Edge (A P v) (B P) (rhs s)

private theorem edge_iff {I : Type} [Fintype I] (P : Rows n r) (v : I → REdge n)
    (s : ℝ) (x y : RVec n × (I → ℝ)) :
    edge P v s x y ↔
      (∀ i, 0 ≤ x.2 i) ∧ (∑ i, x.2 i) = s ∧ y.2 = x.2 ∧
      RealRay P ((x.1, y.1) - ∑ i, x.2 i • v i) := by
  have eq (i : Fin r) :
      realForm P i (left v x) + realForm P i (right y) =
      realForm P i ((x.1, y.1) - ∑ j, x.2 j • v j) := by
    rw [← map_add]
    congr 1
    change (x.1, 0) - offset v x + (0, y.1) = (x.1, y.1) - offset v x
    rw [sub_add_eq_add_sub]
    simp
  have unit_prop (R : Prop) : (∀ _ : Unit, R) ↔ R := ⟨fun t => t (), fun t _ => t⟩
  simp only [edge, Chain.Edge, Sum.forall, unit_prop, A, B, rhs,
    Sum.elim_inl, Sum.elim_inr, LinearMap.zero_apply, add_zero, LinearMap.neg_apply,
    LinearMap.comp_apply, eq, RealRay]
  change (∀ i, 0 ≤ x.2 i) ∧ s ≤ ∑ i, x.2 i ∧ -s ≤ -(∑ i, x.2 i) ∧
    (∀ i, 0 ≤ x.2 i + -y.2 i) ∧ (∀ i, 0 ≤ -x.2 i + y.2 i) ∧ _ ↔ _
  constructor
  · rintro ⟨ok, lo, hi, one, two, cone⟩
    exact ⟨ok, le_antisymm (neg_le_neg_iff.mp hi) lo,
      funext fun i => by linarith only [one i, two i], cone⟩
  · rintro ⟨ok, eq, stay, cone⟩
    rw [stay]
    exact ⟨ok, eq.ge, neg_le_neg eq.le, fun i => by simp, fun i => by simp, cone⟩

private theorem ordinary {I : Type} [Fintype I] (P : Rows n r) (v : I → REdge n)
    (x y : RVec n) :
    RealGenerated P v (x, y) ↔ ∃ w, edge P v 1 (x, w) (y, w) := by
  constructor
  · rintro ⟨z, h, ray⟩
    obtain ⟨w, hw, mass, rfl⟩ := (real_fixed_weights v z).mp h
    exact ⟨w, (edge_iff P v 1 (x, w) (y, w)).mpr ⟨hw, mass, rfl, ray⟩⟩
  · rintro ⟨w, h⟩
    obtain ⟨hw, mass, _, ray⟩ := (edge_iff P v 1 (x, w) (y, w)).mp h
    exact ⟨_, (real_fixed_weights v _).mpr ⟨w, hw, mass, rfl⟩, ray⟩

theorem rank_iff {I : Type} [Fintype I] (P : Rows n r) (v : I → REdge n) (d : ℕ) :
    (∃ a b, Chain.Rank (K := ℝ) (fun x y => RealGenerated P v (x, y)) d a b) ↔
      ∃ a b, Chain.Rank (K := ℝ) (edge P v 1) d a b := by
  classical
  constructor
  · rintro ⟨a, b, rank⟩
    let g (i : ℕ) : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun x => a i x.1
        map_add' := by intro x y; simp
        map_smul' := by intro t x; simp }
    refine ⟨g, b, ?_⟩
    rintro ⟨x, u⟩ ⟨y, w⟩ e
    have eq : w = u := ((edge_iff P v 1 _ _).mp e).2.2.1
    subst w
    exact rank x y ((ordinary P v x y).mpr ⟨u, e⟩)
  · rintro ⟨a, b, rank⟩
    let g (i : ℕ) := proj (a i)
    let c (i : ℕ) := b i + ceiling (a i)
    refine ⟨g, c, fun x y h => ?_⟩
    obtain ⟨w, e⟩ := (ordinary P v x y).mp h
    obtain ⟨ok, sum, _⟩ := (edge_iff P v 1 _ _).mp e
    obtain ⟨i, hi, on, _, drop⟩ := rank _ _ e
    have top : 0 ≤ g i x + c i := by
      rw [split] at on
      unfold g c
      linarith only [on, upper (a i) w ok sum]
    have some : ∃ j, 0 ≤ g j x + c j := ⟨i, top⟩
    have le := Nat.find_min' some top
    refine ⟨Nat.find some, le.trans_lt hi, Nat.find_spec some,
      fun j hj => (lt_of_not_ge (Nat.find_min some hj)).le, fun j hj => ?_⟩
    have dec := drop j (hj.trans le)
    rw [split (a j) x w, split (a j) y w, add_sub_add_right_eq_sub] at dec
    exact dec

private noncomputable def decodeR {I : Type} {m : ℕ} (e : Fin n ⊕ I ≃ Fin m) :
    (Fin m → ℝ) →ₗ[ℝ] RVec n × (I → ℝ) where
  toFun x := (fun j => x (e (.inl j)), fun i => x (e (.inr i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def encodeR {I : Type} {m : ℕ} (e : Fin n ⊕ I ≃ Fin m) :
    (RVec n × (I → ℝ)) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x := fun j => Sum.elim x.1 x.2 (e.symm j)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    cases e.symm j <;> rfl
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    cases e.symm j <;> rfl

private theorem decode_encodeR {I : Type} {m : ℕ} (e : Fin n ⊕ I ≃ Fin m)
    (x : RVec n × (I → ℝ)) : decodeR e (encodeR e x) = x := by
  ext <;> simp [decodeR, encodeR]

private noncomputable def basisR {I : Type} [DecidableEq I] :
    Fin n ⊕ I → RVec n × (I → ℝ) :=
  Sum.elim (fun j => (realCastVec (Rows.unitVec j), 0))
    (fun k => (0, fun i => if k = i then 1 else 0))

private theorem expandR {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : Fin n ⊕ I ≃ Fin m) (x : Fin m → ℝ) :
    ∑ j, x j • basisR (e.symm j) = decodeR e x := by
  rw [← Equiv.sum_comp e]
  ext j
  · simp [Fintype.sum_sum_type, Prod.fst_sum, basisR, realCastVec, Rows.unitVec, decodeR,
      Finset.sum_apply, mul_ite, apply_ite (fun q : ℤ => (q : ℝ))]
  · simp [Fintype.sum_sum_type, Prod.snd_sum, basisR, decodeR, Finset.sum_apply, mul_ite]

private theorem row_evalR {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : Fin n ⊕ I ≃ Fin m) (L : (RVec n × (I → ℝ)) →ₗ[ℝ] ℝ) (x : Fin m → ℝ) :
    ∑ j, L (basisR (e.symm j)) * x j = L (decodeR e x) := by
  rw [← expandR, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem expandQ {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : Fin n ⊕ I ≃ Fin m) (x : QVec m) :
    ∑ j, x j • Box.basis (e.symm j) = Box.decode e x := by
  rw [← Equiv.sum_comp e]
  ext j
  · simp [Fintype.sum_sum_type, Prod.fst_sum, Box.basis, castVec, Rows.unitVec, Box.decode,
      Finset.sum_apply, mul_ite, apply_ite (fun q : ℤ => (q : ℚ))]
  · simp [Fintype.sum_sum_type, Prod.snd_sum, Box.basis, Box.decode, Finset.sum_apply, mul_ite]

private theorem row_evalQ {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : Fin n ⊕ I ≃ Fin m) (L : Aux.State n I →ₗ[ℚ] ℚ) (x : QVec m) :
    ∑ j, L (Box.basis (e.symm j)) * x j = L (Box.decode e x) := by
  rw [← expandQ, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem pullback_rank {K X Y : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {R : X → X → Prop} {S : Y → Y → Prop}
    (p : X →ₗ[K] Y) (sub : ∀ x y, R x y → S (p x) (p y)) {k : ℕ}
    (rank : ∃ a b, Chain.Rank (K := K) S k a b) :
    ∃ a b, Chain.Rank (K := K) R k a b := by
  obtain ⟨a, b, h⟩ := rank
  exact ⟨fun i => (a i).comp p, b, fun x y e => h _ _ (sub x y e)⟩

private theorem A_basis_cast {I : Type} [Fintype I] [DecidableEq I]
    (P : Rows n r) (v : I → QEdge n) (i : Aux.Index r I) (j : Fin n ⊕ I) :
    A P (realOfQEdge ∘ v) i (basisR j) =
      ((Aux.A P v i (Box.basis j) : ℚ) : ℝ) := by
  have coord_cast (k : I) : coord k (basisR j) = ((Aux.coord k (Box.basis j) : ℚ) : ℝ) := by
    cases j <;> simp [coord, Aux.coord, basisR, Box.basis, apply_ite (Rat.cast (K := ℝ))]
  have mass_cast : mass (basisR j) = ((Aux.mass (Box.basis j) : ℚ) : ℝ) := by
    cases j <;> simp [mass, Aux.mass, basisR, Box.basis]
  rcases i with k | _ | _ | k | k | i
  · exact coord_cast k
  · exact mass_cast
  · dsimp only [A, Aux.A, Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply]
    rw [mass_cast, Rat.cast_neg]
  · exact coord_cast k
  · dsimp only [A, Aux.A, Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply]
    rw [coord_cast k, Rat.cast_neg]
  · cases j with
    | inl j0 =>
      simp only [A, Aux.A, Sum.elim_inr, LinearMap.comp_apply, left, Aux.left, offset, Aux.offset,
        basisR, Box.basis, Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        Pi.zero_apply, zero_smul, sum_const_zero, sub_zero]
      have eq1 : (realCastVec (Rows.unitVec j0), (0 : RVec n)) =
          realOfQEdge (castVec (Rows.unitVec j0), (0 : QVec n)) := by
        ext <;> simp [realOfQEdge, Transfer.up, castVec, realCastVec]
      rw [eq1, realForm_realOfQEdge]
    | inr k0 =>
      simp only [A, Aux.A, Sum.elim_inr, LinearMap.comp_apply, left, Aux.left, offset, Aux.offset,
        basisR, Box.basis, Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      have lhs_sum : (∑ x : I, (if k0 = x then (1 : ℝ) else 0) • realOfQEdge (v x)) =
          realOfQEdge (v k0) := by
        rw [sum_eq_single k0]
        · simp
        · intro x _ hx
          simp [ne_comm.mp hx]
        · intro hk0; exact (hk0 (mem_univ k0)).elim
      have rhs_sum : (∑ x : I, (if k0 = x then (1 : ℚ) else 0) • v x) = v k0 := by
        rw [sum_eq_single k0]
        · simp
        · intro x _ hx
          simp [ne_comm.mp hx]
        · intro hk0; exact (hk0 (mem_univ k0)).elim
      rw [lhs_sum, rhs_sum]
      simp only [show ((0 : RVec n), (0 : RVec n)) = 0 from rfl,
        show ((0 : QVec n), (0 : QVec n)) = 0 from rfl, zero_sub, map_neg,
        realForm_realOfQEdge, Rat.cast_neg]

private theorem B_basis_cast {I : Type} [Fintype I] [DecidableEq I]
    (P : Rows n r) (i : Aux.Index r I) (j : Fin n ⊕ I) :
    B P i (basisR j) = ((Aux.B P i (Box.basis j) : ℚ) : ℝ) := by
  have coord_cast (k : I) : coord k (basisR j) = ((Aux.coord k (Box.basis j) : ℚ) : ℝ) := by
    cases j <;> simp [coord, Aux.coord, basisR, Box.basis, apply_ite (Rat.cast (K := ℝ))]
  rcases i with _ | _ | _ | k | k | i
  · simp [B, Aux.B]
  · simp [B, Aux.B]
  · simp [B, Aux.B]
  · dsimp only [B, Aux.B, Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply]
    rw [coord_cast k, Rat.cast_neg]
  · exact coord_cast k
  · cases j with
    | inl j0 =>
      simp only [B, Aux.B, Sum.elim_inr, LinearMap.comp_apply, right, Aux.right,
        basisR, Box.basis, Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk]
      have eq1 : ((0 : RVec n), realCastVec (Rows.unitVec j0)) =
          realOfQEdge ((0 : QVec n), castVec (Rows.unitVec j0)) := by
        ext <;> simp [realOfQEdge, Transfer.up, castVec, realCastVec]
      rw [eq1, realForm_realOfQEdge]
    | inr k0 =>
      simp only [B, Aux.B, Sum.elim_inr, LinearMap.comp_apply, right, Aux.right,
        basisR, Box.basis, Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show ((0 : RVec n), (0 : RVec n)) = 0 from rfl,
        show ((0 : QVec n), (0 : QVec n)) = 0 from rfl, map_zero, map_zero, Rat.cast_zero]

private theorem rhs_cast {I : Type} (i : Aux.Index r I) :
    (rhs (r := r) (I := I) 1 i : ℝ) = ((Aux.rhs 1 i : ℚ) : ℝ) := by
  rcases i with _ | _ | _ | _ | _ | _ <;> simp [rhs, Aux.rhs]

end RealAux

theorem generated_real_iff_rat {I : Type} [Fintype I]
    (P : Rows n r) (v : I → QEdge n) (d : ℕ) :
    Ranked (Generated P v) d ↔
      ∃ a c, Chain.Rank (K := ℝ) (fun x y => RealGenerated P (realOfQEdge ∘ v) (x, y)) d a c := by
  cases d with
  | zero =>
    have q_empty : (∀ x y, ¬ Generated P v (x, y)) ↔ IsEmpty I := by
      constructor
      · intro none
        rw [isEmpty_iff]
        intro i
        exact none (v i).1 (v i).2
          ⟨v i, Conv.single (z := i) trivial, fun k => by simp⟩
      · intro emp x y ⟨_, ⟨J, _, u, w, _, _, mass, _⟩, _⟩
        have hJ : IsEmpty J := ⟨fun j => emp.false (u j)⟩
        have s0 : ∑ j : J, w j = 0 := sum_eq_zero fun j _ => (hJ.false j).elim
        linarith only [mass, s0]
    have r_empty : (∀ x y, ¬ RealGenerated P (realOfQEdge ∘ v) (x, y)) ↔ IsEmpty I := by
      constructor
      · intro none
        rw [isEmpty_iff]
        intro i
        exact none (realOfQEdge (v i)).1 (realOfQEdge (v i)).2
          ⟨realOfQEdge (v i), RealConv.single (z := i) trivial, fun k => by simp⟩
      · intro emp x y ⟨_, ⟨J, _, u, w, _, _, mass, _⟩, _⟩
        have hJ : IsEmpty J := ⟨fun j => emp.false (u j)⟩
        have s0 : ∑ j : J, w j = 0 := sum_eq_zero fun j _ => (hJ.false j).elim
        linarith only [mass, s0]
    have rq : Ranked (Generated P v) 0 ↔ ∀ x y, ¬ Generated P v (x, y) := by
      constructor
      · rintro ⟨a, b, r⟩ x y h
        obtain ⟨i, hi, _⟩ := r x y h
        exact Nat.not_lt_zero _ hi
      · intro none
        exact ⟨fun _ => 0, fun _ => 0, fun x y h => (none x y h).elim⟩
    have rr : (∃ a c, Chain.Rank (K := ℝ)
        (fun x y => RealGenerated P (realOfQEdge ∘ v) (x, y)) 0 a c) ↔
        ∀ x y, ¬ RealGenerated P (realOfQEdge ∘ v) (x, y) := by
      constructor
      · rintro ⟨a, b, r⟩ x y h
        obtain ⟨i, hi, _⟩ := r x y h
        exact Nat.not_lt_zero _ hi
      · intro none
        exact ⟨fun _ => 0, fun _ => 0, fun x y h => (none x y h).elim⟩
    rw [rq, rr, q_empty, r_empty]
  | succ k =>
    classical
    rw [Aux.rank_iff, RealAux.rank_iff]
    let m := n + Fintype.card I
    let e : Fin n ⊕ I ≃ Fin m := Fintype.equivFinOfCardEq (Aux.size n r I).1
    let matA (i : Aux.Index r I) (j : Fin m) : ℚ := Aux.A P v i (Box.basis (e.symm j))
    let matB (i : Aux.Index r I) (j : Fin m) : ℚ := Aux.B P i (Box.basis (e.symm j))
    let rhsQ (i : Aux.Index r I) : ℚ := Aux.rhs 1 i
    have eqQ : ∀ x y, Chain.Edge (Transfer.ratRows matA) (Transfer.ratRows matB) rhsQ x y ↔
        Aux.edge P v 1 (Box.decode e x) (Box.decode e y) := by
      intro x y
      refine forall_congr' fun i => ?_
      simp only [Transfer.ratRows, Chain.row_apply, matA, matB, rhsQ,
        RealAux.row_evalQ]
    have eqR : ∀ x y,
        Chain.Edge (Transfer.realRows matA) (Transfer.realRows matB) (Transfer.realRhs rhsQ) x y ↔
        RealAux.edge P (realOfQEdge ∘ v) 1
          (RealAux.decodeR e x) (RealAux.decodeR e y) := by
      intro x y
      refine forall_congr' fun i => ?_
      have hA : Chain.row (Transfer.up (matA i)) x =
          RealAux.A P (realOfQEdge ∘ v) i (RealAux.decodeR e x) := by
        rw [← RealAux.row_evalR e, Chain.row_apply]
        refine sum_congr rfl fun j _ => ?_
        rw [Transfer.up, RealAux.A_basis_cast]
      have hB : Chain.row (Transfer.up (matB i)) y =
          RealAux.B P i (RealAux.decodeR e y) := by
        rw [← RealAux.row_evalR e, Chain.row_apply]
        refine sum_congr rfl fun j _ => ?_
        rw [Transfer.up, RealAux.B_basis_cast]
      have hC : Transfer.realRhs rhsQ i = RealAux.rhs (r := r) (I := I) 1 i :=
        (RealAux.rhs_cast i).symm
      change Transfer.realRhs rhsQ i ≤
          Chain.row (Transfer.up (matA i)) x + Chain.row (Transfer.up (matB i)) y ↔
        RealAux.rhs (r := r) (I := I) 1 i ≤
          RealAux.A P (realOfQEdge ∘ v) i (RealAux.decodeR e x) +
          RealAux.B P i (RealAux.decodeR e y)
      rw [hA, hB, hC]
    have q_iff : (∃ a b, Chain.Rank (K := ℚ) (Aux.edge P v 1) (k + 1) a b) ↔
        ∃ a b, Chain.Rank (K := ℚ)
          (Chain.Edge (Transfer.ratRows matA) (Transfer.ratRows matB) rhsQ) (k + 1) a b := by
      constructor
      · exact RealAux.pullback_rank (Box.decode e) (fun x y h => (eqQ x y).mp h)
      · refine RealAux.pullback_rank (Box.encodeAux e) fun x y h => ?_
        rw [eqQ, Box.decode_encode, Box.decode_encode]
        exact h
    have r_iff : (∃ a b, Chain.Rank (K := ℝ)
        (RealAux.edge P (realOfQEdge ∘ v) 1) (k + 1) a b) ↔
        ∃ a b, Chain.Rank (K := ℝ)
          (Chain.Edge (Transfer.realRows matA) (Transfer.realRows matB)
            (Transfer.realRhs rhsQ)) (k + 1) a b := by
      constructor
      · exact RealAux.pullback_rank (RealAux.decodeR e) (fun x y h => (eqR x y).mp h)
      · refine RealAux.pullback_rank (RealAux.encodeR e) fun x y h => ?_
        rw [eqR, RealAux.decode_encodeR, RealAux.decode_encodeR]
        exact h
    rw [q_iff, r_iff]
    exact Transfer.rank_iff matA matB rhsQ (Nat.succ_pos k)

end RealAuxEquiv

section ExactDepthAndZero

/-- Multiphase ranking for any natural depth `d : ℕ` (including `d = 0` for empty relations). -/
def IntegerMultiphase {X : Type} (R : X → X → Prop) {d : ℕ} (f : Fin d → X → ℚ) : Prop :=
  ∀ x y, R x y → ∃ i : Fin d, 0 ≤ f i x ∧ (∀ j, j < i → f j x ≤ 0) ∧
    ∀ j, j ≤ i → 1 ≤ f j x - f j y

theorem integerMultiphase_succ {X : Type} (R : X → X → Prop) {k : ℕ}
    (f : Fin (k + 1) → X → ℚ) :
    IntegerMultiphase R f ↔ Ranking.Multiphase R f := Iff.rfl

/-- Integer multiphase depth predicate at any `d : ℕ`, including `d = 0`. -/
def IntegerDepth (R : Vec n → Vec n → Prop) (d : ℕ) : Prop :=
  ∃ f : Fin d → Ranking.Affine n, IntegerMultiphase R (fun i => (f i).eval)

theorem integerDepth_zero (R : Vec n → Vec n → Prop) :
    IntegerDepth R 0 ↔ ∀ x y, ¬ R x y := by
  constructor
  · rintro ⟨f, hf⟩ x y h
    obtain ⟨i, _⟩ := hf x y h
    exact Fin.elim0 i
  · intro none
    exact ⟨Fin.elim0, fun x y h => (none x y h).elim⟩

theorem integerDepth_succ (R : Vec n → Vec n → Prop) (k : ℕ) :
    IntegerDepth R (k + 1) ↔ IntegerRank R k := Iff.rfl

/-- Exact least depth in `WithTop ℕ` (with `0` for empty relations and `⊤` for no finite-depth
ranking) over any linearly ordered field `K`. -/
noncomputable def exactDepth (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : (Fin n → K) → (Fin n → K) → Prop) : WithTop ℕ :=
  letI := Classical.propDecidable
  if h : ∃ d : ℕ, ∃ a c, Chain.Rank (K := K) R d a c
  then (Nat.find h : WithTop ℕ)
  else ⊤

/-- Exact least integer multiphase depth in `WithTop ℕ`. -/
noncomputable def exactIntegerDepth (R : Vec n → Vec n → Prop) : WithTop ℕ :=
  letI := Classical.propDecidable
  if h : ∃ d : ℕ, IntegerDepth R d
  then (Nat.find h : WithTop ℕ)
  else ⊤

private theorem withTop_natCast_eq (a : ℕ) : (a : WithTop ℕ) = (a : Option ℕ) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.cast_succ, ih]
    rfl

theorem exactDepth_eq_coe_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : (Fin n → K) → (Fin n → K) → Prop) (d : ℕ) :
    exactDepth K R = (d : WithTop ℕ) ↔
      (∃ a c, Chain.Rank (K := K) R d a c) ∧
      ∀ d' < d, ¬ ∃ a c, Chain.Rank (K := K) R d' a c := by
  classical
  unfold exactDepth
  split_ifs with h
  · rw [withTop_natCast_eq, withTop_natCast_eq, Option.some_inj]
    constructor
    · intro eq
      subst eq
      exact ⟨Nat.find_spec h, fun d' hd' => Nat.find_min h hd'⟩
    · rintro ⟨hd, min⟩
      exact le_antisymm (Nat.find_min' h hd) (not_lt.mp fun lt => min _ lt (Nat.find_spec h))
  · refine ⟨fun eq => by rw [withTop_natCast_eq] at eq; exact (WithTop.top_ne_coe eq).elim,
      fun ⟨hd, _⟩ => (h ⟨d, hd⟩).elim⟩

theorem exactDepth_eq_top_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : (Fin n → K) → (Fin n → K) → Prop) :
    exactDepth K R = ⊤ ↔ ∀ d : ℕ, ¬ ∃ a c, Chain.Rank (K := K) R d a c := by
  classical
  unfold exactDepth
  split_ifs with h
  · refine ⟨fun eq => by rw [withTop_natCast_eq] at eq; exact (WithTop.coe_ne_top eq).elim,
      fun no => by obtain ⟨d, hd⟩ := h; exact (no d hd).elim⟩
  · simp only [true_iff]
    intro d hd
    exact h ⟨d, hd⟩

theorem exactDepth_eq_zero_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : (Fin n → K) → (Fin n → K) → Prop) :
    exactDepth K R = 0 ↔ ∀ x y, ¬ R x y := by
  rw [show (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from rfl, exactDepth_eq_coe_iff]
  constructor
  · rintro ⟨⟨a, c, r⟩, _⟩ x y h
    obtain ⟨i, hi, _⟩ := r x y h
    exact Nat.not_lt_zero _ hi
  · intro none
    exact ⟨⟨fun _ => 0, fun _ => 0, fun x y h => (none x y h).elim⟩,
      fun d' hd' => (Nat.not_lt_zero _ hd').elim⟩

theorem exactIntegerDepth_eq_coe_iff (R : Vec n → Vec n → Prop) (d : ℕ) :
    exactIntegerDepth R = (d : WithTop ℕ) ↔
      IntegerDepth R d ∧ ∀ d' < d, ¬ IntegerDepth R d' := by
  classical
  unfold exactIntegerDepth
  split_ifs with h
  · rw [withTop_natCast_eq, withTop_natCast_eq, Option.some_inj]
    constructor
    · intro eq
      subst eq
      exact ⟨Nat.find_spec h, fun d' hd' => Nat.find_min h hd'⟩
    · rintro ⟨hd, min⟩
      exact le_antisymm (Nat.find_min' h hd) (not_lt.mp fun lt => min _ lt (Nat.find_spec h))
  · refine ⟨fun eq => by rw [withTop_natCast_eq] at eq; exact (WithTop.top_ne_coe eq).elim,
      fun ⟨hd, _⟩ => (h ⟨d, hd⟩).elim⟩

theorem exactIntegerDepth_eq_top_iff (R : Vec n → Vec n → Prop) :
    exactIntegerDepth R = ⊤ ↔ ¬ Ranking.HasDepth R := by
  classical
  unfold exactIntegerDepth
  split_ifs with h
  · refine ⟨fun eq => by rw [withTop_natCast_eq] at eq; exact (WithTop.coe_ne_top eq).elim,
      fun no => ?_⟩
    obtain ⟨d, hd⟩ := h
    cases d with
    | zero =>
      have none := (integerDepth_zero R).mp hd
      exact (no ⟨0, fun _ => ⟨0, 0⟩, fun x y e => (none x y e).elim⟩).elim
    | succ k =>
      exact (no ⟨k, hd⟩).elim
  · simp only [true_iff]
    rintro ⟨k, hk⟩
    exact h ⟨k + 1, hk⟩

theorem exactIntegerDepth_eq_zero_iff (R : Vec n → Vec n → Prop) :
    exactIntegerDepth R = 0 ↔ ∀ x y, ¬ R x y := by
  rw [show (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from rfl, exactIntegerDepth_eq_coe_iff,
    integerDepth_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, fun d' hd' => (Nat.not_lt_zero _ hd').elim⟩⟩

theorem exactDepth_congr
    {K₁ : Type} [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁]
    {K₂ : Type} [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂]
    {R₁ : (Fin n → K₁) → (Fin n → K₁) → Prop}
    {R₂ : (Fin n → K₂) → (Fin n → K₂) → Prop}
    (h : ∀ d : ℕ, (∃ a c, Chain.Rank (K := K₁) R₁ d a c) ↔
      (∃ a c, Chain.Rank (K := K₂) R₂ d a c)) :
    exactDepth K₁ R₁ = exactDepth K₂ R₂ := by
  classical
  unfold exactDepth
  split_ifs with h1 h2 h2
  · congr 1
    exact le_antisymm
      (Nat.find_min' h1 ((h _).mpr (Nat.find_spec h2)))
      (Nat.find_min' h2 ((h _).mp (Nat.find_spec h1)))
  · obtain ⟨d, hd⟩ := h1
    exact (h2 ⟨d, (h d).mp hd⟩).elim
  · obtain ⟨d, hd⟩ := h2
    exact (h1 ⟨d, (h d).mpr hd⟩).elim
  · rfl

theorem exactIntegerDepth_eq_exactDepth
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {R₁ : Vec n → Vec n → Prop} {R₂ : (Fin n → K) → (Fin n → K) → Prop}
    (h : ∀ d : ℕ, IntegerDepth R₁ d ↔ ∃ a c, Chain.Rank (K := K) R₂ d a c) :
    exactIntegerDepth R₁ = exactDepth K R₂ := by
  classical
  unfold exactIntegerDepth exactDepth
  split_ifs with h1 h2 h2
  · congr 1
    exact le_antisymm
      (Nat.find_min' h1 ((h _).mpr (Nat.find_spec h2)))
      (Nat.find_min' h2 ((h _).mp (Nat.find_spec h1)))
  · obtain ⟨d, hd⟩ := h1
    exact (h2 ⟨d, (h d).mp hd⟩).elim
  · obtain ⟨d, hd⟩ := h2
    exact (h1 ⟨d, (h d).mpr hd⟩).elim
  · rfl

theorem over_nonempty_rat_iff_real (P : Rows n r) :
    (∃ x y, Over ℚ P x y) ↔ (∃ x y, Over ℝ P x y) := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨Transfer.up x, Transfer.up y, fun i => ?_⟩
    have hi : (P.rhs i : ℚ) ≤ form P i (x, y) := h i
    have hR : (P.rhs i : ℝ) ≤ (form P i (x, y) : ℝ) := by exact_mod_cast hi
    rw [← realForm_realOfQEdge] at hR
    exact hR
  · intro hR
    by_contra no
    have no' : ¬ ∃ z : QEdge n, ∀ i : Fin r, (P.rhs i : ℚ) ≤ form P i z := by
      rintro ⟨⟨x, y⟩, h⟩
      exact no ⟨x, y, h⟩
    obtain ⟨w, hw, zero, pos⟩ := (SLC.Paper.farkas (form P) (fun i => (P.rhs i : ℚ))).mp no'
    have zero_real : ∀ z : REdge n, ∑ i : Fin r, (w i : ℝ) * realForm P i z = 0 := by
      intro z
      have basis_fst (j : Fin n) : ∑ i : Fin r, (w i : ℝ) * (P.A i j : ℝ) = 0 := by
        have hq := zero (castVec (Rows.unitVec j), 0)
        simp only [form, LinearMap.coe_mk, AddHom.coe_mk, Chain.row_apply, castVec, Rows.unitVec,
          Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, sum_ite_eq,
          mem_univ, ↓reduceIte, Pi.zero_apply, sum_const_zero, add_zero] at hq
        exact_mod_cast hq
      have basis_snd (j : Fin n) : ∑ i : Fin r, (w i : ℝ) * (P.B i j : ℝ) = 0 := by
        have hq := zero (0, castVec (Rows.unitVec j))
        simp only [form, LinearMap.coe_mk, AddHom.coe_mk, Chain.row_apply, castVec, Rows.unitVec,
          Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, sum_ite_eq,
          mem_univ, ↓reduceIte, Pi.zero_apply, sum_const_zero, zero_add] at hq
        exact_mod_cast hq
      simp only [realForm, LinearMap.coe_mk, AddHom.coe_mk, Chain.row_apply, mul_add,
        sum_add_distrib, mul_sum]
      rw [sum_comm]
      have s1 : ∑ j : Fin n, ∑ i : Fin r, (w i : ℝ) * ((P.A i j : ℝ) * z.1 j) = 0 := by
        apply sum_eq_zero
        intro j _
        simp_rw [← mul_assoc, ← sum_mul, basis_fst j, zero_mul]
      have s2 : ∑ i : Fin r, ∑ j : Fin n, (w i : ℝ) * ((P.B i j : ℝ) * z.2 j) = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro j _
        simp_rw [← mul_assoc, ← sum_mul, basis_snd j, zero_mul]
      rw [s1, s2, add_zero]
    obtain ⟨x, y, hxy⟩ := hR
    have posR : (0 : ℝ) < ∑ i : Fin r, (w i : ℝ) * (P.rhs i : ℝ) := by
      exact_mod_cast pos
    have leR : ∑ i : Fin r, (w i : ℝ) * (P.rhs i : ℝ) ≤
        ∑ i : Fin r, (w i : ℝ) * realForm P i (x, y) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (Rat.cast_nonneg.mpr (hw i))
    rw [zero_real (x, y)] at leR
    exact posR.not_ge leR

theorem depth_rat_iff_real (P : Rows n r) (d : ℕ) :
    Depth (Over ℚ P) d ↔ RealDepth P d := by
  cases d with
  | zero =>
    have q0 : Depth (Over ℚ P) 0 ↔ ∀ x y, ¬ Over ℚ P x y := by
      constructor
      · rintro ⟨a, b, r⟩ x y h
        obtain ⟨i, hi, _⟩ := r x y h
        exact Nat.not_lt_zero _ hi
      · intro none
        exact ⟨fun _ => 0, fun _ => 0, fun x y h => (none x y h).elim⟩
    have r0 : RealDepth P 0 ↔ ∀ x y, ¬ Over ℝ P x y := by
      constructor
      · rintro ⟨a, b, r⟩ x y h
        obtain ⟨i, hi, _⟩ := r x y h
        exact Nat.not_lt_zero _ hi
      · intro none
        exact ⟨fun _ => 0, fun _ => 0, fun x y h => (none x y h).elim⟩
    rw [q0, r0]
    simpa only [not_exists] using (over_nonempty_rat_iff_real P).not
  | succ k => exact real_iff P k

end ExactDepthAndZero

section Lemma30Complete

private theorem conv_equiv_fin {α X : Type} [AddCommGroup X] [Module ℚ X]
    {I : Type} [Fintype I] (e : I ≃ Fin (Fintype.card I)) (v : I → α)
    (f : α → X) (x : X) :
    Conv (fun _ => True) (fun i => f (v i)) x ↔
      Conv (fun _ => True) (fun i : Fin (Fintype.card I) => f (v (e.symm i))) x := by
  constructor
  · rintro ⟨J, inst, u, w, _, hw, mass, rfl⟩
    exact ⟨J, inst, fun j => e (u j), w, fun _ => trivial, hw, mass, by simp⟩
  · rintro ⟨J, inst, u, w, _, hw, mass, rfl⟩
    exact ⟨J, inst, fun j => e.symm (u j), w, fun _ => trivial, hw, mass, rfl⟩

private theorem generated_equiv_fin {I : Type} [Fintype I] (e : I ≃ Fin (Fintype.card I))
    (P : Rows n r) (v : I → QEdge n) (z : QEdge n) :
    Generated P v z ↔ Generated P (fun i => v (e.symm i)) z := by
  constructor
  · rintro ⟨y, hy, ray⟩
    exact ⟨y, (conv_equiv_fin e v id y).mp hy, ray⟩
  · rintro ⟨y, hy, ray⟩
    exact ⟨y, (conv_equiv_fin e v id y).mpr hy, ray⟩

/-- Small (`≤ 2n+1`) bounded-bit integer generator list for `P_I`, preserving depth at every
`d : ℕ` (including `d = 0`), infinite depth, and exact `WithTop ℕ` depth across `ℤ`, `ℚ`, `ℝ`. -/
theorem lemma30_integer_small_complete (P : Rows n r) (h : Box.Height P (2 ^ b)) (hr : r < 2 ^ ρ) :
    ∃ (s : ℕ) (V : Fin s → ZEdge n),
      s ≤ 2 * n + 1 ∧
      (∀ i, valid P (V i) ∧ Box.Fits (Box.edgeBits n b ρ) (V i)) ∧
      ((∃ x y, P.Step x y) ↔ 0 < s) ∧
      (∀ k : ℕ, IntegerRank P.Step k ↔
        Ranked (Generated P (fun i => liftPair (V i))) (k + 1)) ∧
      (∀ d : ℕ,
        (IntegerDepth P.Step d ↔
          Ranked (Generated P (fun i => liftPair (V i))) d) ∧
        (IntegerDepth P.Step d ↔
          ∃ a c, Chain.Rank (K := ℝ)
            (fun x y => RealGenerated P (fun i => realLiftPair (V i)) (x, y)) d a c)) ∧
      exactIntegerDepth P.Step =
        exactDepth ℚ (fun x y => Generated P (fun i => liftPair (V i)) (x, y)) ∧
      exactIntegerDepth P.Step =
        exactDepth ℝ (fun x y => RealGenerated P (fun i => realLiftPair (V i)) (x, y)) := by
  obtain ⟨I, inst, v, size, ok, ne, keep⟩ :=
    Box.integer_list P (Nat.pow_pos (by decide)) h
  let s := Fintype.card I
  let e : I ≃ Fin s := Fintype.equivFin I
  let V : Fin s → ZEdge n := fun i => v (e.symm i)
  have hok : ∀ i, valid P (V i) ∧ Box.Fits (Box.edgeBits n b ρ) (V i) := fun i =>
    ⟨(ok (e.symm i)).1, (ok (e.symm i)).2.fits hr⟩
  have hne : (∃ x y, P.Step x y) ↔ 0 < s := by
    constructor
    · intro hstep
      exact Fintype.card_pos_iff.mpr (ne hstep)
    · intro hs
      obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hs
      exact ⟨(V i).1, (V i).2, (hok i).1⟩
  have gen_eq : ∀ z, Generated P (fun i => liftPair (v i)) z ↔
      Generated P (fun i => liftPair (V i)) z :=
    fun z => generated_equiv_fin e P (fun i => liftPair (v i)) z
  have hrank : ∀ k : ℕ, IntegerRank P.Step k ↔
      Ranked (Generated P (fun i => liftPair (V i))) (k + 1) := by
    intro k
    have eqR : (fun x y => Generated P (fun i => liftPair (v i)) (x, y)) =
        (fun x y => Generated P (fun i => liftPair (V i)) (x, y)) :=
      funext fun x => funext fun y => propext (gen_eq (x, y))
    rw [keep k]
    unfold Ranked
    rw [eqR]
  have hall : ∀ d : ℕ,
      (IntegerDepth P.Step d ↔ Ranked (Generated P (fun i => liftPair (V i))) d) ∧
      (IntegerDepth P.Step d ↔
        ∃ a c, Chain.Rank (K := ℝ)
          (fun x y => RealGenerated P (fun i => realLiftPair (V i)) (x, y)) d a c) := by
    intro d
    have hq : IntegerDepth P.Step d ↔ Ranked (Generated P (fun i => liftPair (V i))) d := by
      cases d with
      | zero =>
        rw [integerDepth_zero]
        have r0 : Ranked (Generated P (fun i => liftPair (V i))) 0 ↔
            ∀ x y, ¬ Generated P (fun i => liftPair (V i)) (x, y) := by
          constructor
          · rintro ⟨a, c, r⟩ x y hg
            obtain ⟨i, hi, _⟩ := r x y hg
            exact Nat.not_lt_zero _ hi
          · intro none
            exact ⟨fun _ => 0, fun _ => 0, fun x y hg => (none x y hg).elim⟩
        rw [r0]
        constructor
        · intro none x y ⟨_, ⟨J, _, u, w, _, _, mass, _⟩, _⟩
          have hs : 0 < s := by
            by_contra! hs0
            have hJ : IsEmpty J := ⟨fun j => Nat.not_lt_zero _ (lt_of_lt_of_le (u j).isLt hs0)⟩
            have s0 : ∑ j : J, w j = 0 := sum_eq_zero fun j _ => (hJ.false j).elim
            linarith only [mass, s0]
          obtain ⟨x0, y0, hstep⟩ := hne.mpr hs
          exact none x0 y0 hstep
        · intro none x y hstep
          obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (hne.mp ⟨x, y, hstep⟩)
          exact none (castVec (V i).1) (castVec (V i).2)
            ⟨liftPair (V i), Conv.single (z := i) trivial, fun k => by
              change 0 ≤ form P k (liftPair (V i) - liftPair (V i))
              rw [sub_self, map_zero]⟩
      | succ k => exact hrank k
    refine ⟨hq, hq.trans ?_⟩
    have eq_lift : (fun i => realLiftPair (V i)) =
        (realOfQEdge ∘ fun i => liftPair (V i)) := by
      funext i
      exact (realOfQEdge_liftPair (V i)).symm
    rw [eq_lift]
    exact generated_real_iff_rat P (fun i => liftPair (V i)) d
  refine ⟨s, V, size, hok, hne, hrank, hall,
    exactIntegerDepth_eq_exactDepth fun d => (hall d).1,
    exactIntegerDepth_eq_exactDepth fun d => (hall d).2⟩

/-- Small (`≤ 2n+1`) bounded-bit rational generator list for `P`, preserving depth at every
`d : ℕ` (including `d = 0`), infinite depth, and exact `WithTop ℕ` depth over `ℚ` and `ℝ`. -/
theorem lemma30_rational_small_complete (P : Rows n r) (h : Box.Height P (2 ^ b)) :
    ∃ (s : ℕ) (V : Fin s → QEdge n),
      s ≤ 2 * n + 1 ∧
      (∀ i, Over ℚ P (V i).1 (V i).2 ∧ RatPointFits (Box.rayExponent n b + 1) (V i)) ∧
      ((∃ x y, Over ℚ P x y) ↔ 0 < s) ∧
      (∀ d : ℕ,
        (Depth (Over ℚ P) d ↔ Ranked (Generated P V) d) ∧
        (RealDepth P d ↔ Ranked (Generated P V) d) ∧
        (RealDepth P d ↔
          ∃ a c, Chain.Rank (K := ℝ)
            (fun x y => RealGenerated P (realOfQEdge ∘ V) (x, y)) d a c)) ∧
      exactDepth ℚ (Over ℚ P) = exactDepth ℝ (Over ℝ P) ∧
      exactDepth ℚ (Over ℚ P) = exactDepth ℚ (fun x y => Generated P V (x, y)) ∧
      exactDepth ℚ (Over ℚ P) =
        exactDepth ℝ (fun x y => RealGenerated P (realOfQEdge ∘ V) (x, y)) := by
  obtain ⟨I, inst, v, size, ne, keep⟩ :=
    Box.rational_list P (Nat.pow_pos (by decide)) h
  let s := Fintype.card I
  let e : I ≃ Fin s := Fintype.equivFin I
  let V : Fin s → QEdge n := fun i => (v (e.symm i)).normalized
  have hok : ∀ i, Over ℚ P (V i).1 (V i).2 ∧
      RatPointFits (Box.rayExponent n b + 1) (V i) := fun i =>
    ⟨(v (e.symm i)).feasible, point_ratPointFits (v (e.symm i))⟩
  have hne : (∃ x y, Over ℚ P x y) ↔ 0 < s := by
    constructor
    · intro hp
      exact Fintype.card_pos_iff.mpr (ne hp)
    · intro hs
      obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hs
      exact ⟨(V i).1, (V i).2, (hok i).1⟩
  have gen_eq : ∀ z, Generated P (fun i => (v i).normalized) z ↔ Generated P V z :=
    fun z => generated_equiv_fin e P (fun i => (v i).normalized) z
  have hall : ∀ d : ℕ,
      (Depth (Over ℚ P) d ↔ Ranked (Generated P V) d) ∧
      (RealDepth P d ↔ Ranked (Generated P V) d) ∧
      (RealDepth P d ↔
        ∃ a c, Chain.Rank (K := ℝ)
          (fun x y => RealGenerated P (realOfQEdge ∘ V) (x, y)) d a c) := by
    intro d
    have hq : Depth (Over ℚ P) d ↔ Ranked (Generated P V) d := by
      cases d with
      | zero =>
        have q0 : Depth (Over ℚ P) 0 ↔ ∀ x y, ¬ Over ℚ P x y := by
          constructor
          · rintro ⟨a, c, r⟩ x y hp
            obtain ⟨i, hi, _⟩ := r x y hp
            exact Nat.not_lt_zero _ hi
          · intro none
            exact ⟨fun _ => 0, fun _ => 0, fun x y hp => (none x y hp).elim⟩
        have g0 : Ranked (Generated P V) 0 ↔ ∀ x y, ¬ Generated P V (x, y) := by
          constructor
          · rintro ⟨a, c, r⟩ x y hg
            obtain ⟨i, hi, _⟩ := r x y hg
            exact Nat.not_lt_zero _ hi
          · intro none
            exact ⟨fun _ => 0, fun _ => 0, fun x y hg => (none x y hg).elim⟩
        rw [q0, g0]
        constructor
        · intro none x y ⟨_, ⟨J, _, u, w, _, _, mass, _⟩, _⟩
          have hs : 0 < s := by
            by_contra! hs0
            have hJ : IsEmpty J := ⟨fun j => Nat.not_lt_zero _ (lt_of_lt_of_le (u j).isLt hs0)⟩
            have s0 : ∑ j : J, w j = 0 := sum_eq_zero fun j _ => (hJ.false j).elim
            linarith only [mass, s0]
          obtain ⟨x0, y0, hp⟩ := hne.mpr hs
          exact none x0 y0 hp
        · intro none x y hp
          obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (hne.mp ⟨x, y, hp⟩)
          exact none (V i).1 (V i).2
            ⟨V i, Conv.single (z := i) trivial, fun k => by simp⟩
      | succ k =>
        have eqR : (fun x y => Generated P (fun i => (v i).normalized) (x, y)) =
            (fun x y => Generated P V (x, y)) :=
          funext fun x => funext fun y => propext (gen_eq (x, y))
        rw [keep k]
        unfold Ranked
        rw [eqR]
    have hr : RealDepth P d ↔ Ranked (Generated P V) d := (depth_rat_iff_real P d).symm.trans hq
    exact ⟨hq, hr, hr.trans (generated_real_iff_rat P V d)⟩
  refine ⟨s, V, size, hok, hne, hall,
    exactDepth_congr (fun d => depth_rat_iff_real P d),
    exactDepth_congr (fun d => (hall d).1),
    exactDepth_congr (fun d => (hall d).1.trans (generated_real_iff_rat P V d))⟩

/-- **Complete Lemma 30** across both hulls (`P_I` and `P`), all domains (`ℤ`, `ℚ`, `ℝ`),
and all depths `d : ℕ` (including `d = 0`, positive finite depth, infinite depth, and `WithTop ℕ`
exact least depth), with explicit polynomial and `O_n(b + ρ)` fixed-dimension bit-length bounds. -/
theorem lemma30_complete (P : Rows n r) (h : Box.Height P (2 ^ b)) (hr : r < 2 ^ ρ) :
    (∃ (I : Type) (_ : Fintype I) (V : I → ZEdge n),
      (∀ i, valid P (V i) ∧ Box.Fits (Box.edgeBits n b ρ) (V i)) ∧
      ((∃ x y, P.Step x y) ↔ Nonempty I) ∧
      (∀ z : QEdge n, hull P z.1 z.2 ↔ Generated P (fun i => liftPair (V i)) z) ∧
      (∀ z : REdge n, realHull P z.1 z.2 ↔ RealGenerated P (fun i => realLiftPair (V i)) z)) ∧
    (∃ (s_I : ℕ) (V_I : Fin s_I → ZEdge n),
      s_I ≤ 2 * n + 1 ∧
      (∀ i, valid P (V_I i) ∧ Box.Fits (Box.edgeBits n b ρ) (V_I i)) ∧
      ((∃ x y, P.Step x y) ↔ 0 < s_I) ∧
      (∀ d : ℕ,
        (IntegerDepth P.Step d ↔
          Ranked (Generated P (fun i => liftPair (V_I i))) d) ∧
        (IntegerDepth P.Step d ↔
          ∃ a c, Chain.Rank (K := ℝ)
            (fun x y => RealGenerated P (fun i => realLiftPair (V_I i)) (x, y)) d a c)) ∧
      exactIntegerDepth P.Step =
        exactDepth ℚ (fun x y => Generated P (fun i => liftPair (V_I i)) (x, y)) ∧
      exactIntegerDepth P.Step =
        exactDepth ℝ (fun x y => RealGenerated P (fun i => realLiftPair (V_I i)) (x, y))) ∧
    (∃ (s_Q : ℕ) (V_Q : Fin s_Q → QEdge n),
      s_Q ≤ 2 * n + 1 ∧
      (∀ i, Over ℚ P (V_Q i).1 (V_Q i).2 ∧
        RatPointFits (Box.rayExponent n b + 1) (V_Q i)) ∧
      ((∃ x y, Over ℚ P x y) ↔ 0 < s_Q) ∧
      (∀ d : ℕ,
        (Depth (Over ℚ P) d ↔ Ranked (Generated P V_Q) d) ∧
        (RealDepth P d ↔ Ranked (Generated P V_Q) d)) ∧
      exactDepth ℚ (Over ℚ P) = exactDepth ℝ (Over ℝ P) ∧
      exactDepth ℚ (Over ℚ P) = exactDepth ℚ (fun x y => Generated P V_Q (x, y))) := by
  obtain ⟨s_I, V_I, hsI, okI, neI, _, allI, exIQ, exIR⟩ :=
    lemma30_integer_small_complete P h hr
  obtain ⟨s_Q, V_Q, hsQ, okQ, neQ, allQ, exQR, exQG, _⟩ :=
    lemma30_rational_small_complete P h
  refine ⟨lemma30_integer_hull_bits_both P h hr,
    ⟨s_I, V_I, hsI, okI, neI, allI, exIQ, exIR⟩,
    ⟨s_Q, V_Q, hsQ, okQ, neQ, fun d => ⟨(allQ d).1, (allQ d).2.1⟩, exQR, exQG⟩⟩

end Lemma30Complete

end SLC.IntegerHull
