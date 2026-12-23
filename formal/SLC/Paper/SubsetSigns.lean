import SLC.Paper.SubsetCodes
import SLC.Covers

/-!
# Eventual signs and finite covers for the Subset Sum family

The general sign statement of Theorem 13 requires Appendix A. For this
family a single geometric orbit, chosen independently of the tests, suffices.
The order argument applies to every affine transition test on such an orbit.
-/

namespace SLC.SubsetRows

open Fields Covers Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d m k : ℕ}

private def signOf (z : K) : Sign :=
  if z < 0 then .negative else if z = 0 then .zero else .positive

omit [IsStrictOrderedRing K] in
private lemma sign_mono (f : ℕ → K) (hf : Monotone f) :
    ∃ N, ∀ t, N ≤ t → signOf (f t) = signOf (f N) := by
  by_cases hp : ∃ n, 0 < f n
  · obtain ⟨n,hn⟩ := hp
    refine ⟨n,fun t ht => ?_⟩
    have h := hn.trans_le (hf ht)
    simp [signOf, not_lt.mpr hn.le, not_lt.mpr h.le, hn.ne', h.ne']
  · by_cases hz : ∃ n, f n = 0
    · obtain ⟨n,hn⟩ := hz
      refine ⟨n,fun t ht => ?_⟩
      have h : f t = f n := le_antisymm
        (by rw [hn]; exact le_of_not_gt fun h => hp ⟨t,h⟩) (hf ht)
      rw [h]
    · have hn (n : ℕ) : f n < 0 := lt_of_le_of_ne
        (le_of_not_gt fun h => hp ⟨n,h⟩) (fun e => hz ⟨n,e⟩)
      exact ⟨0, fun t _ => by simp [signOf, hn]⟩

private def opposite : Sign → Sign
  | .positive => .negative
  | .negative => .positive
  | .zero => .zero

private lemma opposite_sign (x : K) : opposite (signOf (-x)) = signOf x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [signOf, h, h.ne, not_lt.mpr h.le, opposite]
  · simp [h, signOf, opposite]
  · simp [signOf, h, h.ne', not_lt.mpr h.le, opposite]

private lemma sign_geometric (c a g : K) (hg : 1 ≤ g) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → signOf (c + g^t * a) = signOf (c + g^N * a) := by
  rcases le_total 0 a with ha|ha
  · exact sign_mono (fun t => c + g^t * a) fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg h) ha) _
  · have mono : Monotone (fun t : ℕ => -(c + g^t * a)) := by
      intro i j h
      exact neg_le_neg (add_le_add_right
        (mul_le_mul_of_nonpos_right (pow_le_pow_right₀ hg h) ha) _)
    obtain ⟨N,hN⟩ := sign_mono _ mono
    refine ⟨N,fun t ht => ?_⟩
    simpa only [opposite_sign] using congrArg opposite (hN t ht)

/-- Every rational affine transition test eventually has constant
three-valued sign along any ray with ratio at least one. -/
theorem ray_sign (x : Point K d) (g : K) (hg : 1 ≤ g) (T : Test d) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      T.sign (g^t • x) (g^(t+1) • x) = T.sign (g^N • x) (g^(N+1) • x) := by
  let a := ∑ i, ((T.source i : K) * x i + (T.target i : K) * (g * x i))
  have identity (t : ℕ) : T.sign (g^t • x) (g^(t+1) • x) =
      signOf ((T.constant : K) + g^t * a) := by
    have h : (∑ i, ((T.source i : K) * (g^t • x) i +
        (T.target i : K) * (g^(t+1) • x) i)) = g^t * a := by
      unfold a
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul,pow_succ]
      ring
    unfold Test.sign
    rw [h]
    rfl
  obtain ⟨N,hN⟩ := sign_geometric (T.constant : K) a g hg
  exact ⟨N,fun t ht => by rw [identity,identity,hN t ht]⟩

theorem stabilizes_of_ray {R : Point K d → Point K d → Prop}
    (ray : Nontermination R → ∃ x : Point K d, ∃ g : K, 1 ≤ g ∧
      ∀ t : ℕ, R (g^t • x) (g^(t+1) • x)) (F : Fin m → Test d) :
    Stabilizes R F := by
  intro nt
  obtain ⟨x,g,hg,run⟩ := ray nt
  exact ⟨fun t => g^t • x,run,fun i => ray_sign x g hg (F i)⟩

/-! ## A common orbit for the concrete matrices -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem scale_eval {n : ℕ} (a : Form n) (x : Col n → K) (r : K) :
    eval a (r • x) = r * eval a x := by
  unfold eval
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change _ * (r * x i) = _
  rw [mul_left_comm]

theorem relation_scale (I : Instance) {x y : Point K (dimension I.n)}
    (e : Relation I x y) (r : K) (hr : 1 ≤ r) : Relation I (r • x) (r • y) := by
  rw [relation_iff] at e ⊢
  change Step I (r • names x) (r • names y)
  intro i
  rw [scale_eval,scale_eval,← mul_add]
  have nonneg : (0 : K) ≤ rhs i := by cases i <;> simp [rhs]
  exact (le_mul_of_one_le_left nonneg hr).trans
    (mul_le_mul_of_nonneg_left (e i) (zero_le_one.trans hr))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem boolean_square (p : ℕ → K) (n : ℕ)
    (hp : ∀ i < n, p i = 0 ∨ p i = 1) :
    (score n p)^2 = Fields.diag n p + 2 * mixed n (fun i j => p i * p j) := by
  induction n with
  | zero => simp [score,Fields.diag,mixed]
  | succ n ih =>
    have h := ih fun i hi => hp i (hi.trans (Nat.lt_succ_self n))
    have pm : p n ^ 2 = p n := by
      rcases hp n (Nat.lt_succ_self n) with h|h <;> simp [h]
    have calc₁ : (∑ j ∈ range n, (weight n : K) * weight j * (p n * p j)) =
        (weight n : K) * p n * score n p := by
      unfold score
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    unfold score Fields.diag mixed at h ⊢
    unfold score at calc₁
    rw [sum_range_succ, sum_range_succ, sum_range_succ, calc₁, add_sq, h,
      mul_pow,pm]
    ring

/-- A single edge on a ray, witnessed by the Boolean point of height one. -/
theorem ray_edge (I : Instance) (yes : Solvable I) :
    ∃ x : Point K (dimension I.n), ∃ g : K, 1 ≤ g ∧ Relation I x (g • x) := by
  obtain ⟨bits,hbits,sum⟩ := yes
  let p : ℕ → K := fun i => bits i
  have hp (i : ℕ) (hi : i < I.n) : p i = 0 ∨ p i = 1 := by
    rcases hbits i hi with h|h <;> simp [p,h]
  let X : State K := ⟨1,p,fun i j => p i * p j,score I.n p⟩
  have cone : Cone I X := by
    constructor
    · exact zero_le_one
    · intro i hi
      rcases hp i hi with h|h <;> simp [X,h]
    · intro i hi j hj
      rcases hp i hi with h|h <;>
        rcases hp j (hj.trans hi) with h'|h' <;> simp [X,h,h']
    · rfl
    · simp only [X, p, mul_one, ← Nat.cast_mul, ← Nat.cast_sum, sum]
  let g := 1 + score I.n p
  have hg : 1 ≤ g := le_add_of_nonneg_right
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let x := pack I.n X
  have src := (side_iff I X).mpr cone
  have dst (i : Side I.n) : 0 ≤ eval (side I i) (g • x) := by
    rw [scale_eval]
    exact mul_nonneg (zero_le_one.trans hg) (src i)
  refine ⟨number x,g,hg,?_⟩
  rw [relation_iff, names_number]
  change Step I x (g • names (number x))
  rw [names_number]
  intro i
  change (rhs i : K) ≤ eval (left I i) x + eval (right I i) (g • x)
  rcases i with _|⟨(_|_),i⟩|⟨k,b⟩
  · simp [left,right,rhs,h,x,pack,X]
  · simpa only [left,right,rhs,Int.cast_zero,eval_zero,add_zero] using src i
  · simpa only [left,right,rhs,Int.cast_zero,eval_zero,zero_add] using dst i
  · simp only [left,right,rhs,Int.cast_zero]
    suffices eq : eval (unit (.inl k)) (g • x) = eval (dynamics I.n k) x by
      cases b <;> simp only [orient, Bool.false_eq_true, if_false, if_true, eval_neg,
        eq, add_neg_cancel, le_refl]
    rw [scale_eval]
    cases k
    · simp [dynamics,h,q,x,pack,X,g]
    · simp only [dynamics,eval_add,q,x,eval_unit,pack,X,eval_lin,eval_smul,
        Int.cast_ofNat,Nat.cast_pow,eval_cross]
      change g * score I.n p = score I.n p + Fields.diag I.n p + 2 * mixed I.n (fun i j => p i * p j)
      rw [add_assoc,← boolean_square _ _ hp]
      unfold g
      ring

theorem geometric_run (I : Instance) (nt : Nontermination (Relation (K := K) I)) :
    ∃ x : Point K (dimension I.n), ∃ g : K, 1 ≤ g ∧
      ∀ t : ℕ, Relation I (g^t • x) (g^(t+1) • x) := by
  obtain ⟨x,g,hg,e⟩ := ray_edge (K := K) I ((field_iff K I).mp nt)
  refine ⟨x,g,hg,fun t => ?_⟩
  rw [pow_succ,mul_smul]
  exact relation_scale I e _ (one_le_pow₀ hg)

/-- The sign conclusion of Theorem 13 on the Subset Sum family alone. -/
theorem stabilizes (I : Instance) (F : Fin m → Test (dimension I.n)) :
    Stabilizes (Relation (K := K) I) F :=
  stabilizes_of_ray (geometric_run I) F

/-- Corollary 14 on the reduction family, with no sign hypothesis. -/
theorem common_tail (I : Instance) (F : Fin m → Test (dimension I.n))
    (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, Relation (K := K) I x y → ∃ a, member F (U a) x y)
    (nt : Nontermination (Relation (K := K) I)) :
    ∃ a, Nontermination (fun x y : Point K (dimension I.n) =>
      Relation I x y ∧ member F (U a) x y) :=
  Covers.common_tail _ F U (stabilizes I F) cover nt

theorem terminating_cover (I : Instance) (F : Fin m → Test (dimension I.n))
    (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, Relation (K := K) I x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬Nontermination (member (K := K) F (U a))) :
    ¬Nontermination (Relation (K := K) I) :=
  Covers.terminating_cover _ F U (stabilizes I F) cover terminates

end SLC.SubsetRows
