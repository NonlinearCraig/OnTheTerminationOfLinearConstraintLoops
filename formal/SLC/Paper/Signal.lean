import SLC.FlowProjection

/-!
# A maximum at a specified time (Lemma 58)

The same projected rational rows work for every scale and horizon.
The mass starts at a single coordinate. For a rational scale a single
rational execution attains the optimum over both fields.
-/

namespace SLC.Signal
open Bellman FlowRows Finset

variable {r : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A standard basis vector. -/
def basis (i : Fin r) : V K r := fun k => if k = i then 1 else 0

theorem basis_prob (i : Fin r) : Prob (basis (K := K) i) := by
  exact ⟨fun k => by simp [basis]; split <;> simp,by simp [basis]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_basis (i : Fin r) (z : V K r) : dot (basis i) z = z i := by
  simp [dot,basis,ite_mul]

def ell (v μ x m : V K r) : K := dot m v - dot μ x

theorem boxed {v μ x m : V K r} {h : K} (hv : Cube v) (hp : Prob μ)
    (hx : CubeAt h x) (hm : MassAt h m) : |ell v μ x m| ≤ h := by
  have l : 0 ≤ dot m v := sum_nonneg fun k _ => mul_nonneg (hm.1 k) (hv k).1
  have u : dot m v ≤ h :=
    (sum_le_sum fun k _ => mul_le_of_le_one_right (hm.1 k) (hv k).2).trans hm.2
  have b : 0 ≤ dot μ x := sum_nonneg fun k _ => mul_nonneg (hp.1 k) (hx k).1
  have c : dot μ x ≤ h := calc
    _ ≤ ∑ k, μ k * h := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hx k).2 (hp.1 k)
    _ = h := by rw [← sum_mul,hp.2,one_mul]
  exact abs_le.mpr ⟨by unfold ell; linarith only [l,c],by unfold ell; linarith only [u,b]⟩

variable (A : Model ℚ r) (T : Finset (Row A → ℚ))

/-- Finite homogeneous inequalities on two vectors at each endpoint.
There are no flow variables in this relation. -/
structure Edge (h : K) (x m y n : V K r) : Prop where
  src : CubeAt h x ∧ MassAt h m
  dst : CubeAt h y ∧ MassAt h n
  lower : ∀ i a, dot (liftVec K (A.row i a)) x ≤ y i
  tests : Tests A T m n

theorem homogeneous {h a : K} {x m y n : V K r} (ha : 0 ≤ a)
    (e : Edge A T h x m y n) :
    Edge A T (a*h) (scale a x) (scale a m) (scale a y) (scale a n) := by
  have boxes {u w : V K r} (b : CubeAt h u ∧ MassAt h w) :
      CubeAt (a*h) (scale a u) ∧ MassAt (a*h) (scale a w) := by
    refine ⟨fun k => ⟨mul_nonneg ha (b.1 k).1,mul_le_mul_of_nonneg_left (b.1 k).2 ha⟩,
      fun k => mul_nonneg ha (b.2.1 k),?_⟩
    simp only [scale,← mul_sum]
    exact mul_le_mul_of_nonneg_left b.2.2 ha
  refine ⟨boxes e.src,boxes e.dst,fun i b => ?_,?_⟩
  · rw [dot_scale_right]
    exact mul_le_mul_of_nonneg_left (e.lower i b) ha
  · change Tests A T (a • m) (a • n)
    intro w hw
    refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos ha (e.tests w hw))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add,mul_left_comm]

def Projects (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop :=
  ∀ m n, Flow (liftModel K A) m n ↔ Tests A T m n

theorem edge_iff (p : Projects A T K) {h : K} {x m y n : V K r} :
    Edge A T h x m y n ↔ Scaled (liftModel K A) h x m y n :=
  ⟨fun e => ⟨e.src,e.dst,e.lower,(p m n).mpr e.tests⟩,
    fun e => ⟨e.src,e.dst,e.lower,(p m n).mp e.flow⟩⟩

variable (v μ : V ℚ r) (i : Fin r)

/-- The rational signal before multiplying by the scale. -/
def gap (j : ℕ) : ℚ := ((F A)^[j] v) i - dot μ ((F A)^[j] v)

def Trail (h : K) (j : ℕ) (x m : ℕ → V K r) : Prop :=
  x 0 = scale h (liftVec K v) ∧ m 0 = scale h (basis i) ∧
  ∀ k < j, Edge A T h (x k) (m k) (x (k+1)) (m (k+1))

/-- Include the initial point even when the requested horizon is zero. -/
theorem trail_bounds (hv : Cube v) (hp : Prob μ) {h : K} (hh : 0 ≤ h)
    {j : ℕ} {x m : ℕ → V K r} (t : Trail A T v i h j x m) (k : ℕ) (hk : k ≤ j) :
    CubeAt h (x k) ∧ MassAt h (m k) ∧
      |ell (liftVec K v) (liftVec K μ) (x k) (m k)| ≤ h := by
  have b : CubeAt h (x k) ∧ MassAt h (m k) := by
    cases k with
    | zero =>
      rw [t.1,t.2.1]
      have a := cube_cast K hv
      have e := basis_prob (K := K) i
      refine ⟨fun l => ⟨mul_nonneg hh (a l).1,mul_le_of_le_one_right hh (a l).2⟩,
        fun l => mul_nonneg hh (e.1 l),?_⟩
      simp only [scale,← mul_sum,e.2,mul_one,le_refl]
    | succ k => exact (t.2.2 k hk).dst
  exact ⟨b.1,b.2,boxed (cube_cast K hv) (prob_cast K hp) b.1 b.2⟩

theorem gap_cast (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (j : ℕ) :
    (gap A v μ i j : K) =
    ((F (liftModel K A))^[j] (liftVec K v)) i -
      dot (liftVec K μ) ((F (liftModel K A))^[j] (liftVec K v)) := by
  rw [iter_cast,dot_cast,gap,Rat.cast_sub]
  rfl

theorem upper (p : Projects A T K) (hp : Prob μ) {h : K} (hh : 0 ≤ h)
    {j : ℕ} {x m : ℕ → V K r} (t : Trail A T v i h j x m) :
    ell (liftVec K v) (liftVec K μ) (x j) (m j) ≤ h * (gap A v μ i j : K) := by
  obtain ⟨lo,hi⟩ := sandwich_scaled (liftModel K A) (x := x) (m := m) (j := j)
    hh (fun k hk => (edge_iff A T p).mp (t.2.2 k hk)) t.1.ge t.2.1
  have dl := dot_mono (prob_cast K hp).mass lo
  rw [dot_scale_right] at dl
  rw [dot_basis] at hi
  rw [gap_cast,mul_sub]
  exact sub_le_sub hi dl

theorem attainable (p : Projects A T K) (hv : Cube v) {h : K} (hh : 0 ≤ h) (j : ℕ) :
    ∃ x m, Trail A T v i h j x m ∧
      ell (liftVec K v) (liftVec K μ) (x j) (m j) = h * (gap A v μ i j : K) := by
  obtain ⟨x,m,start,fst,run,_,low,high⟩ :=
    attain_scaled (liftModel K A) hh (cube_cast K hv) (basis_prob i) j
  refine ⟨x,m,⟨start,fst,fun k hk => (edge_iff A T p).mpr (run k hk)⟩,?_⟩
  rw [ell,high,dot_basis,low j le_rfl,dot_scale_right,gap_cast,mul_sub]

private theorem q_vec (u : V ℚ r) : liftVec ℚ u = u := by
  funext k
  simp [liftVec]

private theorem q_model : liftModel ℚ A = A := by
  cases A
  simp [liftModel]
  funext k a
  exact q_vec _

private theorem lift_box {h : ℚ} {x m : V ℚ r}
    (e : CubeAt h x ∧ MassAt h m) :
    CubeAt (h : ℝ) (liftVec ℝ x) ∧ MassAt (h : ℝ) (liftVec ℝ m) := by
  refine ⟨fun i => ⟨Rat.cast_nonneg.mpr (e.1 i).1,Rat.cast_le.mpr (e.1 i).2⟩,
    fun i => Rat.cast_nonneg.mpr (e.2.1 i),?_⟩
  rw [cast_total]
  exact Rat.cast_le.mpr e.2.2

theorem lift_edge (pq : Projects A T ℚ) (pr : Projects A T ℝ)
    {h : ℚ} {x m y n : V ℚ r} (e : Edge A T h x m y n) :
    Edge A T (h : ℝ) (liftVec ℝ x) (liftVec ℝ m) (liftVec ℝ y) (liftVec ℝ n) := by
  have step := (edge_iff A T pq).mp e
  rw [q_model] at step
  refine ⟨lift_box step.src,lift_box step.dst,fun k a => ?_,(pr _ _).mp (flow_cast ℝ step.flow)⟩
  rw [dot_cast]
  exact Rat.cast_le.mpr (step.lower k a)

theorem lift_trail (pq : Projects A T ℚ) (pr : Projects A T ℝ)
    {h : ℚ} {j : ℕ} {x m : ℕ → V ℚ r} (t : Trail A T v i h j x m) :
    Trail A T v i (h : ℝ) j (liftVec ℝ ∘ x) (liftVec ℝ ∘ m) := by
  refine ⟨?_,?_,fun k hk => lift_edge A T pq pr (t.2.2 k hk)⟩
  · funext k
    simp [t.1,scale,liftVec]
  · funext k
    simp [t.2.1,scale,liftVec,basis,apply_ite Rat.cast]

/-- The supremum is an attained maximum even for zero steps or zero scale. -/
def Maximum (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop :=
  ∀ h : K, 0 ≤ h → ∀ j : ℕ,
    (∀ x m, Trail A T v i h j x m →
      ell (liftVec K v) (liftVec K μ) (x j) (m j) ≤ h * (gap A v μ i j : K)) ∧
    (∃ x m, Trail A T v i h j x m ∧
      ell (liftVec K v) (liftVec K μ) (x j) (m j) = h * (gap A v μ i j : K))

theorem maximum (p : Projects A T K) (hv : Cube v) (hp : Prob μ) :
    Maximum A T v μ i K :=
  fun _ hh j => ⟨fun _ _ t => upper A T v μ i p hp hh t,attainable A T v μ i p hv hh j⟩

/-- The rational path, embedded coordinate by coordinate, is optimal over ℝ. -/
def Shared : Prop :=
  ∀ h : ℚ, 0 ≤ h → ∀ j : ℕ, ∃ x m : ℕ → V ℚ r,
    Trail A T v i h j x m ∧ ell v μ (x j) (m j) = h * gap A v μ i j ∧
    Trail A T v i (h : ℝ) j (liftVec ℝ ∘ x) (liftVec ℝ ∘ m) ∧
    ell (liftVec ℝ v) (liftVec ℝ μ) (liftVec ℝ (x j)) (liftVec ℝ (m j)) =
      (h : ℝ) * (gap A v μ i j : ℝ)

theorem shared (pq : Projects A T ℚ) (pr : Projects A T ℝ) (hv : Cube v) :
    Shared A T v μ i := by
  intro h hh j
  obtain ⟨x,m,t,e⟩ := attainable A T v μ i pq hv hh j
  rw [q_vec,q_vec,Rat.cast_id] at e
  refine ⟨x,m,t,e,lift_trail A T v i pq pr t,?_⟩
  rw [ell,dot_cast,dot_cast,← Rat.cast_sub,← Rat.cast_mul]
  exact congrArg (fun a : ℚ => (a : ℝ)) e

theorem all_dimensions :
    ∃ T : Finset (Row A → ℚ), ∀ (v μ : V ℚ r) (i : Fin r), Cube v → Prob μ →
      Maximum A T v μ i ℚ ∧ Maximum A T v μ i ℝ ∧ Shared A T v μ i := by
  obtain ⟨U,hq,hr⟩ := project A
  have pq : Projects A U ℚ := by
    unfold Projects
    rw [q_model]
    exact hq
  refine ⟨U,fun v μ i hv hp => ⟨maximum A U v μ i pq hv hp,
    maximum A U v μ i (K := ℝ) hr hv hp,shared A U v μ i pq hr hv⟩⟩

/-- Two four-dimensional vectors and the zero-based coordinate 2. -/
theorem lemma58 (M : Model ℚ 4) :
    ∃ T : Finset (Row M → ℚ), ∀ v μ : V ℚ 4, Cube v → Prob μ →
      Maximum M T v μ 2 ℚ ∧ Maximum M T v μ 2 ℝ ∧ Shared M T v μ 2 := by
  obtain ⟨U,hu⟩ := all_dimensions M
  exact ⟨U,fun v μ => hu v μ 2⟩

end SLC.Signal
