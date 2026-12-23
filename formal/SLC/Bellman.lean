import SLC.BellmanFlow

/-!
# Simultaneous bounds for the relation Q in Lemma 47

For any horizon the state with least value and greatest dual objective
is attained by a single path. The forward coordinates are exact iterates.
At each step the mass is routed using the remaining horizon, independently
of the forward coordinates. All assertions include the zero-step case.
-/

namespace SLC.Bellman

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}
variable (A : Model K r) {x m : ℕ → V K r} {v μ : V K r} {j : ℕ} {h : K}

theorem lower_path (path : ∀ i < j, Scaled A h (x i) (m i) (x (i+1)) (m (i+1)))
    (x0 : v ≤ x 0) : (F A)^[j] v ≤ x j := by
  induction j with
  | zero => exact x0
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have prev := ih (fun i hi => path i (by omega))
    exact (monotone A prev).trans (path j (by omega)).lower_bound

def scale (h : K) (v : V K r) : V K r := fun i => h * v i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem scale_one (x : V K r) : scale 1 x = x := by
  funext i
  simp [scale]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_scale_left (h : K) (x y : V K r) : dot (scale h x) y = h * dot x y := by
  simp [dot,scale,mul_sum,mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_scale_right (h : K) (x y : V K r) : dot x (scale h y) = h * dot x y := by
  simp [dot,scale,mul_sum,mul_left_comm]

theorem homogeneous (hh : 0 ≤ h) (v : V K r) : F A (scale h v) = scale h (F A v) := by
  funext i
  change F A (scale h v) i = h * F A v i
  apply le_antisymm
  · obtain ⟨a,e⟩ := max_row A (scale h v) i
    rw [e,dot_scale_right]
    exact mul_le_mul_of_nonneg_left (row_le A v i a) hh
  · obtain ⟨a,e⟩ := max_row A v i
    rw [e,← dot_scale_right]
    exact row_le A (scale h v) i a

theorem iter_scale (hh : 0 ≤ h) (v : V K r) (j : ℕ) :
    (F A)^[j] (scale h v) = scale h ((F A)^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,homogeneous A hh]

theorem sandwich_scaled (hh : 0 ≤ h)
    (path : ∀ i < j, Scaled A h (x i) (m i) (x (i+1)) (m (i+1)))
    (x0 : scale h v ≤ x 0) (m0 : m 0 = scale h μ) :
    scale h ((F A)^[j] v) ≤ x j ∧ dot (m j) v ≤ h * dot μ ((F A)^[j] v) := by
  have lo := lower_path A path x0
  have hi := flow_path A (u := m) (j := j) (fun i hi => (path i hi).flow) v
  rw [iter_scale A hh] at lo
  rw [m0,dot_scale_left] at hi
  exact ⟨lo,hi⟩

theorem sandwich (path : ∀ i < j, Q A (x i) (m i) (x (i+1)) (m (i+1)))
    (x0 : v ≤ x 0) (m0 : m 0 = μ) :
    (F A)^[j] v ≤ x j ∧ dot (m j) v ≤ dot μ ((F A)^[j] v) := by
  refine ⟨lower_path A path x0,?_⟩
  rw [← m0]
  exact flow_path A (fun i hi => (path i hi).flow) v

theorem attain_scaled (hh : 0 ≤ h) (hv : Cube v) (hm : Prob μ) (j : ℕ) :
    ∃ x m : ℕ → V K r, x 0 = scale h v ∧ m 0 = scale h μ ∧
      (∀ i < j, Scaled A h (x i) (m i) (x (i+1)) (m (i+1))) ∧
      (∀ i ≤ j, CubeAt h (x i) ∧ MassAt h (m i)) ∧
      (∀ i ≤ j, x i = scale h ((F A)^[i] v)) ∧
      dot (m j) v = h * dot μ ((F A)^[j] v) := by
  have initial : MassAt h (scale h μ) := by
    refine ⟨fun i => mul_nonneg hh (hm.1 i),?_⟩
    simp [scale,← mul_sum,hm.2]
  obtain ⟨u,start,steps,guard,last⟩ := route_path A initial v j
  let f : ℕ → V K r := fun i => scale h ((F A)^[i] v)
  have boxes (i : ℕ) (hi : i ≤ j) : CubeAt h (f i) ∧ MassAt h (u i) := by
    refine ⟨fun k => ?_,guard i hi⟩
    have b := iter_cube A hv i k
    exact ⟨mul_nonneg hh b.1,mul_le_of_le_one_right hh b.2⟩
  refine ⟨f,u,rfl,start,?_,boxes,fun _ _ => rfl,by rwa [dot_scale_left] at last⟩
  intro i hi
  refine ⟨boxes i hi.le,boxes (i+1) hi,?_,steps i hi⟩
  intro k a
  have e : f (i+1) = F A (f i) := by
    dsimp only [f]
    rw [Function.iterate_succ_apply',homogeneous A hh]
  rw [e]
  exact row_le A _ _ _

theorem attain (hv : Cube v) (hm : Prob μ) (j : ℕ) :
    ∃ x m : ℕ → V K r, x 0 = v ∧ m 0 = μ ∧
      (∀ i < j, Q A (x i) (m i) (x (i+1)) (m (i+1))) ∧
      (∀ i ≤ j, Cube (x i) ∧ Mass (m i)) ∧
      x j = (F A)^[j] v ∧ dot (m j) v = dot μ ((F A)^[j] v) := by
  obtain ⟨f,u,e,g,steps,guard,lo,hi⟩ := attain_scaled A zero_le_one hv hm j
  exact ⟨f,u,by simpa [scale_one] using e,by simpa [scale_one] using g,steps,guard,
    by simpa [scale_one] using lo j le_rfl,by simpa using hi⟩

end SLC.Bellman
