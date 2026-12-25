import SLC.Paper.RegularSignsAverageSum

/-!
# Repeated averaging by positive finite combinations

At step m the linear functional is supported on indices at least m.
It preserves pointwise limits of sequences since each step uses only
a finite positive combination of earlier functionals.
-/

namespace SLC.RegularSigns.Shift.Average
open Finset Filter Topology
noncomputable section

variable {D : Type} [Fintype D] {β η : ℝ}

abbrev Obs := Seq →ₗ[ℝ] ℝ

def lag (i : ℕ) : Module.End ℝ Seq where
  toFun u n := u (n+i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lag_apply (u : Seq) (i n : ℕ) : lag i u n = u (n+i) := rfl

def avg (η β : ℝ) (u : Seq) : Seq := fun n => η * total β u (n+1)

structure Good (m : ℕ) (A : Obs) : Prop where
  nn : ∀ u, (∀ n ≥ m, 0 ≤ u n) → 0 ≤ A u
  pos : ∀ u, (∀ n ≥ m, 0 < u n) → 0 < A u
  lim : ∀ x : ℕ → Seq, ∀ y : Seq, (∀ j, Tendsto (fun n => x n j) atTop (𝓝 (y j))) →
    Tendsto (fun n => A (x n)) atTop (𝓝 (A y))

def initial : Obs := LinearMap.proj 0

theorem start : Good 0 initial :=
  ⟨fun _ g => g _ le_rfl,fun _ g => g _ le_rfl,fun _ _ g => g 0⟩

theorem Good.step {m : ℕ} {A : Obs} (good : Good m A) (he : 0 < η) (hb : 0 < β)
    (f : D → Seq) (ok : ∀ d, OK β (f d)) :
    ∃ B : Obs, Good (m+1) B ∧ ∀ d, B (f d) = A (avg η β (f d)) := by
  let U (i : ℕ) : Obs := (η * β^i) • A.comp (lag (i+1))
  let x (i : ℕ) (d : D) := U i (f d)
  let y (d : D) := A (avg η β (f d))
  have limit (d : D) : Tendsto (fun n => ∑ i ∈ range n, x i d) atTop (𝓝 (y d)) := by
    let X (n : ℕ) : Seq := ∑ i ∈ range n, (η * β^i) • lag (i+1) (f d)
    have lim (j) : Tendsto (fun n => X n j) atTop (𝓝 (avg η β (f d) j)) := by
      have eq : (fun n => X n j) = fun n => η * part β (f d) (j+1) n := by
        funext n
        simp only [X,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lag_apply,part,mul_sum,mul_assoc]
        exact sum_congr rfl fun i _ => by rw [show j + (i+1) = j+1+i by omega]
      rw [eq]
      exact ((ok d).limit hb (j+1)).const_mul _
    simpa only [X,map_sum,map_smul,x,U,LinearMap.smul_apply,LinearMap.comp_apply,y] using
      good.lim X _ lim
  obtain ⟨N,hN,w,hw,val⟩ := finite_positive x y limit
  refine ⟨∑ i ∈ range N, w i • U i,⟨?_,?_,?_⟩,fun d => ?_⟩
  · intro u hu
    simp only [LinearMap.sum_apply,U,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    exact sum_nonneg fun i hi => mul_nonneg (hw i (mem_range.mp hi)).le
      (mul_nonneg (mul_pos he (pow_pos hb i)).le (good.nn _ fun n hn => hu _ (by omega)))
  · intro u hu
    simp only [LinearMap.sum_apply,U,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    exact sum_pos (fun i hi => mul_pos (hw i (mem_range.mp hi))
      (mul_pos (mul_pos he (pow_pos hb i)) (good.pos _ fun n hn => hu _ (by omega))))
      ⟨0,mem_range.mpr hN⟩
  · intro x y lim
    simp only [LinearMap.sum_apply,U,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    refine tendsto_finsetSum _ (fun i _ => Tendsto.const_mul _ (Tendsto.const_mul _ ?_))
    exact good.lim (fun n => lag (i+1) (x n)) (lag (i+1) y) fun j => lim (j+(i+1))
  · simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact val d

theorem iterate (he : 0 < η) (hb : 0 < β) (f : D → Seq) (ok : ∀ d, OK β (f d)) :
    ∃ A : ℕ → Obs, A 0 = initial ∧ (∀ m, Good m (A m)) ∧
      ∀ m d, A (m+1) (f d) = A m (avg η β (f d)) := by
  let State (m : ℕ) := {A : Obs // Good m A}
  have step (m : ℕ) (a : State m) :
      ∃ b : State (m+1), ∀ d, b.val (f d) = a.val (avg η β (f d)) := by
    obtain ⟨B,hB,eq⟩ := a.property.step he hb f ok
    exact ⟨⟨B,hB⟩,eq⟩
  choose next eq using step
  let path : ∀ m, State m := Nat.rec ⟨initial,start⟩ next
  exact ⟨fun m => (path m).val,rfl,fun m => (path m).property,fun m => eq m (path m)⟩

end
end SLC.RegularSigns.Shift.Average
