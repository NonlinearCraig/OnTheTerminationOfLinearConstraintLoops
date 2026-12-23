import SLC.Concise.BitCore

/-!
# A finite integer-row interface for the static constraints

Every representation carries an explicit zero coefficient in the
specified target column, including rows coming from a finite conjunction.
-/

namespace SLC.Bit
open Isolation Rows Finset
noncomputable section

variable {n r : ℕ} {i j : Fin n}
abbrev Func (n : ℕ) := W n → W n → ℝ

def src (j : Fin n) : Form n := AddMonoidHom.mk' (fun z => z.1 j) (by intros; rfl)
def dst (j : Fin n) : Form n := AddMonoidHom.mk' (fun z => z.2 j) (by intros; rfl)

theorem eval_src (x y : W n) (j : Fin n) : evaluate x y (src j) = x j := by
  simp [evaluate,src,unitVec,ite_mul]

theorem eval_dst (x y : W n) (j : Fin n) : evaluate x y (dst j) = y j := by
  simp [evaluate,dst,unitVec,ite_mul]

theorem cast_iff (P : Rows n r) (x y : Vec n) :
    P.Step x y ↔ FE P (cast x) (cast y) := by
  rw [matrix_iff]
  apply forall_congr'
  intro j
  rw [P.lhs_eq]
  simp only [cast]
  norm_cast

def Linear (i : Fin n) (f : Func n) : Prop :=
  ∃ a : Form n, a (0,unitVec i) = 0 ∧ ∀ x y, evaluate x y a = f x y

namespace Linear
variable {f g : Func n}

theorem left (j : Fin n) : Linear i (fun x _ => x j) :=
  ⟨src j,rfl,fun x y => eval_src x y j⟩

theorem right (ne : j ≠ i) : Linear i (fun _ y => y j) := by
  exact ⟨dst j,by simp [dst,unitVec,Ne.symm ne],fun x y => eval_dst x y j⟩

theorem nil : Linear i (fun _ _ => 0) := ⟨0,rfl,fun _ _ => map_zero _⟩

theorem add (hf : Linear i f) (hg : Linear i g) :
    Linear i (fun x y => f x y + g x y) := by
  obtain ⟨a,u,ha⟩ := hf
  obtain ⟨b,v,hb⟩ := hg
  exact ⟨a+b,by simp [u,v],fun x y => by rw [map_add,ha,hb]⟩

theorem sub (hf : Linear i f) (hg : Linear i g) :
    Linear i (fun x y => f x y - g x y) := by
  obtain ⟨a,u,ha⟩ := hf
  obtain ⟨b,v,hb⟩ := hg
  exact ⟨a-b,by simp [u,v],fun x y => by rw [map_sub,ha,hb]⟩

theorem mul (hf : Linear i f) (z : ℤ) :
    Linear i (fun x y => (z : ℝ) * f x y) := by
  obtain ⟨a,u,h⟩ := hf
  exact ⟨z • a,by simp [u],fun x y => by rw [map_zsmul,zsmul_eq_mul,h]⟩

theorem sum {I : Type} [Fintype I] {f : I → Func n} (hf : ∀ j, Linear i (f j)) :
    Linear i (fun x y => ∑ j, f j x y) := by
  choose a zero h using hf
  refine ⟨∑ j, a j,?_,fun x y => ?_⟩
  · simp [AddMonoidHom.finset_sum_apply,zero]
  · simp only [map_sum,h]

end Linear

def Poly (i : Fin n) (P : W n → W n → Prop) : Prop :=
  ∃ r, ∃ R : Rows n r, (∀ j, R.B j i = 0) ∧ ∀ x y, FE R x y ↔ P x y

namespace Poly

variable {f g : Func n} {P Q : W n → W n → Prop}

theorem and (h : Poly i P) (k : Poly i Q) :
    Poly i (fun x y => P x y ∧ Q x y) := by
  obtain ⟨r,R,z,a⟩ := h
  obtain ⟨s,S,u,b⟩ := k
  refine ⟨r+s,⟨Fin.append R.lhs S.lhs, Fin.append R.rhs S.rhs⟩,?_,fun x y => ?_⟩
  · rw [Fin.forall_fin_add]
    simp only [B,Fin.append_left,Fin.append_right]
    exact ⟨z,u⟩
  · dsimp only
    rw [← a,← b,FE,Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right]
    rfl

theorem lower (z : ℤ) (h : Linear i f) :
    Poly i (fun x y => (z : ℝ) ≤ f x y) := by
  obtain ⟨a,g,e⟩ := h
  exact ⟨1,⟨fun _ => a,fun _ => z⟩,fun _ => g,
    fun x y => by simp only [FE,e,forall_const]⟩

theorem upper (z : ℤ) (h : Linear i f) :
    Poly i (fun x y => f x y ≤ (z : ℝ)) := by
  simpa only [Int.cast_neg,Int.cast_zero,zero_sub,neg_le_neg_iff] using
    lower (-z) (Linear.nil.sub h)

theorem le (hf : Linear i f) (hg : Linear i g) :
    Poly i (fun x y => f x y ≤ g x y) := by
  simpa only [Int.cast_zero,sub_nonneg] using lower 0 (hg.sub hf)

theorem eq (hf : Linear i f) (hg : Linear i g) :
    Poly i (fun x y => f x y = g x y) := by
  simpa only [le_antisymm_iff] using (le hf hg).and (le hg hf)

theorem equal (z : ℤ) (hf : Linear i f) :
    Poly i (fun x y => f x y = (z : ℝ)) := by
  simpa only [le_antisymm_iff] using (upper z hf).and (lower z hf)

theorem all {I : Type} [Fintype I] {P : I → W n → W n → Prop}
    (h : ∀ a, Poly i (P a)) : Poly i (fun x y => ∀ a, P a x y) := by
  classical
  have fold (s : Finset I) : Poly i (fun x y => ∀ a ∈ s, P a x y) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0,⟨Fin.elim0,Fin.elim0⟩,fun a => Fin.elim0 a,fun _ _ => by simp [FE]⟩
    | @insert a s _ ih =>
      simpa only [forall_mem_insert] using (h a).and ih
  simpa only [mem_univ,forall_const] using fold univ

end Poly

end
end SLC.Bit
