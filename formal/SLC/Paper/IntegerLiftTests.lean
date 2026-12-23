import SLC.Paper.IntegerLiftHeight
import Mathlib.Data.Fintype.Pi

/-! Every finite realization reduces pointwise modulo any modulus.
Each individual polynomial row identity holds where its own window fits. -/

namespace SLC.IntegerLift
open Polynomial Finset

variable {N S T : Type} [Fintype N] [Fintype S]
    {A B : Matrix S N ℤ} {b : Word S ℤ} {ℓ : ℕ} {x : Fin (ℓ+1) → N → ℤ}

omit [Fintype S] in
theorem finite_reduce (h : FiniteRun A B b ℓ x) (m : ℕ) :
    FiniteRun (A.map (Int.castRingHom (ZMod m))) (B.map (Int.castRingHom (ZMod m)))
      (castWord (Int.castRingHom (ZMod m)) b) ℓ (fun t j => (x t j : ZMod m)) := by
  intro t
  funext i
  have e := congrArg (Int.castRingHom (ZMod m)) (congrFun (h t) i)
  simpa [step,Matrix.mulVec,dotProduct,castWord] using e

theorem finite_identity (h : FiniteRun A B b ℓ x)
    (L : Matrix T S ℚ[X]) (ann : L * rational (pencil A B) = 0)
    (i : T) (t : ℕ) (fit : ∀ j d, d ∈ (L i j).support → t + d < ℓ) :
    run L (castWord rat b) i t = 0 := by
  obtain ⟨y,hy⟩ := (finite_iff A B b ℓ).mp ⟨x,h⟩
  have eq : run L (castWord rat b) i t =
      run L (castWord rat (run (pencil A B) y)) i t := by
    rw [run_apply,run_apply]
    apply sum_congr rfl
    intro j _
    rw [act_sum,act_sum]
    apply sum_congr rfl
    intro d hd
    simp only [castWord,Function.comp_apply,hy j _ (fit j d hd)]
  rw [eq,← run_map]
  change run L (run (rational (pencil A B)) _) i t = _
  rw [← run_mul,ann,run_zero]
  rfl

omit [Fintype S] in
theorem degree_projector [DecidableEq S] {d : ℕ}
    {U : Matrix N S ℤ[X]} {V : Matrix S N ℚ[X]}
    (du : ∀ i j, (U i j).natDegree ≤ d) (dv : ∀ i j, (V i j).natDegree ≤ 1)
    (i j : S) : (P₀ U V i j).natDegree ≤ d+1 := by
  rw [P₀,Matrix.sub_apply]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [Matrix.one_apply]
    split <;> simp
  · rw [Matrix.mul_apply]
    apply natDegree_sum_le_of_forall_le
    intro k _
    have hu : (rational U k j).natDegree ≤ d := natDegree_map_le.trans (du k j)
    exact (natDegree_mul_le.trans (Nat.add_le_add (dv i k) hu)).trans (Nat.add_comm _ _).le

section Paths

variable {α : Type} [Fintype α]

private theorem common_choice {P : α → ℕ → Prop}
    (down : ∀ u i j, i ≤ j → P u j → P u i) (h : ∀ k, ∃ u, P u k) :
    ∃ u, ∀ k, P u k := by
  classical
  by_contra q
  push Not at q
  choose n hn using q
  obtain ⟨u,hu⟩ := h (univ.sup n)
  exact hn u (down _ _ _ (le_sup (mem_univ u)) hu)

/-- Compactness of paths in a finite state set, allowing a different
transition relation at every instant. -/
theorem finite_alphabet (edge : ℕ → α → α → Prop)
    (h : ∀ k, ∃ z : Fin (k+1) → α, ∀ i : Fin k, edge i.val (z i.castSucc) (z i.succ)) :
    ∃ z : ℕ → α, ∀ i, edge i (z i) (z (i+1)) := by
  classical
  let lasts (t : ℕ) (u : α) (k : ℕ) := ∃ z : ℕ → α, z 0 = u ∧
    ∀ i < k, edge (t+i) (z i) (z (i+1))
  have down (t : ℕ) (u : α) (i j : ℕ) (e : i ≤ j) (w : lasts t u j) : lasts t u i := by
    obtain ⟨z,hz,hw⟩ := w
    exact ⟨z,hz,fun k hk => hw k (hk.trans_le e)⟩
  have ini : ∃ u, ∀ k, lasts 0 u k := by
    apply common_choice (down 0)
    intro k
    obtain ⟨z,hz⟩ := h k
    let x := fun i => if hi : i < k+1 then z ⟨i,hi⟩ else z 0
    refine ⟨x 0,x,rfl,fun i hi => ?_⟩
    simp only [x,dif_pos (show i < k+1 by omega),dif_pos (show i+1 < k+1 by omega),zero_add]
    exact hz ⟨i,hi⟩
  let good (t : ℕ) := {u : α // ∀ k, lasts t u k}
  have advance (t : ℕ) (u : good t) : ∃ v : good (t+1), edge t u.val v.val := by
    have h' : ∃ v, ∀ k, edge t u.val v ∧ lasts (t+1) v k := by
      apply common_choice
      · exact fun v i j hij w => ⟨w.1,down _ _ _ _ hij w.2⟩
      intro k
      obtain ⟨z,hz,hw⟩ := u.property (k+1)
      refine ⟨z 1,?_,fun i => z (i+1),rfl,fun i hi => ?_⟩
      · simpa [hz] using hw 0 (by omega)
      · rw [show t+1+i = t+(i+1) by omega]
        exact hw (i+1) (by omega)
    obtain ⟨v,hv⟩ := h'
    exact ⟨⟨v,fun k => (hv k).2⟩,(hv 0).1⟩
  choose next hnext using advance
  obtain ⟨u,hu⟩ := ini
  let z : ∀ t, good t := Nat.rec (motive := good) ⟨u,hu⟩ next
  exact ⟨fun t => (z t).val,fun t => hnext t (z t)⟩

end Paths

end SLC.IntegerLift
