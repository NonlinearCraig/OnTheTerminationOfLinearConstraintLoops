import SLC.Paper.Hull

/-!
# Proposition 63 for a finite table of integer edges

Use the rational convex hull of the listed displacements. The test
on that hull produces rational coefficients for a single affine
component, evaluated here on the original integer states.
-/

namespace SLC.Reachable

open Chain Ranking

def liftZ {n : ℕ} (x : Vec n) : Fin n → ℚ := fun j => x j

private theorem eval_liftZ {n : ℕ} (f : Affine n) (x : Vec n) :
    f.eval x = f.constant + row f.coeff (liftZ x) := rfl

theorem integer_test {n : ℕ} {I : Type} [Fintype I] (x y : I → Vec n)
    (R : Vec n → Vec n → Prop) (tab : ∀ p q, R p q ↔ ∃ i, x i = p ∧ y i = q) :
    (Ranking.HasDepth R ↔ ¬ InHull (fun i => liftZ (y i) - liftZ (x i)) 0) ∧
    (Ranking.HasDepth R ↔ ∃ f : Ranking.Affine n,
      Ranking.Multiphase R (fun _ : Fin 1 => f.eval)) := by
  have left : HasDepth R → ¬ InHull (fun i => liftZ (y i) - liftZ (x i)) 0 := by
    rintro ⟨k,f,h⟩
    apply (separate _).mpr
    refine ⟨(f 0).coeff,fun i => ?_⟩
    have drop := first_drops h ((tab _ _).mpr ⟨i,rfl,rfl⟩)
    rw [eval_liftZ,eval_liftZ] at drop
    rw [map_sub]
    linarith only [drop]
  have right (no : ¬ InHull (fun i => liftZ (y i) - liftZ (x i)) 0) :
      ∃ f : Affine n, Multiphase R (fun _ : Fin 1 => f.eval) := by
    obtain ⟨test,collapse⟩ := finite_test (fun i => liftZ (x i)) (fun i => liftZ (y i))
    obtain ⟨a,b,h⟩ := collapse.mp (test.mpr no)
    refine ⟨⟨a,b⟩,fun p q e => ?_⟩
    obtain ⟨i,rfl,rfl⟩ := (tab p q).mp e
    obtain ⟨j,_,on,_,dec⟩ := h _ _ ⟨i,rfl,rfl⟩
    refine ⟨0,?_,fun l hl => False.elim ((Fin.not_lt_zero l) hl),fun _ _ => ?_⟩
    · change 0 ≤ b + row a (liftZ (x i))
      rw [add_comm]
      exact on
    · change 1 ≤ b + row a (liftZ (x i)) - (b + row a (liftZ (y i)))
      rw [add_sub_add_left_eq_sub]
      exact dec 0 (Nat.zero_le j)
  have one : (∃ f : Affine n, Multiphase R (fun _ : Fin 1 => f.eval)) → HasDepth R := by
    rintro ⟨f,h⟩
    exact ⟨0,fun _ => f,h⟩
  exact ⟨⟨left,one ∘ right⟩,⟨right ∘ left,one⟩⟩

end SLC.Reachable
