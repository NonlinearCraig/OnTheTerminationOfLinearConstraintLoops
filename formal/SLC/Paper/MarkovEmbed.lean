import SLC.Paper.MarkovEmbedHull

/-!
# Embedding an observed rational orbit in a single Markov orbit

Appending the observations before doubling makes the chosen pair differences
a positive multiple of the observed vector at each time, including time zero.
-/

namespace SLC.MarkovEmbed

open Matrix Reachable

variable {I : Type} [Fintype I] {m : ℕ}
  (S : Matrix I I ℚ) (O : Matrix (Fin m) I ℚ) (u : I → ℚ)

abbrev Appended (I : Type) (m : ℕ) := I ⊕ Fin m

def augment : Matrix (Appended I m) (Appended I m) ℚ :=
  Matrix.of fun i j => match i, j with
    | .inl k, .inl l => S k l
    | .inr k, .inl l => (O * S) k l
    | _, .inr _ => 0

def attach : Appended I m → ℚ := Sum.elim u (O *ᵥ u)

theorem augment_step : augment S O *ᵥ attach O u = attach O (S *ᵥ u) := by
  funext i
  cases i with
  | inl k => simp [attach,augment,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  | inr k =>
    change _ = (O *ᵥ S *ᵥ u) k
    rw [Matrix.mulVec_mulVec]
    simp [attach,augment,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

variable [DecidableEq I]

theorem augment_orbit (j : ℕ) :
    (augment S O ^ j) *ᵥ attach O u = attach O ((S ^ j) *ᵥ u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' S,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih,augment_step]

/-- Observation indices, excluding the original state. -/
def observed (I : Type) (m : ℕ) : Fin m → Appended I m := Sum.inr

theorem dim_eq (I : Type) [Fintype I] (m : ℕ) :
    dim (Appended I m) = 2 * (Fintype.card I + m) := by
  simp [dim,Appended,two_mul]

variable [Nonempty (Appended I m)]
  (e : (Appended I m ⊕ Appended I m) ≃ Fin (dim (Appended I m)))

theorem observed_diff (j : ℕ) (i : Fin m) :
    ((number e (augment S O) ^ j) *ᵥ initial e (attach O u)) (first e (observed I m) i) -
      ((number e (augment S O) ^ j) *ᵥ initial e (attach O u)) (second e (observed I m) i) =
      2 * beta (attach O u) * (2 * alpha (augment S O))^j * (O *ᵥ (S ^ j) *ᵥ u) i := by
  rw [pair_diff,augment_orbit]
  rfl

theorem observed_hit (N : ℕ) :
    Markov.Hit (number e (augment S O)) (initial e (attach O u))
      (first e (observed I m)) (second e (observed I m)) N ↔
    InHull (fun j : Fin (N+1) => O *ᵥ (S ^ j.val) *ᵥ u) 0 := by
  rw [hit_pairs]
  simp only [augment_orbit]
  rfl

/-- One fixed rational instance works simultaneously at all time horizons. -/
theorem embed :
    ∃ (P : Matrix (Fin (dim (Appended I m))) (Fin (dim (Appended I m))) ℚ)
      (p : Fin (dim (Appended I m)) → ℚ) (a b : Fin m → Fin (dim (Appended I m))),
      Valid P p a b ∧ ∀ N : ℕ, InHull (fun j : Fin (N+1) => O *ᵥ (S ^ j.val) *ᵥ u) 0 ↔
        Markov.Hit P p a b N := by
  let e := Fintype.equivFin (Appended I m ⊕ Appended I m)
  exact ⟨_,_,_,_,valid e (augment S O) (attach O u) (observed I m)
    (fun _ _ h => Sum.inr.inj h), fun N => (observed_hit S O u e N).symm⟩

end SLC.MarkovEmbed
