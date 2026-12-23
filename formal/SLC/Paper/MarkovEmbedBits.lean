import SLC.Paper.MarkovEmbedHeight
import SLC.Paper.MarkovTestBits

/-!
# Entry-size bounds for the executable Markov compilation

Suppose the initial table, transition and observation have integer numerators
of absolute value at most B over a common denominator D ≤ B. Appending the
observations takes one matrix product. The second normalization step then
yields a bound quadratic in B and in the output order.
-/

namespace SLC.MarkovEmbed

open Matrix Finset

variable {D B : ℕ}

section Orbit

variable {I : Type} [Fintype I] {m : ℕ} {x : ℚ}

/-- Maximum numerator after a dot product on the original state space. -/
def budget (I : Type) [Fintype I] (B : ℕ) := (Fintype.card I + 1) * (B*B)

theorem Scaled.pad (I : Type) [Fintype I] (db : D ≤ B) (h : Scaled D B x) :
    Scaled (D*D) (budget I B) x := by
  have p := h.mul (Scaled.one db)
  rw [mul_one] at p
  exact p.increase (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem Scaled.dot {f g : I → ℚ} (hf : ∀ i, Scaled D B (f i)) (hg : ∀ i, Scaled D B (g i)) :
    Scaled (D*D) (budget I B) (f ⬝ᵥ g) :=
  (Scaled.sum fun i => (hf i).mul (hg i)).increase
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

variable {S : Matrix I I ℚ} {O : Matrix (Fin m) I ℚ} {u : I → ℚ}

theorem augment_scaled (db : D ≤ B)
    (hS : ∀ i j, Scaled D B (S i j)) (hO : ∀ i j, Scaled D B (O i j))
    (i j : Appended I m) : Scaled (D*D) (budget I B) (augment S O i j) := by
  rcases i with k | k <;> rcases j with l | l
  · exact (hS k l).pad I db
  · exact Scaled.zero _ _
  · exact Scaled.dot (hO k) (fun j => hS j l)
  · exact Scaled.zero _ _

theorem attach_scaled (db : D ≤ B)
    (hO : ∀ i j, Scaled D B (O i j)) (hu : ∀ i, Scaled D B (u i))
    (i : Appended I m) : Scaled (D*D) (budget I B) (attach O u i) := by
  rcases i with k | k
  · exact (hu k).pad I db
  · exact Scaled.dot (hO k) hu

def Instance.heightAtMost {n m : ℕ} (L : Instance n m) (H : ℕ) : Prop :=
  (∀ i j, Height H (L.P i j)) ∧ ∀ i, Height H (L.p i)

theorem compileOrbit_height [Nonempty (Appended I m)]
    (e : (Appended I m ⊕ Appended I m) ≃ Fin (dim (Appended I m)))
    (hD : 0 < D) (db : D ≤ B)
    (hS : ∀ i j, Scaled D B (S i j)) (hO : ∀ i j, Scaled D B (O i j))
    (hu : ∀ i, Scaled D B (u i)) :
    (compileOrbit e S O u).heightAtMost (3 * dim (Appended I m) * (D*D + budget I B)) :=
  ⟨fun i j => matrix_height (Nat.mul_pos hD hD) (augment_scaled db hS hO) (e.symm i) (e.symm j),
    fun i => start_height (Nat.mul_pos hD hD) (attach_scaled db hO hu) (e.symm i)⟩

end Orbit

variable {r m : ℕ} {M : Matrix (Fin r) (Fin r) ℚ} {W : Fin m → Fin r → ℚ}
  {b : Fin r → ℚ} {J : ℚ}

theorem update_scaled (m : ℕ) (db : D ≤ B) (hM : ∀ i j, Scaled D B (M i j))
    (hJ : Scaled D B J⁻¹) (i j : DataIndex m r) :
    Scaled D B (update m M J i j) := by
  rcases i with ⟨k,l⟩ | (_ | _) <;> rcases j with ⟨s,t⟩ | (_ | _)
  · simp only [update,Matrix.of_apply]
    split
    · exact hM _ _
    · exact Scaled.zero _ _
  all_goals first | exact Scaled.zero _ _ | exact Scaled.one db | exact hJ

theorem transition_scaled (m : ℕ) (db : D ≤ B) (hM : ∀ i j, Scaled D B (M i j))
    (hJ : Scaled D B J⁻¹) (i j : States m r) :
    Scaled D B (transition m M J i j) := by
  simp only [transition,shift,Matrix.of_apply]
  split
  · split
    · exact update_scaled _ db hM hJ _ _
    · rw [Matrix.one_apply]
      split
      · exact Scaled.one db
      · exact Scaled.zero _ _
  · exact Scaled.zero _ _

theorem project_scaled (db : D ≤ B) (hb : ∀ i, Scaled D B (b i))
    (s : Fin m ⊕ Bool) (l : Fin (r+1)) (p : DataIndex m r) :
    Scaled D B (project b s l p) := by
  refine Fin.lastCases ?_ (fun i => ?_) l
  · simp only [project,Matrix.of_apply,Fin.snoc_last]
    split
    · split
      · exact (Scaled.one db).neg
      · exact Scaled.one db
    · exact Scaled.zero _ _
  · rcases s with j | (_ | _) <;> rcases p with t | (_ | _)
    · simp only [project,Matrix.of_apply,Fin.snoc_castSucc]
      split
      · exact Scaled.one db
      · exact Scaled.zero _ _
    all_goals
      simp only [project,Matrix.of_apply,Fin.snoc_castSucc]
      first | exact Scaled.zero _ _ | exact (hb i).neg

theorem init_scaled (db : D ≤ B) (hW : ∀ i j, Scaled D B (W i j)) (i : States m r) :
    Scaled D B (init W i) := by
  rcases i with ⟨i,j⟩
  simp only [init,active]
  split
  · rcases j with ⟨s,t⟩ | (_ | _)
    · exact hW _ _
    · exact Scaled.one db
    · exact Scaled.one db
  · exact Scaled.zero _ _

theorem compileList_height (hD : 0 < D) (db : D ≤ B)
    (hM : ∀ i j, Scaled D B (M i j)) (hW : ∀ i j, Scaled D B (W i j))
    (hb : ∀ i, Scaled D B (b i)) (hJ : Scaled D B J⁻¹) :
    (compileList M W b J).heightAtMost (3 * order m r * (D*D + budget (States m r) B)) :=
  compileOrbit_height (indexList m r) hD db (transition_scaled m db hM hJ)
    (O := observation m b) (fun i p => project_scaled db hb _ i p.2) (init_scaled db hW)

def Instance.fitsBits {n m : ℕ} (L : Instance n m) (s : ℕ) : Prop :=
  (∀ i j, Markov.Fits s (L.P i j)) ∧ ∀ i, Markov.Fits s (L.p i)

theorem Instance.bits_of_height {n m H s : ℕ} {L : Instance n m}
    (h : L.heightAtMost H) (le : H < 2^s) : L.fitsBits s :=
  ⟨fun i j => ⟨lt_of_le_of_lt (h.1 i j).1 le,lt_of_le_of_lt (h.1 i j).2 le⟩,
    fun i => ⟨lt_of_le_of_lt (h.2 i).1 le,lt_of_le_of_lt (h.2 i).2 le⟩⟩

theorem budget_le (m r : ℕ) (db : D ≤ B) :
    D*D + budget (States m r) B ≤ order m r * (B*B) := by
  unfold budget
  calc
    _ ≤ B*B + (Fintype.card (States m r)+1)*(B*B) :=
      Nat.add_le_add_right (Nat.mul_le_mul db db) _
    _ = (Fintype.card (States m r)+2)*(B*B) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [order,dim_eq]
      omega

/-- The numerator magnitude and the denominator each fit in this many bits. -/
theorem compileList_bits {s t : ℕ} (hD : 0 < D) (db : D ≤ B)
    (hM : ∀ i j, Scaled D B (M i j)) (hW : ∀ i j, Scaled D B (W i j))
    (hb : ∀ i, Scaled D B (b i)) (hJ : Scaled D B J⁻¹)
    (hB : B ≤ 2^s) (hd : order m r ≤ 2^t) :
    (compileList M W b J).fitsBits (2 + t + t + s + s) := by
  apply Instance.bits_of_height (compileList_height hD db hM hW hb hJ)
  calc
    _ ≤ 3 * 2^t * (2^t * (2^s * 2^s)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd)
        ((budget_le m r db).trans (Nat.mul_le_mul hd (Nat.mul_le_mul hB hB)))
    _ < 4 * 2^t * (2^t * (2^s * 2^s)) := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.pow_pos (by decide))) (by positivity)
    _ = _ := by simp only [pow_add]; ring

end SLC.MarkovEmbed
