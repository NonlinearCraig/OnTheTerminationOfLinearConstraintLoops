import SLC.Paper.FieldBounds

/-!
# Row coding covers every finite rational input in Theorem 56

All numerators come from one augmented matrix. The same code serves for
rational and real reachable edges, and the initial rows apply only at time zero.
-/

namespace SLC.FieldBounds
open Reachable Chain Transfer Coding
open ReachableBounds (Instance Candidate)
variable {n r s : ℕ} (P : System n (Fin r) (Fin s) ℚ)

def table : Matrix (Fin r ⊕ Fin s) (Option (Fin n ⊕ Fin n)) ℚ :=
  Matrix.of fun i j => Sum.elim
    (fun a => j.elim (P.c a) (Sum.elim (P.A a) (P.B a)))
    (fun b => j.elim (P.h b) (Sum.elim (P.G b) (fun _ => 0))) i

def code : Instance :=
  let M := (table P).num
  (Coding.encode (fun i j => M (.inl i) (some (.inl j)))
    (fun i j => M (.inl i) (some (.inr j))) (fun i => M (.inl i) none),
   s,matrixCode (fun i j => M (.inr i) (some (.inl j))),
   vecCode (fun i => M (.inr i) none))

theorem cell (i j) :
    ((table P).num i j : ℚ) = table P i j * (table P).den :=
  (div_eq_iff (Nat.cast_ne_zero.mpr (table P).den_ne_zero)).mp ((table P).num_div_den i j)

theorem rhs_code (i : Fin r) :
    (data (code P)).c i = P.c i * (table P).den := by
  let v := fun i : Fin r => (table P).num (.inl i) none
  change (vec r (vecCode v) i : ℚ) = _
  rw [vec_code]
  exact cell P (.inl i) none

theorem start_code : (data (code P)).start = P.start := by
  have pos : (0 : ℚ) < (table P).den :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (table P).den_ne_zero)
  have rhs (i : Fin s) : (data (code P)).h i = P.h i * (table P).den := by
    let v := fun i : Fin s => (table P).num (.inr i) none
    change (vec s (vecCode v) i : ℚ) = _
    rw [vec_code]
    exact cell P (.inr i) none
  have coef (i : Fin s) (j : Fin n) :
      (data (code P)).G i j = P.G i j * (table P).den := by
    let m := fun (i : Fin s) (j : Fin n) => (table P).num (.inr i) (some (.inl j))
    change (vec n (pick (matrixCode m) i.val) j : ℚ) = _
    rw [matrix_code m i]
    exact cell P (.inr i) (some (.inl j))
  ext x
  change (∀ i : Fin s, (data (code P)).h i ≤ row ((data (code P)).G i) x) ↔
    ∀ i, P.h i ≤ row (P.G i) x
  apply forall_congr'
  intro i
  rw [rhs,← mul_le_mul_iff_left₀ pos (b := P.h i)]
  simp only [row_apply,coef,Finset.sum_mul,mul_right_comm]
  rfl

theorem step_code : (data (code P)).step = P.step := by
  have pos : (0 : ℚ) < (table P).den :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (table P).den_ne_zero)
  have a (i : Fin r) (j : Fin n) :
      (data (code P)).A i j = P.A i j * (table P).den := by
    let m := fun (i : Fin r) (j : Fin n) => (table P).num (.inl i) (some (.inl j))
    change (vec n (pick (matrixCode m) i.val) j : ℚ) = _
    rw [matrix_code m i]
    exact cell P (.inl i) (some (.inl j))
  have b (i : Fin r) (j : Fin n) :
      (data (code P)).B i j = P.B i j * (table P).den := by
    let m := fun (i : Fin r) (j : Fin n) => (table P).num (.inl i) (some (.inr j))
    change (vec n (pick (matrixCode m) i.val) j : ℚ) = _
    rw [matrix_code m i]
    exact cell P (.inl i) (some (.inr j))
  funext x y
  apply propext
  unfold System.step Edge
  apply forall_congr'
  intro i
  rw [rhs_code,← mul_le_mul_iff_left₀ pos (b := P.c i)]
  simp only [row_apply,a,b,add_mul,Finset.sum_mul,mul_right_comm]
  rfl

theorem edges_code : (data (code P)).reach = P.reach := by
  unfold System.reach
  rw [step_code,start_code]

theorem verify_input (k : ℕ) (c : Candidate) :
    (Rank P.reach (k+1) (ratRows (slope n c)) (intercept c) ↔
      ∀ t, test ((code P,k),c) t) ∧
    (Rank P.real.reach (k+1) (realRows (slope n c)) (realRhs (intercept c)) ↔
      ∀ t, test ((code P,k),c) t) := by
  rw [← P.rank_iff]
  have h := test_iff ((code P,k),c)
  change Rank (data (code P)).reach (k+1) (ratRows (slope n c)) (intercept c) ↔ _ at h
  rw [edges_code] at h
  exact ⟨h,h⟩

theorem synthesis_input (k : ℕ) :
    ((∃ a b, Rank P.reach (k+1) (ratRows a) b) ↔
      ∃ w, ∀ t, test ((code P,k),unpackTuple w) t) ∧
    ((∃ a b, Rank P.real.reach (k+1) (realRows a) (realRhs b)) ↔
      ∃ w, ∀ t, test ((code P,k),unpackTuple w) t) := by
  have h := atDepth_iff (code P) k
  unfold AtDepth at h
  rw [edges_code] at h
  exact ⟨h,(exists_congr fun _ => exists_congr fun _ => (P.rank_iff _ _ _).symm).trans h⟩

end SLC.FieldBounds

