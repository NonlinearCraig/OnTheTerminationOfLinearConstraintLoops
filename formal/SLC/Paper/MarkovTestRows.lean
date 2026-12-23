import SLC.Paper.MarkovTestList
import SLC.Paper.AffineThreshold

/-!
# The transposed guard orbit and the Farkas representation in Theorem 51

The last column homogenizes the update. Independent positive factors
permit clearing denominators in both the update and guard arrays.
-/

namespace SLC.Markov
open Matrix AffineThreshold
noncomputable section

variable {n m k : ℕ} {K : Type} [Field K]
  (P : Loop K (Fin n → K) (Fin m)) (a d : K)

def iter (x : Fin n → K) : ℕ → Fin n → K
  | 0 => x
  | j+1 => P.F (iter x j) + P.u

/-- The last coordinate is one at every unscaled iterate. -/
def aug (x : Fin n → K) : Fin (n+1) → K := Fin.snoc x 1

def M : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of (Fin.snoc
    (fun i => Fin.snoc (fun j => P.F (Pi.single j 1) i) (P.u i))
    (Fin.snoc 0 1))

def W (i : Fin m) : Fin (n+1) → K :=
  Fin.snoc (fun j => P.G i (Pi.single j 1)) (-P.b i)

def target (n : ℕ) : Fin (n+1) → K := Fin.snoc 0 (-1)

def trows (j : ℕ) (i : Fin m) : Fin (n+1) → K :=
  ((a • M P)ᵀ ^ j) *ᵥ (d • W P i)

theorem trows_succ (j : ℕ) (i : Fin m) :
    trows P a d (j+1) i = (a • M P)ᵀ *ᵥ trows P a d j i := by
  rw [trows, pow_succ', ← mulVec_mulVec]
  rfl

private theorem units (x : Fin n → K) :
    ∑ i, x i • (Pi.single i 1 : Fin n → K) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

theorem aug_dot (u : Fin (n+1) → K) (x : Fin n → K) :
    u ⬝ᵥ aug x = (fun i : Fin n => u i.castSucc) ⬝ᵥ x + u (Fin.last n) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [aug, Fin.snoc_last, Fin.snoc_castSucc, mul_one, dotProduct]

theorem M_aug (x : Fin n → K) : M P *ᵥ aug x = aug (P.F x + P.u) := by
  have eq : P.F x = ∑ j, x j • P.F (Pi.single j 1) := by
    have e := congrArg P.F (units x)
    simp only [map_sum, map_smul] at e
    exact e.symm
  funext l
  refine Fin.lastCases ?_ (fun i => ?_) l
  · change (M P (Fin.last n)) ⬝ᵥ aug x = _
    rw [aug_dot]
    simp [M, aug]
  · change (M P i.castSucc) ⬝ᵥ aug x = _
    rw [aug_dot, eq]
    simp [M, aug, dotProduct, Finset.sum_apply, mul_comm]

theorem W_aug (i : Fin m) (x : Fin n → K) : W P i ⬝ᵥ aug x = P.G i x - P.b i := by
  have eq := congrArg (P.G i) (units x)
  simp only [map_sum, map_smul, smul_eq_mul] at eq
  rw [aug_dot, ← eq]
  simp [W, dotProduct, sub_eq_add_neg, mul_comm]

theorem M_iter (j : ℕ) (x : Fin n → K) :
    ((a • M P) ^ j) *ᵥ aug x = a ^ j • aug (iter P x j) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, smul_mulVec, mulVec_smul, M_aug,
      smul_smul, pow_succ', iter]

theorem trows_eval (j : ℕ) (i : Fin m) (x : Fin n → K) :
    trows P a d j i ⬝ᵥ aug x = d * (a ^ j * (P.G i (iter P x j) - P.b i)) := by
  rw [trows, ← transpose_pow, mulVec_transpose, ← dotProduct_mulVec, M_iter,
    smul_dotProduct, dotProduct_smul, W_aug, smul_eq_mul, smul_eq_mul]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem trows_path (ha : 0 < a) (hd : 0 < d) :
    P.Path (k+1) ↔ ∃ x, ∀ i : GuardIndex k m,
      0 ≤ trows P a d i.1.val i.2 ⬝ᵥ aug x := by
  have iff (j : ℕ) (i : Fin m) (x : Fin n → K) :
      0 ≤ trows P a d j i ⬝ᵥ aug x ↔ P.b i ≤ P.G i (iter P x j) := by
    rw [trows_eval, mul_nonneg_iff_of_pos_left hd,
      mul_nonneg_iff_of_pos_left (pow_pos ha j), sub_nonneg]
  constructor
  · rintro ⟨z, run⟩
    have eq (j : ℕ) (hj : j ≤ k) : z j = iter P (z 0) j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [((P.edge_iff _ _).mp (run j (by omega))).2, ih (by omega), iter]
    refine ⟨z 0, fun i => (iff _ _ _).mpr ?_⟩
    rw [← eq i.1.val (Nat.le_of_lt_succ i.1.isLt)]
    exact ((P.edge_iff _ _).mp (run i.1.val i.1.isLt)).1 i.2
  · rintro ⟨x, h⟩
    refine ⟨iter P x, fun j hj => (P.edge_iff _ _).mpr ⟨?_, rfl⟩⟩
    exact fun i => (iff _ _ _).mp (h (⟨j, hj⟩, i))

/-- Homogeneous Farkas alternative with the fixed target −e_last. -/
theorem target_iff {I : Type} [Fintype I] (v : I → Fin (n+1) → K) :
    (¬ ∃ x, ∀ i, 0 ≤ v i ⬝ᵥ aug x) ↔
      ∃ w : I → K, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = target n := by
  let A (i : I) := Chain.row (fun j : Fin n => v i j.castSucc)
  let c (i : I) := -v i (Fin.last n)
  have test (i : I) (x : Fin n → K) : 0 ≤ v i ⬝ᵥ aug x ↔ c i ≤ A i x := by
    rw [aug_dot]
    exact neg_le_iff_add_nonneg.symm
  simp only [test]
  rw [SLC.Paper.farkas A c]
  constructor
  · rintro ⟨w, nn, vanish, pos⟩
    let s := ∑ i, w i * c i
    have sp : 0 < s := pos
    refine ⟨fun i => s⁻¹ * w i, fun i => mul_nonneg (inv_pos.mpr sp).le (nn _), ?_⟩
    funext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · have eq : ∑ i, w i * v i (Fin.last n) = -s := by simp [s, c]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target, Fin.snoc_last,
        mul_assoc, ← Finset.mul_sum, eq, mul_neg, inv_mul_cancel₀ sp.ne']
    · have eq : ∑ i, w i * v i j.castSucc = 0 := by
        simpa [A, Chain.row_apply, Pi.single_apply, mul_ite] using vanish (Pi.single j 1)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target, Fin.snoc_castSucc,
        mul_assoc, ← Finset.mul_sum, eq, mul_zero, Pi.zero_apply]
  · rintro ⟨w, nn, eq⟩
    refine ⟨w, nn, ?_, ?_⟩
    · intro x
      have h (j : Fin n) : ∑ i, w i * v i j.castSucc = 0 := by
        simpa [Finset.sum_apply, target] using congrFun eq j.castSucc
      simp only [A, Chain.row_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]
    · have e := congrFun eq (Fin.last n)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target, Fin.snoc_last] at e
      simp only [c, mul_neg, Finset.sum_neg_distrib, e, neg_neg, zero_lt_one]

theorem time_weights (ha : 0 < a) (hd : 0 < d) :
    P.Time k ↔ ∃ w : GuardIndex k m → K, (∀ i, 0 ≤ w i) ∧
      ∑ i, w i • trows P a d i.1.val i.2 = target n := by
  rw [Loop.Time, trows_path P a d ha hd]
  exact target_iff _

end
end SLC.Markov
