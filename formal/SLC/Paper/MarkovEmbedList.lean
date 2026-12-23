import SLC.Paper.MarkovEmbedShift
import SLC.Paper.MarkovTestList

/-!
# Theorem 51, from the finite list to a positive Markov orbit

Each round updates the guard vectors, a constant coordinate and a
geometric scalar. There are m guard blocks, one slack block and one
target block. The matrices and the tested pairs are independent of k.
-/

namespace SLC.MarkovEmbed

open Matrix Finset Reachable Markov

variable {r m : ℕ}

abbrev DataIndex (m r : ℕ) := (Fin m × Fin r) ⊕ Bool

def data (v : Fin m → Fin r → ℚ) (d : ℚ) : DataIndex m r → ℚ
  | .inl (i,l) => v i l
  | .inr false => 1
  | .inr true => d

/-- One simultaneous update of all row vectors; the two extra coordinates
carry the constant 1 and the geometric scalar, respectively. -/
def update (m : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (J : ℚ) :
    Matrix (DataIndex m r) (DataIndex m r) ℚ :=
  Matrix.of fun i j => match i, j with
    | .inl (s,l), .inl (t,h) => if t = s then M l h else 0
    | .inr false, .inr false => 1
    | .inr true, .inr true => J⁻¹
    | _, _ => 0

theorem update_data (M : Matrix (Fin r) (Fin r) ℚ) (v : Fin m → Fin r → ℚ) (J d : ℚ) :
    update m M J *ᵥ data v d = data (fun i => M *ᵥ v i) (J⁻¹ * d) := by
  funext i
  rcases i with ⟨s,l⟩ | (_ | _)
  · unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]
    simp [data,update,ite_mul]
  · simp [data,update,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  · simp [data,update,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem data_orbit (M : Matrix (Fin r) (Fin r) ℚ) (v : ℕ → Fin m → Fin r → ℚ)
    (recurrence : ∀ j i, v (j+1) i = M *ᵥ v j i) (J : ℚ) (j : ℕ) :
    (update m M J ^ j) *ᵥ data (v 0) 1 = data (v j) (J ^ j)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,update_data,pow_succ,mul_inv_rev]
    rw [funext (recurrence j)]

/-- The three read-out matrices give exactly the guard, slack and target entries.
The sign in the last coordinate is supplied by the constant coordinate. -/
def project (b : Fin r → ℚ) (s : Fin m ⊕ Bool) : Matrix (Fin (r+1)) (DataIndex m r) ℚ :=
  Matrix.of (Fin.snoc
    (fun i p => match s,p with
      | .inl j, .inl t => if t = (j,i) then 1 else 0
      | .inr true, .inr true => -b i
      | _, _ => 0)
    (fun p => if p = .inr false then (if s = .inr true then -1 else 1) else 0))

theorem project_data (v : Fin m → Fin r → ℚ) (b : Fin r → ℚ) (d : ℚ) (s : Fin m ⊕ Bool) :
    project b s *ᵥ data v d = Markov.entry v b d s := by
  funext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · rcases s with j | (_ | _) <;>
      simp [Matrix.mulVec,dotProduct,project,data,Markov.entry]
  · rcases s with j | (_ | _) <;>
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,project,data,Markov.entry,mul_comm]

def slot (m : ℕ) : Fin m ⊕ Bool ≃ Fin (m+2) :=
  (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv

abbrev States (m r : ℕ) := Fin (m+2) × DataIndex m r

def transition (m : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (J : ℚ) :
    Matrix (States m r) (States m r) ℚ := shift (update m M J) (m+1)

def observation (m : ℕ) (b : Fin r → ℚ) : Matrix (Fin (r+1)) (States m r) ℚ :=
  read (fun i => project b ((slot m).symm i))

def init (v : Fin m → Fin r → ℚ) : States m r → ℚ := active 0 (data v 1)

variable (M : Matrix (Fin r) (Fin r) ℚ) (v : ℕ → Fin m → Fin r → ℚ)
  (recurrence : ∀ j i, v (j+1) i = M *ᵥ v j i) (b : Fin r → ℚ) (J : ℚ)

include recurrence

theorem list_realized (k : ℕ) (t : ListIndex k m) :
    observation m b *ᵥ (transition m M J ^ (times (slot m) k t).val) *ᵥ init (v 0) =
      orbitList v b J k t := by
  unfold observation transition init orbitList
  rw [times_val,read_shift,Equiv.symm_apply_apply,data_orbit M v recurrence,project_data]

theorem list_hull (k : ℕ) :
    InHull (orbitList v b J k) 0 ↔ InHull (fun j : Fin (horizon m k + 1) =>
      observation m b *ᵥ (transition m M J ^ j.val) *ᵥ init (v 0)) 0 := by
  rw [← hull_comp (times (slot m) k) (fun j : Fin (horizon m k + 1) =>
      observation m b *ᵥ (transition m M J ^ j.val) *ᵥ init (v 0))]
  simp only [list_realized M v recurrence]

abbrev order (m r : ℕ) := dim (Appended (States m r) (r+1))

omit recurrence in
theorem order_eq (m r : ℕ) : order m r = 2 * ((m+2) * (m*r+2) + (r+1)) := by
  rw [order,dim_eq]
  simp [States,DataIndex]

theorem list_embed :
    ∃ (P : Matrix (Fin (order m r)) (Fin (order m r)) ℚ)
      (p : Fin (order m r) → ℚ) (a c : Fin (r+1) → Fin (order m r)),
      Valid P p a c ∧ ∀ k : ℕ, InHull (orbitList v b J k) 0 ↔
        Markov.Hit P p a c (horizon m k) := by
  obtain ⟨P,p,a,c,h,hits⟩ := embed (transition m M J) (observation m b) (init (v 0))
  exact ⟨P,p,a,c,h,fun k => (list_hull M v recurrence b J k).trans (hits (horizon m k))⟩

theorem bounded_embed (hJ : 1 ≤ J) :
    ∃ (P : Matrix (Fin (order m r)) (Fin (order m r)) ℚ)
      (p : Fin (order m r) → ℚ) (a c : Fin (r+1) → Fin (order m r)),
      Valid P p a c ∧ ∀ k : ℕ, BoundedWeights v b J k ↔
        Markov.Hit P p a c (horizon m k) := by
  obtain ⟨P,p,a,c,h,hits⟩ := list_embed M v recurrence b J
  exact ⟨P,p,a,c,h,fun k => (orbitList_iff v b J hJ).symm.trans (hits k)⟩

end SLC.MarkovEmbed
