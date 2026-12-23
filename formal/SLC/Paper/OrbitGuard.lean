import SLC.Paper.OrbitInteger
import SLC.Paper.SeparationChain
import SLC.Paper.Hull

/-!
# The forward orbit query in Corollary 64

A dummy zero guard also covers the case of no guards. The query has
(m+1)(n+1) coordinates. Failure gives a finite edge table, not an
automatic ranking. Two consecutive edges can have opposite displacements.
-/

namespace SLC.SingleOrbit
open Matrix AffineThreshold Markov MarkovEmbed

variable {m n : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m)) (x : Fin n → ℚ)

def observe (i : Fin (m+1)) : Matrix (Fin 1) (Fin (n+1)) ℚ :=
  Matrix.of fun _ => Fin.lastCases (motive := fun _ => Fin (n+1) → ℚ) 0 (W P) i

def query : Query ((m+1)*(n+1)) :=
  compile finProdFinEquiv (shift (M P) m) (MarkovEmbed.read (observe P) 0) (active 0 (aug x))

theorem at_block (j : ℕ) (i : Fin (m+1)) :
    (0 ≤ (query P x).term (j*(m+1)+i.val)) ↔
      0 ≤ (observe P i *ᵥ (M P ^ j) *ᵥ aug x) 0 := by
  unfold query
  rw [sign,← read_shift]
  rfl

theorem run_value (j : ℕ) : (M P ^ j) *ᵥ aug x = aug (iter P x j) := by
  simpa only [one_smul,one_pow] using M_iter P 1 j x

def pass (j : ℕ) := ∀ i, P.b i ≤ P.G i (iter P x j)

theorem positive_iff :
    (query P x).Positive ↔ ∀ j, pass P x j := by
  have guard (j) (i : Fin m) :
      (0 ≤ (query P x).term (j*(m+1)+i.castSucc.val)) ↔
        P.b i ≤ P.G i (iter P x j) := by
    rw [at_block,run_value]
    change 0 ≤ Fin.lastCases (motive := fun _ => Fin (n+1) → ℚ) 0 (W P) i.castSucc ⬝ᵥ aug (iter P x j) ↔ _
    rw [Fin.lastCases_castSucc,W_aug,sub_nonneg]
  constructor
  · exact fun h j i => (guard j i).mp (h _)
  · intro h t
    have split (j : ℕ) (i : Fin (m+1)) : 0 ≤ (query P x).term (j*(m+1)+i.val) := by
      cases i using Fin.lastCases with
      | cast i => exact (guard j i).mpr (h j i)
      | last =>
        rw [at_block]
        change 0 ≤ Fin.lastCases (motive := fun _ => Fin (n+1) → ℚ) 0 (W P) (Fin.last m) ⬝ᵥ _ 
        simp
    have r := split (t / (m+1)) ⟨t % (m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    dsimp only at r
    rw [Nat.div_add_mod' t (m+1)] at r
    exact r

/-- The actual transition relation with one specified initial point. -/
def reached (p q : Fin n → ℚ) :=
  (∃ (j : ℕ) (u : ℕ → Fin n → ℚ), u 0 = x ∧ u j = p ∧
    ∀ t < j, P.Edge (u t) (u (t+1))) ∧ P.Edge p q

theorem reached_iff (p q : Fin n → ℚ) :
    reached P x p q ↔ ∃ j, (∀ t ≤ j, pass P x t) ∧
      iter P x j = p ∧ iter P x (j+1) = q := by
  constructor
  · rintro ⟨⟨j,u,h0,rfl,run⟩,e⟩
    have eq (t) (ht : t ≤ j) : u t = iter P x t := by
      induction t with
      | zero => exact h0
      | succ t ih => rw [((P.edge_iff _ _).mp (run t ht)).2,ih (by omega),iter]
    refine ⟨j,?_,(eq j le_rfl).symm,?_⟩
    · intro t ht
      unfold pass
      rw [← eq t ht]
      rcases ht.eq_or_lt with rfl|lt
      · exact ((P.edge_iff _ _).mp e).1
      · exact ((P.edge_iff _ _).mp (run t lt)).1
    · rw [iter,← eq j le_rfl]
      exact ((P.edge_iff _ _).mp e).2.symm
  · rintro ⟨j,h,rfl,rfl⟩
    have e (t) (ht : t ≤ j) := (P.edge_iff (iter P x t) (iter P x (t+1))).mpr ⟨h t ht,rfl⟩
    exact ⟨⟨j,iter P x,rfl,rfl,fun t ht => e t ht.le⟩,e j le_rfl⟩

theorem infinite_iff :
    Nontermination (reached P x) ↔ (query P x).Positive := by
  rw [positive_iff]
  constructor
  · rintro ⟨_,u,_,h⟩ j
    have longer (t : ℕ) : ∃ k ≥ t, u t = iter P x k ∧ ∀ l < k, pass P x l := by
      induction t with
      | zero =>
        obtain ⟨k,ok,e,_⟩ := (reached_iff _ _ _ _).mp (h 0)
        exact ⟨k,Nat.zero_le _,e.symm,fun l hl => ok l hl.le⟩
      | succ t ih =>
        obtain ⟨k,g,eq,good⟩ := ih
        obtain ⟨guard,step⟩ := (P.edge_iff _ _).mp (h t).2
        refine ⟨k+1,by omega,by rw [step,eq,iter],?_⟩
        intro l hl
        rcases (Nat.le_of_lt_succ hl).eq_or_lt with rfl|lt
        · rw [eq] at guard
          exact guard
        · exact good l lt
    obtain ⟨k,hk,_,ok⟩ := longer (j+1)
    exact ok j hk
  · intro ok
    exact ⟨x,iter P x,rfl,fun j => (reached_iff _ _ _ _).mpr
      ⟨j,fun t _ => ok t,rfl,rfl⟩⟩

theorem failure_table {J : ℕ} (before : ∀ i < J, pass P x i) (bad : ¬pass P x J) (p q) :
    reached P x p q ↔ Reachable.listed (fun i : Fin J => iter P x i.val)
      (fun i => iter P x (i.val+1)) p q := by
  rw [reached_iff]
  constructor
  · rintro ⟨j,ok,e,f⟩
    exact ⟨⟨j,lt_of_not_ge fun le => bad (ok J le)⟩,e,f⟩
  · rintro ⟨i,e,f⟩
    exact ⟨i.val,fun t ht => before t (ht.trans_lt i.isLt),e,f⟩

end SLC.SingleOrbit
