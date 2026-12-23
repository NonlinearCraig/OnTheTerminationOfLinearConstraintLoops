import SLC.Paper.SeparationProduct
import SLC.Paper.DualSum
import SLC.Paper.SubsetClasses

/-!
# Corollary 41, the promise reduction

Over either field the two combination laws settle the depth test. Over
the integers the key point is that a rank of the product would still
exclude any infinite run of the input. Two successive projections of
the affine inequalities prove this directly on integer edges.
-/

namespace SLC.Separations.Promise

open Ranking

def countdown : Loop := ⟨1,3,mat1⟩
def growth : Loop := ⟨2,6,mat2⟩

def out (P : Loop) := frozen (product P growth) countdown

theorem size (P : Loop) :
    (out P).dim = P.dim + 4 ∧ (out P).rows = P.rows + 13 :=
  ⟨rfl, by change 4 + (P.rows + 6 + 3) = P.rows + 13; omega⟩

/-- Only the constants of the two fixed witnesses are added. -/
theorem bounded_entries {P : Loop} {H : ℕ} (hP : BoundedEntries P H) (h : 3 ≤ H) :
    BoundedEntries (out P) H := by
  refine frozen_bounded_entries (by omega) (product_bounded_entries hP ?_) ?_
  · simp [BoundedEntries,growth,mat2,Fin.forall_fin_succ,Rows.A,Rows.B,Rows.unitVec]
    omega
  · simp [BoundedEntries,countdown,mat1,Fin.forall_fin_succ,Rows.A,Rows.B,Rows.unitVec]
    omega

theorem real_terminating (P : Loop) : out P ∈ C3 :=
  (frozen_C3 _ _).mpr ⟨(product_C3 _ _).mpr (.inr witness2.1),incl23 witness1.1⟩

theorem field_iff (P : Loop) : out P ∈ C2 ↔ P ∈ C2 := by
  rw [out,frozen_C2,product_C2]
  exact ⟨fun h => h.1.resolve_right witness2.2, fun h => ⟨.inl h,witness1.1⟩⟩

private theorem step (P : Loop) (x y : Vec P.dim) :
    P.data.Step x y ↔ Scaled P (1:ℤ) x y := by
  simp only [Rows.Step,Rows.lhs_eq,Scaled,Int.cast_id,one_mul]

private theorem vacant (P : Loop) : Scaled P (0:ℤ) 0 0 := by
  intro i
  simp

/-- The entire integer countdown embeds in the second branch. -/
theorem integer_unbounded (P : Loop) (n : ℕ) : ∃ z, PathFrom (out P).data.Step z n := by
  let u (t : ℕ) : Vec 1 := fun _ => (n:ℤ) - t
  refine ⟨_,fun t => Frozen.pack (product P growth) countdown 0 0 (u t),rfl,fun t ht => ?_⟩
  rw [step]
  apply (scaled_frozen (product P growth) countdown (1:ℤ) _ _).mpr
  simp only [Frozen.pack_head,Frozen.pack_left,Frozen.pack_right,sub_zero]
  refine ⟨le_rfl,zero_le_one,trivial,vacant _,(step _ _ _).mp ?_⟩
  change mat1.Step (u t) (u (t+1))
  simp [Rows.Step,mat1,Fin.forall_fin_succ,u]
  omega

private def embed (P : Loop) (x : Vec P.dim) (a b : ℤ) : Vec (out P).dim :=
  Frozen.pack (product P growth) countdown 1 (Fin.append x ![a,b]) 0

private theorem embed_step (P : Loop) {x y : Vec P.dim} (e : P.data.Step x y)
    {a b : ℤ} (hb : 1 ≤ b) (ha : b ≤ a) :
    (out P).data.Step (embed P x a b) (embed P y (2*a) (3*b)) := by
  have g : mat2.Step ![a,b] ![2*a,3*b] := by
    simp [Rows.Step,mat2,Fin.forall_fin_succ]
    omega
  rw [step]
  apply (scaled_frozen (product P growth) countdown (1:ℤ) _ _).mpr
  simp only [embed,Frozen.pack_head,Frozen.pack_left,Frozen.pack_right,sub_self]
  refine ⟨zero_le_one,le_rfl,trivial,(step _ _ _).mp ?_,vacant _⟩
  have eq := Sync.grid_iff P growth Nat.one_pos (Fin.append x ![a,b]) (Fin.append y ![2*a,3*b])
  simp only [Sync.left_pair,Sync.right_pair,Grid.OnGrid,Nat.cast_one,one_mul] at eq
  exact eq.mpr ⟨e,g⟩

private def ca (P : Loop) (f : Affine (out P).dim) : ℚ :=
  f.coeff (Fin.castAdd 1 (Fin.natAdd P.dim (0:Fin 2))).succ

private def cb (P : Loop) (f : Affine (out P).dim) : ℚ :=
  f.coeff (Fin.castAdd 1 (Fin.natAdd P.dim (1:Fin 2))).succ

private theorem eval_embed (P : Loop) (f : Affine (out P).dim) (x : Vec P.dim) (a b : ℤ) :
    f.eval (embed P x a b) = f.eval (embed P x 0 0) + (b:ℚ) * cb P f + (a:ℚ) * ca P f := by
  simp only [Affine.eval,embed,Frozen.pack,out,frozen,product,growth,countdown,ca,cb]
  simp only [Fin.sum_univ_succ (n := P.dim+2+1)]
  simp only [Fin.sum_univ_add,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right]
  simp [Fin.sum_univ_two]
  ring

variable {k : ℕ}

/-- Keep only the phases that survive projection. -/
private def Drops (valid : Fin k → Prop) (A B : Fin k → ℚ) : Prop :=
  ∃ i, valid i ∧ 0 ≤ A i ∧ ∀ j ≤ i, valid j → 1 ≤ A j - B j

/-- For a sufficiently large positive integer t, a phase with nonzero
coefficient of t either starts negative or fails the required decrease. -/
private theorem project (valid : Fin k → Prop) (A B c : Fin k → ℚ)
    (m : ℚ) (hm : 1 < m) (n : ℕ)
    (h : ∀ t : ℕ, n ≤ t →
      Drops valid (fun i => A i + t*c i) (fun i => B i + m*t*c i)) :
    Drops (fun i => valid i ∧ c i = 0) A B := by
  have eventual (i : Fin k) : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      0 ≤ A i + t*c i → 1 ≤ A i + t*c i - (B i + m*t*c i) → c i = 0 := by
    rcases lt_trichotomy (c i) 0 with neg|eq|pos
    · obtain ⟨N,hN⟩ := exists_nat_gt (A i / -c i)
      refine ⟨N,fun t ht on _ => ?_⟩
      have large := (div_lt_iff₀ (neg_pos.mpr neg)).mp (hN.trans_le (Nat.cast_le.mpr ht))
      linarith only [on,large]
    · exact ⟨0,fun _ _ _ _ => eq⟩
    · obtain ⟨N,hN⟩ := exists_nat_gt ((A i - B i) / ((m-1)*c i))
      refine ⟨N,fun t ht _ drop => ?_⟩
      have large := (div_lt_iff₀ (mul_pos (sub_pos.mpr hm) pos)).mp
        (hN.trans_le (Nat.cast_le.mpr ht))
      linarith only [drop,large]
  choose N hN using eventual
  let t := max n (Finset.univ.sup N)
  obtain ⟨i,hi,on,drop⟩ := h t (le_max_left _ _)
  have big : N i ≤ t := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (le_max_right _ _)
  have z := hN i t big on (drop i le_rfl hi)
  refine ⟨i,⟨hi,z⟩,by simpa [z] using on,fun j hj act => ?_⟩
  simpa [act.2] using drop j hj act.1

private theorem impossible (valid : Fin k → Prop) (g : ℕ → Fin k → ℚ)
    (h : ∀ t, Drops valid (g t) (g (t+1))) : False := by
  have neg (j : ℕ) (hj : j ≤ k) :
      ∃ N, ∀ t ≥ N, ∀ i : Fin k, i.val < j → valid i → g t i < 0 := by
    induction j with
    | zero => exact ⟨0,fun _ _ i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ j ih =>
      obtain ⟨N,early⟩ := ih (by omega)
      let u : Fin k := ⟨j,hj⟩
      have later : ∃ M, ∀ t ≥ M, valid u → g t u < 0 := by
        by_cases v : valid u
        · have step (t : ℕ) (ht : N ≤ t) : 1 ≤ g t u - g (t+1) u := by
            obtain ⟨i,vi,on,drop⟩ := h t
            exact drop u (le_of_not_gt fun lt => (early t ht i lt vi).not_ge on) v
          have bound (m : ℕ) : g (N+m) u + m ≤ g N u := by
            induction m with
            | zero => simp
            | succ m hi =>
              rw [Nat.cast_succ,← Nat.add_assoc]
              linarith only [hi,step (N+m) (by omega)]
          obtain ⟨m,hm⟩ := exists_nat_gt (g N u)
          refine ⟨N+m,fun t ht _ => ?_⟩
          have hmt : (m:ℚ) ≤ ((t-N:ℕ):ℚ) := Nat.cast_le.mpr (by omega)
          have last := bound (t-N)
          rw [Nat.add_sub_of_le (by omega : N ≤ t)] at last
          linarith only [hm,hmt,last]
        · exact ⟨0,fun _ _ vu => (v vu).elim⟩
      obtain ⟨M,mature⟩ := later
      refine ⟨max N M,fun t ht i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
      · exact early t (by omega) i lt
      · rw [show i = u from Fin.ext eq]
        exact mature t (by omega)
  obtain ⟨N,bad⟩ := neg k le_rfl
  obtain ⟨i,vi,on,_⟩ := h N
  exact (bad N le_rfl i i.isLt vi).not_ge on

/-- Any infinite integer run in the input excludes integer depth in the
output, even though the product itself has no infinite real run. -/
theorem integer_obstruction (P : Loop) (run : Nontermination P.data.Step) :
    ¬ HasDepth (out P).data.Step := by
  obtain ⟨_,x,_,path⟩ := run
  rintro ⟨d,f,rank⟩
  let g (t : ℕ) (i : Fin (d+1)) := (f i).eval (embed P (x t) 0 0)
  let u (i : Fin (d+1)) := ca P (f i)
  let v (i : Fin (d+1)) := cb P (f i)
  apply impossible (fun i => (True ∧ u i = 0) ∧ v i = 0) g
  intro t
  apply project (fun i => True ∧ u i = 0) (g t) (g (t+1)) v 3 (by norm_num) 1
  intro b hb
  apply project (fun _ => True) _ _ u 2 (by norm_num) b
  intro a ha
  have e := embed_step P (path t) (a := a) (b := b) (by omega) (by omega)
  obtain ⟨i,on,_,drop⟩ := rank _ _ e
  dsimp only at on drop
  refine ⟨i,trivial,?_,fun j hj _ => ?_⟩
  · rw [eval_embed] at on
    simpa only [Int.cast_natCast] using on
  · have dec := drop j hj
    rw [eval_embed P (f j) (x t) (a:ℤ) (b:ℤ), eval_embed P (f j) (x (t+1))] at dec
    push_cast at dec
    exact dec

open Chain Transfer in
/-- Rational affine components restrict to the integer steps. -/
theorem integer_of_C2 (P : Loop) (h : P ∈ C2) : HasDepth P.data.Step := by
  let A := fun i j => (P.data.A i j : ℚ)
  let B := fun i j => (P.data.B i j : ℚ)
  let c := fun i => (P.data.rhs i : ℚ)
  obtain ⟨k,hk,r⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨u,hu⟩ := (Dual.rank_iff (ratRows A) (ratRows B) c hk).mp r
  obtain ⟨a,b,hq,_⟩ := rational_witness A B c hk hu
  let f (i : Fin (k+1)) : Affine P.dim := ⟨a i.val,b i.val⟩
  let upZ (v : Vec P.dim) : Fin P.dim → ℚ := fun j => v j
  have eq (i : Fin (k+1)) (v : Vec P.dim) :
      (f i).eval v = ratRows a i.val (upZ v) + b i.val := by
    simp only [f,Affine.eval,ratRows,row_apply,upZ,add_comm]
  refine ⟨k,f,?_⟩
  intro x y e
  have edge : Edge (ratRows A) (ratRows B) c (upZ x) (upZ y) := by
    intro i
    have h := (Int.cast_le (R := ℚ)).mpr (e i)
    rw [Rows.lhs_eq] at h
    push_cast at h
    exact h
  simpa only [eq] using rank_iff_multiphase.mp hq _ _ edge

open SubsetRows (FiniteInstance)

/-- The semantic reduction in Corollary 41. The two promises hold on all
inputs. Each of the three depth questions accepts exactly the negative
Subset Sum instances. -/
theorem corollary41 (I : FiniteInstance) :
    let R := out I.toLoop
    R ∈ C3 ∧ (∀ n, ∃ z, PathFrom R.data.Step z n) ∧
      (R ∈ C2 ↔ ¬ I.Yes) ∧
      ((∃ d : ℕ, 1 ≤ d ∧ ∃ a b, Chain.Rank (K := ℝ) (Over ℝ R.data) d a b) ↔ ¬ I.Yes) ∧
      (HasDepth R.data.Step ↔ ¬ I.Yes) := by
  have eq := (field_iff I.toLoop).trans I.five.2.1
  refine ⟨real_terminating _,integer_unbounded _,eq,(c2_real _).symm.trans eq,?_,
    fun no => integer_of_C2 _ (eq.mpr no)⟩
  intro rank yes
  apply integer_obstruction I.toLoop _ rank
  have run := (SubsetRows.numbered_iff (K := ℤ) I.data).mpr
    ((SubsetRows.integer_iff I.data).mpr (I.yes_iff.mpr yes))
  rw [← SubsetRows.asRows_step] at run
  exact run

end SLC.Separations.Promise
