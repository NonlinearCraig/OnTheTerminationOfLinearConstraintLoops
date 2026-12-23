import SLC.Paper.BoundedGraphPaths
import SLC.FinitePath
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Integer boxes and the finite threshold of Corollary 49

A symmetric radius B provides exactly (2B+1)^d integer points. Neither
every integer point nor every edge of the box need be present.
-/

namespace SLC.BoundedGraph

variable {d r B k : ℕ}

def InBox (B : ℕ) (x : Vec d) : Prop := ∀ i, |x i| ≤ (B : ℤ)

def Boxed (P : Rows d r) (B : ℕ) : Prop :=
  ∀ x y, P.Step x y → InBox B x ∧ InBox B y

abbrev Index (d B : ℕ) := Fin d → Fin (2*B+1)

def S (d B : ℕ) := (2*B+1)^d

def point (u : Index d B) : Vec d := fun i => ((u i).val : ℤ) - B

theorem point_mem (u : Index d B) : InBox B (point u) := by
  intro i
  rw [point,abs_le]
  have := (u i).isLt
  omega

def boxEquiv (d B : ℕ) : Index d B ≃ {x : Vec d // InBox B x} where
  toFun u := ⟨point u,point_mem u⟩
  invFun x i := ⟨(x.val i + B).toNat,by have := abs_le.mp (x.property i); omega⟩
  left_inv u := by
    funext i
    apply Fin.ext
    change (point u i + B).toNat = (u i).val
    rw [point]
    omega
  right_inv x := by
    apply Subtype.ext
    funext i
    change (((x.val i + B).toNat : ℤ) - B) = x.val i
    have := abs_le.mp (x.property i)
    omega

instance boxFintype (d B : ℕ) : Fintype {x : Vec d // InBox B x} :=
  Fintype.ofEquiv _ (boxEquiv d B)

theorem index_size (d B : ℕ) : Fintype.card (Index d B) = S d B := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem box_size (d B : ℕ) : Fintype.card {x : Vec d // InBox B x} = (2*B+1)^d :=
  (Fintype.card_congr (boxEquiv d B)).symm.trans (index_size _ _)

theorem positive (d B : ℕ) : 0 < S d B := Nat.pow_pos (Nat.succ_pos _)

/-- A bound on the number of binary digits of the threshold. -/
theorem binary_bound (d : ℕ) {h : ℕ} (hB : B < 2^h) :
    S d B < 2^((h+1)*d+1) := by
  have side : 2*B+1 ≤ 2^(h+1) := by rw [Nat.pow_succ]; omega
  have le := Nat.pow_le_pow_left side d
  rw [← Nat.pow_mul] at le
  unfold S
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem represented {x : Vec d} (h : InBox B x) : ∃ u : Index d B, point u = x :=
  ⟨(boxEquiv d B).symm ⟨x,h⟩,congrArg Subtype.val ((boxEquiv d B).apply_symm_apply ⟨x,h⟩)⟩

variable {P : Rows d r}

theorem Boxed.cover (h : Boxed P B) (x y : Vec d) (e : P.Step x y) :
    (∃ u : Index d B, point u = x) ∧ ∃ v : Index d B, point v = y :=
  ⟨represented (h x y e).1,represented (h x y e).2⟩

/-- In fact S edges (S+1 vertices) already suffice. -/
theorem same_start (h : Boxed P B) (x : Vec d) :
    PathFrom P.Step x (S d B) ↔ RunFrom P.Step x :=
  from_iff point h.cover (index_size d B).le (positive d B)

theorem sharp_cutoff (h : Boxed P B) :
    (FiniteTime P.Step ↔ Cap P.Step (S d B-1)) ∧
    (¬ Nontermination P.Step ↔ Cap P.Step (S d B-1)) ∧
    (Nontermination P.Step ↔ Budgets.Cycle P.Step) := by
  apply finite_iff point h.cover
  rw [index_size]
  omega

/-- The binary threshold test enumerates the starts, and uses the
verified integer path test with that exact start for the remaining query. -/
def test (P : Rows d r) (B k : ℕ) : Bool :=
  decide (∀ u : Index d B, ¬ P.test (point u) (k+1) = true)

theorem test_iff (h : Boxed P B) (k : ℕ) : test P B k = true ↔ Cap P.Step k := by
  simp only [test,decide_eq_true_eq,Rows.test_iff,cap_iff]
  refine ⟨fun all x p => ?_,fun all u => all (point u)⟩
  obtain ⟨w,rfl,steps⟩ := p
  obtain ⟨u,eq⟩ := (h.cover _ _ (steps 0 (Nat.succ_pos k))).1
  exact all u ⟨w,eq.symm,steps⟩

/-- The reduction k=S in Corollary 49 and the bounded-graph part of
Corollary 44, with a Boolean test for every threshold. -/
theorem corollary49 (h : Boxed P B) :
    Fintype.card {x : Vec d // InBox B x} = S d B ∧ 1 ≤ S d B ∧
    (∀ k, test P B k = true ↔ Cap P.Step k) ∧
    (FiniteTime P.Step ↔ Cap P.Step (S d B)) ∧
    (¬ Nontermination P.Step ↔ Cap P.Step (S d B)) ∧
    (Nontermination P.Step ↔ Budgets.Cycle P.Step) :=
  ⟨box_size d B,positive d B,test_iff h,
    finite_iff point h.cover ((index_size d B).le.trans (Nat.le_succ _))⟩

theorem terminates_iff (h : Boxed P B) :
    ¬ Nontermination P.Step ↔ FiniteTime P.Step := by
  obtain ⟨_,_,_,finite,terminates,_⟩ := corollary49 h
  exact terminates.trans finite.symm

theorem remaining_rank (h : Boxed P B) (t : ¬ Nontermination P.Step) :
    ∃ r : Vec d → ℕ, (∀ x, r x < S d B) ∧ (∀ x n, PathFrom P.Step x n ↔ n ≤ r x) ∧
      ∀ x y, P.Step x y → r y < r x := by
  obtain ⟨r,b,spec,drop⟩ := exact_rank ((sharp_cutoff h).2.1.mp t)
  exact ⟨r,fun x => by have := b x; have := positive d B; omega,spec,drop⟩

end SLC.BoundedGraph
