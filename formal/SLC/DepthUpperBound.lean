import SLC.DepthUpper
import SLC.ConsequencesCertificates

/-!
# Checking a fixed multiphase tuple by bounded integer feasibility

Each proposed tuple partitions pairs of states by the truth values of
the system rows, both signs of every source value, and each unit drop.
Every inhabited part of this partition has a bounded representative.
Consequently the existential search for a tuple has a primitive recursive
matrix, even for variable systems, dimensions and tuple lengths.
-/

namespace SLC.DepthUpper

open SLC.Coding (Input dot pick entry vec vecCode cap system)
open SLC.Ranking (HasDepth)

section Cell

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]

/-- A false integer inequality is replaced by its reversed inequality
with threshold shifted by one. This preserves all bits simultaneously. -/
private theorem small_cell (L : I → ((D → ℤ) →+ ℤ)) (h : I → ℤ) (v : D → ℤ) (r : ℕ)
    (hl : ∀ i b, (L i (Feasibility.digit b)).natAbs ≤ r)
    (hh : ∀ i, (h i).natAbs ≤ r) :
    ∃ u, (∀ i, h i ≤ L i u ↔ h i ≤ L i v) ∧
      ∀ j, (u j).natAbs ≤ 2 ^ ((2 * (r+1) + 1) ^ Fintype.card I + 1) := by
  let F (i : I) := if h i ≤ L i v then L i else -L i
  let g (i : I) := if h i ≤ L i v then h i else 1 - h i
  have spec (i : I) (x : D → ℤ) : g i ≤ F i x ↔ (h i ≤ L i x ↔ h i ≤ L i v) := by
    by_cases hi : h i ≤ L i v
    · simp [g,F,hi]
    · simp only [g,F,if_neg hi,AddMonoidHom.neg_apply]
      omega
  have sat : Feasibility.Sat F g := ⟨v,fun i => (spec i v).mpr Iff.rfl⟩
  have rad : Feasibility.radius F g ≤ r+1 := by
    apply max_le
    · apply Finset.sup_le
      intro i _
      have := hh i
      unfold g
      split <;> omega
    · apply Finset.sup_le
      rintro ⟨i,b⟩ _
      have := hl i b
      dsimp only [F]
      split
      · omega
      · rw [AddMonoidHom.neg_apply,Int.natAbs_neg]
        omega
  have ok := (Feasibility.check_iff F g).mpr sat
  unfold Feasibility.check at ok
  obtain ⟨u,hu,small⟩ := Feasibility.small_solution F ok
  refine ⟨u,fun i => (spec i u).mp (hu i),fun j => ?_⟩
  exact (small j).le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 rad)) _)))

end Cell

private abbrev Coords (d : ℕ) := Bool × Fin d

private abbrev Atoms (n k : ℕ) :=
  Fin n ⊕ Fin (k+1) ⊕ Fin (k+1) ⊕ Fin (k+1)

private def linear {d : ℕ} (t : Bool) (a : ℕ) : (Coords d → ℤ) →+ ℤ where
  toFun := fun u => dot a (fun j : Fin d => u (t,j))
  map_zero' := by simp [dot]
  map_add' := by
    intro u v
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem linear_bound {d : ℕ} (t : Bool) (A i : ℕ) (u : Coords d → Bool) :
    (linear t (pick A i) (Feasibility.digit u)).natAbs ≤ d * A := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  change |dot (pick A i) (fun j : Fin d => Feasibility.digit u (t,j))| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, (A : ℤ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Int.natCast_natAbs,Nat.cast_le,Int.natAbs_mul]
      have ec := (Coding.entry_le (pick A i) j.val).trans (Coding.pick_le _ _)
      simp only [Feasibility.digit]
      split <;> simp [ec]
    _ = _ := by simp

private def forms (p : Input) (k A : ℕ) :
    Atoms p.2.1 k → ((Coords p.1 → ℤ) →+ ℤ)
  | .inl i => linear false (pick p.2.2.1 i) + linear true (pick p.2.2.2.1 i)
  | .inr (.inl i) => linear false (pick A i)
  | .inr (.inr (.inl i)) => -linear false (pick A i)
  | .inr (.inr (.inr i)) => linear false (pick A i) - linear true (pick A i)

private def thresholds (p : Input) (k b : ℕ) : Atoms p.2.1 k → ℤ
  | .inl i => entry p.2.2.2.2 i
  | .inr (.inl i) => -entry b i
  | .inr (.inr (.inl i)) => entry b i
  | .inr (.inr (.inr _)) => 1

private def radius (p : Input) (A b : ℕ) :=
  p.2.2.2.2 + b + 1 + (p.1 * p.2.2.1 + p.1 * p.2.2.2.1) + (p.1 * A + p.1 * A)

private theorem forms_le (p : Input) (k A b : ℕ)
    (i : Atoms p.2.1 k) (u : Coords p.1 → Bool) :
    (forms p k A i (Feasibility.digit u)).natAbs ≤ radius p A b := by
  unfold radius
  rcases i with i | (i | (i | i))
  · rw [forms,AddMonoidHom.add_apply]
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (linear_bound _ _ _ u)
      (linear_bound _ _ _ u)).trans (by omega))
  · rw [forms]
    exact (linear_bound _ _ _ u).trans (by omega)
  · rw [forms,AddMonoidHom.neg_apply,Int.natAbs_neg]
    exact (linear_bound _ _ _ u).trans (by omega)
  · rw [forms,AddMonoidHom.sub_apply]
    exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (linear_bound _ _ _ u)
      (linear_bound _ _ _ u)).trans (by omega))

private theorem thresholds_le (p : Input) (k A b : ℕ) (i : Atoms p.2.1 k) :
    (thresholds p k b i).natAbs ≤ radius p A b := by
  unfold radius
  rcases i with i | (i | (i | i))
  · exact (Coding.entry_le p.2.2.2.2 i).trans (by omega)
  · rw [thresholds,Int.natAbs_neg]
    exact (Coding.entry_le b i).trans (by omega)
  · exact (Coding.entry_le b i).trans (by omega)
  · rw [thresholds]
    omega

def magnitude (p : Input) (k A b : ℕ) :=
  2 ^ ((2 * (radius p A b + 1) + 1) ^ (p.2.1 + (k+1 + (k+1 + (k+1)))) + 1)

def bound (p : Input) (k A b : ℕ) :=
  cap (Nat.pair (magnitude p k A b) (magnitude p k A b)) p.1 + 1

/-- It suffices to check the finitely many pairs of encoded states below
the bound. Both endpoints of a representative pair use the same bound. -/
theorem bound_iff (p : Input) (k A b : ℕ) :
    (∀ x y, check p k A b x y) ↔
      ∀ x < bound p k A b, ∀ y < bound p k A b, check p k A b x y := by
  refine ⟨fun h x _ y _ => h x y,?_⟩
  intro h x y edge
  let v (j : Coords p.1) := if j.1 then vec p.1 y j.2 else vec p.1 x j.2
  obtain ⟨u,agree,small⟩ := small_cell (forms p k A) (thresholds p k b) v
    (radius p A b) (forms_le p k A b) (thresholds_le p k A b)
  simp only [Atoms,Fintype.card_sum,Fintype.card_fin] at small
  let code (t : Bool) := vecCode (fun j : Fin p.1 => u (t,j))
  have lt (t : Bool) : code t < bound p k A b :=
    Nat.lt_succ_of_le (Coding.vecCode_le (fun j => small (t,j)))
  have edge' : rowsHold p (code false) (code true) := by
    intro i hi
    have ai := agree (.inl ⟨i,hi⟩)
    simp only [forms,thresholds,AddMonoidHom.add_apply,linear,AddMonoidHom.coe_mk,
      ZeroHom.coe_mk,v,Bool.false_eq_true,if_false,if_true] at ai
    have orig := edge i hi
    simp only [Coding.evalDot_eq,code,Coding.vec_code] at orig ⊢
    exact ai.mpr orig
  have signs (i : ℕ) (hi : i < k+1) :
      (0 ≤ value p.1 A b i (code false) ↔ 0 ≤ value p.1 A b i x) ∧
      (value p.1 A b i (code false) ≤ 0 ↔ value p.1 A b i x ≤ 0) ∧
      (1 + value p.1 A b i (code true) ≤ value p.1 A b i (code false) ↔
       1 + value p.1 A b i y ≤ value p.1 A b i x) := by
    have pos := agree (.inr (.inl ⟨i,hi⟩))
    have neg := agree (.inr (.inr (.inl ⟨i,hi⟩)))
    have drop := agree (.inr (.inr (.inr ⟨i,hi⟩)))
    simp only [forms,thresholds,AddMonoidHom.neg_apply,AddMonoidHom.sub_apply,
      linear,AddMonoidHom.coe_mk,ZeroHom.coe_mk,v,Bool.false_eq_true,if_false,if_true]
        at pos neg drop
    change -entry b i ≤ dot (pick A i) (fun j : Fin p.1 => u (false,j)) ↔
      -entry b i ≤ dot (pick A i) (vec p.1 x) at pos
    change entry b i ≤ -dot (pick A i) (fun j : Fin p.1 => u (false,j)) ↔
      entry b i ≤ -dot (pick A i) (vec p.1 x) at neg
    change 1 ≤ dot (pick A i) (fun j : Fin p.1 => u (false,j)) -
      dot (pick A i) (fun j : Fin p.1 => u (true,j)) ↔
      1 ≤ dot (pick A i) (vec p.1 x) - dot (pick A i) (vec p.1 y) at drop
    simp only [value,Coding.evalDot_eq,code,Coding.vec_code]
    omega
  obtain ⟨i,hi,a,c,d⟩ := h _ (lt false) _ (lt true) edge'
  exact ⟨i,hi,(signs i hi).1.mp a,fun j hj => (signs j (hj.trans hi)).2.1.mp (c j hj),
    fun j hj => (signs j (by omega)).2.2.mp (d j hj)⟩

/-- This is a bounded test of the whole proposed tuple, with no residual
unbounded quantification over edges. -/
def certificate (p : Input) (w : ℕ) : Prop :=
  let k := w.unpair.1
  let A := w.unpair.2.unpair.1
  let b := w.unpair.2.unpair.2
  ∀ x < bound p k A b, ∀ y < bound p k A b, check p k A b x y

theorem hasDepth_certificate (p : Input) :
    HasDepth (system p).Step ↔ ∃ w, certificate p w := by
  rw [hasDepth_iff]
  constructor
  · rintro ⟨k,A,b,h⟩
    exact ⟨Nat.pair k (Nat.pair A b),by simpa [certificate] using (bound_iff _ _ _ _).mp h⟩
  · rintro ⟨w,h⟩
    exact ⟨_,_,_,(bound_iff _ _ _ _).mpr h⟩
section Computability

open Primrec
variable {α : Type} [Primcodable α]

private theorem bounded_forall {n : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred fun q : α × ℕ => P q.1 q.2) :
    PrimrecPred fun a => ∀ i < n a, P a i := by
  have rel : PrimrecRel fun i a => P a i := hp.comp (snd.pair fst)
  exact (rel.forall_mem_list.comp (list_range.comp hn) .id).of_eq fun _ => by simp

theorem bound_pr {p : α → Input} {k A b : α → ℕ}
    (hp : Primrec p) (hk : Primrec k) (hA : Primrec A) (hb : Primrec b) :
    Primrec fun a => bound (p a) (k a) (A a) (b a) := by
  have step : Primrec₂ fun (q : ℕ × ℕ) (r : ℕ × ℕ) => Nat.pair q.1 r.2 :=
    Primrec₂.natPair.comp₂ (fst.comp₂ .left) (snd.comp₂ .right)
  have pc : Primrec₂ cap := nat_rec' snd (const 0) step
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have d := fst.comp hp
  have c := snd.comp (snd.comp hp)
  have terms := nat_add.comp (nat_mul.comp d (fst.comp c))
    (nat_mul.comp d (fst.comp (snd.comp c)))
  have z := nat_add.comp (nat_add.comp (snd.comp (snd.comp c)) hb) (const 1)
  have t := nat_mul.comp d hA
  have r := nat_add.comp (nat_add.comp z terms) (nat_add.comp t t)
  have l := nat_add.comp hk (const 1)
  have count := nat_add.comp (fst.comp (snd.comp hp)) (nat_add.comp l (nat_add.comp l l))
  have width := nat_add.comp (nat_mul.comp (const 2) (nat_add.comp r (const 1))) (const 1)
  have m := pow.comp (const 2) (nat_add.comp (pow.comp width count) (const 1))
  exact nat_add.comp (pc.comp (Primrec₂.natPair.comp m m) d) (const 1)

/-- The search through a box is primitive recursive. Its bound serves
the complexity classification and can be very large. -/
theorem certificate_pr : PrimrecPred fun q : Input × ℕ => certificate q.1 q.2 := by
  have p : Primrec fun q : Input × ℕ => q.1 := fst
  have w : Primrec fun q : Input × ℕ => q.2.unpair := unpair.comp snd
  have k := fst.comp w
  have A := fst.comp (unpair.comp (snd.comp w))
  have b := snd.comp (unpair.comp (snd.comp w))
  have n := bound_pr p k A b
  unfold certificate
  apply bounded_forall n
  apply bounded_forall (n.comp fst)
  exact check_pr (p.comp (fst.comp fst)) (k.comp (fst.comp fst))
    (A.comp (fst.comp fst)) (b.comp (fst.comp fst)) (snd.comp fst) snd

theorem hasDepth_re : REPred fun p : Input => HasDepth (system p).Step :=
  Consequences.Checks.recognizable (check := fun q : Input × ℕ => certificate q.1 q.2)
    hasDepth_certificate certificate_pr.computablePred

/-- Explicit Π₁ form of nonexistence of any finite-depth ranking. -/
theorem no_depth_pi1 :
    ∃ R : Input × ℕ → Prop, PrimrecPred R ∧
      ∀ p, (¬ HasDepth (system p).Step) ↔ ∀ w, R (p,w) := by
  refine ⟨_,certificate_pr.not,fun p => ?_⟩
  rw [hasDepth_certificate,not_exists]

end Computability

end SLC.DepthUpper
