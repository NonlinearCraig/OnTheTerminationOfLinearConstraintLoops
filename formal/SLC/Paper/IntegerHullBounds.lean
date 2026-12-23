import SLC.Paper.IntegerHullBox
import SLC.Paper.IntegerHullRational
import SLC.Paper.IntegerHullSmall

/-!
# Explicit sizes for Lemma 30, Theorem 31 and Theorem 42

Write m = 4n+1 and B = (2mH+1)^m for an input of height H ≥ 1.
One list of at most 2n+1 integer edges with coordinates bounded by
(m+r)B preserves all depth thresholds. For rational points the list
has the same cardinality, with individual denominators at most B.
Their product works simultaneously for every depth and all its multiples.
-/

namespace SLC.IntegerHull.Box

open Finset Separations

variable {n r H : ℕ}

theorem integer_list (P : Rows n r) (pos : 1 ≤ H) (h : Height P H) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i) ∧ Bounded (intBound n r H) (v i)) ∧
      ((∃ x y, P.Step x y) → Nonempty I) ∧
      ∀ k : ℕ, IntegerRank P.Step k ↔
        Ranked (Generated P (fun i => liftPair (v i))) (k+1) := by
  obtain ⟨I,inst,v,ok,h⟩ := integer_bounded_generators P pos h
  obtain ⟨S,small,ne,keep⟩ := small_list P (fun i => liftPair (v i))
  refine ⟨S,inferInstance,fun i => v i,by simpa using small,fun i => ok _,?_,fun k => ?_⟩
  · rintro ⟨x,y,e⟩
    obtain ⟨z,hz,_⟩ := (h (liftPair (x,y))).mp (hull_single e)
    apply ne
    by_contra none
    letI : IsEmpty I := ⟨fun i => none ⟨i⟩⟩
    obtain ⟨w,_,mass,_⟩ := (fixed_weights _ _).mp hz
    simp at mass
  · rw [rank_iff_hull,← keep]
    unfold Ranked
    have eq : hull P = fun x y => Generated P (fun i => liftPair (v i)) (x,y) :=
      funext fun x => funext fun y => propext (h (x,y))
    rw [eq]

theorem rational_list (P : Rows n r) (pos : 1 ≤ H) (h : Height P H) :
    ∃ (I : Type) (_ : Fintype I) (v : I → Point P (bound n H)),
      Fintype.card I ≤ 2*n+1 ∧ ((∃ x y, Over ℚ P x y) → Nonempty I) ∧
      ∀ k : ℕ, Depth (Over ℚ P) (k+1) ↔
        Ranked (Generated P (fun i => (v i).normalized)) (k+1) := by
  let T := Point P (bound n H)
  letI : Fintype T := Fintype.ofFinite T
  obtain ⟨S,small,ne,keep⟩ := small_list P (fun p : T => p.normalized)
  have gen := rational_bounded_generators P pos h
  refine ⟨S,inferInstance,Subtype.val,by simpa using small,?_,fun k => ?_⟩
  · rintro ⟨x,y,e⟩
    obtain ⟨z,hz,_⟩ := (gen (x,y)).mp e
    apply ne
    by_contra none
    letI : IsEmpty T := ⟨fun i => none ⟨i⟩⟩
    obtain ⟨w,_,mass,_⟩ := (fixed_weights _ _).mp hz
    simp at mass
  · rw [← keep]
    unfold Ranked
    have eq : Over ℚ P = fun x y => Generated P (fun p : T => p.normalized) (x,y) :=
      funext fun x => funext fun y => propext (gen (x,y))
    rw [eq]

/-- Theorem 31, the bounded list version of the auxiliary reduction. -/
theorem bounded_augmentation (P : Rows n r) (pos : 1 ≤ H) (h : Height P H) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i) ∧ Bounded (intBound n r H) (v i)) ∧
      ∀ k : ℕ, IntegerRank P.Step k ↔
        ∃ a b, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  obtain ⟨I,inst,v,small,ok,_,keep⟩ := integer_list P pos h
  exact ⟨I,inst,v,small,ok,fun k => (keep k).trans (Aux.rank_iff _ _ _)⟩

theorem bounded_certificate (P : Rows n r) (pos : 1 ≤ H) (h : Height P H) :
    ¬ Ranking.HasDepth P.Step ↔
      ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
        Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i) ∧ Bounded (intBound n r H) (v i)) ∧
        ∀ k : ℕ, ¬ ∃ a b, Chain.Rank (K := ℚ)
          (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  constructor
  · intro no
    obtain ⟨I,inst,v,small,ok,keep⟩ := bounded_augmentation P pos h
    exact ⟨I,inst,v,small,ok,fun k rank => no ⟨k,(keep k).mpr rank⟩⟩
  · rintro ⟨I,inst,v,small,ok,no⟩
    exact (infinite_certificate P).mpr ⟨I,inst,v,small,fun i => (ok i).1,no⟩

/-- The ranking conclusion of Theorem 42 with an explicit scale bound. -/
theorem short_denominator (P : Rows n r) (pos : 1 ≤ H) (h : Height P H) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (bound n H)^(2*n+1) ∧
      ∀ m : ℕ, 0 < m → q ∣ m → ∀ k : ℕ,
        IntegerRank (Grid.OnGrid P m) k ↔ Depth (Over ℚ P) (k+1) := by
  obtain ⟨I,inst,v,size,_,keep⟩ := rational_list P pos h
  let q := ∏ i, (v i).den
  have pq : 0 < q := prod_pos fun i _ => (v i).pos
  have bq : q ≤ (bound n H)^(2*n+1) := by
    calc
      _ ≤ ∏ _ : I, bound n H :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => (v i).property.2.2.1
      _ = bound n H ^ Fintype.card I := by rw [prod_const,card_univ]
      _ ≤ _ := Nat.pow_le_pow_right (radius_pos _ _) size
  have clear : Clears q (fun i => (v i).normalized) := by
    intro i
    have dvd : (v i).den ∣ q := dvd_prod_of_mem _ (mem_univ i)
    obtain ⟨t,div⟩ := dvd
    refine ⟨t • (v i).num,?_⟩
    rw [map_nsmul,(v i).cleared,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,div,
      Nat.cast_mul,mul_comm]
  exact ⟨q,pq,bq,fun m hm dvd k => grid_depth_of_generators hm (clear.multiple dvd)
    (fun i => (v i).feasible) (keep k).mpr⟩

end SLC.IntegerHull.Box
