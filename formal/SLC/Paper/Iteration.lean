import SLC.Paper.SignalBridge
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# A fixed four-coordinate iteration (the algebraic part of Lemma 46)

From three differences of finite rational maxima we construct four
families of stochastic rows. The common offset and denominator depend
only on the map, never on the initial point or the number of iterations.
The tape simulation and its complexity are not assumed to be formalized.
-/

namespace SLC.Iteration

open Bellman Finset

abbrev X := V ℚ 3
abbrev Z := V ℚ 4

/-- A finite maximum of rational linear forms. -/
def Peak (f : X → ℚ) : Prop :=
  ∃ n : ℕ, ∃ u : Fin (n+1) → X, ∀ x,
    (∀ a, dot (u a) x ≤ f x) ∧ ∃ a, dot (u a) x = f x

theorem Peak.linear (v : X) : Peak (dot v) :=
  ⟨0,fun _ => v,fun _ => ⟨fun _ => le_rfl,0,rfl⟩⟩

private theorem of_finite {I : Type} [Fintype I] (v : I → X) {f : X → ℚ}
    (h : ∀ x, (∀ i, dot (v i) x ≤ f x) ∧ ∃ i, dot (v i) x = f x) : Peak f := by
  obtain ⟨i,_⟩ := (h 0).2
  haveI : Nonempty I := ⟨i⟩
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let σ := Fintype.equivFinOfCardEq e
  refine ⟨n,fun j => v (σ.symm j),fun x => ⟨fun _ => (h x).1 _,?_⟩⟩
  obtain ⟨j,hj⟩ := (h x).2
  exact ⟨σ j,by simpa using hj⟩

variable {f g : X → ℚ}

theorem Peak.add (u : Peak f) (v : Peak g) : Peak (fun x => f x + g x) := by
  obtain ⟨m,a,ha⟩ := u
  obtain ⟨n,b,hb⟩ := v
  have e (x : X) (i j) : dot (a i + b j) x = dot (a i) x + dot (b j) x := by
    simp [dot,add_mul,sum_add_distrib]
  apply of_finite (fun p : Fin (m+1) × Fin (n+1) => a p.1 + b p.2)
  intro x
  obtain ⟨i,hi⟩ := (ha x).2
  obtain ⟨j,hj⟩ := (hb x).2
  exact ⟨fun p => (e x _ _).le.trans (add_le_add ((ha x).1 _) ((hb x).1 _)),
    (i,j),by simp only [e,hi,hj]⟩

theorem Peak.maximum (u : Peak f) (v : Peak g) : Peak (fun x => max (f x) (g x)) := by
  obtain ⟨m,a,ha⟩ := u
  obtain ⟨n,b,hb⟩ := v
  apply of_finite (Sum.elim a b)
  intro x
  constructor
  · rintro (i|j)
    · exact ((ha x).1 i).trans (le_max_left _ _)
    · exact ((hb x).1 j).trans (le_max_right _ _)
  · rcases le_total (f x) (g x) with l|l
    · obtain ⟨j,hj⟩ := (hb x).2
      exact ⟨.inr j,hj.trans (max_eq_right l).symm⟩
    · obtain ⟨i,hi⟩ := (ha x).2
      exact ⟨.inl i,hi.trans (max_eq_left l).symm⟩

theorem Peak.sum (u : Fin 3 → X → ℚ) (h : ∀ i, Peak (u i)) (s : Finset (Fin 3)) :
    Peak (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : dot (0 : X) = (fun _ => 0) := by funext x; simp [dot]
    simpa [eq] using Peak.linear 0
  | @insert i s hi ih =>
    simpa [sum_insert hi] using (h i).add ih

theorem Peak.scale_eq (hf : Peak f) (x : X) {c : ℚ} (hc : 0 ≤ c) :
    f (scale c x) = c * f x := by
  obtain ⟨_,_,h⟩ := hf
  obtain ⟨i,hi⟩ := (h x).2
  obtain ⟨j,hj⟩ := (h (scale c x)).2
  apply le_antisymm
  · rw [← hj,dot_scale_right]
    exact mul_le_mul_of_nonneg_left ((h x).1 j) hc
  · rw [← hi,← dot_scale_right]
    exact (h _).1 _

def Difference (f : X → ℚ) : Prop :=
  ∃ p q, Peak p ∧ Peak q ∧ ∀ x, f x = p x - q x

theorem Difference.linear (v : X) : Difference (dot v) :=
  ⟨dot v,dot 0,Peak.linear _,Peak.linear _,fun _ => by simp [dot]⟩

theorem Difference.neg (hf : Difference f) : Difference (fun x => -f x) := by
  obtain ⟨p,q,hp,hq,e⟩ := hf
  exact ⟨q,p,hq,hp,fun x => by simp only [e,neg_sub]⟩

theorem Difference.add (hf : Difference f) (hg : Difference g) :
    Difference (fun x => f x + g x) := by
  obtain ⟨p,q,hp,hq,e⟩ := hf
  obtain ⟨u,v,hu,hv,t⟩ := hg
  exact ⟨_,_,hp.add hu,hq.add hv,fun x => by simp only [e,t]; ring⟩

theorem Difference.maximum (hf : Difference f) (hg : Difference g) :
    Difference (fun x => max (f x) (g x)) := by
  obtain ⟨p,q,hp,hq,e⟩ := hf
  obtain ⟨u,v,hu,hv,t⟩ := hg
  refine ⟨_,_,(hp.add hv).maximum (hu.add hq),hq.add hv,fun x => ?_⟩
  simp only [e,t]
  rcases le_total (p x - q x) (u x - v x) with h|h
  · rw [max_eq_right h,max_eq_right (show p x + v x ≤ u x + q x by linarith)]; ring
  · rw [max_eq_left h,max_eq_left (show u x + q x ≤ p x + v x by linarith)]; ring

def project (y : Z) : X := fun i => y i.succ - y 0

def pull (u : X) : Z := Fin.cons (-(∑ i, u i)) u

theorem pull_dot (u : X) (y : Z) : dot (pull u) y = dot u (project y) := by
  simp only [dot,pull,Fin.sum_univ_succ (n := 3),Fin.cons_zero,Fin.cons_succ,
    project,mul_sub,sum_sub_distrib,neg_mul,← sum_mul]
  ring

theorem pull_zero (u : X) : ∑ j, pull u j = 0 := by
  simp [pull,Fin.sum_univ_succ (n := 3)]

variable (G : X → X)

def Represented : Prop := ∀ i, Difference (fun x => G x i)

theorem aggregate (hG : Represented G) :
    ∃ R : Fin 4 → X → ℚ, (∀ i, Peak (R i)) ∧
      ∀ x i, G x i = R i.succ x - R 0 x := by
  choose P Q hp hq e using hG
  let R : Fin 4 → X → ℚ := Fin.cons (fun x => ∑ j, Q j x)
    (fun i x => P i x + ∑ j ∈ univ.erase i, Q j x)
  refine ⟨R,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [R] using Peak.sum Q hq univ
    | succ j => simpa [R] using (hp j).add (Peak.sum Q hq (univ.erase j))
  · intro x i
    simp only [R,Fin.cons_zero,Fin.cons_succ,e i x]
    rw [← add_sum_erase _ (fun j => Q j x) (mem_univ i)]
    ring


private theorem bound (n : Fin 4 → ℕ) (u : ∀ i, Fin (n i+1) → X) :
    ∃ N : ℕ, 0 < N ∧ ∀ i a j, -(N : ℚ) ≤ pull (u i a) j := by
  let v (i) (a) (j) := |pull (u i a) j|
  have zeros (i a j) : 0 ≤ v i a j := abs_nonneg _
  have nn (i a) : 0 ≤ ∑ j, v i a j := sum_nonneg fun _ _ => zeros _ _ _
  have nn' (i) : 0 ≤ ∑ a, ∑ j, v i a j := sum_nonneg fun _ _ => nn _ _
  obtain ⟨N,h⟩ := exists_nat_gt (∑ i, ∑ a, ∑ j, v i a j)
  have hn : (0 : ℚ) < N := lt_of_le_of_lt (sum_nonneg fun _ _ => nn' _) h
  refine ⟨N,by exact_mod_cast hn,fun i a j => ?_⟩
  refine (abs_le.mp ?_).1
  calc
    v i a j ≤ ∑ k, v i a k := single_le_sum (fun k _ => zeros i a k) (mem_univ j)
    _ ≤ ∑ b, ∑ k, v i b k := single_le_sum (fun b _ => nn i b) (mem_univ a)
    _ ≤ ∑ t, ∑ b, ∑ k, v t b k := single_le_sum (fun t _ => nn' t) (mem_univ i)
    _ ≤ N := h.le

def shift (N : ℕ) (u : X) : Z := fun j => (pull u j + N) / (4 * (N : ℚ))

theorem stochastic {N : ℕ} (hn : 0 < N) (u : X)
    (lower : ∀ j, -(N : ℚ) ≤ pull u j) : Prob (shift N u) := by
  have cp : (0 : ℚ) < 4*N := by positivity
  refine ⟨fun j => div_nonneg (by linarith only [lower j]) cp.le,?_⟩
  simp only [shift,div_eq_mul_inv,← sum_mul,sum_add_distrib,pull_zero,zero_add]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact mul_inv_cancel₀ cp.ne'

theorem shift_dot {N : ℕ} (hn : 0 < N) (u : X) (y : Z) :
    4*(N : ℚ)*dot (shift N u) y = dot u (project y) + N*(∑ j, y j) := by
  have cp : (0 : ℚ) < 4*N := by positivity
  rw [← pull_dot,dot,dot,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [shift,← mul_assoc,mul_div_cancel₀ _ cp.ne',add_mul]


theorem homogeneous (hG : Represented G) {c : ℚ} (hc : 0 ≤ c) (x : X) :
    G (scale c x) = scale c (G x) := by
  funext i
  obtain ⟨p,q,hp,hq,e⟩ := hG i
  change G (scale c x) i = c * G x i
  simp only [e,hp.scale_eq x hc,hq.scale_eq x hc,mul_sub]

/-- Stronger than substochasticity, each output action sums to one.
A single positive integer C rescales all three projected coordinates. -/
structure Compiled (M : Model ℚ 4) (C : ℕ) : Prop where
  positive : 0 < C
  rows : ∀ i a, Prob (M.row i a)
  projects : ∀ y i, (C : ℚ) * project (F M y) i = G (project y) i

theorem compile (hG : Represented G) :
    ∃ M C, Compiled G M C := by
  obtain ⟨R,hR,he⟩ := aggregate G hG
  choose n u ok using hR
  obtain ⟨N,hn,lower⟩ := bound n u
  let M : Model ℚ 4 := ⟨n,fun i a => shift N (u i a),
    fun i a => (stochastic hn _ (lower i a)).mass⟩
  have cp : (0 : ℚ) < 4*N := by positivity
  have key (y : Z) (i : Fin 4) :
      4*(N : ℚ)*F M y i = R i (project y) + N*(∑ j, y j) := by
    apply le_antisymm
    · obtain ⟨a,e⟩ := max_row M y i
      rw [e]
      exact (shift_dot hn (u i a) y).le.trans (add_le_add_left ((ok i _).1 a) _)
    · obtain ⟨a,e⟩ := (ok i (project y)).2
      rw [← e,← shift_dot hn]
      exact mul_le_mul_of_nonneg_left (row_le M y i a) cp.le
  refine ⟨M,4*N,by omega,fun i a => stochastic hn _ (lower i a),?_⟩
  intro y i
  rw [he,Nat.cast_mul,Nat.cast_ofNat,project,mul_sub,key,key]
  ring

variable {G} {M : Model ℚ 4} {C : ℕ}

theorem Compiled.iterate (h : Compiled G M C) (hG : Represented G) (y : Z) (j : ℕ) :
    G^[j] (project y) = scale ((C : ℚ)^j) (project ((F M)^[j] y)) := by
  induction j with
  | zero => simp [scale_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,homogeneous G hG (by positivity),
      Function.iterate_succ_apply',pow_succ]
    funext i
    simp only [scale,mul_assoc,h.projects]

end SLC.Iteration
