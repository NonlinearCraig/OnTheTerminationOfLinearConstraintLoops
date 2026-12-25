import SLC.Paper.RegularSignsWindows

/-!
# First regularization layer for polynomial matrices, Lemma 65

Every original coordinate is positive infinitely often. A nonempty
support is realized by one polynomial-exponential solution of degree
at most the window dimension. In the finite case, the missing
coordinates are summable with the reciprocal rate weight.
-/

namespace SLC.RegularSigns.Windows
open Finset Polynomial

variable {I : Type} {l k : ℕ} {r : ℝ} {T : Matrix I l k}

/-- One rate, strictly positive on a prescribed support, zero elsewhere. -/
def Piece (T : Matrix I l k) (r : ℝ) (J : Fin k → Prop) : Prop :=
  ∃ p : ℕ → Fin k → ℝ, Solves T (fun n => r^n • p n) ∧
    (∀ j, Degree ((l+1)*k) (fun n => p n j)) ∧
    ∀ j, (J j → ∀ n, 1 ≤ p n j) ∧ (¬ J j → ∀ n, p n j = 0)

def head (J : Fin ((l+1)*k) → Prop) (j : Fin k) := J (index (0 : Fin (l+1)) j)

theorem project {J : Fin ((l+1)*k) → Prop} (ne : ∃ i, J i)
    (h : Rate.Layer (U T) (V T) r J) :
    (∃ j, head (l := l) J j) ∧ Piece T r (head (l := l) J) := by
  obtain ⟨p,run,deg,supp⟩ := h
  let z (n : ℕ) := r^n • p n
  obtain ⟨eq,sol⟩ := recover (z := z) run
  have read_eq : read z = fun n => r^n • read p n := rfl
  rw [read_eq] at sol
  refine ⟨?_,read p,sol,fun j => deg (cell (0 : Fin (l+1)) j),
    fun j => supp (index (0 : Fin (l+1)) j)⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  refine ⟨j,?_⟩
  by_contra no
  have silent := (supp (index (0 : Fin (l+1)) j)).2 no
  have at0 : 1 ≤ z 0 (index t j) := by
    have hi' : J (index t j) := hi
    simpa only [z,Pi.smul_apply,smul_eq_mul,pow_zero,one_mul] using (supp (index t j)).1 hi' 0
  rw [eq,slide_index,read_eq] at at0
  simp only [Pi.smul_apply,smul_eq_mul,read,silent,mul_zero] at at0
  exact zero_lt_one.not_ge at0

variable [Fintype I] {u : ℕ → Fin k → ℝ}

theorem first_layer (hk : 0 < k) (eq : Solves T u) (nn : ∀ n j, 0 ≤ u n j)
    (often : ∀ j N, ∃ n ≥ N, 0 < u n j) :
    ∃ J : Fin k → Prop, (∃ j, J j) ∧
      ((∃ C : ℝ, 1 ≤ C ∧ ∀ r ≥ C, Piece T r J) ∨
        ∃ r : ℝ, 0 < r ∧ Piece T r J ∧
          (∀ j, ¬ J j → BoundedSum (fun n => r⁻¹ ^ n * u n j)) ∧
          (∀ j, ¬ BoundedSum (fun n => u n j) → 1 ≤ r)) := by
  have positive (N : ℕ) : ∃ n ≥ N, 0 < Rate.mass ((l+1)*k) (slide l u n) := by
    let j : Fin k := ⟨0,hk⟩
    obtain ⟨n,hn,pos⟩ := often j N
    have b := Rate.component_le (x := slide l u n) (fun _ => nn _ _)
      (index (0 : Fin (l+1)) j)
    rw [slide_index,Fin.val_zero,add_zero] at b
    exact ⟨n,hn,pos.trans_le b⟩
  obtain ⟨J,ne,h⟩ := Rate.first_layer (pack_run eq nn) (rows T) positive
  rcases h with ⟨C,hC,all⟩ | ⟨r,hr,layer,tail,div⟩
  · exact ⟨head (l := l) J,(project ne (all C le_rfl)).1,.inl
      ⟨C,hC,fun r h => (project ne (all r h)).2⟩⟩
  obtain ⟨someJ,piece⟩ := project ne layer
  refine ⟨head (l := l) J,someJ,.inr ⟨r,hr,piece,fun j hj => ?_,fun j => ?_⟩⟩
  · simpa only [slide_index,Fin.val_zero,add_zero] using
      tail (index (0 : Fin (l+1)) j) hj
  simpa only [slide_index,Fin.val_zero,add_zero] using
    div (index (0 : Fin (l+1)) j)

/-- If a layer covers all coordinates, positivity and rate preservation
are simultaneous. In particular this settles the one-column case. -/
theorem single_column {T : Matrix I l 1} {u : ℕ → Fin 1 → ℝ}
    (eq : Solves T u) (nn : ∀ n j, 0 ≤ u n j)
    (often : ∀ j N, ∃ n ≥ N, 0 < u n j) :
    ∃ r : ℝ, 0 < r ∧ (¬ BoundedSum (fun n => u n 0) → 1 ≤ r) ∧
      ∃ p : ℕ → Fin 1 → ℝ, Solves T (fun n => r^n • p n) ∧
        (∀ j, Degree (l+1) (fun n => p n j)) ∧ ∀ j n, 1 ≤ p n j := by
  obtain ⟨J,⟨j,hj⟩,layers⟩ := first_layer Nat.one_pos eq nn often
  have each (i : Fin 1) : J i := (Subsingleton.elim j i) ▸ hj
  have pick : ∃ r : ℝ, 0 < r ∧ (¬ BoundedSum (fun n => u n 0) → 1 ≤ r) ∧ Piece T r J := by
    rcases layers with ⟨C,hC,all⟩|⟨r,hr,h,_,div⟩
    · exact ⟨C,zero_lt_one.trans_le hC,fun _ => hC,all C le_rfl⟩
    exact ⟨r,hr,div 0,h⟩
  obtain ⟨r,hr,div,p,sol,deg,supp⟩ := pick
  exact ⟨r,hr,div,p,sol,by simpa only [mul_one] using deg,fun i => (supp i).1 (each i)⟩

end SLC.RegularSigns.Windows
