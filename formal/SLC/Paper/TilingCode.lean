import SLC.Paper.TilingSize
import SLC.Coding
import SLC.Covers
import Mathlib.Logic.Equiv.Finset

/-!
# Numbered integer matrices for Theorem 48

We use the existing project input code for the equality of the decoded
relations. The separate bit-width statement is about matrix coefficients.
-/

namespace SLC.Tiling

open TimedRows

def dim (b : ℕ) := 14+2*b

def index (b : ℕ) : Col b ≃ Fin (dim b) :=
  Encodable.fintypeEquivFin.trans (finCongr (col_count b))

variable {b : ℕ}

def number (x : State b) : Vec (dim b) := fun j => pack x ((index b).symm j)

def names (x : Vec (dim b)) : State b := unpack (fun j => x (index b j))

@[simp] theorem names_number (x : State b) : names (number x) = x := by
  simp [names,number]

@[simp] theorem pack_names (x : Vec (dim b)) (j : Col b) : pack (names x) j = x (index b j) := by
  simp [names]

@[simp] theorem number_names (x : Vec (dim b)) : number (names x) = x := by
  funext i
  simp [number]

variable (T : Table b) (W : ℕ)

def line (i : Fin (rowCount b)) : Lin b :=
  (Family.compile T W).get (finCongr (Family.row_count W T).symm i)

theorem line_mem (i : Fin (rowCount b)) : line T W i ∈ Family.compile T W :=
  List.get_mem _ _

theorem forall_lines (P : Lin b → Prop) :
    (∀ i, P (line T W i)) ↔ ∀ l ∈ Family.compile T W, P l := by
  constructor
  · intro h l hl
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
    obtain ⟨i,rfl⟩ := (finCongr (Family.row_count W T).symm).surjective j
    exact h i
  · exact fun h i => h _ (line_mem T W i)

def M (s : Bool) (i : Fin (rowCount b)) : Vec (dim b) :=
  fun j => -((line T W i).form.coeff (s,(index b).symm j))

def rhs (i : Fin (rowCount b)) : ℤ := (line T W i).form.offset

def code : Coding.Input := Coding.encode (M T W false) (M T W true) (rhs T W)

theorem shape : (code T W).1 = 14+2*b ∧ (code T W).2.1 = 75+6*b+2*b^2 := ⟨rfl,rfl⟩

theorem matrix_bound (i : Fin (rowCount b)) : (rhs T W i).natAbs ≤ cap b W ∧
    ∀ s j, (M T W s i j).natAbs ≤ cap b W := by
  have small := (line T W i).bound.mono (Family.compile_fit W T _ (line_mem T W i))
  refine ⟨small.2,fun s j => ?_⟩
  rw [M,Int.natAbs_neg]
  exact small.1 _

private theorem eval_side (i : Fin (rowCount b)) (s : Bool) (x : Vec (dim b)) :
    (∑ j, M T W s i j*x j) =
      -(∑ j, (line T W i).form.coeff (s,j) * pack (names x) j) := by
  rw [← Equiv.sum_comp (index b)]
  simp [M,Finset.sum_neg_distrib]

theorem matrix_row_iff (i : Fin (rowCount b)) (x y : Vec (dim b)) :
    (rhs T W i ≤ (∑ j, M T W false i j * x j) + ∑ j, M T W true i j * y j) ↔
    (line T W i).eval (names x) (names y) ≤ 0 := by
  rw [eval_side,eval_side,rhs,Lin.eval,Form.eval,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [joined,atSide,if_true,Bool.false_eq_true,if_false,Int.cast_id]
  omega

theorem code_step (x y : Vec (dim b)) :
    (Coding.system (code T W)).Step x y ↔ Edge T W (names x) (names y) := by
  change (Coding.system (Coding.encode (M T W false) (M T W true) (rhs T W))).Step x y ↔ _
  rw [Coding.encode_iff,← Family.compile_iff]
  simp only [matrix_row_iff]
  exact forall_lines T W fun l => l.eval (names x) (names y) ≤ 0

theorem code_path (n : ℕ) :
    Path (Coding.system (code T W)).Step n ↔ Path (Edge T W) n := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun j => names (x j),fun j hj => (code_step T W _ _).mp (h j hj)⟩
  · rintro ⟨x,h⟩
    refine ⟨fun j => number (x j),fun j hj => (code_step T W _ _).mpr ?_⟩
    simpa only [names_number] using h j hj

theorem code_runtime (n : ℕ) :
    Runtime (Coding.system (code T W)).Step n ↔ Runtime (Edge T W) n := by
  simp only [Runtime,code_path]

def ranker (b W : ℕ) : Ranking.Affine (dim b) :=
  ⟨fun j => if j = index b (.inl 0) then -1 else 0,N W⟩

theorem rank_eval (x : Vec (dim b)) :
    (ranker b W).eval x = ((N W : ℤ)-(names x).t : ℤ) := by
  simp [Ranking.Affine.eval,ranker,names,unpack,ite_mul,sub_eq_add_neg]

theorem one_component :
    Ranking.Multiphase (Coding.system (code T W)).Step
      (fun _ : Fin 1 => (ranker b W).eval) := by
  intro x y h
  obtain ⟨nn,diff⟩ := ranking ((code_step T W x y).mp h)
  refine ⟨0,?_,fun j hj => (Fin.not_lt_zero j hj).elim,fun j _ => ?_⟩
  · change 0 ≤ (ranker b W).eval x
    rw [rank_eval]
    exact_mod_cast nn
  · change 1 ≤ (ranker b W).eval x - (ranker b W).eval y
    rw [rank_eval,rank_eval,← Int.cast_sub,diff]
    norm_num

end SLC.Tiling
