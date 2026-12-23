import SLC.Paper.TapeUniversal
import SLC.Paper.MachineConsequences
import SLC.Paper.UnaryNumerals
import SLC.Paper.DivergenceZero

/-!
# One fixed four-coordinate model with computable inputs

Only coordinate 2 depends on the source index. The numerator and
denominator of that coordinate are primitive recursive functions.
The proof retains the signal gap, with fixed rational parameters.
-/

namespace SLC.Sweep
open Bellman StackCode PiecewiseMap Iteration Restarts SignalBridge

variable {A L : Type} {m : ℕ}

private theorem digits (B : ℕ) (c d : Digit m) (p : ℕ) :
    StackCode.code B (List.replicate p c ++ [d]) =
    Restarts.tail B c.val d.val p := by
  induction p with
  | zero => simp [Restarts.tail,StackCode.code,StackCode.push]
  | succ p ih =>
    rw [List.replicate_succ,List.cons_append,StackCode.code,ih]
    rfl

def vector (a b : ℕ) : V ℚ 4 :=
  Iteration.start (PiecewiseMap.point 0 (a / (b : ℚ)))

theorem unary_code (e : Codec m A L) (B : ℕ) (hb : 0 < B) (q : L) (a b : A) :
    ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ p, 0 < g p ∧
      tapePoint e B (unary q a b p) = vector (f p) (g p) := by
  obtain ⟨f,g,hf,hg,h⟩ := horner_pr B (e.mark q b).val (e.mark q a).val
    (e.plain a).val (e.plain b).val hb
  refine ⟨f,g,hf,hg,fun p => ⟨(h p).1,?_⟩⟩
  rw [vector,← (h p).2]
  cases p with
  | zero =>
    simp [unary,Horner,tapePoint,state,Codec.encodeTape,StackCode.code,StackCode.push]
  | succ p =>
    simp only [unary,tapePoint,state,Codec.encodeTape,List.map_append,List.map_replicate,
      List.map_cons,List.map_nil,StackCode.code,digits,Horner,StackCode.push]

/-- A fixed choice of transition data for a family of source indices. -/
structure SignalData (O : ℕ → ℕ → Prop) where
  M : Model ℚ 4
  μ : V ℚ 4
  C : ℕ
  δ : ℚ
  f : ℕ → ℕ
  g : ℕ → ℕ
  positive : 0 < C
  prob : Prob μ
  gap : 0 < δ
  num_pr : Primrec f
  den_pr : Primrec g
  denom : ∀ p, 0 < g p
  cube : ∀ p, Cube (vector (f p) (g p))
  signal : ∀ p, Encodes M (vector (f p) (g p)) μ 2 (O p) (C : ℝ) (δ : ℝ)

theorem compile_tape [Fintype A] [Fintype L] [Nonempty L]
    (blank a b : A) (q : L) (p : Program A L) (signal : L → Prop) :
    Nonempty (SignalData fun n => emitted blank p signal (unary q a b n)) := by
  obtain ⟨m,k,e,hb,hk,km,marks⟩ := exists_codec blank signal
  obtain ⟨M,μ,C,hc,hμ,hd,enc⟩ :=
    tape_iteration e p (show m+1 < m+2 by omega) hk km signal marks
  obtain ⟨f,g,hf,hg,h⟩ := unary_code e (m+2) (by omega) q a b
  rw [hb] at enc
  refine ⟨⟨M,μ,C,margin m (m+2) k,f,g,hc,hμ,hd,hf,hg,fun i => (h i).1,
    fun i => ?_,fun i => ?_⟩⟩
  · rw [← (h i).2]
    exact (enc _).1
  · rw [← (h i).2]
    exact (enc _).2.2

def SourceOutput (O : ℕ → ℕ → Prop) : Prop :=
  ∀ p, ((∃ N, ∀ k ≥ N, ¬ O p k) ↔ Source.SomeDivergence p) ∧
    ((∀ k, ¬ O p k) ↔ Source.Diverges p 0)

theorem fixed_signal :
    ∃ O, SourceOutput O ∧ Nonempty (SignalData O) := by
  obtain ⟨A,L,fa,fl,nl,blank,a,b,q,m,s,h⟩ := universal_tape
  exact ⟨_,h,compile_tape blank a b q m s⟩

end SLC.Sweep
