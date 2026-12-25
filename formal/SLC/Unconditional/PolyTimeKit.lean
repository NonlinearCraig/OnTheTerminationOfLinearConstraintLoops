import SLC.Paper.ComplexityClasses
import Complexity.Classes
import Complexity.PolynomialBound

/-!
# Shared Polynomial-Time Combinator Interface (`PolyTimeKit`)

Shared interface between `RegDSL.lean` (which constructs `regDSL_kit : PolyTimeKit` on single-tape
Turing machines `_root_.Complexity.Machine`) and `ArithAndCodecs.lean` (which builds binary
arithmetic, canonical codecs, and rational Gaussian elimination purely from `PolyTimeKit`).

Note: Inside `namespace SLC...`, always qualify external `NPCompleteness-Lean4` declarations with
`_root_.Complexity.*` (or use `TMPolyTime`, `TMPolyBound`) because `SLC.Complexity` shadows
unqualified `Complexity.*`.
-/

namespace SLC.Unconditional

open SLC.Complexity

/-- Single-tape Turing-machine polynomial-time computability (`_root_.Complexity.PolyTime`). -/
abbrev TMPolyTime (f : Word → Word) : Prop := _root_.Complexity.PolyTime f

/-- Polynomial numerical upper bound (`_root_.Complexity.PolynomialBound`). -/
abbrev TMPolyBound (B : ℕ → ℕ) : Prop := _root_.Complexity.PolynomialBound B

/-- Second projection of `SLC.Complexity.unpair`, returning `[]` on malformed words. -/
def sndWord (z : Word) : Word :=
  (unpair z).elim [] Prod.snd

@[simp] theorem sndWord_pair (x y : Word) : sndWord (pair x y) = y := by
  simp [sndWord]

theorem length_sndWord_le (z : Word) : (sndWord z).length ≤ z.length := by
  unfold sndWord
  cases hz : unpair z with
  | none => simp
  | some p =>
    have hp := pair_of_unpair hz
    subst hp
    simp only [Option.elim_some, length_pair]
    omega

/-- Compositional `_root_.Complexity.PolyTime` combinator kit over `Word = List Bool`. -/
structure PolyTimeKit : Prop where
  id : TMPolyTime (fun x => x)
  comp : ∀ {f g : Word → Word},
    TMPolyTime g → TMPolyTime f → TMPolyTime (fun x => g (f x))
  const : ∀ c : Word, TMPolyTime (fun _ => c)
  cons : ∀ b : Bool, TMPolyTime (fun x => b :: x)
  tail : TMPolyTime (List.tail (α := Bool))
  headBool : TMPolyTime (fun x => match x with | b :: _ => [b] | [] => [])
  isEmpty : TMPolyTime (fun x => if x.isEmpty then [true] else [])
  reverse : TMPolyTime (List.reverse (α := Bool))
  append : ∀ {f g : Word → Word},
    TMPolyTime f → TMPolyTime g → TMPolyTime (fun x => f x ++ g x)
  pair_fun : ∀ {f g : Word → Word},
    TMPolyTime f → TMPolyTime g →
    TMPolyTime (fun x => pair (f x) (g x))
  fst : TMPolyTime SLC.Complexity.fst
  snd : TMPolyTime sndWord
  isPair : TMPolyTime (fun z => if (unpair z).isSome then [true] else [])
  ite : ∀ {c t e : Word → Word},
    TMPolyTime c → TMPolyTime t → TMPolyTime e →
    TMPolyTime (fun x => if !(c x).isEmpty then t x else e x)
  wordEq : ∀ {f g : Word → Word},
    TMPolyTime f → TMPolyTime g →
    TMPolyTime (fun x => if f x == g x then [true] else [])
  unaryLen : TMPolyTime (fun x => unary x.length)
  boundedLoop : ∀ {init step : Word → Word} {count : Word → ℕ} {B : ℕ → ℕ},
    TMPolyTime init →
    TMPolyTime step →
    TMPolyTime (fun x => unary (count x)) →
    TMPolyBound B →
    (∀ x i, i ≤ count x → ((step^[i]) (init x)).length ≤ B x.length) →
    TMPolyTime (fun x => (step^[count x]) (init x))

end SLC.Unconditional
