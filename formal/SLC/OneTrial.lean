import SLC.GrowthStage
import SLC.PulseStage
import SLC.TrialEnds
import SLC.PhysicalReserveCore

/-!
A complete trial on physical coordinates, including all intermediate
guards. The outbound direction uses a viable continuation after Q.
The inbound direction bounds the weight on every single edge.
-/
namespace SLC.OneTrial
open SLC.Physical
open SLC.TrialProgram (Program Cell)
open SLC.PhysicalReserve (Single ticks)
open SLC.Budgets (Mark)
open SLC.TrialClock (read)
open SLC.Phases (Phase)
open List (replicate)

variable {R L V : Type} {r n p B : ℕ} {x : Core R} {w : List (Letter R)}

private def ordinary (w : List (Letter R)) := ∀ e ∈ w, e.mark = .other

private theorem ordinary_append {v : List (Letter R)} (h : ordinary v)
    (k : ordinary w) : ordinary (v++w) :=
  fun e he => (List.mem_append.mp he).elim (h e) (k e)

private theorem strip_mark (m q r) (f : Pattern R) : ordinary (strip m q f r) :=
  fun e he => (strip_other m q f r e he).1

private theorem expansion_mark {D : V → Bool → Duo R × Option V} {q z : Phase} {v}
    (h : Expansion D v q w z) : ordinary w := by
  induction h with
  | done => simp [ordinary]
  | more _ _ _ _ _ ih =>
    exact ordinary_append (ordinary_append (strip_mark _ _ _ _) (strip_mark _ _ _ _)) ih

private theorem marks [DecidableEq R] {P : Program R L r} (h : TourWord P w) :
    w.map Letter.mark = Mark.P :: replicate (w.length-1) Mark.other := by
  obtain ⟨u,v,z,q,s,t,i,j,k,h₁,h₂,h₃,rfl⟩ := h
  have last : ordinary (closing R t i j k) :=
    ordinary_append (strip_mark _ _ _ _)
      (ordinary_append (strip_mark _ _ _ _) (strip_mark _ _ _ _))
  have h := ordinary_append (expansion_mark h₁)
    (ordinary_append (expansion_mark h₂) (ordinary_append (expansion_mark h₃) last))
  have head : (prelude R).map Letter.mark = Mark.P :: replicate 7 Mark.other := rfl
  rw [List.map_append,head,List.map_eq_replicate_iff.mpr h,List.cons_append,
    List.replicate_append_replicate]
  simp only [List.length_append,show (prelude R).length = 8 from rfl]
  congr 2
  omega

private theorem time (t : Phase) (hn : 4 ≤ n) {u v z : List (Letter R)}
    (a : u.map Letter.tick = replicate (Reserves.growing n) 0)
    (b : v.map Letter.tick = replicate (Pulses.duration n) 1)
    (c : z.map Letter.tick = replicate (Pulses.duration n) (-1)) :
    (prelude R ++ (u ++ (v ++ (z ++ closing R t (n-4) (n-4) (n-4))))).map Letter.tick =
      ticks n := by
  have head : (prelude R).map Letter.tick = replicate 8 0 := rfl
  have last : (closing R t (n-4) (n-4) (n-4)).map Letter.tick = replicate (3*n) 0 := by
    simp only [closing,List.map_append,strip_ticks,finish,Nat.sub_add_cancel hn,
      List.replicate_append_replicate,show n+(n+n)=3*n by omega]
  rw [List.map_append,head,List.map_append,a,List.map_append,b,List.map_append,c,last]
  unfold ticks Pulses.pair
  rw [← List.replicate_append_replicate]
  simp only [List.append_assoc]

variable [DecidableEq R] (P : Program R L r)

theorem sound [Fintype R] (tour : TourWord P w) (tr : Path P.a p B Core.zero w x)
    (hy : ∀ t, (read t x.timer).viable) :
    x = Core.zero ∧ ∃ e t s, e ≤ B ∧ Universal.valid P.M P.pc P.a P.f p e t ∧
      s ≤ 2*e+p+t ∧ w.map Letter.tick = ticks (Pulses.capacity p e t s r) := by
  obtain ⟨u,v,z,q,d,f,i,j,k,g,pos,neg,rfl⟩ := tour
  obtain ⟨x₁,h₀,h⟩ := trace_append.mp tr
  obtain ⟨x₂,h₁,h⟩ := trace_append.mp h
  obtain ⟨x₃,h₂,h⟩ := trace_append.mp h
  obtain ⟨x₄,h₃,h₄⟩ := trace_append.mp h
  have safe₄ := TrialEnds.back h₄ hy
  have safe₃ := GrowthStage.back neg h₃ safe₄
  have safe₂ := GrowthStage.back pos h₂ safe₃
  obtain ⟨start,reg⟩ := TrialEnds.prelude_sound h₀
  obtain ⟨e,t,s,he,hv,hs,hc,hreg,ht⟩ := GrowthStage.sound P start reg g h₁ safe₂
  have hn : 4 ≤ Pulses.capacity p e t s r := by unfold Pulses.capacity; omega
  obtain ⟨hp,rp,tp⟩ := PulseStage.sound hn hc hreg pos h₂ safe₃
  obtain ⟨hm,rm,tm⟩ := PulseStage.sound hn hp rp neg h₃ safe₄
  obtain ⟨rfl,rfl,rfl,eq⟩ := TrialEnds.closing_sound hn hm rm h₄ hy
  exact ⟨eq,e,t,s,he,hv,hs,time f hn ht tp tm⟩

theorem complete [Fintype R] {e t : ℕ}
    (hv : Universal.valid P.M P.pc P.a P.f p e t) :
    ∃ s ≤ 2*e+p+t, ∃ w, TourWord P w ∧ Single P.a p e r (Pulses.capacity p e t s r) w := by
  obtain ⟨x₁,h₀,start,reg⟩ := TrialEnds.prelude_complete P.a p e
  obtain ⟨s,hs,u,q,x₂,g,h₁,hc,hreg,ht⟩ := GrowthStage.complete P start reg (le_refl e) hv
  let n := Pulses.capacity p e t s r
  have hn : 5 ≤ n := by unfold n Pulses.capacity; omega
  have minN : 4 ≤ n := by omega
  obtain ⟨v,d,x₃,pos,h₂,hp,rp,tp⟩ := PulseStage.complete P.a p e 1 minN hc hreg
  obtain ⟨z,f,x₄,neg,h₃,hm,rm,tm⟩ := PulseStage.complete P.a p e (-1) minN hp rp
  have h₄ := TrialEnds.closing_complete P.a p e minN hm rm
  have run := (h₀.mono hn).append (h₁.append (h₂.append (h₃.append h₄)))
  let w := prelude R ++ (u ++ (v ++ (z ++ closing R f (n-4) (n-4) (n-4))))
  have tour : TourWord P w := ⟨u,v,z,q,d,f,_,_,_,g,pos,neg,rfl⟩
  refine ⟨s,hs,w,tour,run.path,time f minN ht tp tm,marks tour,?_⟩
  intro k _ y h
  have size : Fintype.card (Cell R) = r := by
    rw [← Fintype.card_congr P.order, Fintype.card_fin]
  exact (run.bound k y h).weight size (by omega : 1 ≤ n)

end SLC.OneTrial
