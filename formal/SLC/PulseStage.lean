import SLC.PulseData
import SLC.GrowthStagePair

/-! A full constant-capacity call, starting and finishing with cleared counters. -/
namespace SLC.PulseStage

open SLC.Physical
open SLC.CountPulse (PC Act Fits Ready Run update)
open SLC.TrialClock (read src)
open SLC.Phases (Phase)
open List (replicate)

variable {R : Type} {a : R} {p B n : ℕ} {x y : Core R} {b : ℤ}
  {w : List (Letter R)} {q z : Phase} {v : Option PC}

private theorem edge {t : PC} {c : Bool} {o : Act} {u : Option PC}
    (ht : CountPulse.table t c = (o,u)) :
    constantStage R b t c = (callDuo R b o,u) := by
  rw [constantStage,ht]
  rfl

private theorem ticks (R : Type) (b : ℤ) (o : Act) (q : Phase) (hn : 4 ≤ n) :
    ((callDuo R b o).actual q n).map Letter.tick = replicate (2*n) b := by
  simp only [Duo.actual,Duo.pair,callDuo,TrialClock.step,List.map_append,strip_ticks,
    pulse,Nat.sub_add_cancel hn,List.replicate_append_replicate,two_mul]

private theorem parse (hn : 4 ≤ n) (exp : Expansion (constantStage R b) v q w z)
    (tr : Path a p B x w y) (safe : (read z y.timer).viable)
    (start : read q x.timer = src .stay n) {u : CountPulse.Store} (ok : Fits n u)
    (reg : x.reg = enc n (scratch R u)) :
    ∃ l d, Run n v u l none d ∧ read z y.timer = src .stay n ∧
      y.reg = enc n (scratch R d) ∧ w.map Letter.tick = replicate (2*n*l.length) b := by
  induction exp generalizing x u with
  | done =>
    have eq : x = y := tr
    subst y
    exact ⟨[],u,.nil _ _,start,reg,by simp⟩
  | @more t d t' q w z c r s h tail ih =>
    obtain ⟨o,j,ht⟩ : ∃ o j, CountPulse.table t c = (o,j) := ⟨_,_,rfl⟩
    rw [edge ht] at h
    cases h
    obtain ⟨m,g,k⟩ := trace_append.mp tr
    have vm := GrowthStage.back tail k safe
    obtain ⟨hr,hs,hc⟩ := (callDuo R b o).force q hn start g vm
    change s = n-4 at hs
    subst r s
    let D := callDuo R b o
    have transfer := ((trace_iff (D.clean q _ _) (D.ne q _ _)).mp g).2.1
    rw [reg] at transfer
    obtain ⟨ho,hu⟩ := (pulse_iff b o q u m.reg hn ok).mp transfer
    obtain ⟨l,store,run,hf,hd,eq⟩ := ih k safe hc (CountPulse.fits_next ok ho) hu
    refine ⟨o::l,store,.cons c ht ho run,hf,hd,?_⟩
    change ((D.actual q n) ++ w).map Letter.tick = _
    rw [List.map_append,eq,ticks R b o q hn,List.replicate_append_replicate,
      List.length_cons,Nat.mul_succ, Nat.add_comm]

theorem sound (hn : 4 ≤ n) (start : read q x.timer = src .stay n)
    (reg : x.reg = enc n 0)
    (exp : Expansion (constantStage R b) (some (.up 0)) q w z)
    (tr : Path a p B x w y) (safe : (read z y.timer).viable) :
    read z y.timer = src .stay n ∧ y.reg = enc n 0 ∧
      w.map Letter.tick = replicate (Pulses.duration n) b := by
  have zero : scratch R 0 = 0 := by funext i; cases i <;> rfl
  rw [← zero] at reg
  obtain ⟨l,d,h,f,g,k⟩ := parse hn exp tr safe start (u := 0) (fun _ => Nat.zero_le _) reg
  obtain ⟨len,rfl⟩ := CountPulse.exact_call h
  rw [len] at k
  exact ⟨f,by rwa [zero] at g,k⟩

private theorem initial (hn : 4 ≤ n) (start : read q x.timer = src .stay n)
    {u : CountPulse.Store} (reg : x.reg = enc n (scratch R u)) : Limit n x := by
  have tr : TrialClock.Legal x.timer ((TrialClock.slot .stay q (n-4)).take 0) x.timer := rfl
  refine ⟨TrialClock.prefix_bound hn start tr,?_⟩
  intro j
  rw [reg]
  simp [enc,Machine.encode]

private theorem realize (hn : 4 ≤ n) {u d : CountPulse.Store} {l : List Act}
    (run : Run n v u l none d) (start : read q x.timer = src .stay n)
    (ok : Fits n u) (reg : x.reg = enc n (scratch R u))
    (a : R) (p B : ℕ) (b : ℤ) :
    ∃ w z y, Expansion (constantStage R b) v q w z ∧ Bounded a p B n x w y ∧
      read z y.timer = src .stay n ∧ y.reg = enc n (scratch R d) ∧
      w.map Letter.tick = replicate (2*n*l.length) b := by
  generalize endEq : (none : Option PC) = target at run
  induction run generalizing x q with
  | nil =>
    cases endEq
    refine ⟨[],q,x,.done _,⟨rfl,?_⟩,start,reg,by simp⟩
    intro k y h
    rw [List.take_nil] at h
    have e : x = y := h
    exact e ▸ initial hn start reg
  | @cons t u o k l _ d c ht ho _ ih =>
    let D := callDuo R b o
    let bank := enc n (scratch R (update u o))
    have count := (pulse_iff b o q u bank hn ok).mpr ⟨ho,rfl⟩
    have check := pulse_signed a p B b o q u hn
    have bound := pulse_bound (R := R) b o q u hn
    rw [← reg] at count check bound
    have last : (bank .alpha).c ≤ (B:ℤ) := by simp [bank,enc,Machine.encode,scratch]
    obtain ⟨m,good,hc,hm⟩ := D.build q hn start count check last bound
    obtain ⟨w,z,y,exp,tail,hf,hy,time⟩ := ih hc (CountPulse.fits_next ok ho) hm endEq
    refine ⟨D.actual q n ++ w,z,y,.more c (n-4) (n-4) (edge ht) exp,
      good.append tail,hf,hy,?_⟩
    rw [List.map_append,time,ticks R b o q hn,List.replicate_append_replicate,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem complete (a : R) (p B : ℕ) (b : ℤ) (hn : 4 ≤ n)
    (start : read q x.timer = src .stay n) (reg : x.reg = enc n 0) :
    ∃ w z y, Expansion (constantStage R b) (some (.up 0)) q w z ∧
      Bounded a p B n x w y ∧ read z y.timer = src .stay n ∧ y.reg = enc n 0 ∧
      w.map Letter.tick = replicate (Pulses.duration n) b := by
  obtain ⟨l,run,len⟩ := CountPulse.execute n
  have zero : scratch R 0 = 0 := by funext i; cases i <;> rfl
  rw [← zero] at reg
  obtain ⟨w,z,y,h,t,hc,hy,eq⟩ := realize hn run start (fun _ => Nat.zero_le _) reg a p B b
  rw [zero] at hy
  rw [len] at eq
  exact ⟨w,z,y,h,t,hc,hy,eq⟩

end SLC.PulseStage
