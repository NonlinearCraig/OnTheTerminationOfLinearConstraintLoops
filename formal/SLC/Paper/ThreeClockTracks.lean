import SLC.Paper.ThreeClockData

/-! Appendix B. Adapted from programs/rc3-lean/Tracks.lean. -/

namespace RC3

/-- The four head positions, the repeated position, and two spacers. -/
structure Track (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  g : α

abbrev CT := Track Acc
abbrev RT := Track Reg

structure Slot where
  i : CT
  j : CT
  k : CT
  z : RT
  w : RT

def head4 {α β : Type} (p : α → β → Nat → α) (s : Track β) (x : α) : α :=
  p (p (p (p x s.a 1) s.b 1) s.c 1) s.d 1

def lastAct {α β : Type} (p : α → β → Nat → α) (s : Track β) (x : α) (n : Nat) : α :=
  p (head4 p s x) s.e n

def gap {α β : Type} (p : α → β → Nat → α) (s : Track β) (x : α) (n : Nat) : α :=
  p (lastAct p s x n) s.f 1

def leave {α β : Type} (p : α → β → Nat → α) (s : Track β) (x : α) (n : Nat) : α :=
  p (gap p s x n) s.g 1

def legal {α β : Type} (p : α → β → Nat → α) (o : α → Prop)
    (s : Track β) (x : α) (n : Nat) : Prop :=
  o x ∧ o (p x s.a 1) ∧ o (p (p x s.a 1) s.b 1) ∧
  o (p (p (p x s.a 1) s.b 1) s.c 1) ∧
  (∀ t, t < n → o (lastAct p s x t)) ∧ o (lastAct p s x n) ∧ o (gap p s x n)

def plays {α β : Type} (p : α → β → Nat → α) (o : α → Prop)
    (s : Track β) (x : α) (n : Nat) (y : α) : Prop :=
  legal p o s x n ∧ leave p s x n = y

abbrev clocks := @plays Cl Acc cp clOK
abbrev regs := @plays Reg Reg rp regOK

def atPos (s : Slot) (i : CT → Acc) (j : RT → Reg) : D :=
  ⟨i s.i, i s.j, i s.k, j s.z, j s.w⟩
def pack (s : Slot) : Track D :=
  ⟨atPos s Track.a Track.a, atPos s Track.b Track.b,
   atPos s Track.c Track.c, atPos s Track.d Track.d, atPos s Track.e Track.e,
   atPos s Track.f Track.f, atPos s Track.g Track.g⟩
def emit (s : Slot) : Word :=
  let v := pack s
  [.one v.a, .one v.b, .one v.c, .one v.d, .plus v.e, .one v.f, .one v.g]

def full (s : Slot) (x : X) (n : Nat) (y : X) := plays power ok (pack s) x n y

theorem combine {s : Slot} {x y : X} {n : Nat}
    (i : clocks s.i x.i n y.i) (j : clocks s.j x.j n y.j)
    (k : clocks s.k x.k n y.k) (z : regs s.z x.z n y.z)
    (w : regs s.w x.w n y.w) : full s x n y := by
  rcases i with ⟨⟨ia,ib,ic,id,ie,iff₁,ig⟩,ii⟩
  rcases j with ⟨⟨ja,jb,jc,jd,je,jf,jg⟩,jj⟩
  rcases k with ⟨⟨ka,kb,kc,kd,ke,kf,kg⟩,kk⟩
  rcases z with ⟨⟨za,zb,zc,zd,ze,zf,zg⟩,zz⟩
  rcases w with ⟨⟨wa,wb,wc,wd,we,wf,wg⟩,ww⟩
  refine ⟨⟨⟨ia,ja,ka,za,wa⟩, ⟨ib,jb,kb,zb,wb⟩, ⟨ic,jc,kc,zc,wc⟩, ⟨id,jd,kd,zd,wd⟩,
    fun t ht => ⟨ie t ht,je t ht,ke t ht,ze t ht,we t ht⟩, ⟨iff₁,jf,kf,zf,wf⟩,
    ⟨ig,jg,kg,zg,wg⟩⟩, ?_⟩
  exact congrArg5Quad ii jj kk zz ww
where
  congrArg5Quad {a b c : Cl} {d e : Reg} (h : a = y.i) (j : b = y.j)
      (k : c = y.k) (l : d = y.z) (m : e = y.w) : (⟨a,b,c,d,e⟩ : X) = y := by
    rw [h,j,k,l,m]

theorem one_iff {d : D} {l : Word} {x y : X} :
    Exec (.one d :: l) x y ↔ ok x ∧ Exec l (adv x d) y := by
  constructor
  · intro h; cases h with | step o k => exact ⟨o,k⟩
  · rintro ⟨o,k⟩; exact .step o k

theorem emit_iff (s : Slot) (l : Word) (x y : X) :
    Exec (emit s ++ l) x y ↔
    ∃ n : Nat, 0 < n ∧ legal power ok (pack s) x n ∧
      Exec l (leave power (pack s) x n) y := by
  simp only [emit, List.cons_append, List.nil_append, one_iff, batch_iff]
  constructor
  · rintro ⟨a,b,c,d,n,h,k,f,g,v⟩
    exact ⟨n,h,⟨a,b,c,d,k,f,g⟩,v⟩
  · rintro ⟨n,h,⟨a,b,c,d,k,f,g⟩,v⟩
    exact ⟨a,b,c,d,n,h,k,f,g,v⟩

def active : CT := ⟨⟨1,-1⟩,⟨1,-1⟩,⟨1,-1⟩,⟨1,-1⟩,⟨1,-1⟩,az,az⟩
def ready (n : Int) : Cl := ⟨n*n, -n, n⟩
def prep (n : Int) : Cl := ⟨n*n, n, 0⟩
def valN (m : Nat) : Int := (m:Int)+6

theorem force_time (m r : Nat)
    (o : clOK (lastAct cp active (ready (valN m)) r))
    (h : future (gap cp active (ready (valN m)) r)) : r = m+2 := by
  have oh := o.2
  simp [lastAct, head4, active, ready, valN, cp] at oh
  apply Classical.byContradiction
  intro bad
  have lt : r < m+2 := by omega
  have hv := h (m+1-r)
  have he : ((m+1-r : Nat) : Int) = (m:Int)+1-r := by omega
  simp only [gap, lastAct, head4, active, ready, valN, cp, az, he,
    Int.natCast_one, Int.mul_one, Int.mul_zero, Int.add_zero] at hv
  grind

def On (s : Slot) (p : X) (m : Nat) : Prop :=
  (s.i = active ∧ p.i = ready (valN m)) ∨
  (s.j = active ∧ p.j = ready (valN m)) ∨
  (s.k = active ∧ p.k = ready (valN m))

theorem force_slot {s : Slot} {l : Word} {x z : X} {m : Nat}
    (on : On s x m) (caps : Caps (emit s ++ l)) (fz : safe z) :
    Exec (emit s ++ l) x z ↔ legal power ok (pack s) x (m+2) ∧
      Exec l (leave power (pack s) x (m+2)) z := by
  rw [emit_iff]
  constructor
  · rintro ⟨r,_,o,h⟩
    have b : Caps l := fun t ht => caps t (List.mem_append_right _ ht)
    have bg : bounded (pack s).g := caps (.one (pack s).g) (by simp [emit])
    have o1 := o.2.2.2.2.2.1
    have f := prevSafe bg o.2.2.2.2.2.2 (safe_of_exec h b fz)
    have eq : r = m+2 := by
      rcases on with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
      · have h1 : clOK (lastAct cp s.i x.i r) := o1.1
        have h2 : future (gap cp s.i x.i r) := f.1
        rw [a,c] at h1 h2; exact force_time m r h1 h2
      · have h1 : clOK (lastAct cp s.j x.j r) := o1.2.1
        have h2 : future (gap cp s.j x.j r) := f.2.1
        rw [a,c] at h1 h2; exact force_time m r h1 h2
      · have h1 : clOK (lastAct cp s.k x.k r) := o1.2.2.1
        have h2 : future (gap cp s.k x.k r) := f.2.2
        rw [a,c] at h1 h2; exact force_time m r h1 h2
    subst r
    exact ⟨o,h⟩
  · rintro ⟨o,h⟩; exact ⟨m+2, by omega, o, h⟩

theorem slot_exact {s : Slot} {l : Word} {x y z : X} {m : Nat}
    (on : On s x m) (caps : Caps (emit s ++ l)) (fz : safe z)
    (p : full s x (m+2) y) : Exec (emit s ++ l) x z ↔ Exec l y z := by
  rw [force_slot on caps fz, p.2, and_iff_right p.1]

end RC3
