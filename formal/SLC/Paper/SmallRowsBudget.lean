import SLC.Paper.ThreeClockData
import SLC.Budgets
import SLC.Paths

/-!
# The two budgets in equation (52) of Appendix B

Both endpoints contribute to the cost. This forces all three signed velocities
to vanish when a designated wait does not decrease its own budget. For the
converse we accept any finite path, even one containing waits.
-/

namespace RC3.SmallRows
open SLC SLC.Budgets

def mass (x : X) : Int :=
  x.i.x + x.i.y + x.j.x + x.j.y + x.k.x + x.k.y + x.z.c + x.z.r + x.w.c + x.w.r

theorem mass_blank : mass blank = 0 := rfl

theorem mass_nonneg {x : X} (hx : ok x) : 0 ≤ mass x := by
  simp only [ok,clOK,regOK,mass] at *
  omega

theorem wait_zero {x y : X} (hx : ok x) (hy : ok y) (e : adv x idle = y)
    (h : mass x + mass y = 0) : x = blank ∧ y = blank := by
  subst y
  suffices x = blank by rw [this]; exact ⟨rfl,idle_blank⟩
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h',i⟩,⟨j,k⟩,⟨l,m⟩⟩ := x
  simp [ok,clOK,regOK,mass,adv,power,cp,rp,idle,az,rz] at hx hy h
  simp only [blank,cz,rz,Quad.mk.injEq,Cl.mk.injEq,Reg.mk.injEq]
  omega

abbrev Cash := X × Int × Int
abbrev Loc (V : Type) := V × Cash
abbrev Table (V : Type) := V → Bool → V × D

def valid (x : Cash) : Prop := ok x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2

variable {V : Type} [DecidableEq V] (step : Table V) (P Q : V)

def hit (p : V) (e : V × Bool) : Int := if e = (p,false) then 1 else 0

def Motion (e : V × Bool) (x y : Cash) : Prop :=
  valid x ∧ valid y ∧ adv x.1 (step e.1 e.2).2 = y.1 ∧
  y.2.1 - x.2.1 + 3*mass x.1 + 3*mass y.1 = -1 + 3*hit P e ∧
  y.2.2 - x.2.2 + 3*mass x.1 + 3*mass y.1 = -1 + 3*hit Q e

def Paid (x y : Loc V) : Prop :=
  ∃ b, (step x.1 b).1 = y.1 ∧ Motion step P Q (x.1,b) x.2 y.2

def base (x : Loc V) : V × X := (x.1,x.2.1)
def keep (x : V × X) (u v : Int) : Loc V := (x.1,x.2,u,v)

variable {step P Q}

theorem project {x y : Loc V} (h : Paid step P Q x y) : Edge step (base x) (base y) := by
  obtain ⟨b,dst,hx,hy,adv,_⟩ := h
  exact ⟨b,dst,hx.1,hy.1,adv⟩

private theorem charge {p : V} (hp : step p false = (p,idle))
    {e : V × Bool} {x y : X} (hx : ok x) (hy : ok y) (upd : adv x (step e.1 e.2).2 = y)
    {u v : Int} (cost : v-u + 3*mass x + 3*mass y = -1 + 3*hit p e)
    (miss : (e.1,x) ≠ (p,blank)) : v ≤ u - 1 := by
  have a := mass_nonneg hx
  have b := mass_nonneg hy
  unfold hit at cost
  split at cost
  · next eq =>
      subst e
      rw [hp] at upd
      have hn : mass x + mass y ≠ 0 := by
        intro he
        exact miss (Prod.ext rfl (wait_zero hx hy upd he).1)
      omega
  · omega

private theorem visit {p : V} {z : Nat → Loc V} (money : Cash → Int)
    (hp : step p false = (p,idle)) (run : ∀ i, Paid step P Q (z i) (z (i+1)))
    (nonneg : ∀ a, valid a → 0 ≤ money a)
    (pay : ∀ e x y, Motion step P Q e x y →
      money y - money x + 3*mass x.1 + 3*mass y.1 = -1 + 3*hit p e)
    (t : Nat) :
    ∃ n, t ≤ n ∧ (n : Int) ≤ t + money (z t).2 ∧ base (z n) = (p,blank) := by
  have guard (i : Nat) : 0 ≤ money (z i).2 := by
    obtain ⟨_,_,h⟩ := run i
    exact nonneg _ h.1
  apply Classical.byContradiction
  intro no
  have drop (n : Nat) (h : (n : Int) ≤ money (z t).2+1) :
      money (z (t+n)).2 ≤ money (z t).2 - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have old := ih (by omega)
      obtain ⟨b,_,s⟩ := run (t+n)
      have miss : base (z (t+n)) ≠ (p,blank) := fun eq => no ⟨_,by omega,by omega,eq⟩
      have := charge hp s.1.1 s.2.1.1 s.2.2.1 (pay _ _ _ s) miss
      rw [← Nat.add_assoc]
      omega
  have := drop ((money (z t).2).toNat + 1) (by have := guard t; omega)
  have := guard (t + ((money (z t).2).toNat + 1))
  omega

theorem exact_visits (hp : step P false = (P,idle)) (hq : step Q false = (Q,idle))
    {z : Nat → Loc V} (run : ∀ i, Paid step P Q (z i) (z (i+1))) (t : Nat) :
    (∃ n, t ≤ n ∧ (n : Int) ≤ t + (z t).2.2.1 ∧ base (z n) = (P,blank)) ∧
    (∃ n, t ≤ n ∧ (n : Int) ≤ t + (z t).2.2.2 ∧ base (z n) = (Q,blank)) :=
  ⟨visit (fun x => x.2.1) hp run (fun _ h => h.2.1) (fun _ _ _ h => h.2.2.2.1) t,
   visit (fun x => x.2.2) hq run (fun _ h => h.2.2) (fun _ _ _ h => h.2.2.2.2) t⟩

theorem path_of_run (hp : step P false = (P,idle)) (hq : step Q false = (Q,idle))
    (h : Nontermination (Paid step P Q)) : Walk (Edge step) (P,blank) (Q,blank) := by
  obtain ⟨_,z,_,run⟩ := h
  obtain ⟨n,_,_,e⟩ := (exact_visits hp hq run 0).1
  obtain ⟨m,hm,_,f⟩ := (exact_visits hp hq run n).2
  have seg (i j : Nat) : Walk (Edge step) (base (z i)) (base (z (i+j))) := by
    induction j generalizing i with
    | zero => exact .nil _
    | succ j ih =>
      rw [show i+j.succ = i+1+j by omega]
      exact .cons (project (run i)) (ih (i+1))
  have w := seg n (m-n)
  rwa [show n+(m-n)=m by omega,e,f] at w

/-- Costs (a,b) mean net change (-2a+b,a-2b). The same lower bound on
the initial balances suffices for all intermediate guards. -/
private def Route (step : Table V) (P Q : V) (x y : V × X) (a b : Int) : Prop :=
  ∃ r : Int, 0 ≤ r ∧ ∀ u v : Int, r ≤ u → r ≤ v →
    Walk (Paid step P Q) (keep x u v) (keep y (u - 2*a + b) (v + a - 2*b))

private theorem Route.nil (step : Table V) (P Q : V) (x : V × X) :
    Route step P Q x x 0 0 := by
  refine ⟨0,by decide,fun u v _ _ => ?_⟩
  simp only [Int.mul_zero,Int.sub_zero,Int.add_zero]
  exact .nil _

private theorem Route.single {x y : V × X} {a b : Int} {c : Bool}
    (dst : (step x.1 c).1 = y.1) (hx : ok x.2) (hy : ok y.2)
    (upd : adv x.2 (step x.1 c).2 = y.2)
    (u : -2*a+b + 3*mass x.2 + 3*mass y.2 = -1 + 3*hit P (x.1,c))
    (v : a-2*b + 3*mass x.2 + 3*mass y.2 = -1 + 3*hit Q (x.1,c)) :
    Route step P Q x y a b := by
  refine ⟨max 0 (max (2*a-b) (2*b-a)),by omega,?_⟩
  intro s t hs ht
  refine .cons (y := keep y (s-2*a+b) (t+a-2*b)) ?_ (.nil _)
  exact ⟨c,dst,⟨hx,by dsimp [keep]; omega,by dsimp [keep]; omega⟩,
    ⟨hy,by dsimp [keep]; omega,by dsimp [keep]; omega⟩,upd,
    by dsimp [keep]; omega,by dsimp [keep]; omega⟩

private theorem concat {T : Type} {R : T → T → Prop} {x y z : T}
    (h : Walk R x y) (g : Walk R y z) : Walk R x z := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

private theorem Route.join {x y z : V × X} {a b c d : Int}
    (h : Route step P Q x y a b) (k : Route step P Q y z c d) :
    Route step P Q x z (a+c) (b+d) := by
  obtain ⟨r,hr,f⟩ := h
  obtain ⟨s,_,g⟩ := k
  refine ⟨max r (max (s+2*a-b) (s+2*b-a)),by omega,?_⟩
  intro u v hu hv
  have w := concat (f u v (by omega) (by omega))
    (g (u-2*a+b) (v+a-2*b) (by omega) (by omega))
  rwa [show u-2*a+b-2*c+d = u-2*(a+c)+(b+d) by omega,
    show v+a-2*b+c-2*d = v+(a+c)-2*(b+d) by omega] at w

private theorem Route.repeat {x : V × X} {a b : Int}
    (h : Route step P Q x x a b) (n : Nat) : Route step P Q x x (n*a) (n*b) := by
  induction n with
  | zero => simpa using Route.nil step P Q x
  | succ n ih =>
    simpa only [Int.natCast_succ,Int.add_mul,Int.one_mul] using ih.join h

/-- A wait that earns credit can be omitted. At every remaining step the
costs in both wait directions are nonnegative, including nonexact waits. -/
private theorem cost (hp : step P false = (P,idle)) (hq : step Q false = (Q,idle))
    {x y : V × X} (h : Edge step x y) :
    ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ Route step P Q x y a b := by
  by_cases eq : x = y
  · subst y
    exact ⟨0,0,by decide,by decide,Route.nil _ _ _ _⟩
  obtain ⟨c,dst,hx,hy,upd⟩ := h
  let C := 1 + 3*mass x.2 + 3*mass y.2
  have u := mass_nonneg hx
  have v := mass_nonneg hy
  have hit_cost (p : V) (e : step p false = (p,idle)) : 3*hit p (x.1,c) ≤ C := by
    unfold C hit
    split
    · next he =>
        obtain ⟨left,right⟩ := Prod.mk.inj he
        rw [left,right,e] at dst upd
        have hz : mass x.2 + mass y.2 ≠ 0 := by
          intro z
          obtain ⟨a,b⟩ := wait_zero hx hy upd z
          exact eq (Prod.ext (left.trans dst) (a.trans b.symm))
        omega
    · omega
  have H := hit_cost P hp
  have G := hit_cost Q hq
  refine ⟨C-2*hit P (x.1,c)-hit Q (x.1,c), C-hit P (x.1,c)-2*hit Q (x.1,c),
    by omega,by omega,?_⟩
  exact Route.single dst hx hy upd (by dsimp [C]; omega) (by dsimp [C]; omega)

private theorem total (hp : step P false = (P,idle)) (hq : step Q false = (Q,idle))
    {x y : V × X} (h : Walk (Edge step) x y) :
    ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ Route step P Q x y a b := by
  induction h with
  | nil => exact ⟨0,0,by decide,by decide,Route.nil _ _ _ _⟩
  | cons e _ ih =>
    obtain ⟨a,b,ha,hb,r⟩ := cost hp hq e
    obtain ⟨c,d,hc,hd,t⟩ := ih
    exact ⟨_,_,Int.add_nonneg ha hc,Int.add_nonneg hb hd,r.join t⟩

theorem cycle_of_path (pq : P ≠ Q) (hp : step P false = (P,idle))
    (hq : step Q false = (Q,idle)) (back : step Q true = (P,idle))
    (h : Walk (Edge step) (P,blank) (Q,blank)) : Cycle (Paid step P Q) := by
  have wp : Route step P Q (P,blank) (P,blank) (-1) 0 := by
    apply Route.single (c := false)
    all_goals simp [hp,ok_blank,idle_blank,hit,pq,mass_blank]
  have wq : Route step P Q (Q,blank) (Q,blank) 0 (-1) := by
    apply Route.single (c := false)
    all_goals simp [hq,ok_blank,idle_blank,hit,Ne.symm pq,mass_blank]
  obtain ⟨a,b,ha,hb,r⟩ := total hp hq h
  have route := ((wp.repeat (a+1).toNat).join r).join (wq.repeat (b+1).toNat)
  simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] at route
  rw [show -((a+1).toNat : Int) + a + 0 = -1 by omega,
      show (0 : Int) + b + -((b+1).toNat : Int) = -1 by omega] at route
  obtain ⟨k,hk,pay⟩ := route
  have w := pay k k (Int.le_refl _) (Int.le_refl _)
  rw [show k-2*(-1)+(-1) = k+1 by omega,show k+(-1)-2*(-1) = k+1 by omega] at w
  refine ⟨_,_,?_,w⟩
  refine ⟨true,?_,⟨ok_blank,?_,?_⟩,⟨ok_blank,hk,hk⟩,?_,?_,?_⟩
  all_goals simp [keep,back,hit,idle_blank,mass_blank] <;> omega

theorem budget_iff (pq : P ≠ Q) (hp : step P false = (P,idle))
    (hq : step Q false = (Q,idle)) (back : step Q true = (P,idle)) :
    (Walk (Edge step) (P,blank) (Q,blank) ↔ Cycle (Paid step P Q)) ∧
    (Cycle (Paid step P Q) ↔ Nontermination (Paid step P Q)) := by
  have inf : Cycle (Paid step P Q) → Nontermination (Paid step P Q) := by
    intro h
    obtain ⟨z,e⟩ := h.infinite
    exact ⟨_,z,rfl,e⟩
  exact ⟨⟨cycle_of_path pq hp hq back,fun c => path_of_run hp hq (inf c)⟩,
    ⟨inf,fun nt => cycle_of_path pq hp hq back (path_of_run hp hq nt)⟩⟩

end RC3.SmallRows

