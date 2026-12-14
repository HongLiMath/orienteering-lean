import Orienteering.TreePrefix

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}


/-- The conditions used to select a path in a large block. The
starting region can be specified without knowing the comparison walk. -/
structure Suitable (I : Instance V) (A : V → Bool) (lam t g : Rat) (base : V → Bool)
    (b : Block V) : Prop where
  listed : b ∈ increments (run I A lam).periods
  early : Divides (sample I A lam t) b
  start : ∃ x, b.mask x ∧ base x
  wide : ∃ u v, b.mask u ∧ b.mask v ∧ 2*g ≤ I.d u v

def startPoint (I : Instance V) (base : V → Bool) (b : Block V) :=
  I.vertices.find? (fun x => b.mask x && base x)

def farPoint (I : Instance V) (b : Block V) (g : Rat) (x : V) :=
  I.vertices.find? (fun y => b.mask y && decide (g ≤ I.d x y))

def segment (I : Instance V) (A : V → Bool) (lam g : Rat) (base : V → Bool) (b : Block V) :=
  (startPoint I base b).bind fun x =>
    (farPoint I b g x).map fun y => stopAt I x g (joinPath I (completeTree I A lam) x y)

structure Paid (I : Instance V) (fs : List (Frame V)) (g t : Rat) (base : V → Bool)
    (b : Block V) (q : Trip V) : Prop where
  path : Trail q.src q.dst q.arcs
  src : b.mask q.src
  dst : b.mask q.dst
  start : base q.src
  inside : ∀ e ∈ q.arcs, b.mask e.1 ∧ b.mask e.2
  lower : g ≤ total (metric I) q.arcs
  upper : total (metric I) q.arcs ≤ g + 2*t
  paid : total (metric I) q.arcs = total (fun c => c.weight * load c q.arcs) (increments fs)
  cap : ∀ c ∈ increments fs, load c q.arcs ≤ 2

theorem Suitable.endpoints (h : Suitable I A lam t g base b) :
    ∃ x y, startPoint I base b = some x ∧ farPoint I b g x = some y ∧
      b.mask x ∧ base x ∧ b.mask y ∧ g ≤ I.d x y := by
  cases k : startPoint I base b with
  | none =>
    obtain ⟨x,m,r⟩ := h.start
    exact False.elim (List.find?_eq_none.mp k _ (I.complete x) ((Bool.and_eq_true ..).mpr ⟨m,r⟩))
  | some x =>
    have l : b.mask x ∧ base x :=
      (Bool.and_eq_true ..).mp (List.find?_some (p := fun x => b.mask x && base x) k)
    cases f : farPoint I b g x with
    | some y =>
      have r := List.find?_some (p := fun y => b.mask y && decide (g ≤ I.d x y)) f
      exact ⟨x,y,rfl,f,l.1,l.2,by simpa using r⟩
    | none =>
      obtain ⟨u,v,mu,mv,far⟩ := h.wide
      have short (y : V) (m : b.mask y) : ¬g ≤ I.d x y :=
        fun k => List.find?_eq_none.mp f y (I.complete y)
          ((Bool.and_eq_true ..).mpr ⟨m,decide_eq_true k⟩)
      have := short u mu
      have := short v mv
      have a := I.triangle u x v
      rw [I.symm u x] at a
      grind

theorem segment_spec (fixed : A u = true) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (h : Suitable I A lam t g base b) :
    ∃ q, segment I A lam g base b = some q ∧ Paid I (run I A lam).periods g t base b q := by
  obtain ⟨x,y,k,f,mx,bx,my,far⟩ := h.endpoints
  have hist := (record I A pos).1
  have tree := complete_tree I fixed pos
  have sp := join_spec tree I x y
  have inb := sp.stays tree (hist.subtree (source h.listed _)) mx my
  have length := Rat.le_trans far (endpoint I sp.trail)
  have small : ∀ e ∈ joinPath I (completeTree I A lam) x y, metric I e ≤ 2*t := by
    intro e m
    obtain ⟨edge,l,r⟩ := inb e m
    have eq := inside_merged h.listed h.early l r
    exact short_edge pos tp edge eq
  obtain ⟨start,dst,path,sub,le,ub⟩ := stop_spec I sp.trail mx
    (fun e m => (inb e m).2.2) small gp length
  unfold segment
  rw [k]
  simp only [Option.bind_some,f,Option.map_some]
  refine ⟨_,rfl,path,start.symm ▸ mx,dst,start.symm ▸ bx,
    fun e m => (inb e (sub.subset m)).2,le,ub,tree_price hist
      (fun e m => (inb _ (sub.subset m)).1),?_⟩
  intro c m
  have cap := sp.crossings tree (hist.subtree (source m _))
  have left : 0 ≤ bit (c.mask x) := by unfold bit; split <;> grind
  have right : 0 ≤ bit (c.mask y) := by unfold bit; split <;> grind
  exact Rat.le_trans (sublist_price sub (crosses c) (fun _ => by unfold crosses; split <;> grind))
    (by unfold load at cap; grind)


end Reserve

end Orienteering.Discount
