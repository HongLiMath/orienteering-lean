import Orienteering.RestrictedTree

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}


/-- Fix the comparison set only in the analysis. The same enlarged set
works for every path collection supported at the sampling time. -/
def enlarge (A : V → Bool) (q : State V) (X : Region V) : Region V :=
  fun v => X v ∨ ∃ w, A w = true ∧ q.rep v = q.rep w

def Merged (q : State V) (H : Pairs V) :=
  ∀ e ∈ H, q.rep e.1 = q.rep e.2

structure Domain (A : V → Bool) (q : State V) (H : Pairs V) (X B : Region V) : Prop where
  contains : Prune.Sub (enlarge A q X) B
  merged : Merged q H
  anchors : ∀ v, onPath H v → ∃ w, A w = true ∧ q.rep v = q.rep w

omit [DecidableEq V] in
theorem Domain.fixed (b : Domain A q H X B) (m : A v = true) : B v :=
  b.contains (.inr ⟨v,m,rfl⟩)

omit [DecidableEq V] in
theorem Domain.used (b : Domain A q H X B) : Prune.Sub (onPath H) B :=
  fun _ m => b.contains (.inr (b.anchors _ m))

theorem Merged.rep (m : Merged q H) (eq : (seed I H).name v = (seed I H).name x) :
    q.rep v = q.rep x := by
  refine Wood.monochrome (seed_valid I H) _ ?_ eq
  intro a b e
  rcases initial_edge e with e | e
  · exact m _ e
  exact (m _ e).symm

theorem domain (sub : Prune.Sub (enlarge A q X) B) (m : Merged q H)
    (paths : Anchored I A H anchors) : Domain A q H X B := by
  refine ⟨sub,m,?_⟩
  intro v hv
  obtain ⟨r,_,p,eq⟩ := paths v hv
  exact ⟨r,p,m.rep eq⟩

def clip (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :=
  (finish I H fs).survivors (rules H fs) xs

theorem clip_spec (h : History I A lam fs s) (H : Pairs V) (xs : List V) :
    Blocks (guarded h.hierarchy H) (finish I H fs).graph (members xs) (members (clip I H fs xs)) ∧
    Stable (guarded h.hierarchy H) (finish I H fs).graph (members (clip I H fs xs)) :=
  Wood.survivors_ok _ _ (describes h H)

theorem conn (h : History I A lam fs s) (d : Domain A q H X B) (bl : Block fs s B) :
    Connected (finish I H fs).graph B full :=
  Wood.full_iff.mp (Restricted.contains h bl d.used)

theorem compatible_at (h : History I A lam fs s) (d : Domain A q H X B) (bl : Block fs s B)
    (span : ∀ z, s.rep z = s.rep x) :
    Compatible (guarded h.hierarchy H) (finish I H fs).graph B := by
  intro C D r a sub
  exact intersection I (tree h H span) (Restricted.contains h bl d.used)
    (compatible h H r a sub)


end Restricted

end Orienteering.Growth.Completion
