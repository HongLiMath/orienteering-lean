import Orienteering.LandmarkSites

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)


omit [DecidableEq V] in
theorem loop_sum {κ : Rat} (h : ∀ t ∈ ts, Loops.Loop I A pins (accepts Z.allowed) κ t) :
    Rings Z pins ts ∧ total (metric I) (arcs ts) ≤ (ts.length:Rat)*κ := by
  constructor
  · intro t m
    have l := h t m
    exact ⟨l.mem,l.start,l.closed,l.piece.path,
      fun e k => Bool.and_eq_true_iff.mpr (l.piece.inside e k)⟩
  induction ts with
  | nil => change (0:Rat) ≤ 0*κ; grind
  | cons t ts ih =>
    have cost := (h t (.head _)).piece.size
    have tail := ih (fun a m => h a (.tail _ m))
    change total (metric I) (t.arcs++arcs ts) ≤ _
    rw [total_append,List.length_cons,Rat.natCast_add]
    grind

structure Rich (I : Instance V) [DecidableEq V] (r : Settings V) (pins : List V)
    (es : Pairs V) (size : Rat) (y : Proposal V) : Prop where
  subset : y.anchors ⊆ pins
  rings : Rings r.zone y.anchors y.trips
  gain : 10000000*size + total (metric I) (arcs y.trips) ≤
    1000*(score I (r.frames I) y.anchors y.trips + insideCost I r es)

theorem frame_score (pos : 0 ≤ r.price) (I : Instance V) (pins : List V) (ts : List (Trip V)) :
    score I (r.frames I) pins ts = Loops.saving I (r.frames I) pins (arcs ts) :=
  score_eq (record I r.fixed pos).1 pins ts

theorem Rich.real {y : Proposal V} (rich : Rich I r pins es size y)
    (fixed : ∀ a ∈ pins, r.fixed a) (pos : 0 ≤ r.price) :
    Rooted I r.fixed y.anchors (arcs y.trips) ∧
    10000000*size + total (metric I) (arcs y.trips) ≤
      1000*(Loops.saving I (r.frames I) y.anchors (arcs y.trips) + insideCost I r es) := by
  refine ⟨roots I rich.rings (fun z m => fixed _ (rich.subset m)),?_⟩
  rw [← frame_score pos]
  exact rich.gain

theorem stock_rich (pos : 0 ≤ r.price) (room : 100*size ≤ (n:Rat)*w)
    (eq : ts.length = n)
    (s : Loops.Supply I r.fixed (r.frames I) pins (accepts r.zone.allowed)
      u (210*w) (90*((n:Rat)*w)) 0 ts) (es : Pairs V) :
    Rich I r pins es size ⟨pins,ts⟩ := by
  obtain ⟨rings,len⟩ := loop_sum s.loops
  rw [eq] at len
  have nn := inside_pos (I := I) pos es
  have wp : 0 ≤ w := by have := s.nn; grind
  have h := s.enough
  have npos : 0 ≤ (n:Rat)*w := Rat.mul_nonneg Rat.natCast_nonneg wp
  refine ⟨fun _ m => m,rings,?_⟩
  dsimp only
  rw [frame_score pos]
  grind

end Orienteering.Discount.Landmark
