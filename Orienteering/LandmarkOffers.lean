import Orienteering.LandmarkCross
import Orienteering.LandmarkPass
import Orienteering.LandmarkMoveCount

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

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}


/-- Changes of paths are shared by all choices at the right end.
Only the last change of multiplier depends on which choice is kept. -/
def listAt (I : Instance V) (A : V → Bool) (b : Plan V) (l r η width budget₀ : Rat)
    (u v : V) (ys : List V) (m n k : Nat) :=
  let a := (jobAt I A l width u v ys).fixed
  offers I a b l (movesAt I A l r width budget₀ u v ys n k) ++
    (rowsAt I A r width u v ys n k).flatMap fun f =>
      Return.table I a (reroute b (shortAt I A r width budget₀ u v ys f)) l r η m

theorem included {f : Landmark.Proposal V} (h : f ∈ rowsAt I A r width u v ys n k) :
    Series.menu I (jobAt I A l width u v ys).fixed b l r η m
      (movesAt I A l r width budget₀ u v ys n k) (shortAt I A r width budget₀ u v ys f) ⊆
    listAt I A b l r η width budget₀ u v ys m n k := by
  intro e me
  exact List.mem_append.mpr ((List.mem_append.mp me).imp_right fun q =>
    List.mem_flatMap.mpr ⟨_,h,q⟩)

theorem interval (sched : Schedule I A width budget₀ u v xs ys n k chosen)
    (wp : 0 < width) (size : 25000000000000000*width ≤ budget₀)
    (grid : Mix.Grid I (jobAt I A l width u v ys).fixed b.x l r η limit m js)
    (time : 0 ≤ t)
    (area : Fits I (jobAt I A l width u v ys).fixed b l t (route u v ys)
      (jobAt I A l width u v ys).zone β W L R)
    (lo : Ledger I (jobAt I A l width u v ys).fixed l
      ((jobAt I A l width u v ys).frames I) (run I (jobAt I A l width u v ys).fixed l).last us)
    (hi : Ledger I (jobAt I A l width u v ys).fixed r
      ((jobAt I A r width u v ys).frames I) (run I (jobAt I A l width u v ys).fixed r).last ws)
    (incl : ∀ z, (jobAt I A l width u v ys).fixed z → z ∈ route b.x b.y zs)
    (listed : p ∈ blockList I (run I (jobAt I A l width u v ys).fixed l).periods
      (run I (jobAt I A l width u v ys).fixed l).last)
    (left : minimalAt I (jobAt I A l width u v ys).fixed b l t zs (inBlock I p))
    (right : minimalAt I (jobAt I A l width u v ys).fixed b r t zs ls)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : listAt I A b l r η width budget₀ u v ys m n k ⊆ slot.menu) :
    let j := jobAt I A l width u v ys
    let H := shortAt I A l width budget₀ u v ys (chosen l)
    let K := shortAt I A r width budget₀ u v ys (chosen r)
    let gain := floorGain I j (500*width) η (steps u v xs)
    Bridge slot (4*l) (Loops.cost b I j.fixed l r η t us ws zs L R W gain 0 K.length)
      (atPlan I j.fixed b l p H) (ordinaryAt I j.fixed (reroute b K) r ls) := by
  let j := jobAt I A l width u v ys
  let K := shortAt I A r width budget₀ u v ys (chosen r)
  have step := sched.chain wp size grid
  obtain ⟨good,path,enough⟩ := sched.last wp size grid
  have ready := area _ good
  have pair : Pair I j.fixed (reroute b K) l r η limit t m js us ws (chosen r).anchors zs β W L R :=
    ⟨grid,lo,hi,time,ready.merged,path.anchored,ready.suit,incl⟩
  exact cross pair step area path enough listed left right target base
    (fun _ h => items (included (sched r grid.sides.2.2).1 h))

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
