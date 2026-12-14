import Orienteering.BandAxisChordStrip

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}

open RouteTable
variable {lo hi : Strip.State V} {o : List V}

variable {c : Parameters} {γ : Rat} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}


theorem install {R' : Rat} (sc : Scales c g β ρ γ R') (pos : 0 ≤ R)
    (src : Strip.loc a b lo = x) (dst : Strip.loc a b hi = y)
    (ok : Strip.Inside I a lo hi (route x y o)) (orig : WithinStrip I a R x y o)
    (eq : Carve.chain (.inl x) edges = refined m (route x y o))
    (s : Segment c (subdivide I m) (.inl a) g β R' k k'
       (.inl x) (.inl y) edges parts marked n)
    (outside : Exterior (subdivide I m) (.inl a) γ (refined m (route x y o)) marked) :
    let J := subdivide I m
    let d := inner c I a b m g β ρ sc.nn
    let α := (c.C:Rat)*g
    let vs := refined m (route x y o)
    Portion J (.inl a) (.inl b) (tab I a b d) R' (24*ρ+27*α)
      (portId J d (up m lo)) (portId J d (up m hi)) vs
      (guaranteed J (.inl x) (.inl y) β α parts vs.length) vs.length := by
  intro J d α vs
  have rn : 0 ≤ ρ := by have := sc.rn; have := sc.pos; grind
  have inx := refined_inside pos orig ok m
  rw [← eq] at inx outside
  have mx : Strip.loc (.inl a) (.inl b) (up m lo) = .inl x := by rw [up_loc,src]
  have my : Strip.loc (.inl a) (.inl b) (up m hi) = .inl y := by rw [up_loc,dst]
  have ad := placed d (markers (.inl x) (.inl y) parts) β rn mx
    (.head _) (Carve.Band.last_mem s.seq.path.1) inx

  have free : Grid.fee J (.inl a) R' (.inl y)
      ((d.makeBook J (.inl a) (.inl b)).node J (.inl a) (.inl b) (portId J d (up m hi))) = 0 := by
    rw [port_node,my,self_fee]
  dsimp only [vs]
  rw [← eq]
  exact s.assemble sc outside (Nat.le_refl _) ad free

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
