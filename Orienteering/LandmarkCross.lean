import Orienteering.LandmarkStage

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

variable {anc : List V}

theorem fixed_price (grid : Mix.Grid I A b.x l r η limit m js)
    (path : Rooted I A anc H) (u : τ ≤ Loops.saving I (run I A l).periods anc H)
    (us ws : V → List (Atom V)) (zs : List V) :
    Return.budget I A (reroute b H) l r η t us ws anc zs W L R ≤
      Loops.cost b I A l r η t us ws zs L R W τ 0 H.length := by
  have shift := path.change grid
  obtain ⟨v,v'⟩ := balance_le b I A l r us ws zs L R
  obtain ⟨_,w,k,p⟩ := extra_le I.vertices.length (H.length+6*I.vertices.length+1) η t 0 0 grid.mesh
  unfold baseCost at v v'
  unfold edgeError at k p
  unfold Loops.saving at u
  unfold Loops.cost Return.budget
  apply greatest_le
  · simp only [sideBill,Restricted.bill,Plan.change,reroute]
    grind
  · simp only [Mix.budget,Plan.change,reroute]
    grind
  simp only [sideBill,Restricted.bill,Plan.change,reroute]
  grind


theorem cross (a : Pair I A (reroute b H') l r η limit t m js us ws anc zs β W L R)
    (d : Through (Landmark.Step I A (run I A l).periods anchors z₀ α) ms H H')
    (area : Fits I A b l t anchors z₀ β W L R)
    (path : Rooted I A anc H')
    (enough : α ≤ Loops.saving I (run I A l).periods anc H')
    (listed : p ∈ blockList I (run I A l).periods (run I A l).last)
    (left : minimalAt I A b l t zs (inBlock I p)) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : Series.menu I A b l r η m ms H' ⊆ slot.menu) :
    Bridge slot (4*l) (Loops.cost b I A l r η t us ws zs L R W α 0 H'.length) (atPlan I A b l p H) (ordinaryAt I A (reroute b H') r ys) := by
  have stage : Stage I A b l t us zs p ms slot :=
    ⟨a.grid.sides.1,a.pos,a.lo,a.incl,listed,left,target,base,
      fun _ e => items (List.mem_append.mpr (.inl e))⟩
  have last := a.bridge left right target base (fun _ e => items (List.mem_append.mpr (.inr e)))
  have le : baseCost b I (run I A l).periods us zs L R + W + 6*t - α ≤
      Loops.cost b I A l r η t us ws zs L R W α 0 H'.length := by
    have h := (balance_le b I A l r us ws zs L R).1
    have k := (extra_le I.vertices.length (H'.length+6*I.vertices.length+1) η t 0 0 a.grid.mesh).1
    unfold Loops.cost
    grind
  have bound := fixed_price a.grid path enough us ws zs (b := b) (L := L) (R := R) (W := W) (t := t)
  exact (bridge stage area le d).1.append
    (raise_price last (fun _ e => e) rfl (Rat.add_le_add_left.mpr bound))

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
