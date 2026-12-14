import Orienteering.MixOffer

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

variable {τ W β : Rat} {zs ys rs : List V} {us : V → List (Atom V)}
  {L R : Discount.Gap.Slot V → Rat} {slot : DP.Slot V} {o : Plan V} {n : Nat}
  {g : Wood V} {anchors : List V} {Y : Region V}

variable (a₀ : Setup I A o l r η limit τ m js us anchors zs Y (members rs) β W L R)


def entries (I : Instance V) (o : Plan V) (g : Wood V) (ys vs : List V) :=
  (Wood.views ys vs).map fun z => o.offer I z.1 (paid I o.H g z.1)

theorem entries_size (I : Instance V) (o : Plan V) (g : Wood V) (ys vs : List V) :
    (entries I o g ys vs).length = vs.length ∧
      ∀ e ∈ entries I o g ys vs, e.credit ≤ value I (e.emit ++ [o.y]) ∧
        e.emit.length ≤ 2*(o.H.length + g.links.length*(o.n+2) + 2*o.gaps.length)+1 := by
  refine ⟨by rw [entries,List.length_map,Wood.views_size],?_⟩
  intro e m
  obtain ⟨⟨ls,v⟩,_,rfl⟩ := List.mem_map.mp m
  refine ⟨o.valid I _ _,Nat.le_trans (o.size I ls (paid I o.H g ls)) ?_⟩
  have := Nat.mul_le_mul_right (o.n+2)
    (show (paid I o.H g ls).length ≤ g.links.length from List.length_filter_le _ _)
  omega

theorem Setup.bridge (p : Window I A o.H l r η k f) (mk : k ≤ m)
    (trace : Blocks (a₀.grid.hierarchy p) f.graph (members rs) (members ys))
    (ord : Wood.Order (Charged (a₀.grid.hierarchy p) f.graph g.graph (members ys)) (members ys) Z vs)
    (conn : Connected g.graph (members ys) full)
    (pins : ∀ ⦃v⦄, A v = true → Z v) (used : Prune.Sub (onPath o.H) Z)
    (extra : ∃ u z, ∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph u z).edge i j)
    (distinct : NoRepeat g.links)
    (inside : ∀ ⦃i j⦄, g.graph.edge i j → (seed I o.H).name i = (seed I o.H).name j →
      (seed I o.H).graph.edge i j)
    (size : g.links.length ≤ n)
    (tight : ∀ ⦃i j⦄, g.graph.edge i j → (seed I o.H).name i ≠ (seed I o.H).name j →
      I.d i j ≤ prices (run I A l).periods (across i j) + 2*error I.vertices.length η)
    (target : slot.target = reward I o.x o.y zs)
    (base : slot.base = 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)))
    (items : entries I o g ys vs ⊆ slot.menu) :
    Bridge slot (4*l) (budget I A o l η τ us anchors zs W L R n)
      (rewardSet I Z) (rewardSet I (members ys)) := by
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨whole,sub,S,pt⟩ := ord.stage (f := g) conn mem
  have found := mem
  rw [← Wood.views_eq] at found
  obtain ⟨⟨xs,w⟩,m,eq⟩ := List.mem_map.mp found
  cases eq
  have step : Step I A o.H f g xs :=
    ⟨p.tree,extra,distinct,whole,fun _ a => sub (pins a),used.trans sub,inside⟩
  obtain ⟨credit,le⟩ := a₀.entry p mk trace step pt size tight
  refine ⟨o.offer I xs (paid I o.H g xs),items (List.mem_map.mpr ⟨_,m,rfl⟩),
    by rw [credit]; exact Rat.le_refl,?_⟩
  rw [target,base]
  exact le


end Mix

end Orienteering.Growth.Completion
