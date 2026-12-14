import Orienteering.BandAxisGetWalk

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace RouteTable
open Program
variable {N : Program.Network V} {L : DP.Labels V} {i j t₁ t₂ : Nat} {b : V}
  {e : DP.Arc V} {l : DP.Labels V} {ss : List (DP.Slot V)}
  {arcs : List (DP.Arc V)} {P : DP.Graph V} {entry : DP.Entry V} {R h : Rat}

variable {D : DP.Labels (Node V m)} {net : Program.Network (Node V m)}
  {menu : List (DP.Slot (Node V m))} {chosen : List (DP.Arc (Node V m))}
  {cols : List (Column (Node V m))} {ref fee price₁ price₂ : Rat}
  {book : Book (Node V m)} {lo hi : Strip.State V}

variable {q q' w w' price price' ref' fee' : Rat} {p : Nat}
  {arc : DP.Arc V} {menu₁ menu₂ : List (DP.Slot V)}

variable {c : Parameters} {g β ρ : Rat} {nn : 0 ≤ β} {d₀ : Draft V}
  {o : List V} {BK : Book V}

variable {d' : Draft (Node V m)} {ε save : Rat}


theorem realize_strip (d' : Draft (Node V m))
    (pn : 0 < n) (pos : 0 ≤ h) (size : cols.length ≤ 2*n)
    (sub : Strip.past I a lo ⊆ Strip.past I a hi)
    (inside : x ∉ Strip.past I a lo ∧ x ∈ Strip.past I a hi)
    (src : Strip.loc a b lo = x) (dst : Strip.loc a b hi = y)
    (quota : total Column.target cols = reward I x y o)
    (path : let J := subdivide I m
            let A : Node V m := .inl a
            let Z : Node V m := .inl b
            Loops.Aligned J A ((d'.makeBook J A Z).network J A Z)
              (portId J d' (up m lo)) (portId J d' (up m hi)) cols ref 0) :
    let d := outer I a b d' n h
    Realize I ((d.makeBook I a b).network I a b) (portId I d lo) (portId I d hi) n h
      cols (length I x y o - (I.d a y - I.d a x)) 0 1 := by
  subst x y
  let J := subdivide I m
  let A : Node V m := .inl a
  let Z : Node V m := .inl b
  let B := d'.makeBook J A Z
  let D := B.states J A Z
  let i := portId J d' (up m lo)
  let j := portId J d' (up m hi)
  let d := outer I a b d' n h
  let L := (d.makeBook I a b).states I a b
  have valid : Program.Valid J A Z (B.network J A Z) D := networkAt_valid .. 
  have lift (s : Strip.State V) (v : V) :
      Sum.inl v ∈ D.past (portId J d' (up m s)) ↔ v ∈ Strip.past I a s := by
    dsimp only [D,B]
    rw [port_past]
    exact up_past ..

  have ne : i ≠ j := by
    intro he
    have r : Sum.inl (Strip.loc a b lo) ∈ D.past j := (lift hi _).mpr inside.2
    rw [← he] at r
    exact inside.1 ((lift lo _).mp r)
  have new (v : V) (m : assigned D i j (.inl v)) :
      v ∉ L.past (portId I d lo) ∧ v ∈ L.past (portId I d hi) := by
    simp only [assigned, decide_eq_true_eq] at m
    have k := m
    dsimp only [L]
    rw [port_past,port_past]
    exact ⟨fun z => k.1 ((lift lo _).mpr z),(lift hi _).mp k.2⟩
  have node (s : Strip.State V) : D.vertex (portId J d' (up m s)) = .inl (Strip.loc a b s) :=
    (port_node J d' A Z _).trans (up_loc ..)
  dsimp only
  intro α p q arcs sel
  obtain ⟨nonneg,restore⟩ := issue_walk valid (node lo) (node hi) new ne path pn pos size sel
  refine ⟨nonneg,fun cap => ?_⟩
  obtain ⟨zs,mem,gain,cost⟩ := restore cap
  rw [quota]
  exact Receipt.walk o zs (walk_fixed (d' := d') (lo := lo) (hi := hi) mem)
    (portId_valid ..) (port_node ..) (port_node ..)
    (by rw [port_past,port_past]; exact sub) gain cost (Nat.le_refl 1)

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
