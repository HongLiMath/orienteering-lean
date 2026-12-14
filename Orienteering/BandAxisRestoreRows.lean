import Orienteering.BandAxisInternal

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


def originalWalks (I : Instance V) (a : V) (D : DP.Labels (Node V m))
    (net : Program.Network (Node V m)) (i j n : Nat) (h : Rat) :=
  (rows (subdivide I m) (.inl a) D net i j n h).map
    (fun entry => entry.path.filterMap Refine.restore)

omit [DecidableEq V] in
theorem walk_count (I : Instance V) (a : V) (D : DP.Labels (Node V m))
    (net : Program.Network (Node V m)) (i j n : Nat) (h : Rat) :
    (originalWalks I a D net i j n h).length ≤ Program.columns n + 1 := by
  rw [originalWalks,List.length_map]
  exact rows_count ..

theorem restore_at (ok : Program.Valid (subdivide I m) (.inl a) (.inl b) net D)
    (left : D.vertex i = .inl x) (right : D.vertex j = .inl y) (ne : i ≠ j)
    (new : ∀ v, assigned D i j (.inl v) → v ∉ L.past t₁ ∧ v ∈ L.past t₂)
    (path : Program.Joins net i j menu) (sel : DP.Selection menu chosen)
    (pn : 0 < n) (pos : 0 ≤ h) (steps : menu.length ≤ 2*n)
    (fit : DP.cost chosen + (menu.length:Rat)*tick n h ≤ Program.limit n h) :
    ∃ o ∈ originalWalks I a D net i j n h,
      DP.score chosen ≤ value I (Loops.fresh L t₁ t₂ (route x y o)) ∧
      length I x y o + I.d a x - I.d a y ≤ DP.cost chosen + (menu.length:Rat)*tick n h := by
  obtain ⟨q,mq,claim,len⟩ := row_at ok ne path sel pn pos steps fit
  rw [left,right,fresh_value] at claim
  rw [left,right,Refine.original,Refine.original] at len
  obtain ⟨short,keep⟩ := restore_walk I m L _ new x y q.path
  rw [muted_length] at short
  exact ⟨_,List.mem_map.mpr ⟨q,mq,rfl⟩,Rat.le_trans claim keep,by grind⟩

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
