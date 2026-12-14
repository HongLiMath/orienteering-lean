import Orienteering.BandAxisOuter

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


theorem Receipt.walk (o zs : List V)
    (offer : (⟨i,j,.walk y zs⟩ : Proposal V) ∈ BK.fixed)
    (size : j ≤ BK.ports.length+1) (start : BK.node I a b i = x)
    (last : BK.node I a b j = y)
    (sub : (BK.states I a b).past i ⊆ (BK.states I a b).past j)
    (gain : w ≤ value I (Loops.fresh (BK.states I a b) i j (route x y zs)))
    (cost : length I x y zs + I.d a x - I.d a y ≤ price) (pos : 1 ≤ n) :
    Receipt I (BK.network I a b) i j (reward I x y o)
      (length I x y o - (I.d a y - I.d a x)) 0 w price n := by
  subst x
  let L := BK.states I a b
  let x := L.vertex i
  let e := emitAt I a L ⟨i,j,.walk y zs⟩
  have mem : e ∈ (BK.network I a b).arcs :=
    in_networkAt (List.mem_append.mpr (.inl offer)) (acceptable.mpr ⟨size,sub⟩)
  have len : e.cost = length I x y zs + I.d a x - I.d a y + 2*0 := by
    change _ + 2*Orienteering.Grid.step I a y (BK.node I a b j) = _
    rw [last,self_step]
  have rep : Loops.Represents I a e (reward I x y o)
      (length I x y o - (I.d a y - I.d a x - 0)) 0 :=
    .walk x y o zs 0 Rat.le_refl (fun v => v ∈ Loops.fresh L i j (route x y zs))
      (fun _ m => (fresh_mem.mp m).1) (Strip.same_value ..) len
  rw [show I.d a y - I.d a x - 0 = I.d a y - I.d a x by grind] at rep
  exact Receipt.one mem rfl rfl rep gain (by rw [len]; change length I x y zs + I.d a x - I.d a y ≤ price at cost; grind) pos

variable {d' : Draft (Node V m)}

theorem walk_fixed (sel : o ∈ recovered I a b d' n h lo hi) :
    let draft := outer I a b d' n h
    (⟨portId I draft lo,portId I draft hi,.walk (Strip.loc a b hi) o⟩ : Proposal V) ∈
      (draft.makeBook I a b).fixed := by
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨lo,Strip.all_states I lo,
    List.mem_flatMap.mpr ⟨hi,Strip.all_states I hi,List.mem_map.mpr ⟨o,sel,rfl⟩⟩⟩))

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
