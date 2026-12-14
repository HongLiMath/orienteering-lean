import Orienteering.BandAxisRealStrip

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


/-- The endpoints are already paid for by the adjacent strips. -/
theorem Receipt.bridge (d₀ : Draft V) (I : Instance V) (a b x y : V) :
    Receipt I ((d₀.makeBook I a b).network I a b)
      (portId I d₀ (.before x y)) (portId I d₀ (.after x y)) 0
      (Orienteering.Grid.step I a x y) (Orienteering.Grid.step I a x y)
      0 (Orienteering.Grid.step I a x y) 1 := by
  let B := d₀.makeBook I a b
  let z : Proposal V := ⟨portId I d₀ (.before x y),portId I d₀ (.after x y),.link⟩
  let e := emitAt I a (B.states I a b) z
  have ok : z ∈ B.all := List.mem_append.mpr (.inl (long_link ..))
  have mem : e ∈ (B.network I a b).arcs := by
    apply in_networkAt ok
    refine acceptable.mpr ⟨portId_valid I d₀ a b (.after x y),?_⟩
    change ((d₀.makeBook I a b).states I a b).past (portId I d₀ (.before x y)) ⊆
      ((d₀.makeBook I a b).states I a b).past (portId I d₀ (.after x y))
    rw [port_past,port_past]
    exact List.Subset.refl _
  have cost : e.cost = Orienteering.Grid.step I a x y := by
    change Orienteering.Grid.step I a (B.node I a b (portId I d₀ (.before x y)))
      (B.node I a b (portId I d₀ (.after x y))) = _
    dsimp only [B]
    rw [port_node,port_node]
    rfl
  rw [← cost]
  exact Receipt.one mem rfl rfl (a := a) .link Rat.le_refl Rat.le_refl (Nat.le_refl _)

variable {Z : Type}

def toll (Z : Type) (f : Rat) : Column Z :=
  let e : DP.Arc Z := ⟨0,0,[],0,f,0⟩
  ⟨0,f,[e],fun _ => e⟩

omit [DecidableEq V] in
theorem realize_toll (pn : 0 < n) (pos : 0 ≤ h)
    (r : Receipt I N i j 0 fee fee 0 fee 1) :
    Realize I N i j n h [toll Z fee] fee fee 1 := by
  intro α p q arcs sel
  cases sel with
  | cons mem rest =>
    cases rest
    obtain rfl := List.mem_singleton.mp mem
    change fee ≤ fee + 0 ∧ (_ → Receipt I N i j (0+0) fee fee (0+0)
      (fee + 0 + ((1:Nat):Rat)*tick n h) 1)
    rw [Rat.add_zero,Rat.add_zero]
    refine ⟨Rat.le_refl,fun _ => ?_⟩
    obtain ⟨ls,ok,ref,charge,target,value,cost,path,size⟩ := r
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := 1)) (tick_spec pn pos).1
    exact ⟨ls,ok,ref,charge,target,value,by grind,path,size⟩

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
