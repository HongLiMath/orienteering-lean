import Orienteering.BandAxisBridge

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

variable {cs ds : List (Column (Node V m))} {save' : Rat} {xs ys : List V}


/-- All strips are indexed by one price grid. The columns live on
the subdivision, but every selection is realized in the original network. -/
def Through (I : Instance V) (N : Program.Network V) (book : Book (Node V m))
    (n : Nat) (h ε : Rat) (i j : Nat) (q ref fee save : Rat) (k out : Nat) :=
  ∃ cs : List (Column (Node V m)),
    Realize I N i j n h cs ref fee out ∧
    (∀ c ∈ cs, Coherent book.grid (top book.limit book.tasks) ε c) ∧
    total Column.target cs = q ∧
    total Column.base cs + save ≤ 2*ref - fee ∧ cs.length ≤ k

omit [DecidableEq V] in
theorem Through.add (pn : 0 < n) (pos : 0 ≤ h)
    (l : Through I N book n h ε i p q ref fee save K U)
    (r : Through I N book n h ε p j q' ref' fee' save' M H) :
    Through I N book n h ε i j (q+q') (ref+ref') (fee+fee') (save+save') (K+M) (U+H) := by
  obtain ⟨cs,path,a,b,c,d⟩ := l
  obtain ⟨ds,path',a',b',c',d'⟩ := r
  refine ⟨cs++ds,Realize.append pn pos path path',fun _ m =>
    (List.mem_append.mp m).elim (a _) (a' _),?_,?_,?_⟩
  · rw [total_append,b,b']
  · rw [total_append]; grind
  rw [List.length_append]; exact Nat.add_le_add d d'

theorem Through.bridge (d : Draft V) (I : Instance V) (a b x y : V)
    (book : Book (Node V m)) (ε : Rat) (pn : 0 < n) (pos : 0 ≤ h) :
    Through I ((d.makeBook I a b).network I a b) book n h ε
      (portId I d (.before x y)) (portId I d (.after x y)) 0
      (Orienteering.Grid.step I a x y) (Orienteering.Grid.step I a x y) 0 1 1 := by
  let f := Orienteering.Grid.step I a x y
  let e : DP.Arc (Node V m) := ⟨0,0,[],0,f,0⟩
  refine ⟨[toll _ f],realize_toll pn pos (Receipt.bridge ..),?_,?_,?_,Nat.le_refl _⟩
  · intro v mem
    obtain rfl := List.mem_singleton.mp mem
    exact constant_column e _ _ _ (grid_price book.tasks book.limit book.mesh book.times)
  · exact Rat.add_zero 0
  change f + 0 + 0 ≤ 2*f - f
  grind

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
