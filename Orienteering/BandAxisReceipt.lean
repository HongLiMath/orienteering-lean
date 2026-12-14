import Orienteering.BandAxisPick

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


/-- A route through the original network after removing subdivision
vertices. Its lines record the reference cost and the separate charge
for long connectors in the original units. -/
def Receipt (I : Instance V) (N : Program.Network V) (i j : Nat)
    (q ref fee w price : Rat) (n : Nat) :=
  ∃ ls : List (Program.Line V),
    (∀ d ∈ ls, Program.Verified I 0 0 d) ∧
    total Program.Line.reference ls = ref ∧ total Program.Line.connector ls = fee ∧
    DP.target (ls.map Program.Line.slot) = q ∧ w ≤ DP.hi (ls.map Program.Line.slot) ∧
    DP.base (ls.map Program.Line.slot) ≤ price ∧
    Program.Joins N i j (ls.map Program.Line.slot) ∧ ls.length ≤ n

omit [DecidableEq V] in
theorem join_paths (l : Program.Joins N i p menu₁) (r : Program.Joins N p j menu₂) :
    Program.Joins N i j (menu₁ ++ menu₂) := by
  induction l with
  | empty => exact r
  | next m _ ih => exact .next m (ih r)

theorem Receipt.one (m : e ∈ N.arcs) (src : e.src = i) (dst : e.dst = j)
    (rep : Loops.Represents I a e q ref fee) (g : w ≤ e.credit)
    (c : e.cost ≤ price) (pos : 1 ≤ n) : Receipt I N i j q ref fee w price n := by
  obtain ⟨l,ok,x,y,eq⟩ := rep.line
  refine ⟨[l],by simpa using ok,?_,?_,?_,?_,?_,?_,pos⟩
  · rw [total,x,total,Rat.add_zero]
  · rw [total,y,total,Rat.add_zero]
  · simp [eq,DP.target,total,Rat.add_zero]
  · simpa [eq,DP.hi,total,Rat.add_zero] using g
  · simpa [eq,DP.base,total,Rat.add_zero] using c
  rw [List.map_cons,eq]
  exact .next (fun z mem => by obtain rfl := List.mem_singleton.mp mem; exact ⟨m,src,dst⟩) (.empty _)

omit [DecidableEq V] in
theorem Receipt.append (l : Receipt I N i p q ref fee w price n)
    (r : Receipt I N p j q' ref' fee' w' price' M) :
    Receipt I N i j (q+q') (ref+ref') (fee+fee') (w+w') (price+price') (n+M) := by
  obtain ⟨ls,ok,a,b,c,d,e,f,g⟩ := l
  obtain ⟨rs,ok',a',b',c',d',e',f',g'⟩ := r
  refine ⟨ls++rs,fun _ m => (List.mem_append.mp m).elim (ok _) (ok' _),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [total_append,a,a']
  · rw [total_append,b,b']
  · rw [List.map_append,DP.target,total_append]; unfold DP.target at c c'; rw [c,c']
  · rw [List.map_append,DP.hi,total_append]; unfold DP.hi at d d'; grind
  · rw [List.map_append,DP.base,total_append]; unfold DP.base at e e'; grind
  · rw [List.map_append]; exact join_paths f f'
  rw [List.length_append]
  exact Nat.add_le_add g g'

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
