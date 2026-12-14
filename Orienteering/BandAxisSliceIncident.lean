import Orienteering.BandAxisSliceSplit

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Carve.Band Carve.Band.Boundary
variable {l r b σ γ δ : Rat} {u w : V} {e : V × V} {fs gs hs ds ts : Pairs V}

variable {S : Slice I a R l r x u v w y fs hs ts gs}
  {mid : List (Part V)} {ps : List (Part V)}


omit [DecidableEq V] in
theorem incident_coordinate {f : V × V} (tr : Trail x y es) (mem : f ∈ es)
    (h : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)
    (d : I.d e.1 e.2 ≤ R) (a : V) :
    ∃ z ∈ chain x es, I.d a e.1 ≤ I.d a z + R ∧ I.d a z ≤ I.d a e.1 + R := by
  obtain ⟨l,r⟩ := member_arc tr mem
  have ge := I.nonneg e.1 e.2
  have t := I.triangle a e.1 e.2
  have w := I.triangle a e.2 e.1
  rw [I.symm e.2 e.1] at w
  rcases h with h|h|h|h
  · exact ⟨_,l,by grind⟩
  · exact ⟨_,r,by grind⟩
  · exact ⟨_,l,by grind⟩
  exact ⟨_,r,by grind⟩

omit [DecidableEq V] in
theorem Slice.incident (S : Slice I a R l r x u v w y fs hs ts gs) {f : V × V} (mem : f ∈ fs++(hs++(ts++gs)))
    (h : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)
    (d : I.d e.1 e.2 ≤ R) (pre : l+32*R ≤ I.d a e.1)
    (side : I.d a e.1 ≤ r-32*R ∨ r+32*R ≤ I.d a e.1) :
    (f ∈ hs ∧ I.d a e.1 ≤ r-32*R) ∨ (f ∈ gs ∧ r+32*R ≤ I.d a e.1) := by
  have pos := S.pos
  simp only [List.mem_append] at mem
  rcases mem with mf|mh|mt|mg
  · obtain ⟨z,mz,low,high⟩ := incident_coordinate S.start.left mf h d a
    have up := S.start.upper (Rat.le_of_lt pos) (List.ne_nil_of_mem mf) mz
    grind
  · obtain ⟨z,mz,low,high⟩ := incident_coordinate S.stop.left mh h d a
    have up := S.low mz
    exact .inl ⟨mh,by grind⟩
  · obtain ⟨z,mz,low,high⟩ := incident_coordinate S.next.left mt h d a
    obtain ⟨up,down⟩ := S.gap_band (List.ne_nil_of_mem mt) mz
    grind
  obtain ⟨z,mz,low,high⟩ := incident_coordinate S.next.right mg h d a
  have up := S.high (List.ne_nil_of_mem mg) mz
  exact .inr ⟨mg,by grind⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
