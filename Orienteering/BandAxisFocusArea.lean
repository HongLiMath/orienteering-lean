import Orienteering.BandAxisSliceData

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


def focus (sm : Strip.Small I a R vs) (len : 2 ≤ vs.length) : Area I a R where
  marks us := List.IsInfix vs us
  single x h := by have k := h.sublist.length_le; simp only [List.length_cons,List.length_nil] at k; omega
  side _ _ big h := no_cross big h sm

omit [DecidableEq V] in
theorem Isolated.identify (h : Isolated I a R us vs)
    (k : List.IsInfix zs us) (sm : Strip.Small I a R zs) (m : List.IsInfix vs zs)
    (len : 2 ≤ vs.length) : vs = zs := by
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil vs (by rintro rfl; simp at len)
  have l := h zs k sm z (m.subset mz) mz
  have t := l.sublist.length_le
  obtain ⟨pre,post,rfl⟩ := m
  rw [List.length_append,List.length_append] at t
  have a : pre = [] := List.length_eq_zero_iff.mp (by omega)
  have b : post = [] := List.length_eq_zero_iff.mp (by omega)
  simp [a,b]

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
