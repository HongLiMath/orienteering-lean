import Orienteering.BandAxisIssueWalk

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


theorem issue_walk (ok : Program.Valid (subdivide I m) (.inl a) (.inl b) net D)
    (src : D.vertex i = .inl x) (dst : D.vertex j = .inl y)
    (new : ∀ v, assigned D i j (.inl v) → v ∉ L.past t₁ ∧ v ∈ L.past t₂)
    (ne : i ≠ j)
    (path : Loops.Aligned (subdivide I m) (.inl a) net i j cols ref 0)
    (pn : 0 < n) (pos : 0 ≤ h) (size : cols.length ≤ 2*n)
    (sel : DP.Selection (row cols α price₁ price₂).slots chosen) :
    0 ≤ DP.cost chosen ∧
    (DP.cost chosen - 0 + (cols.length:Rat)*tick n h ≤ Program.limit n h →
      ∃ p ∈ originalWalks I a D net i j n h,
        DP.score chosen ≤ value I (Loops.fresh L t₁ t₂ (route x y p)) ∧
        length I x y p + I.d a x - I.d a y ≤ DP.cost chosen + (cols.length:Rat)*tick n h) := by
  obtain ⟨slots,arcs,join,walk,count,gain,bound⟩ := follow_choice path sel
  refine ⟨Rat.le_trans (join.nonneg walk ok.nonneg) bound,fun cap => ?_⟩
  obtain ⟨p,mem,g,c⟩ := restore_at ok src dst ne new join walk pn pos
    (by rw [count]; exact size) (by rw [count]; grind)
  rw [count] at c
  exact ⟨p,mem,Rat.le_trans gain g,by grind⟩

theorem aligned_pos {vs₀ : List (Column V)} (path : Loops.Aligned I a N i j vs₀ ref fee)
    (ne : i ≠ j) : 1 ≤ vs₀.length := by
  cases path with
  | nil => contradiction
  | cons => simp

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
