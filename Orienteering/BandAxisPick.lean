import Orienteering.BandAxisRestoreRows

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


/-- Extract actual arcs after the common multiplier and the position
of the reward change have been chosen. The network may pay more than
the advertised reward, but need not pay any more in length. -/
theorem follow_choice {vs₀ : List (Column V)} (path : Loops.Aligned I a N i j
      vs₀ ref fee)
    (sel : DP.Selection (row vs₀ α price₁ price₂).slots arcs) :
    ∃ (slots : List (DP.Slot V)) (walk : List (DP.Arc V)),
      Program.Joins N i j slots ∧ DP.Selection slots walk ∧
      slots.length = vs₀.length ∧ DP.score arcs ≤ DP.score walk ∧
      DP.cost walk ≤ DP.cost arcs := by
  induction path generalizing arcs with
  | nil =>
    cases sel
    exact ⟨[],[],.empty _,.nil,rfl,Rat.le_refl,Rat.le_refl⟩
  | @cons i j k d ds x y f g here rest ih =>
    change DP.Selection (d.atPair price₁ price₂ :: (row ds α price₁ price₂).slots) arcs at sel
    cases sel with
    | @cons _ e _ es m sel =>
      obtain ⟨w,mw,src,dst,big,small,_⟩ := here e m
      obtain ⟨ss,ws,joins,tail,cnt,q,cost⟩ := ih sel
      let s := DP.Slot.mk d.target w.cost w w [w]
      refine ⟨s::ss,w::ws,.next ?_ joins,.cons (.head _) tail,by simp [cnt],?_,?_⟩
      · intro v m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨mw,src,dst⟩
      · change e.credit + DP.score es ≤ w.credit + DP.score ws
        grind
      change w.cost + DP.cost ws ≤ e.cost + DP.cost es
      grind

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
