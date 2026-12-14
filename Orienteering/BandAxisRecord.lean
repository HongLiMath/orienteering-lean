import Orienteering.BandAxisReceipt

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


def RecordAt (I : Instance V) (N : Program.Network V) (n : Nat) (q ref fee R : Rat) :=
  ∃ s ss, s.price = 0 ∧ DP.Chain q (DP.lo s.slots) (s::ss) ∧
    ∀ v ∈ s::ss, Program.StageProof I N n q ref fee R v

omit [DecidableEq V] in
theorem Receipt.finish (h : Receipt I N 0 N.sink q ref fee w price M)
    (gain : q ≤ w) (room : price ≤ Program.reserve ref fee R) (size : M ≤ 2*n) :
    RecordAt I N n q ref fee R := by
  obtain ⟨ls,ok,r₁,r₂,qt,reach,cost,path,cnt⟩ := h
  let s := finalStage ls
  have stage : Program.StageProof I N n q ref fee R s := by
    refine ⟨⟨0,ls,Rat.le_refl,(Rat.mul_zero _).symm,rfl,ok,r₁,r₂,?_⟩,qt,
      Rat.le_refl,path,?_⟩
    · have balance := Program.totals ok
      rw [r₁,r₂] at balance
      unfold Program.reserve at room
      simp only [s,finalStage]
      grind
    change (ls.map Program.Line.slot).length ≤ 2*n
    rw [List.length_map]
    exact Nat.le_trans cnt size
  exact ⟨s,[],rfl,.step (.done (Rat.le_trans gain reach)),by simpa using stage⟩

omit [DecidableEq V] in
theorem separate_choice (sel : DP.Selection (menu₁ ++ menu₂) arcs) :
    ∃ ls rs, arcs = ls ++ rs ∧ DP.Selection menu₁ ls ∧ DP.Selection menu₂ rs := by
  induction menu₁ generalizing arcs with
  | nil => exact ⟨[],arcs,rfl,.nil,sel⟩
  | cons d ds ih =>
    cases sel with
    | cons m tail =>
      obtain ⟨ls,rs,rfl,l,r⟩ := ih tail
      exact ⟨_::ls,rs,rfl,.cons m l,r⟩

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
