import Orienteering.BandAxisParallel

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
variable {area : Area I a R}

open Program.Parallel
open Series.Landmarks (AllLight networks settingFor samples_or_records AtPath)
variable {G : Program.Network V} {gen : V → V → Rat → Draft (Node V m)}
  {depth factor : Nat}


/-- Each family of candidates is built before a comparison is used
in the proof. The two networks share their source and sink. -/
def joined (I : Instance V) [DecidableEq V] (factor depth : Nat)
    (gen : V → V → Rat → Draft (Node V m)) : Program.Builder V :=
  Program.Parallel.union (networks I (settingFor factor depth))
    (fun a b R =>
      let d := outer I a b (gen a b R) (steps I m) R
      (d.makeBook I a b).network I a b)

theorem join_at (factor depth : Nat) (gen : V → V → Rat → Draft (Node V m))
    (nd : (route a b o).Nodup) (rad : Grid.Maximum I a (Grid.pairs (route a b o)) R)
    (serve : AllLight I a R factor depth (route a b o) →
      ∃ (area : Area I a R) (ε : Rat), area.marks (route a b o) ∧ 0 ≤ ε ∧
        Offers I a b (gen a b R) (steps I m) R ε area (route a b o)) :
    let N := joined I factor depth gen a b R
    (∃ l, Program.Valid I a b N l) ∧ RecordAt I N (steps I m)
      (reward I a b o) (excess I a b o) (Grid.connectors I a R a b o) R := by
  obtain ⟨_,pos⟩ := Grid.Maximum.guessed I rad
  have left : ∃ p, Program.Parallel.Ends I a b
      (networks I (settingFor factor depth) a b R) p := by
    rw [networks,if_pos pos]
    exact ⟨_,Program.Parallel.book ..⟩
  obtain ⟨_,u⟩ := left
  let d := outer I a b (gen a b R) (steps I m) R
  apply merge_at u (Program.Parallel.book I a b (d.makeBook I a b))
  rcases samples_or_records factor depth nd rad with light|done
  · obtain ⟨area,ε,marked,nn,hs⟩ := serve light
    exact .inr (RecordAt.more (hs.record marked nn nd rad) (steps_bound I m).2.2.1)
  exact .inl (RecordAt.more done.2 (steps_bound I m).2.2.1)

theorem joined_records
    (serve : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
        AllLight I a R factor depth (route a b o) →
        ∃ (area : Area I a R) (ε : Rat), area.marks (route a b o) ∧ 0 ≤ ε ∧
        Offers I a b (gen a b R) (steps I m) R ε area (route a b o)) :
    Program.Records I (joined I factor depth gen) (steps I m) := by
  intro a b ne o nd back R rad
  exact join_at factor depth gen nd rad (serve a b ne o nd back R rad)

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
