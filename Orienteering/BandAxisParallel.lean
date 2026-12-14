import Orienteering.BandAxisAtRoute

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


omit [DecidableEq V] in
theorem RecordAt.more (ok : RecordAt I N M q ref fee R) (sz : M ≤ n) :
    RecordAt I N n q ref fee R := by
  obtain ⟨s,ss,h,c,g⟩ := ok
  refine ⟨s,ss,h,c,fun v mem => ?_⟩
  have p := g v mem
  exact ⟨p.records,p.target,p.surcharge,p.joins,Nat.le_trans p.count (Nat.mul_le_mul_left 2 sz)⟩

omit [DecidableEq V] in
theorem RecordAt.move {f : Nat → Nat} (ok : RecordAt I N n q ref fee R)
    (u : Embeds N G f) : RecordAt I G n q ref fee R := by
  obtain ⟨s,ss,h,c,g⟩ := ok
  have path := linked f c
  rw [← low f s.slots] at path
  refine ⟨Program.Parallel.stage f s,ss.map (Program.Parallel.stage f),h,path,fun v mem => ?_⟩
  change v ∈ (s::ss).map (Program.Parallel.stage f) at mem
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp mem
  exact u.prove (g w m)

theorem merge_at (left : Program.Parallel.Ends I a b N L)
    (right : Program.Parallel.Ends I a b G l)
    (recOk : RecordAt I N n q ref fee R ∨ RecordAt I G n q ref fee R) :
    (∃ L, Program.Valid I a b (Program.Parallel.combine N G) L) ∧
      RecordAt I (Program.Parallel.combine N G) n q ref fee R := by
  refine ⟨⟨_,(Program.Parallel.together left right).valid⟩,?_⟩
  rcases recOk with u|v
  · exact u.move (first_side G left.pos)
  exact v.move (second_side N right.pos)

theorem Offers.record (serves : Offers I a b d' (steps I m) R ε area (route a b o))
    (marked : area.marks (route a b o)) (nn : 0 ≤ ε) (nd : (route a b o).Nodup)
    (rad : Grid.Maximum I a (Grid.pairs (route a b o)) R) :
    let d := outer I a b d' (steps I m) R
    RecordAt I ((d.makeBook I a b).network I a b) (Grid.size I) (reward I a b o)
      (excess I a b o) (Grid.connectors I a R a b o) R := by
  have ed : Strip.Ends (Strip.loc a b .start) (Strip.loc a b .finish) (route a b o) :=
    Strip.route_ends a b o
  have pos := Rat.le_of_lt (Grid.Maximum.guessed I rad).2
  have ok := serves.full (steps_bound I m).2.2.2 pos ed nd rad.bound
    (fun v _ => ⟨List.not_mem_nil,I.complete v⟩) ⟨[],[],by simp⟩ (fun _ m _ _ _ _ => m)
  exact Paid.record ok marked nn nd rad

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
