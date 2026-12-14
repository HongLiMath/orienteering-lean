import Orienteering.BandAxisDrawBook

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {draft : Draft (Node V m)} {lo hi : Strip.State V} {s : Calibration.Choice}

variable {inner : Program.Network (Node V m)} {labels : DP.Labels (Node V m)}


def outsideRows (N n : Nat) := N*N+(Strip.space N+2)*(Strip.space N+2)+
  Strip.space N*(Strip.space N*(Program.columns n+1))

theorem outside_rows_poly {f : Nat → Nat} (a : Poly f) :
    Poly (fun N => outsideRows N (f N)) := by
  have states := Poly.space.plus (constant 2)
  have cols := (((constant 256).times a).times a).plus (constant 1)
  exact (Poly.square.plus (states.times states)).plus (Poly.space.times (Poly.space.times cols))

theorem outer_card (a b : V) (R : Rat) (n : Nat)
    (u : FitsSize ((RouteTable.tab I a b draft).network (subdivide I m) (.inl a) (.inl b)) k) :
    let d := RouteTable.outer I a b draft n R
    Card I (d.makeBook I a b) (Strip.space I.vertices.length+2)
      (outsideRows I.vertices.length n) (pathSize (k+2) n) := by
  intro d
  let N := I.vertices.length
  let w := d.makeBook I a b
  have count : d.extraWalks.length ≤ Strip.space N * (Strip.space N * (Program.columns n + 1)) := by
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
    intro lo _
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
    intro hi _
    rw [List.length_map]
    exact RouteTable.walk_count ..
  obtain ⟨st,fx⟩ := prepare_size I a b [] d.extraWalks [] 0 0 0
  have ports : w.ports.length+2 ≤ Strip.space N+2 := Nat.add_le_add_right st _
  refine ⟨ports,?_,?_,?_⟩
  · intro p m
    change p ∈ borders I a b ++ [] at m
    rw [List.append_nil] at m
    exact back_size I a b m
  · change (w.fixed++[]).length ≤ _
    rw [List.append_nil]
    exact Nat.le_trans fx (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul ports ports) _) count)
  intro p fixed
  change p ∈ w.fixed++[] at fixed
  rw [List.append_nil] at fixed
  apply Payload.fixed (ps:=[]) (I:=I) (a:=a) (t:=b) (ex:=d.extraWalks) _ fixed
  intro p h
  obtain ⟨lo,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨hi,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨xs,m,rfl⟩ := List.mem_map.mp h
  exact u.restored m


end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
