import Orienteering.BandAxisRawPath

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


def orderSub (m N : Nat) := N+N*(N*m)
def widthSub (m N : Nat) := (orderSub m N+6)*(N+1)

theorem sub_poly (m : Nat) : Poly (orderSub m) :=
  input.plus (input.times (input.times (constant _)))

theorem width_poly (m : Nat) : Poly (widthSub m) :=
  ((sub_poly m).plus (constant _)).times Poly.succ

omit [DecidableEq V] in
theorem steps_eq (I : Instance V) (m : Nat) :
    RouteTable.steps I m = widthSub m I.vertices.length := by
  change ((Refine.all I m).length+6)*(I.vertices.length+1) = _
  rw [all_length]; rfl

def outerCap (N n k : Nat) :=
  let states := Strip.space N+2
  let extra := Strip.space N * (Strip.space N * (Program.columns n + 1))
  states + (N*N+states*states+extra) + (pathSize (k+2) n + 2)

theorem outside_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun N => outerCap N (f N) (g N)) := by
  have states := Poly.space.plus (constant 2)
  have cols := (((constant 256).times a).times a).plus (constant 1)
  have extra := Poly.space.times (Poly.space.times cols)
  have arcs := (Poly.square.plus (states.times states)).plus extra
  exact (states.plus arcs).plus ((path_poly (b.plus (constant 2)) a).plus (constant 2))

theorem outer_size (a b : V) (R : Rat) (n : Nat)
    (u : FitsSize ((RouteTable.tab I a b draft).network (subdivide I m) (.inl a) (.inl b)) k) :
    let d := RouteTable.outer I a b draft n R
    FitsSize ((d.makeBook I a b).network I a b) (outerCap I.vertices.length n k) := by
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
  have lines : (w.network I a b).arcs.length ≤ N*N+(Strip.space N+2)*(Strip.space N+2)+
      Strip.space N*(Strip.space N*(Program.columns n+1)) := by
    refine Nat.le_trans (networkAt_size ..) ?_
    change (w.fixed++[]).length ≤ _
    rw [List.append_nil]
    exact Nat.le_trans fx (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul ports ports) _) count)
  refine ⟨?_,Nat.le_trans lines (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)),?_⟩
  · change w.ports.length+1 ≤ _
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) ports)
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  intro e mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  have fixed : p ∈ w.fixed++[] := (List.mem_filter.mp h).1
  rw [List.append_nil] at fixed
  refine Nat.le_trans (Payload.volume_le ..) (Nat.le_trans (Nat.add_le_add_right ?_ 2)
    (Nat.le_add_left ..))
  apply Payload.fixed (ps:=[]) (I:=I) (a:=a) (t:=b) (ex:=d.extraWalks) _ fixed
  intro p h
  obtain ⟨lo,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨hi,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨xs,m,rfl⟩ := List.mem_map.mp h
  exact u.restored m

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
